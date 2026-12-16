-- trureturing-ref: dd54fdd578f86e18e925e7a20dea08bcbc079506
import Target
import OccupiedDiagonalBound
import D5.S1.Words.Patterns.Separable.OccupiedComparison

open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.MinimumCutKernel
open D5.S1.Words.Patterns.Separable.ProperCut
open D5.S1.Words.Patterns.Separable.OccupiedComparison hiding occupiedCount

open private normalizedOccupation occupiedCount occupiedA occupiedRho from Target

theorem occupied_count_eq_pinned_count (n : ℕ) (e : ℤ) :
    occupiedCount n e =
      D5.S1.Words.Patterns.Separable.OccupiedComparison.occupiedCount n e := by
  unfold occupiedCount D5.S1.Words.Patterns.Separable.OccupiedComparison.occupiedCount
  apply Nat.card_congr
  refine
    { toFun := fun p =>
        ⟨⟨⟨p.val, p.property.1, p.property.2.1⟩, p.property.2.2.1⟩, p.property.2.2.2⟩
      invFun := fun p =>
        ⟨p.val.val.val, p.val.val.property.1, p.val.val.property.2, p.val.property, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem occupied_normalized_matches_pinned (e : ℤ) :
    normalizedOccupation e = occupation e := by
  unfold normalizedOccupation occupation rawOccupation
  simp only [occupied_count_eq_pinned_count]
  rfl

theorem occupied_target_of_raw_lower
    (h : ∃ c : ℝ, 0<c ∧ ∀ e : ℤ,
      c/(Real.sqrt (2+(e.natAbs:ℝ))*Real.log (2+(e.natAbs:ℝ))) ≤ rawOccupation e) :
    wishpool_target_prop := by
  obtain ⟨c,hc,h⟩ := h
  have ha : 0 < a := by
    dsimp [a,b]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  unfold wishpool_target_prop
  refine ⟨(2/a)*c,by positivity,?_⟩
  intro e
  rw [occupied_normalized_matches_pinned, occupation, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h e) (by positivity)

theorem wishpool_solution : wishpool_target_prop :=
  occupied_target_of_raw_lower occupied_raw_uniform_lower_bound
