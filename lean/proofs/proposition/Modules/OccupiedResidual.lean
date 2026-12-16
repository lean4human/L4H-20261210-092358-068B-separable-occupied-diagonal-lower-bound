import MixtureKernel
import QuadraticMixture

open Set MeasureTheory Filter
open scoped Topology Interval

theorem occupied_mixture_unit_bound (e : ℤ) : occupiedMixture e ≤ 1 := by
  unfold occupiedMixture powerMixture
  let x := 2+(e.natAbs:ℝ)
  have hx : 0<x := by dsimp [x]; positivity
  apply le_trans (_ : _ ≤ ∫ t in (1/2:ℝ)..3/4, (1:ℝ)) _
  · apply intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_power_in_exponent x hx).intervalIntegrable _ _) intervalIntegrable_const
    intro beta hb
    exact Real.rpow_le_one_of_one_le_of_nonpos (by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) e.natAbs])
      (by linarith [hb.1])
  · norm_num [intervalIntegral.integral_const]

theorem occupied_mixture_even (e : ℤ) : occupiedMixture (-e) = occupiedMixture e := by
  simp only [occupiedMixture, Int.natAbs_neg]

noncomputable def integerMixtureResidual (K : ℕ → ℝ) (e : ℤ) : ℝ :=
  ∑' n : ℕ, K n*(occupiedMixture (e+((n:ℤ)+1)) +
    occupiedMixture (e-((n:ℤ)+1)) - 2*occupiedMixture e)

noncomputable def integerQuadraticLoss (K : ℕ → ℝ) (e : ℤ) : ℝ :=
  ∑' n : ℕ, K n*((occupiedMixture (e+((n:ℤ)+1)))^2 +
    (occupiedMixture (e-((n:ℤ)+1)))^2)

theorem occupied_mixture_residual_on_nat (K : ℕ → ℝ) (n : ℕ) :
    integerMixtureResidual K (n:ℤ) = mixtureLinearResidual K n := by
  unfold integerMixtureResidual mixtureLinearResidual
  congr 1
  funext k
  have hp : ((n:ℤ)+((k:ℤ)+1)).natAbs = n+(k+1) := by
    exact_mod_cast (Int.natAbs_natCast (n+(k+1)))
  have hm : (((n:ℤ)-((k:ℤ)+1)).natAbs:ℝ) = |(n:ℝ)-((k:ℝ)+1)| := by
    rw [int_natAbs_real]
    push_cast <;> rfl
  rw [occupiedMixture,occupiedMixture,occupiedMixture,hp,hm,Int.natAbs_natCast]
  push_cast <;> rfl

theorem integer_mixture_residual_even (K : ℕ → ℝ) (e : ℤ) :
    integerMixtureResidual K (-e) = integerMixtureResidual K e := by
  unfold integerMixtureResidual
  congr 1
  funext n
  rw [show -e+((n:ℤ)+1) = -(e-((n:ℤ)+1)) by ring,
      show -e-((n:ℤ)+1) = -(e+((n:ℤ)+1)) by ring]
  simp only [occupied_mixture_even]
  ring

theorem integer_quadratic_loss_even (K : ℕ → ℝ) (e : ℤ) :
    integerQuadraticLoss K (-e) = integerQuadraticLoss K e := by
  unfold integerQuadraticLoss
  congr 1
  funext n
  rw [show -e+((n:ℤ)+1) = -(e-((n:ℤ)+1)) by ring,
      show -e-((n:ℤ)+1) = -(e+((n:ℤ)+1)) by ring]
  simp only [occupied_mixture_even]
  ring

theorem occupied_mixture_vanishes (scale ε : ℝ) (hs : 0<scale) (he : 0<ε) :
    {e : ℤ | ε ≤ scale*occupiedMixture e}.Finite := by
  let d := (ε/scale)^2
  have hd : 0<d := pow_pos (div_pos he hs) _
  have ht : Tendsto (fun e : ℤ => (occupiedMixture e)^2) cofinite (𝓝 0) :=
    power_mixture_integer_squares_summable.tendsto_cofinite_zero
  have hfin : {e : ℤ | d ≤ (occupiedMixture e)^2}.Finite := by
    have H := ht.eventually_lt_const hd
    simpa only [Set.compl_setOf, not_lt] using Filter.mem_cofinite.mp H
  apply hfin.subset
  intro e h
  change ε ≤ scale*occupiedMixture e at h
  change d ≤ (occupiedMixture e)^2
  apply pow_le_pow_left₀ (div_nonneg he.le hs.le)
  exact (div_le_iff₀ hs).2 (by linarith)

theorem finite_abs_core (N : ℕ) : {e : ℤ | e.natAbs < N}.Finite := by
  refine (Set.finite_Icc (a := -(N:ℤ)) (b := (N:ℤ))).subset ?_
  intro e he
  change e.natAbs<N at he
  have ha : |e| ≤ (N:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_of_lt he)
  exact abs_le.mp ha
