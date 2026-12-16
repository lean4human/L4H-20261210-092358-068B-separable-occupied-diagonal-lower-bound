import Mathlib

theorem finite_scale {ι : Type*} (s : Finset ι) (cap : ℝ) (hcap : 0 < cap)
    (bound : ι → ℝ) (hbound : ∀ i ∈ s, 0 < bound i) :
    ∃ scale : ℝ, 0 < scale ∧ scale ≤ cap ∧ ∀ i ∈ s, scale ≤ bound i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨cap, hcap, le_rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨scale, hscale, hle, hs⟩ := ih (fun i hi => hbound i (by simp [hi]))
    have hba : 0 < bound a := hbound a (by simp)
    refine ⟨min scale (bound a), lt_min hscale hba, (min_le_left ..).trans hle, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right ..
    · exact (min_le_left ..).trans (hs i hi)

theorem subsolution_scale {ι : Type*} (s : Finset ι)
    (forcing residual loss : ι → ℝ) (cap : ℝ) (hcap : 0 < cap)
    (hf : ∀ i, 0 ≤ forcing i) (hs : ∀ i ∈ s, 0 < forcing i)
    (hq : ∀ i, 0 ≤ loss i)
    (houtside : ∀ i ∉ s, cap * loss i ≤ residual i) :
    ∃ scale : ℝ, 0 < scale ∧ scale ≤ cap ∧ ∀ i,
      0 ≤ forcing i + scale * residual i - scale ^ 2 * loss i := by
  let denom (i : ι) := |residual i| + loss i + 1
  have hdenom (i : ι) : 0 < denom i := by
    dsimp [denom]
    linarith [abs_nonneg (residual i), hq i]
  let bound (i : ι) := forcing i / denom i
  obtain ⟨scale, hscale, hle, hsmall⟩ :=
    finite_scale s (min 1 cap) (lt_min zero_lt_one hcap) bound
      (fun i hi => div_pos (hs i hi) (hdenom i))
  refine ⟨scale, hscale, hle.trans (min_le_right ..), ?_⟩
  intro i
  by_cases hi : i ∈ s
  · have hcore : scale * denom i ≤ forcing i :=
      (le_div_iff₀ (hdenom i)).mp (hsmall i hi)
    have hunit : scale ≤ 1 := hle.trans (min_le_left ..)
    have hq' : scale ^ 2 * loss i ≤ scale * loss i := by
      have hsq : scale ^ 2 ≤ scale := by nlinarith [mul_nonneg hscale.le (sub_nonneg.mpr hunit)]
      exact mul_le_mul_of_nonneg_right hsq (hq i)
    have hr : -scale * residual i ≤ scale * |residual i| := by
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hscale.le
    dsimp [denom] at hcore
    linarith
  · have hle' : scale ≤ cap := hle.trans (min_le_right ..)
    have hr : scale * loss i ≤ residual i :=
      (mul_le_mul_of_nonneg_right hle' (hq i)).trans (houtside i hi)
    have hmul := mul_le_mul_of_nonneg_left hr hscale.le
    rw [← mul_assoc, ← pow_two] at hmul
    linarith [hf i]
