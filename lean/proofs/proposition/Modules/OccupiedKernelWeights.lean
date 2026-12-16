import KernelAsymptotic
import DiscreteKernelApproximation
import D5.S1.Words.Patterns.Separable.OccupiedComparison

open D5.S1.Words.Patterns.Separable.CutFactorization
open D5.S1.Words.Patterns.Separable.OccupiedComparison

theorem occupied_shape_weight_formula (n : ℕ) :
    shapeWeight n = SchroderWeight.rho^(n+1)*(Nat.largeSchroder n:ℝ) := by
  unfold shapeWeight
  rw [D5.S1.Words.Patterns.Separable.ActualCardinality.actual_schroder_cardinality.2.1
    (n+1) (by omega)]
  rfl

theorem shift_three_halves (x : ℝ) (hx : 0<x) :
    |(x+1)^(-(3/2):ℝ) - x^(-(3/2):ℝ)| ≤ (3/2)*x^(-(5/2):ℝ) := by
  have hd (y : ℝ) (hy : y ∈ Set.Ici x) :
      HasDerivAt (fun z : ℝ => z^(-(3/2):ℝ)) ((-(3/2):ℝ)*y^(-(5/2):ℝ)) y := by
    have H := Real.hasDerivAt_rpow_const (p := (-(3/2):ℝ))
      (Or.inl (ne_of_gt (hx.trans_le hy)))
    convert H using 1 <;> norm_num
  have hb (y : ℝ) (hy : y ∈ Set.Ici x) :
      ‖deriv (fun z : ℝ => z^(-(3/2):ℝ)) y‖ ≤ (3/2)*x^(-(5/2):ℝ) := by
    rw [(hd y hy).deriv,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hx.le.trans hy) _)]
    have H := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx hy (by norm_num : (-(5/2):ℝ)≤0))
      (by norm_num : (0:ℝ)≤3/2)
    rw [abs_of_neg (by norm_num : (-(3/2):ℝ)<0),neg_neg]
    exact H
  have h := (convex_Ici x).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hd y hy).differentiableAt) hb
    (show x ∈ Set.Ici x from Set.mem_Ici.mpr le_rfl) (show x+1 ∈ Set.Ici x from Set.mem_Ici.mpr (by linarith))
  simpa [Real.norm_eq_abs] using h

theorem power_three_halves_formula (x : ℝ) (hx : 0<x) :
    x^(-(3/2):ℝ) = 1/(x*Real.sqrt x) := by
  rw [Real.rpow_neg hx.le,show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add hx,Real.rpow_one,←Real.sqrt_eq_rpow,one_div]

theorem power_five_halves_formula (x : ℝ) (hx : 0<x) :
    x^(-(5/2):ℝ) = 1/(x^2*Real.sqrt x) := by
  rw [Real.rpow_neg hx.le,show (5/2:ℝ)=2+1/2 by norm_num,
    Real.rpow_add hx,Real.rpow_two,←Real.sqrt_eq_rpow,one_div]

theorem occupied_kernel_asymptotic :
    ∃ k C : ℝ, 0<k ∧ 0≤C ∧
      ∀ n : ℕ, |kernelWeight n-k*stepPower (-(3/2)) n| ≤ C*stepPower (-(5/2)) n := by
  obtain ⟨k,hk,hklarge⟩ := weighted_schroder_coefficient
  let error n := |kernelWeight n-k*stepPower (-(3/2)) n|
  let C := 154*k + ∑ n ∈ Finset.range 74, error n / stepPower (-(5/2)) n
  have hp (n : ℕ) : 0<stepPower (-(5/2)) n := by unfold stepPower; positivity
  have hC : 154*k ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun n _ => div_nonneg (abs_nonneg _) (hp n).le))
  refine ⟨k,C,hk,by linarith,fun n => ?_⟩
  by_cases hsmall : n<74
  · have hn := Finset.single_le_sum
      (f := fun m => error m / stepPower (-(5/2)) m)
      (fun m _ => div_nonneg (abs_nonneg _) (hp m).le) (Finset.mem_range.mpr hsmall)
    exact (div_le_iff₀ (hp n)).mp (hn.trans (by dsimp [C]; linarith))
  · have hn : 74 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    let x := (n:ℝ)+1
    have hx : 0<x := by dsimp [x]; positivity
    have hx' : 0<x+1 := by positivity
    have e : (n:ℝ)+2=x+1 := by dsimp [x]; ring
    have H := hklarge n hn
    rw [e,← occupied_shape_weight_formula n,← mul_one_div k,
      ← power_three_halves_formula _ hx',← mul_one_div (152*k),← power_five_halves_formula _ hx'] at H
    unfold kernelWeight
    rw [ite_eq_right hn0,add_zero]
    change |shapeWeight n-k*x^(-(3/2):ℝ)|≤C*x^(-(5/2):ℝ)
    have H₁ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx (by linarith : x≤x+1) (by norm_num : (-(5/2):ℝ)≤0))
      (by positivity : 0≤152*k)
    have H₂ := mul_le_mul_of_nonneg_left (shift_three_halves x hx) hk.le
    have he : shapeWeight n-k*x^(-(3/2):ℝ) =
        (shapeWeight n-k*(x+1)^(-(3/2):ℝ))+
          k*((x+1)^(-(3/2):ℝ)-x^(-(3/2):ℝ)) := by ring
    rw [he]
    have H₃ := abs_add_le (shapeWeight n-k*(x+1)^(-(3/2):ℝ))
      (k*((x+1)^(-(3/2):ℝ)-x^(-(3/2):ℝ)))
    rw [abs_mul,abs_of_pos hk] at H₃
    have H₄ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx.le (-(5/2):ℝ))
    linarith [mul_nonneg hk.le (Real.rpow_nonneg hx.le (-(5/2):ℝ))]
