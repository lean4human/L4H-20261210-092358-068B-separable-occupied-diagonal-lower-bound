import LogarithmicProfile

open Set MeasureTheory Filter
open scoped Topology

noncomputable def logarithmicSquareBound (x : ℝ) : ℝ := 1/(x*(Real.log x)^2)

theorem log_inv_neg_derivative (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => -(Real.log y)⁻¹) (logarithmicSquareBound x) x := by
  have h : x ≠ 0 := by linarith
  have hL := (Real.log_pos hx).ne'
  have H := ((Real.hasDerivAt_log h).inv hL).neg
  convert H using 1
  unfold logarithmicSquareBound
  field_simp

theorem logarithmic_square_bound_nonneg (x : ℝ) (hx : 1<x) :
    0 ≤ logarithmicSquareBound x := by
  have hx₀ : 0<x := by linarith
  unfold logarithmicSquareBound
  positivity

theorem logarithmic_square_bound_summable :
    Summable (fun n : ℕ => logarithmicSquareBound (2+(n:ℝ))) := by
  have hm : AntitoneOn logarithmicSquareBound (Ici (2:ℝ)) := by
    intro x hx y hy hxy
    change 2≤x at hx
    change 2≤y at hy
    have hp : 0 < x := by linarith
    have hL := Real.log_pos (show 1 < x by linarith)
    have hlog := Real.log_le_log hp hxy
    have hl2 := pow_le_pow_left₀ hL.le hlog 2
    unfold logarithmicSquareBound
    apply one_div_le_one_div_of_le (by positivity)
    gcongr <;> positivity
  have hi : IntegrableOn logarithmicSquareBound (Ioi (2:ℝ)) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (l := (0:ℝ)) (fun x hx => log_inv_neg_derivative x
      (by linarith [mem_Ici.mp hx])) (fun x hx =>
      logarithmic_square_bound_nonneg x (by linarith [mem_Ioi.mp hx])) ?_
    have H : Tendsto (fun y : ℝ => (Real.log y)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp Real.tendsto_log_atTop
    simpa only [neg_zero] using H.neg
  have hs := AntitoneOn.summable_of_integrableOn_Ioi (N := 2) hm hi (fun x hx =>
    logarithmic_square_bound_nonneg x (by have hh : (2:ℝ)<x := hx; linarith))
  simpa only [Nat.cast_add,Nat.cast_ofNat,add_comm (2:ℝ)] using
    (summable_nat_add_iff 2).2 hs

theorem power_mixture_square_le (x : ℝ) (hx : 2 ≤ x) :
    (powerMixture x)^2 ≤ logarithmicSquareBound x := by
  have hp : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  have hs := Real.sqrt_pos.2 hp
  have hb := power_mixture_bounds x hx
  have hm : 0 ≤ powerMixture x := le_trans
    (div_nonneg power_mixture_lower_numerator_pos.le (by positivity)) hb.1
  have H := pow_le_pow_left₀ hm hb.2 2
  refine H.trans_eq ?_
  unfold logarithmicSquareBound
  rw [div_pow,mul_pow,Real.sq_sqrt hp.le,one_pow]

theorem power_mixture_integer_squares_summable :
    Summable (fun e : ℤ => (powerMixture (2+(e.natAbs:ℝ)))^2) := by
  have hp : Summable (fun n : ℕ => (powerMixture (2+(n:ℝ)))^2) :=
    logarithmic_square_bound_summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => power_mixture_square_le _ (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.natAbs_natCast,Int.natAbs_neg,and_self] using hp

theorem decay_logarithmic_power (r q : ℝ) (hq : 0 < q) :
    Tendsto (fun x : ℝ => (Real.log x)^r*x^(-q)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r q hq).comp Real.tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Function.comp_apply,Real.rpow_def_of_pos hx]
  congr 2
  ring

theorem mixture_moment_factor_eventually :
    ∀ᶠ x : ℝ in atTop, 1/2 ≤ 1-(1+Real.log x/4)*x^(-(1/4):ℝ) := by
  have h₀ := decay_logarithmic_power 0 (1/4) (by norm_num)
  have h₁ := decay_logarithmic_power 1 (1/4) (by norm_num)
  simp only [Real.rpow_zero,one_mul,Real.rpow_one] at h₀ h₁
  have G : Tendsto (fun x : ℝ => (1+Real.log x/4)*x^(-(1/4):ℝ)) atTop (𝓝 0) := by
    have h := h₀.add (h₁.const_mul (1/4:ℝ))
    simp only [mul_zero, add_zero] at h
    exact h.congr (fun x => by ring)
  filter_upwards [G.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with x hx
  linarith
