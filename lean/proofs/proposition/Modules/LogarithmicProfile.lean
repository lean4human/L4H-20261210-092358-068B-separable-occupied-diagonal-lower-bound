import Mathlib

open Set MeasureTheory Filter
open scoped Topology Interval

noncomputable def powerMixture (x : ℝ) : ℝ :=
  ∫ beta in (1/2:ℝ)..3/4, x^(-beta)

theorem integral_exp_affine_neg (L a b : ℝ) (hL : L ≠ 0) :
    (∫ t in a..b, Real.exp (-L*t)) =
      (Real.exp (-L*a)-Real.exp (-L*b))/L := by
  have hd (t : ℝ) : HasDerivAt (fun z => Real.exp (-L*z)/(-L))
      (Real.exp (-L*t)) t := by
    have H := (((hasDerivAt_id t).const_mul (-L)).exp).div_const (-L)
    convert H using 1
    · rfl
    · simp only [id_eq, mul_one]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t => Real.exp (-L*t))).intervalIntegrable a b)]
  field_simp
  ring

theorem integral_exp_linear_neg (L a b : ℝ) (hL : L ≠ 0) :
    (∫ t in a..b, t*Real.exp (-L*t)) =
      ((1+L*a)*Real.exp (-L*a)-(1+L*b)*Real.exp (-L*b))/L^2 := by
  have hd (t : ℝ) :
      HasDerivAt (fun z => -(1+L*z)*Real.exp (-L*z)/L^2)
        (t*Real.exp (-L*t)) t := by
    have h₁ := (((hasDerivAt_id t).const_mul L).const_add 1).neg
    have h₂ := ((hasDerivAt_id t).const_mul (-L)).exp
    convert (h₁.mul h₂).div_const (L^2) using 1
    · rfl
    · simp only [id_eq, Pi.neg_apply, mul_one]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t => t*Real.exp (-L*t))).intervalIntegrable a b)]
  ring

theorem power_mixture_formula (x : ℝ) (hx : 1 < x) :
    powerMixture x = x^(-(1/2):ℝ) * (1-x^(-(1/4):ℝ)) / Real.log x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx' : 0 < x := by linarith
  unfold powerMixture
  have hpow (beta : ℝ) : x^(-beta) = Real.exp (-(Real.log x)*beta) := by
    rw [Real.rpow_def_of_pos hx']
    congr 1
    ring
  change (∫ beta in (1/2:ℝ)..3/4, x^(-beta)) = _
  conv_lhs => rw [show (fun beta : ℝ => x^(-beta)) = (fun beta => Real.exp (-Real.log x*beta)) from funext hpow]
  rw [integral_exp_affine_neg _ _ _ hL.ne']
  have ha : Real.exp (-Real.log x*(1/2)) = x^(-(1/2):ℝ) := by rw [hpow]
  have hb : Real.exp (-Real.log x*(3/4)) = x^(-(1/2):ℝ)*x^(-(1/4):ℝ) := by
    rw [← Real.rpow_add hx']
    convert (hpow (3/4)).symm using 1
    congr 1
    norm_num
  rw [ha,hb]
  ring

theorem power_mixture_bounds (x : ℝ) (hx : 2 ≤ x) :
    (1-(2:ℝ)^(-(1/4):ℝ))/(Real.sqrt x*Real.log x) ≤ powerMixture x ∧
      powerMixture x ≤ 1/(Real.sqrt x*Real.log x) := by
  have h₁ : 1 < x := by linarith
  have hp : 0 < x := by linarith
  have hL := Real.log_pos h₁
  have hs := Real.sqrt_pos.2 hp
  rw [power_mixture_formula x h₁,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow]
  have hA : x^(-(1/4):ℝ) ≤ (2:ℝ)^(-(1/4):ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
  have hB : 0 ≤ x^(-(1/4):ℝ) := Real.rpow_nonneg hp.le _
  have eq (a : ℝ) : (Real.sqrt x)⁻¹ * a / Real.log x = a/(Real.sqrt x*Real.log x) := by
    field_simp
  rw [eq]
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

theorem power_mixture_lower_numerator_pos :
    0 < 1-(2:ℝ)^(-(1/4):ℝ) := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    (by norm_num : (-(1/4):ℝ)<0)
  rw [Real.rpow_zero] at h
  linarith

theorem power_mixture_first_moment (x : ℝ) (hx : 1 < x) :
    (∫ beta in (1/2:ℝ)..3/4, (beta-1/2)*x^(-(beta+1/2))) =
      x⁻¹ * (1-(1+Real.log x/4)*x^(-(1/4):ℝ))/(Real.log x)^2 := by
  have hp : 0 < x := by linarith
  have hL := Real.log_pos hx
  let F (t : ℝ) := t*x^(-(t+1))
  have ht : (∫ t in (0:ℝ)..1/4, F (t+(1/2)-1/2)) =
      ∫ t in (1/2:ℝ)..3/4, F (t-1/2) := by
    convert intervalIntegral.integral_comp_add_right (f := fun z => F (z-1/2))
      (a := (0:ℝ)) (b := 1/4) (1/2:ℝ) using 2 <;> norm_num
  have h₁ (t : ℝ) : F (t+1/2-1/2) = x⁻¹*(t*Real.exp (-Real.log x*t)) := by
    dsimp [F]
    rw [show t+1/2-1/2=t by ring,show -(t+1)=(-1)+(-t) by ring,Real.rpow_add hp,
      Real.rpow_neg_one,Real.rpow_def_of_pos hp]
    rw [show Real.log x * -t = -Real.log x*t by ring]
    ring
  have h₂ (t : ℝ) : F (t-1/2) = (t-1/2)*x^(-(t+1/2)) := by
    dsimp [F]
    rw [show t-1/2+1=t+1/2 by ring]
  simp only [h₁,h₂] at ht
  rw [← ht,intervalIntegral.integral_const_mul,integral_exp_linear_neg _ _ _ hL.ne']
  have he : Real.exp (-Real.log x*(1/4)) = x^(-(1/4):ℝ) := by
    rw [Real.rpow_def_of_pos hp]
    congr 1
    ring
  rw [he]
  simp only [mul_zero,add_zero,Real.exp_zero,mul_one]
  ring
