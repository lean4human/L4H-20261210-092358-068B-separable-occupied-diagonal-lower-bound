import Mathlib

open Filter Set Topology MeasureTheory
open scoped Interval

noncomputable def halfPowerPrimitive (sign t : ℝ) : ℝ :=
  2 * ((Real.sqrt t)⁻¹ - Real.sqrt (t⁻¹+sign))

noncomputable def halfPowerTailPrimitive (t : ℝ) : ℝ :=
  2 * ((Real.sqrt t)⁻¹ + Real.sqrt (1-t⁻¹))

theorem half_power_deriv (sign t : ℝ) (ht : 0 < t) (hs : 0 < 1+sign*t) :
    HasDerivAt (halfPowerPrimitive sign)
      (((Real.sqrt (1+sign*t))⁻¹ - 1) / (t*Real.sqrt t)) t := by
  have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t^2)⁻¹) t := by
    convert (hasDerivAt_id t).inv ht.ne' using 1 <;> first | rfl | simp [div_eq_mul_inv, neg_mul]
  have hins : t⁻¹+sign = (1+sign*t)/t := by field_simp
  have hp : 0 < t⁻¹+sign := hins ▸ div_pos hs ht
  have h₁ := (Real.hasDerivAt_sqrt ht.ne').inv ht'
  have h₂ := (hinv.add_const sign).sqrt hp.ne'
  convert (h₁.sub h₂).const_mul 2 using 1
  · rfl
  rw [hins, Real.sqrt_div hs.le]
  have hs' : Real.sqrt (1+sign*t) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hg : (Real.sqrt t)^2=t := Real.sq_sqrt ht.le
  field_simp
  linear_combination -(Real.sqrt (1+sign*t)*t+(Real.sqrt t)^2)*hg

theorem half_power_tail_deriv (t : ℝ) (ht : 1 < t) :
    HasDerivAt halfPowerTailPrimitive
      (((Real.sqrt (t-1))⁻¹ - 1) / (t*Real.sqrt t)) t := by
  have hp : 0 < t := by linarith
  have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t^2)⁻¹) t := by
    convert (hasDerivAt_id t).inv hp.ne' using 1 <;> first | rfl | simp [div_eq_mul_inv, neg_mul]
  have hins : 1-t⁻¹ = (t-1)/t := by field_simp
  have hpos : 0 < 1-t⁻¹ := hins ▸ div_pos (sub_pos.2 ht) hp
  have h₁ := (Real.hasDerivAt_sqrt hp.ne').inv ht'
  have h₂ := (hinv.const_sub 1).sqrt hpos.ne'
  convert (h₁.add h₂).const_mul 2 using 1
  · rfl
  rw [hins, Real.sqrt_div (sub_nonneg.2 ht.le)]
  have hs' : Real.sqrt (t-1) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ht)).ne'
  have hg : (Real.sqrt t)^2=t := Real.sq_sqrt hp.le
  field_simp
  linear_combination -(Real.sqrt (t-1)*t+(Real.sqrt t)^2)*hg

noncomputable def halfPowerAtZero (sign t : ℝ) : ℝ :=
  -(2*sign)*Real.sqrt t/(1+Real.sqrt (1+sign*t))

theorem halfPowerAtZero_continuous (sign : ℝ) : Continuous (halfPowerAtZero sign) := by
  unfold halfPowerAtZero
  exact (continuous_const.mul Real.continuous_sqrt).div
    (continuous_const.add (Real.continuous_sqrt.comp (by fun_prop)))
    (fun t => by linarith [Real.sqrt_nonneg (1+sign*t)])

theorem halfPowerAtZero_eq (sign t : ℝ) (ht : 0<t) (hs : 0≤1+sign*t) :
    halfPowerAtZero sign t = halfPowerPrimitive sign t := by
  unfold halfPowerAtZero halfPowerPrimitive
  have he : t⁻¹+sign=(1+sign*t)/t := by field_simp
  rw [he, Real.sqrt_div hs]
  have hprod : (1+Real.sqrt (1+sign*t))*(1-Real.sqrt (1+sign*t)) = -sign*t := by
    linarith [Real.sq_sqrt hs]
  have hden : 1+Real.sqrt (1+sign*t) ≠ 0 := by linarith [Real.sqrt_nonneg (1+sign*t)]
  have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  field_simp
  linear_combination -hprod - sign*(Real.sq_sqrt ht.le)

theorem half_power_at_zero_deriv (sign t : ℝ) (ht : 0<t) (hs : 0<1+sign*t) :
    HasDerivAt (halfPowerAtZero sign)
      (((Real.sqrt (1+sign*t))⁻¹ - 1) / (t*Real.sqrt t)) t := by
  apply (half_power_deriv sign t ht hs).congr_of_eventuallyEq
  have h₁ : ∀ᶠ u in 𝓝 t, 0<u := lt_mem_nhds ht
  have h₂ : ∀ᶠ u : ℝ in 𝓝 t, 0<1+sign*u :=
    (show ContinuousAt (fun u : ℝ => 1+sign*u) t by fun_prop).eventually (lt_mem_nhds hs)
  filter_upwards [h₁,h₂] with u hu₁ hu₂
  exact halfPowerAtZero_eq sign u hu₁ hu₂.le

theorem half_power_plus_limit : Tendsto (halfPowerAtZero 1) atTop (𝓝 (-2)) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hn : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hq : Tendsto (fun t : ℝ => Real.sqrt (t⁻¹+1)) atTop (𝓝 1) := by
    simpa only [zero_add, Real.sqrt_one] using (hinv.add (tendsto_const_nhds (x := (1:ℝ)))).sqrt
  have hfull : Tendsto (halfPowerPrimitive 1) atTop (𝓝 (-2)) := by
    change Tendsto (fun t : ℝ => 2 * ((Real.sqrt t)⁻¹ - Real.sqrt (t⁻¹+1))) atTop (𝓝 (-2))
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul (hn.sub hq)
  apply hfull.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (halfPowerAtZero_eq 1 t ht (by linarith)).symm

theorem half_power_tail_limit : Tendsto halfPowerTailPrimitive atTop (𝓝 2) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hn : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hq : Tendsto (fun t : ℝ => Real.sqrt (1-t⁻¹)) atTop (𝓝 1) := by
    simpa only [sub_zero, Real.sqrt_one] using ((tendsto_const_nhds (x := (1:ℝ))).sub hinv).sqrt
  change Tendsto (fun t : ℝ => 2 * ((Real.sqrt t)⁻¹ + Real.sqrt (1-t⁻¹))) atTop (𝓝 2)
  simpa using (tendsto_const_nhds (x := (2:ℝ))).mul (hn.add hq)

noncomputable def halfPowerHeadIntegrand (sign t : ℝ) : ℝ :=
  (((Real.sqrt (1+sign*t))⁻¹ - 1) / (t*Real.sqrt t))

noncomputable def halfPowerTailIntegrand (t : ℝ) : ℝ :=
  (((Real.sqrt (t-1))⁻¹ - 1) / (t*Real.sqrt t))

theorem half_power_plus_integral :
    IntegrableOn (halfPowerHeadIntegrand 1) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), halfPowerHeadIntegrand 1 x) = -2 := by
  have hcont : ContinuousWithinAt (halfPowerAtZero 1) (Ici 0) (0:ℝ) :=
    (halfPowerAtZero_continuous 1).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (halfPowerAtZero 1) (halfPowerHeadIntegrand 1 x) x := by
    intro x hx
    exact half_power_at_zero_deriv 1 x hx (by linarith [mem_Ioi.mp hx])
  have hneg : ∀ x ∈ Ioi (0:ℝ), halfPowerHeadIntegrand 1 x ≤ 0 := by
    intro x hx
    have hx' : 0 < x := hx
    have hs : 1 ≤ Real.sqrt (1+1*x) := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (by linarith : (1:ℝ) ≤ 1+1*x)
    have hi : (Real.sqrt (1+1*x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (by positivity)
  refine ⟨integrableOn_Ioi_deriv_of_nonpos hcont hdiff hneg half_power_plus_limit, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonpos hcont hdiff hneg half_power_plus_limit]
  simp [halfPowerAtZero]

theorem half_power_minus_head_integral :
    IntegrableOn (halfPowerHeadIntegrand (-1)) (Ioc 0 1) ∧
    (∫ x in (0:ℝ)..1, halfPowerHeadIntegrand (-1) x) = 2 := by
  have hcont : ContinuousOn (halfPowerAtZero (-1)) (Icc 0 1) :=
    (halfPowerAtZero_continuous (-1)).continuousOn
  have hdiff : ∀ x ∈ Ioo (0:ℝ) 1,
      HasDerivAt (halfPowerAtZero (-1)) (halfPowerHeadIntegrand (-1) x) x := by
    intro x hx
    exact half_power_at_zero_deriv (-1) x hx.1 (by linarith [hx.2])
  have hpos : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ halfPowerHeadIntegrand (-1) x := by
    intro x hx
    have hx' : 0 < x := hx.1
    have hv : 0 < 1+(-1)*x := by linarith [hx.2]
    have hs₀ : 0 < Real.sqrt (1+(-1)*x) := Real.sqrt_pos.2 hv
    have hs₁ : Real.sqrt (1+(-1)*x) ≤ 1 := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (by linarith : 1+(-1)*x ≤ (1:ℝ))
    have hi : 1 ≤ (Real.sqrt (1+(-1)*x))⁻¹ := one_le_inv₀ hs₀ |>.2 hs₁
    exact div_nonneg (sub_nonneg.mpr hi) (by positivity)
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hdiff hpos
  refine ⟨hint, ?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0:ℝ) ≤ 1)).2 hint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hdiff hi]
  norm_num [halfPowerAtZero]

theorem half_power_tail_integral :
    IntegrableOn halfPowerTailIntegrand (Ioi 1) ∧
    (∫ x in Ioi (1:ℝ), halfPowerTailIntegrand x) = 0 := by
  have hcont : ContinuousOn halfPowerTailPrimitive (Ici 1) := by
    unfold halfPowerTailPrimitive
    have hid : ContinuousOn (fun t : ℝ => t⁻¹) (Ici 1) :=
      continuous_id.continuousOn.inv₀ (fun x hx => by
        change x ≠ 0
        linarith [mem_Ici.mp hx])
    have hs : ContinuousOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Ici 1) :=
      Real.continuous_sqrt.continuousOn.inv₀ (fun x hx =>
        (Real.sqrt_pos.2 (by linarith [mem_Ici.mp hx])).ne')
    exact continuousOn_const.mul (hs.add
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub hid)))
  have hdiff : ∀ x ∈ Ioi (1:ℝ), HasDerivAt halfPowerTailPrimitive (halfPowerTailIntegrand x) x := by
    intro x hx
    exact half_power_tail_deriv x hx
  have hpos : ∀ x ∈ Ioo (1:ℝ) 2, 0 ≤ halfPowerTailIntegrand x := by
    intro x hx
    have hx' : 0 < x := by linarith [hx.1]
    have hs₀ : 0 < Real.sqrt (x-1) := Real.sqrt_pos.2 (sub_pos.2 hx.1)
    have hs₁ : Real.sqrt (x-1) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith [hx.2] : x-1 ≤ 1)
    exact div_nonneg (sub_nonneg.mpr ((one_le_inv₀ hs₀).2 hs₁)) (by positivity)
  have hneg : ∀ x ∈ Ioi (2:ℝ), halfPowerTailIntegrand x ≤ 0 := by
    intro x hx
    have hx' : 0 < x := by linarith [mem_Ioi.mp hx]
    have hs : 1 ≤ Real.sqrt (x-1) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith [mem_Ioi.mp hx] : 1 ≤ x-1)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (inv_le_one_of_one_le₀ hs)) (by positivity)
  have hcont12 : ContinuousOn halfPowerTailPrimitive (Icc 1 2) := hcont.mono Icc_subset_Ici_self
  have hint12 := intervalIntegral.integrableOn_deriv_of_nonneg hcont12 (fun x hx => hdiff x hx.1) hpos
  have houtercont : ContinuousWithinAt halfPowerTailPrimitive (Ici 2) 2 :=
    (hcont.mono (Ici_subset_Ici.mpr (by norm_num))).continuousWithinAt self_mem_Ici
  have houterdiff (x : ℝ) (hx : x ∈ Ioi 2) := hdiff x (by linarith [mem_Ioi.mp hx] : 1<x)
  have hint2 := integrableOn_Ioi_deriv_of_nonpos houtercont houterdiff hneg half_power_tail_limit
  have hval2 := integral_Ioi_of_hasDerivAt_of_nonpos houtercont houterdiff hneg half_power_tail_limit
  have hle : (1:ℝ) ≤ 2 := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 hint12
  have hval12 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont12
    (fun x hx => hdiff x hx.1) hi
  rw [intervalIntegral.integral_of_le hle] at hval12
  rw [← Ioc_union_Ioi_eq_Ioi hle]
  refine ⟨hint12.union hint2, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint12 hint2, hval12, hval2]
  norm_num [halfPowerTailPrimitive]

noncomputable def halfPowerMinusIntegrand (t : ℝ) : ℝ :=
  (((Real.sqrt |1-t|)⁻¹ - 1) / (t*Real.sqrt t))

theorem half_power_minus_integral :
    IntegrableOn halfPowerMinusIntegrand (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), halfPowerMinusIntegrand x) = 2 := by
  have hhead_eq (x : ℝ) (hx : x ∈ Ioc 0 1) :
      halfPowerHeadIntegrand (-1) x = halfPowerMinusIntegrand x := by
    unfold halfPowerHeadIntegrand halfPowerMinusIntegrand
    rw [abs_of_nonneg (sub_nonneg.2 hx.2)]
    ring_nf
  have htail_eq (x : ℝ) (hx : x ∈ Ioi 1) :
      halfPowerTailIntegrand x = halfPowerMinusIntegrand x := by
    unfold halfPowerTailIntegrand halfPowerMinusIntegrand
    rw [abs_of_nonpos (by linarith [mem_Ioi.mp hx] : 1-x ≤ 0)]
    ring_nf
  have hhead := half_power_minus_head_integral.1.congr_fun hhead_eq measurableSet_Ioc
  have htail := half_power_tail_integral.1.congr_fun htail_eq measurableSet_Ioi
  have hvalhead := half_power_minus_head_integral.2
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    setIntegral_congr_fun measurableSet_Ioc hhead_eq] at hvalhead
  have hvaltail := half_power_tail_integral.2
  rw [setIntegral_congr_fun measurableSet_Ioi htail_eq] at hvaltail
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1)]
  refine ⟨hhead.union htail, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hhead htail,
    hvalhead, hvaltail, add_zero]

theorem critical_half_power_integral :
    (∫ x in Ioi (0:ℝ),
      (((Real.sqrt (1+x))⁻¹ + (Real.sqrt |1-x|)⁻¹ - 2) / (x*Real.sqrt x))) = 0 := by
  have heq (x : ℝ) (hx : x ∈ Ioi 0) :
      (((Real.sqrt (1+x))⁻¹ + (Real.sqrt |1-x|)⁻¹ - 2) / (x*Real.sqrt x)) =
        halfPowerHeadIntegrand 1 x + halfPowerMinusIntegrand x := by
    simp only [halfPowerHeadIntegrand, halfPowerMinusIntegrand, one_mul, ← add_div]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  rw [integral_add half_power_plus_integral.1 half_power_minus_integral.1,
    half_power_plus_integral.2, half_power_minus_integral.2]
  norm_num

noncomputable def powerDifference (beta t : ℝ) : ℝ :=
   (Real.exp (-Real.log (1+t)*beta) + Real.exp (-Real.log (|1-t|)*beta) - 2) /
     (t * Real.sqrt t)

noncomputable def continuumCoefficient (beta : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), powerDifference beta t

theorem convex_exponent_difference (t : ℝ) (ht : 0<t) :
    StrictConvexOn ℝ univ (fun b => powerDifference b t) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let L := -Real.log (1+t)
  let M := -Real.log |1-t|
  have hL : L ≠ 0 := neg_ne_zero.mpr (Real.log_pos (by linarith : 1<1+t)).ne'
  have hsep : L*x ≠ L*y := by
    intro h
    exact hxy (mul_left_cancel₀ hL h)
  have h₁ := strictConvexOn_exp.2 (x := L*x) (y := L*y) (mem_univ _) (mem_univ _)
    hsep ha hb hab
  have h₂ := convexOn_exp.2 (x := M*x) (y := M*y) (mem_univ _) (mem_univ _)
    ha.le hb.le hab
  change Real.exp (a*(L*x)+b*(L*y)) < a*Real.exp (L*x)+b*Real.exp (L*y) at h₁
  change Real.exp (a*(M*x)+b*(M*y)) ≤ a*Real.exp (M*x)+b*Real.exp (M*y) at h₂
  have eL : a*(L*x)+b*(L*y)=L*(a*x+b*y) := by ring
  have eM : a*(M*x)+b*(M*y)=M*(a*x+b*y) := by ring
  rw [eL] at h₁
  rw [eM] at h₂
  change (Real.exp (L*(a*x+b*y))+Real.exp (M*(a*x+b*y))-2)/(t*Real.sqrt t) <
    a*((Real.exp (L*x)+Real.exp (M*x)-2)/(t*Real.sqrt t)) +
      b*((Real.exp (L*y)+Real.exp (M*y)-2)/(t*Real.sqrt t))
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply (div_lt_div_iff_of_pos_right (by positivity : 0<t*Real.sqrt t)).2
  linarith

theorem continuum_coefficient_convex
    (hint : ∀ beta ∈ Icc (0:ℝ) (3/4), IntegrableOn (powerDifference beta) (Ioi 0)) :
    StrictConvexOn ℝ (Icc (0:ℝ) (3/4)) continuumCoefficient := by
  refine ⟨convex_Icc .., ?_⟩
  intro x hx y hy hne a b ha hb hab
  let z := a*x+b*y
  have hz : z ∈ Icc (0:ℝ) (3/4) :=
    (convex_Icc (0:ℝ) (3/4)) hx hy ha.le hb.le hab
  let g (t : ℝ) := a*powerDifference x t + b*powerDifference y t - powerDifference z t
  have hg_int : IntegrableOn g (Ioi 0) :=
    (((hint x hx).const_mul a).add ((hint y hy).const_mul b)).sub (hint z hz)
  have hg_pos (t : ℝ) (ht : t∈Ioi (0:ℝ)) : 0<g t := by
    exact sub_pos.mpr ((convex_exponent_difference t ht).2 (mem_univ _) (mem_univ _)
      hne ha hb hab)
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hg_pos t ht).le
  have hg_integral : 0 < ∫ t in Ioi (0:ℝ), g t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int).2
    have hsubset : Ioo (1:ℝ) 2 ⊆ Function.support g ∩ Ioi 0 := by
      intro t ht
      have ht₀ : 0<t := by linarith [ht.1]
      exact ⟨(hg_pos t ht₀).ne', ht₀⟩
    apply lt_of_lt_of_le _ (measure_mono hsubset)
    simp [Real.volume_Ioo]
  change 0 < ∫ t in Ioi (0:ℝ),
    a*powerDifference x t + b*powerDifference y t - powerDifference z t at hg_integral
  have hsplit := integral_sub (((hint x hx).const_mul a).add ((hint y hy).const_mul b)) (hint z hz)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b),
    integral_const_mul, integral_const_mul] at hg_integral
  exact sub_pos.mp hg_integral

theorem continuum_coefficient_zero : continuumCoefficient 0 = 0 := by
  norm_num [continuumCoefficient, powerDifference]

theorem continuum_coefficient_half : continuumCoefficient (1/2) = 0 := by
  unfold continuumCoefficient
  have heq : powerDifference (1/2) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun x => (((Real.sqrt (1+x))⁻¹ + (Real.sqrt |1-x|)⁻¹ - 2) / (x*Real.sqrt x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, (volume.restrict (Ioi (0:ℝ))).ae_ne 1]
      with x hx hxne
    have hpos : 0 < 1+x := by linarith [mem_Ioi.mp hx]
    have hpos' : 0 < |1-x| := abs_pos.mpr (sub_ne_zero.mpr hxne.symm)
    have hexp (a : ℝ) (ha : 0<a) : Real.exp (-Real.log a*(1/2)) = (Real.sqrt a)⁻¹ := by
      rw [show -Real.log a*(1/2) = Real.log a*(-(1/2)) by ring,
        ← Real.rpow_def_of_pos ha, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
    simp only [powerDifference, hexp _ hpos, hexp _ hpos']
  rw [integral_congr_ae heq]
  exact critical_half_power_integral

theorem continuum_coefficient_positive_slope
    (hint : ∀ beta ∈ Icc (0:ℝ) (3/4), IntegrableOn (powerDifference beta) (Ioi 0)) :
    ∃ c : ℝ, 0<c ∧ ∀ beta ∈ Icc (1/2:ℝ) (3/4),
      c*(beta-1/2) ≤ continuumCoefficient beta := by
  have hconv := continuum_coefficient_convex hint
  have hq : continuumCoefficient (1/4) < 0 := by
    have h := hconv.2 (show (0:ℝ) ∈ Icc (0:ℝ) (3/4) by norm_num)
      (show (1/2:ℝ) ∈ Icc (0:ℝ) (3/4) by norm_num) (by norm_num)
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    change continuumCoefficient ((1/2:ℝ)*0+(1/2)*(1/2)) <
      (1/2)*continuumCoefficient 0+(1/2)*continuumCoefficient (1/2) at h
    rw [show (1/2:ℝ)*0+(1/2)*(1/2)=1/4 by norm_num,
      continuum_coefficient_zero, continuum_coefficient_half] at h
    simpa only [mul_zero, add_zero] using h
  let c := -4*continuumCoefficient (1/4)
  refine ⟨c, by dsimp [c]; linarith, ?_⟩
  intro beta hb
  rcases eq_or_lt_of_le hb.1 with h | h
  · rw [← h, continuum_coefficient_half]
    simp
  · have hs := hconv.convexOn.slope_mono_adjacent
      (x := (1/4:ℝ)) (y := (1/2:ℝ)) (z := beta) (by norm_num)
      ⟨by linarith, hb.2⟩ (by norm_num) h
    rw [continuum_coefficient_half, zero_sub, sub_zero] at hs
    have hs' : c ≤ continuumCoefficient beta/(beta-1/2) := by
      convert hs using 1
      dsimp [c]
      ring
    exact (le_div_iff₀ (sub_pos.mpr h)).1 hs'

theorem power_difference_measurable (beta : ℝ) : Measurable (powerDifference beta) := by
  unfold powerDifference
  fun_prop

theorem power_difference_near_zero (beta : ℝ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/2 ∧ IntegrableOn (powerDifference beta) (Ioc 0 δ) := by
  let N (t : ℝ) := Real.exp (-Real.log (1+t)*beta) +
    Real.exp (-Real.log |1-t| * beta)-2
  have hN : DifferentiableAt ℝ N 0 := by
    let N' (t : ℝ) := Real.exp (-Real.log (1+t)*beta) +
      Real.exp (-Real.log (1-t)*beta)-2
    have hN' : DifferentiableAt ℝ N' 0 := by
      have ha : (1:ℝ)+0 ≠ 0 := by norm_num
      have hb : (1:ℝ)-0 ≠ 0 := by norm_num
      unfold N'
      fun_prop
    apply hN'.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1)] with t ht
    simp [N,N']
  obtain ⟨C,hC⟩ := hN.hasDerivAt.isBigO_sub.bound
  have hN0 : N 0 = 0 := by norm_num [N]
  have hloc : ∀ᶠ t in 𝓝 (0:ℝ), |N t| ≤ C*|t| := by
    filter_upwards [hC] with t ht using
      (by simpa only [hN0, sub_zero, Real.norm_eq_abs] using ht)
  obtain ⟨ε,hε,hεlocal⟩ := Metric.eventually_nhds_iff.mp hloc
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ 1/2 := min_le_right ..
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left ..) (by linarith)
  let g (t : ℝ) := t ^ (-(1/2):ℝ)
  have hgint : IntervalIntegrable g volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg : IntegrableOn (fun t => C * g t) (Ioc 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1 hgint).const_mul C
  refine ⟨δ,hδ,hδ₁,hg.mono' (power_difference_measurable beta).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht₀ : 0 < t := ht.1
  have htball : dist t 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht₀]
    exact lt_of_le_of_lt ht.2 hδε
  have hbound := hεlocal htball
  rw [abs_of_pos ht₀] at hbound
  have hden : 0 < t*Real.sqrt t := mul_pos ht₀ (Real.sqrt_pos.2 ht₀)
  change ‖N t / (t*Real.sqrt t)‖ ≤ C*g t
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  calc
    _ ≤ (C*t)/(t*Real.sqrt t) := div_le_div_of_nonneg_right hbound hden.le
    _ = _ := by
      dsimp [g]
      rw [Real.rpow_neg ht₀.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.2 ht₀).ne',ht₀.ne']

theorem power_difference_tail (beta : ℝ) (hb : 0 ≤ beta) :
    IntegrableOn (powerDifference beta) (Ioi 2) := by
  let g (t : ℝ) := t ^ (-(3/2):ℝ)
  have hg0 : IntegrableOn g (Ioi 2) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hg : IntegrableOn (fun t => 2*g t) (Ioi 2) := hg0.const_mul 2
  apply hg.mono' (power_difference_measurable beta).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 2<t := ht
  have ht₀ : 0<t := by linarith
  have h₁ : Real.exp (-Real.log (1+t)*beta) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg (by linarith))) hb
  have h₂ : Real.exp (-Real.log (|1-t|)*beta) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hlo : 1 ≤ |1-t| := by rw [abs_of_nonpos (by linarith)]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg hlo)) hb
  have hden : 0 < t*Real.sqrt t := mul_pos ht₀ (Real.sqrt_pos.2 ht₀)
  unfold powerDifference
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  have htop : |Real.exp (-Real.log (1+t)*beta) +
      Real.exp (-Real.log (|1-t|)*beta)-2| ≤ 2 := by
    have h₁pos := Real.exp_pos (-Real.log (1+t)*beta)
    have h₂pos := Real.exp_pos (-Real.log (|1-t|)*beta)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ 2/(t*Real.sqrt t) := div_le_div_of_nonneg_right htop hden.le
    _ = 2*g t := by
      dsimp [g]
      rw [Real.rpow_neg ht₀.le, show (3/2:ℝ) = 1+1/2 by norm_num,
        Real.rpow_add ht₀, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [div_eq_mul_inv]

theorem power_difference_middle (beta δ : ℝ) (hb : 0≤beta) (hb₁ : beta<1)
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    IntegrableOn (powerDifference beta) (Ioc δ 2) := by
  let gp (t : ℝ) := t ^ (-beta)
  have hg₁ : IntervalIntegrable gp volume 0 (1-δ) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hg₂ : IntervalIntegrable gp volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hleft : IntervalIntegrable (fun t => gp (1-t)) volume δ 1 := by
    have hh := (hg₁.comp_sub_left 1).symm
    rw [show (1:ℝ)-(1-δ)=δ by ring, sub_zero] at hh
    exact hh
  have hright : IntervalIntegrable (fun t => gp (t-1)) volume 1 2 := by
    simpa only [zero_add, one_add_one_eq_two] using hg₂.comp_sub_right 1
  have hli := (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₁).1 hleft
  have hri := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1:ℝ)≤2)).1 hright
  have hli' : IntegrableOn (fun t => gp |1-t|) (Ioc δ 1) := by
    refine hli.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
  have hri' : IntegrableOn (fun t => gp |1-t|) (Ioc 1 2) := by
    refine hri.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [abs_of_nonpos (sub_nonpos.2 ht.1.le), neg_sub]
  have hδ₂ : δ ≤ 2 := hδ₁.trans (by norm_num)
  have hunion : Ioc δ 1 ∪ Ioc (1:ℝ) 2 = Ioc δ 2 :=
    Ioc_union_Ioc_eq_Ioc hδ₁ (by norm_num)
  have hbnd : IntegrableOn (fun t => gp |1-t|) (Ioc δ 2) := hunion ▸ hli'.union hri'
  have hconst : IntegrableOn (fun _ : ℝ => (3:ℝ)) (Ioc δ 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₂).1 (intervalIntegrable_const)
  let d := δ*Real.sqrt δ
  have hd : 0 < d := mul_pos hδ (Real.sqrt_pos.2 hδ)
  have hdom : IntegrableOn (fun t => d⁻¹ * (gp |1-t|+3)) (Ioc δ 2) :=
    (hbnd.add hconst).const_mul _
  apply hdom.mono' (power_difference_measurable beta).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc, (volume.restrict (Ioc δ 2)).ae_ne 1]
    with t ht ht₁
  have ht₀ : 0 < t := hδ.trans ht.1
  have hpos : 0 < |1-t| := abs_pos.mpr (sub_ne_zero.mpr ht₁.symm)
  have hden : d ≤ t*Real.sqrt t :=
    mul_le_mul ht.1.le (Real.sqrt_le_sqrt ht.1.le) (Real.sqrt_nonneg _) ht₀.le
  have hden' : 0 < t*Real.sqrt t := hd.trans_le hden
  have h₁ : Real.exp (-Real.log (1+t)*beta) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg (by linarith))) hb
  have h₂ : Real.exp (-Real.log (|1-t|)*beta) = gp |1-t| := by
    unfold gp
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  have hp : 0 ≤ gp |1-t| := Real.rpow_nonneg (abs_nonneg _) _
  have htop : |Real.exp (-Real.log (1+t)*beta) + gp |1-t| - 2| ≤ gp |1-t|+3 := by
    have h₀ := Real.exp_pos (-Real.log (1+t)*beta)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold powerDifference
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden', h₂]
  calc
    _ ≤ (gp |1-t|+3)/(t*Real.sqrt t) := div_le_div_of_nonneg_right htop hden'.le
    _ ≤ (gp |1-t|+3)/d := div_le_div_of_nonneg_left (by linarith) hd hden
    _ = _ := by rw [div_eq_mul_inv,mul_comm]

theorem power_difference_integrable (beta : ℝ) (hb : beta ∈ Icc (0:ℝ) (3/4)) :
    IntegrableOn (powerDifference beta) (Ioi 0) := by
  obtain ⟨δ,hδ,hδ₁,hhead⟩ := power_difference_near_zero beta
  have hm := power_difference_middle beta δ hb.1 (by linarith [hb.2]) hδ
    (hδ₁.trans (by norm_num))
  have ht := power_difference_tail beta hb.1
  have hδ₂ : δ≤2 := hδ₁.trans (by norm_num)
  have hjoin : Ioc (0:ℝ) δ ∪ Ioc δ 2 = Ioc 0 2 := Ioc_union_Ioc_eq_Ioc hδ.le hδ₂
  have hpart : IntegrableOn (powerDifference beta) (Ioc 0 2) :=
    hjoin ▸ hhead.union hm
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤2)]
  exact hpart.union ht

theorem continuum_coefficient_lower_slope :
    ∃ c : ℝ, 0<c ∧ ∀ beta ∈ Icc (1/2:ℝ) (3/4),
      c*(beta-1/2) ≤ continuumCoefficient beta :=
  continuum_coefficient_positive_slope power_difference_integrable
