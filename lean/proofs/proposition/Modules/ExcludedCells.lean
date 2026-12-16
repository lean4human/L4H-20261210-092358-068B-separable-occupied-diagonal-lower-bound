import PowerMeshLocal
import ContinuumIntegrability

open Filter Set MeasureTheory
open scoped Interval BigOperators

theorem power_kernel_ae_eq (beta : ℝ) :
    powerKernel beta =ᵐ[volume.restrict (Ioi (0:ℝ))] powerDifference beta := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, (volume.restrict (Ioi (0:ℝ))).ae_ne 1]
    with t ht htne
  have ht₀ : 0<t := ht
  have hp : 0<1+t := by linarith
  have hm : 0 < |1-t| := abs_pos.mpr (sub_ne_zero.mpr htne.symm)
  have hexp (a : ℝ) (ha : 0<a) :
      Real.exp (-Real.log a*beta) = a^(-beta) := by
    rw [Real.rpow_def_of_pos ha]
    congr 1
    ring
  have hpw : t^(-(3/2):ℝ) = (t*Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht₀.le, show (3/2:ℝ)=1+1/2 by norm_num,
      Real.rpow_add ht₀, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [powerKernel, powerDifference, hexp _ hp, hexp _ hm, hpw, div_eq_mul_inv, mul_comm]

theorem power_kernel_integrable (beta : ℝ) (hb : beta∈Icc (0:ℝ) (3/4)) :
    IntegrableOn (powerKernel beta) (Ioi 0) :=
  (power_difference_integrable beta hb).congr (power_kernel_ae_eq beta).symm

theorem power_kernel_integral (beta : ℝ) :
    (∫ t in Ioi (0:ℝ), powerKernel beta t) = continuumCoefficient beta :=
  integral_congr_ae (power_kernel_ae_eq beta)

theorem zero_cell_error (beta h : ℝ) (hb : beta∈Icc (0:ℝ) 1)
    (hh : 0<h) (hh₁ : h≤1/2) :
    |h*powerKernel beta h-(∫ t in (0:ℝ)..h, powerKernel beta t)| ≤
      32*h*h^(1/2:ℝ) := by
  have hpoint (t : ℝ) (ht : t∈Ioc (0:ℝ) h) :
      ‖powerKernel beta t‖ ≤ 16*h^(1/2:ℝ) := by
    have ht₀ : 0<t := ht.1
    have ht₁ : t≤1/2 := ht.2.trans hh₁
    rw [local_power_kernel_eq beta t (by linarith)]
    exact (weighted_symmetric_local_bound beta t hb ⟨ht₀,ht₁⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀.le ht.2 (by norm_num)) (by norm_num))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := h) (f := powerKernel beta)
    (fun t ht => hpoint t (uIoc_of_le hh.le ▸ ht))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at hint
  have hs := hpoint h ⟨hh,le_rfl⟩
  rw [Real.norm_eq_abs] at hs
  have hsample := mul_le_mul_of_nonneg_left hs hh.le
  have htri : |h*powerKernel beta h-(∫ t in (0:ℝ)..h, powerKernel beta t)| ≤
      |h*powerKernel beta h| + |∫ t in (0:ℝ)..h, powerKernel beta t| := by
    simpa only [sub_eq_add_neg,abs_neg] using
      abs_add_le (h*powerKernel beta h) (-(∫ t in (0:ℝ)..h, powerKernel beta t))
  rw [abs_mul,abs_of_pos hh] at htri
  nlinarith

theorem singular_cells_integral (beta h : ℝ) (hb : beta∈Icc (0:ℝ) (3/4))
    (hh : 0<h) (hh₁ : h≤1/2) :
    |∫ t in (1-h)..(1+h), powerKernel beta t| ≤ 2048*h^(1/4:ℝ) := by
  have h₁ : 1-h ≤ 1 := by linarith
  have h₂ : 1 ≤ 1+h := by linarith
  have h₃ : 1-h ≤ 1+h := h₁.trans h₂
  have hfi : IntervalIntegrable (powerKernel beta) volume (1-h) (1+h) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h₃).2
    exact (power_kernel_integrable beta hb).mono_set (fun x hx => by
      have hleft := (mem_Ioc.mp hx).1
      exact (show 0<1-h by linarith).trans hleft)
  let B (t : ℝ) := 256*|1-t|^(-(3/4):ℝ)
  have hf₁ : IntervalIntegrable (fun t : ℝ => t^(-(3/4):ℝ)) volume 0 h :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hleft : IntervalIntegrable (fun t : ℝ => (1-t)^(-(3/4):ℝ)) volume (1-h) 1 := by
    simpa only [sub_zero] using (hf₁.comp_sub_left 1).symm
  have hright : IntervalIntegrable (fun t : ℝ => (t-1)^(-(3/4):ℝ)) volume 1 (1+h) := by
    simpa only [zero_add,add_comm h 1] using hf₁.comp_sub_right 1
  have eqleft (t : ℝ) (ht : t ∈ [[1-h,1]]) :
      B t = 256*(1-t)^(-(3/4):ℝ) := by
    rw [uIcc_of_le h₁] at ht
    unfold B
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
  have eqright (t : ℝ) (ht : t ∈ [[1,1+h]]) :
      B t = 256*(t-1)^(-(3/4):ℝ) := by
    rw [uIcc_of_le h₂] at ht
    unfold B
    rw [abs_of_nonpos (sub_nonpos.2 ht.1), neg_sub]
  have hB₁ : IntervalIntegrable B volume (1-h) 1 :=
    (hleft.const_mul 256).congr (fun t ht => (eqleft t (uIoc_subset_uIcc ht)).symm)
  have hB₂ : IntervalIntegrable B volume 1 (1+h) :=
    (hright.const_mul 256).congr (fun t ht => (eqright t (uIoc_subset_uIcc ht)).symm)
  have hdom : (fun t => ‖powerKernel beta t‖) ≤ᵐ[volume.restrict (Icc (1-h) (1+h))] B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, (volume.restrict (Icc (1-h) (1+h))).ae_ne 1]
      with t ht htne
    have ht' : t ∈ Icc (1/4:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact power_kernel_middle_value_bound beta t hb ht' htne
  have hbval₁ : (∫ t in (1-h)..1, B t) = 1024*h^(1/4:ℝ) := by
    rw [intervalIntegral.integral_congr eqleft, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(-(3/4):ℝ)),
      sub_self, show (1:ℝ)-(1-h)=h by ring, integral_singular_value_weight]
    ring
  have hbval₂ : (∫ t in (1:ℝ)..(1+h), B t) = 1024*h^(1/4:ℝ) := by
    rw [intervalIntegral.integral_congr eqright, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^(-(3/4):ℝ)),
      sub_self, show (1:ℝ)+h-1=h by ring, integral_singular_value_weight]
    ring
  calc
    _ ≤ ∫ t in (1-h)..(1+h), ‖powerKernel beta t‖ := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm h₃
    _ ≤ ∫ t in (1-h)..(1+h), B t :=
      intervalIntegral.integral_mono_ae_restrict h₃ hfi.norm (hB₁.trans hB₂) hdom
    _ = _ := by rw [← intervalIntegral.integral_add_adjacent_intervals hB₁ hB₂,hbval₁,hbval₂]; ring

theorem power_kernel_center_bound (beta : ℝ) (hb : 0≤beta) :
    ‖powerKernel beta 1‖ ≤ 3 := by
  unfold powerKernel
  norm_num [Real.one_rpow,Real.norm_eq_abs]
  have hp : (2:ℝ)^(-beta)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hb)
  have hq : 0≤(2:ℝ)^(-beta) := Real.rpow_nonneg (by norm_num) _
  have hr : (0:ℝ)^(-beta)≤1 := Real.zero_rpow_le_one _
  have hs : 0≤(0:ℝ)^(-beta) := Real.rpow_nonneg (by norm_num) _
  rw [abs_le]
  constructor <;> linarith

theorem singular_cells_mesh_error (beta h : ℝ) (hb : beta∈Icc (0:ℝ) (3/4))
    (hh : 0<h) (hh₁ : h≤1/2) :
    |h*(powerKernel beta 1+powerKernel beta (1+h)) -
       (∫ t in (1-h)..(1+h), powerKernel beta t)| ≤ 2307*h^(1/4:ℝ) := by
  have hmid : (1+h) ∈ Icc (1/4:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hvalue := power_kernel_middle_value_bound beta (1+h) hb hmid (by linarith)
  rw [show (1:ℝ)-(1+h) = -h by ring, abs_neg, abs_of_pos hh] at hvalue
  have hcenter := power_kernel_center_bound beta hb.1
  have hsum := (norm_add_le (powerKernel beta 1) (powerKernel beta (1+h))).trans
      (add_le_add hcenter hvalue)
  have hsample :
      |h*(powerKernel beta 1+powerKernel beta (1+h))| ≤ 259*h^(1/4:ℝ) := by
    rw [abs_mul,abs_of_pos hh,← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hsum hh.le).trans ?_
    have hp : h*h^(-(3/4):ℝ) = h^(1/4:ℝ) := by
      calc
        _ = h^(1:ℝ)*h^(-(3/4):ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hh]; congr 1; norm_num
    have hle : h≤h^(1/4:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh
        (hh₁.trans (by norm_num)) (by norm_num : (1/4:ℝ)≤1)
    calc
      _ = 3*h+256*h^(1/4:ℝ) := by rw [← hp]; ring
      _ ≤ _ := by linarith
  have hi := singular_cells_integral beta h hb hh hh₁
  have htri := abs_add_le (h*(powerKernel beta 1+powerKernel beta (1+h)))
    (-(∫ t in (1-h)..(1+h), powerKernel beta t))
  rw [abs_neg,← sub_eq_add_neg] at htri
  linarith
