import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter Set MeasureTheory
open scoped Interval

theorem right_rectangle_error {f B : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hB : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ B t)
    (hB₀ : ∀ t ∈ Ioc a b, 0 ≤ B t)
    (hBi : IntervalIntegrable B volume a b) :
    |(b-a)*f b - (∫ t in a..b, f t)| ≤ (b-a) * (∫ t in a..b, B t) := by
  have hae : 0 ≤ᵐ[volume.restrict (Ioc a b)] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hB₀ t ht
  have hpoint (x : ℝ) (hx : x ∈ Ι a b) :
      ‖f b - f x‖ ≤ ∫ t in a..b, B t := by
    rw [uIoc_of_le hab] at hx
    have hcont' := hcont.mono (Icc_subset_Icc_left hx.1.le)
    have hdiff' := hdiff.mono (Ioo_subset_Ioo_left hx.1.le)
    have hint := hBi.mono_set' (by
      rw [uIoc_of_le hx.2, uIoc_of_le hab]
      exact Ioc_subset_Ioc_left hx.1.le)
    exact (norm_sub_le_integral_of_norm_deriv_le_of_le hx.2
      hcont' hdiff' (Eventually.of_forall (fun t ht => hB t ⟨hx.1.trans ht.1,ht.2⟩)) hint).trans
      (intervalIntegral.integral_mono_interval hx.1.le hx.2 le_rfl hae hBi)
  have hi : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at hnorm
  rw [smul_eq_mul, mul_comm (∫ t in a..b, B t) (b-a)] at hnorm
  exact hnorm

open scoped BigOperators

theorem mesh_right_error {f B : ℝ → ℝ} {p : ℕ → ℝ} {h : ℝ} {n : ℕ}
    (h₀ : 0 ≤ h) (hmesh : ∀ k<n, p (k+1)-p k = h)
    (hcont : ∀ k<n, ContinuousOn f (Icc (p k) (p (k+1))))
    (hdiff : ∀ k<n, DifferentiableOn ℝ f (Ioo (p k) (p (k+1))))
    (hB : ∀ k<n, ∀ t ∈ Ioo (p k) (p (k+1)), ‖deriv f t‖ ≤ B t)
    (hB₀ : ∀ k<n, ∀ t ∈ Ioc (p k) (p (k+1)), 0 ≤ B t)
    (hBi : ∀ k<n, IntervalIntegrable B volume (p k) (p (k+1))) :
    |h * (∑ k ∈ Finset.range n, f (p (k+1))) - (∫ t in p 0..p n, f t)| ≤
      h*(∫ t in p 0..p n, B t) := by
  have hone (k : ℕ) (hk : k<n) : p k ≤ p (k+1) :=
    sub_nonneg.mp ((hmesh k hk).symm ▸ h₀)
  have hFi (k : ℕ) (hk : k<n) : IntervalIntegrable f volume (p k) (p (k+1)) :=
    (hcont k hk).intervalIntegrable_of_Icc (hone k hk)
  rw [← intervalIntegral.sum_integral_adjacent_intervals hFi,
    ← intervalIntegral.sum_integral_adjacent_intervals hBi,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k<n := Finset.mem_range.mp hk
  have hc := right_rectangle_error (hone k hk') (hcont k hk') (hdiff k hk')
    (hB k hk') (hB₀ k hk') (hBi k hk')
  rwa [hmesh k hk'] at hc

open Set

noncomputable def powerKernel (beta t : ℝ) : ℝ :=
  t^(-(3/2):ℝ)*((1+t)^(-beta)+|1-t|^(-beta)-2)

noncomputable def powerKernelDeriv (beta t : ℝ) : ℝ :=
  (-(3/2):ℝ)*t^(-(5/2):ℝ)*((1+t)^(-beta)+|1-t|^(-beta)-2) +
    t^(-(3/2):ℝ)*(-beta*(1+t)^(-beta-1) +
      (if t<1 then beta else -beta)*|1-t|^(-beta-1))

theorem power_kernel_deriv (beta t : ℝ) (ht : 0<t) (htne : t≠1) :
    HasDerivAt (powerKernel beta) (powerKernelDeriv beta t) t := by
  have h₀ := Real.hasDerivAt_rpow_const (p := -(3/2)) (Or.inl ht.ne')
  have hnon : 1+t ≠ 0 := by linarith
  have h₁ := ((hasDerivAt_id t).const_add 1).rpow_const (p := -beta) (Or.inl hnon)
  rcases lt_or_gt_of_ne htne with hl | hr
  · have hnon' : 1-t ≠ 0 := by linarith
    have h₂ := ((hasDerivAt_id t).const_sub 1).rpow_const (p := -beta) (Or.inl hnon')
    have h := h₀.mul ((h₁.add h₂).sub_const 2)
    have hpa : powerKernel beta =ᶠ[nhds t]
        (fun x => x^(-(3/2):ℝ)*((1+x)^(-beta)+(1-x)^(-beta)-2)) := by
      filter_upwards [gt_mem_nhds hl] with x hx
      simp [powerKernel, abs_of_nonneg (sub_nonneg.mpr hx.le)]
    convert (h.congr_of_eventuallyEq hpa) using 1
    simp [powerKernelDeriv, hl, abs_of_nonneg (sub_nonneg.mpr hl.le), id]
    ring_nf
    simp
  · have hnon' : t-1 ≠ 0 := by linarith
    have h₂ := ((hasDerivAt_id t).sub_const 1).rpow_const (p := -beta) (Or.inl hnon')
    have h := h₀.mul ((h₁.add h₂).sub_const 2)
    have hpa : powerKernel beta =ᶠ[nhds t]
        (fun x => x^(-(3/2):ℝ)*((1+x)^(-beta)+(x-1)^(-beta)-2)) := by
      filter_upwards [lt_mem_nhds hr] with x hx
      simp [powerKernel, abs_of_nonpos (sub_nonpos.mpr hx.le)]
    convert (h.congr_of_eventuallyEq hpa) using 1
    simp [powerKernelDeriv, hr.not_gt, abs_of_nonpos (sub_nonpos.mpr hr.le), id]
    ring_nf
    simp

theorem rpow_negative_bounded_from_quarter {t p : ℝ} (ht : 1/4≤t)
    (hp : -3≤p) (hp' : p≤0) : t^p ≤ 64 := by
  by_cases ht₁ : t≤1
  · calc
      _ ≤ t^(-3:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by linarith) ht₁ hp
      _ ≤ (1/4:ℝ)^(-3:ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) ht (by norm_num)
      _ = 64 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge ht₁) hp').trans (by norm_num)

theorem power_kernel_middle_deriv_bound (beta t : ℝ) (hb : beta ∈ Icc (0:ℝ) (3/4))
    (ht : t∈Icc (1/4:ℝ) 2) (htne : t≠1) :
    ‖deriv (powerKernel beta) t‖ ≤ 512 * |1-t| ^ (-(7/4):ℝ) := by
  have ht₀ : 0<t := lt_of_lt_of_le (by norm_num) ht.1
  let r := |1-t|
  let H := r ^ (-(7/4):ℝ)
  have hr₀ : 0<r := abs_pos.mpr (sub_ne_zero.mpr htne.symm)
  have hr₁ : r≤1 := abs_le.mpr ⟨by linarith [ht.2], by linarith⟩
  have hH : 1≤H := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (by norm_num : (-(7/4):ℝ)≤0)
  have ha : (1+t)^(-beta) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hb.1])
  have ha' : (1+t)^(-beta-1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hb.1])
  have hb₀ : r^(-beta) ≤ H :=
    Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (by linarith [hb.2])
  have hb' : r^(-beta-1) ≤ H :=
    Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (by linarith [hb.2])
  have hthree : t^(-(3/2):ℝ)≤64 :=
    rpow_negative_bounded_from_quarter ht.1 (by norm_num) (by norm_num)
  have hfive : t^(-(5/2):ℝ)≤64 :=
    rpow_negative_bounded_from_quarter ht.1 (by norm_num) (by norm_num)
  have hA : ‖(1+t)^(-beta)+r^(-beta)-2‖ ≤ 4*H := by
    rw [Real.norm_eq_abs]
    have h1 := Real.rpow_nonneg (by linarith : 0≤1+t) (-beta)
    have h2 := Real.rpow_nonneg hr₀.le (-beta)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hbeta : ‖beta‖ ≤ 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2.trans (by norm_num : (3/4:ℝ)≤1)
  have hB : ‖-beta*(1+t)^(-beta-1)+(if t<1 then beta else -beta)*r^(-beta-1)‖ ≤ 2*H := by
    have hc : ‖(if t<1 then beta else -beta)‖ = ‖beta‖ := by split <;> simp
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, hc]
    rw [Real.norm_eq_abs ((1+t)^(-beta-1)), abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_eq_abs (r^(-beta-1)), abs_of_nonneg (Real.rpow_nonneg hr₀.le _)]
    have h1 := mul_le_mul hbeta (ha'.trans hH) (Real.rpow_nonneg (by linarith : 0≤1+t) _) (by norm_num)
    have h2 := mul_le_mul hbeta hb' (Real.rpow_nonneg hr₀.le _) (by norm_num)
    linarith
  rw [(power_kernel_deriv beta t ht₀ htne).deriv, powerKernelDeriv]
  change ‖(-(3/2):ℝ)*t^(-(5/2):ℝ)*((1+t)^(-beta)+r^(-beta)-2) +
    t^(-(3/2):ℝ)*(-beta*(1+t)^(-beta-1)+(if t<1 then beta else -beta)*r^(-beta-1))‖ ≤ 512*H
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (t^(-(3/2):ℝ)), abs_of_nonneg (Real.rpow_nonneg ht₀.le _),
    Real.norm_eq_abs (t^(-(5/2):ℝ)), abs_of_nonneg (Real.rpow_nonneg ht₀.le _)]
  have hC : ‖(-(3/2):ℝ)‖ = 3/2 := by norm_num [Real.norm_eq_abs]
  rw [hC]
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left hfive (by norm_num : (0:ℝ)≤3/2))
    hA (norm_nonneg _) (by norm_num : (0:ℝ)≤(3/2)*64)
  have hR := mul_le_mul hthree hB (norm_nonneg _) (by norm_num : (0:ℝ)≤64)
  linarith

theorem power_kernel_far_deriv_bound (beta t : ℝ) (hb : beta ∈ Icc (0:ℝ) 1)
    (ht : 2≤t) :
    ‖deriv (powerKernel beta) t‖ ≤ 5*t^(-(3/2):ℝ) := by
  have ht₀ : 0<t := by linarith
  have htne : t≠1 := by linarith
  have hr : 1≤|1-t| := by rw [abs_of_nonpos (by linarith), neg_sub]; linarith
  have hA (p : ℝ) (hp : p≤0) : (1+t)^p≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hp
  have hB (p : ℝ) (hp : p≤0) : |1-t|^p≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr hp
  have hprod : ‖(1+t)^(-beta)+|1-t|^(-beta)-2‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    have h1 := Real.rpow_nonneg (by linarith : 0≤1+t) (-beta)
    have h2 := Real.rpow_nonneg (abs_nonneg (1-t)) (-beta)
    have h3 := hA (-beta) (neg_nonpos.mpr hb.1)
    have h4 := hB (-beta) (neg_nonpos.mpr hb.1)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hi : ‖-beta*(1+t)^(-beta-1)+(if t<1 then beta else -beta)*|1-t|^(-beta-1)‖ ≤ 2 := by
    have hcond : ¬t<1 := by linarith
    rw [ite_eq_right hcond]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_neg]
    have hnorm : ‖beta‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
    rw [Real.norm_eq_abs ((1+t)^(-beta-1)),abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_eq_abs (|1-t|^(-beta-1)),abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have h₁ := mul_le_mul hnorm (hA (-beta-1) (by linarith [hb.1]))
      (Real.rpow_nonneg (by linarith : 0≤1+t) _) zero_le_one
    have h₂ := mul_le_mul hnorm (hB (-beta-1) (by linarith [hb.1]))
      (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one
    linarith
  rw [(power_kernel_deriv beta t ht₀ htne).deriv, powerKernelDeriv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (t^(-(3/2):ℝ)), abs_of_nonneg (Real.rpow_nonneg ht₀.le _),
    Real.norm_eq_abs (t^(-(5/2):ℝ)), abs_of_nonneg (Real.rpow_nonneg ht₀.le _)]
  have hC : ‖(-(3/2):ℝ)‖=3/2 := by norm_num [Real.norm_eq_abs]
  rw [hC]
  have hp : t^(-(5/2):ℝ)≤t^(-(3/2):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤3/2))
    hprod (norm_nonneg _) (by positivity : 0≤(3/2:ℝ)*t^(-(3/2):ℝ))
  have hR := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg ht₀.le (-(3/2):ℝ))
  linarith

theorem power_kernel_middle_value_bound (beta t : ℝ) (hb : beta ∈ Icc (0:ℝ) (3/4))
    (ht : t∈Icc (1/4:ℝ) 2) (htne : t≠1) :
    ‖powerKernel beta t‖ ≤ 256 * |1-t| ^ (-(3/4):ℝ) := by
  have ht₀ : 0<t := lt_of_lt_of_le (by norm_num) ht.1
  let r := |1-t|
  let H := r ^ (-(3/4):ℝ)
  have hr₀ : 0<r := abs_pos.mpr (sub_ne_zero.mpr htne.symm)
  have hr₁ : r≤1 := abs_le.mpr ⟨by linarith [ht.2], by linarith⟩
  have hH : 1≤H := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (by norm_num : (-(3/4):ℝ)≤0)
  have ha : (1+t)^(-beta) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hb.1])
  have hbr : r^(-beta) ≤ H :=
    Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ (by linarith [hb.2])
  have hthree : t^(-(3/2):ℝ)≤64 :=
    rpow_negative_bounded_from_quarter ht.1 (by norm_num) (by norm_num)
  have hA : ‖(1+t)^(-beta)+r^(-beta)-2‖ ≤ 4*H := by
    rw [Real.norm_eq_abs]
    have h1 := Real.rpow_nonneg (by linarith : 0≤1+t) (-beta)
    have h2 := Real.rpow_nonneg hr₀.le (-beta)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold powerKernel
  rw [norm_mul, Real.norm_eq_abs (t^(-(3/2):ℝ)),abs_of_nonneg (Real.rpow_nonneg ht₀.le _)]
  refine (mul_le_mul hthree hA (norm_nonneg _) (by norm_num : (0:ℝ)≤64)).trans_eq ?_
  ring

open scoped Interval

theorem integral_singular_derivative_weight {h a b : ℝ} (hh : 0<h) (ha : h≤a)
    (hab : a≤b) :
    (∫ x in a..b, x^(-(7/4):ℝ)) ≤ (4/3)*h^(-(3/4):ℝ) := by
  have ha₀ : 0<a := hh.trans_le ha
  rw [integral_rpow (Or.inr ⟨by norm_num, by rw [uIcc_of_le hab]; intro hx; exact ha₀.not_ge hx.1⟩),
    show -(7/4:ℝ)+1 = -(3/4) by norm_num]
  have h₁ : a^(-(3/4):ℝ) ≤ h^(-(3/4):ℝ) :=
    Real.rpow_le_rpow_of_nonpos hh ha (by norm_num)
  have h₂ : 0≤b^(-(3/4):ℝ) := Real.rpow_nonneg (ha₀.le.trans hab) _
  linarith

theorem integral_singular_value_weight {h : ℝ} :
    (∫ x in (0:ℝ)..h, x^(-(3/4):ℝ)) = 4*h^(1/4:ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num)),
    show -(3/4:ℝ)+1 = 1/4 by norm_num,
    Real.zero_rpow (by norm_num : (1/4:ℝ)≠0),sub_zero]
  ring

theorem mesh_right_error_interval {f B : ℝ → ℝ} {p : ℕ → ℝ} {h a b : ℝ} {n : ℕ}
    (hab : a≤b) (h₀ : 0≤h) (hmesh : ∀ k<n, p (k+1)-p k = h)
    (hp : ∀ k≤n, p k ∈ Icc a b) (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hB : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ B t)
    (hB₀ : ∀ t ∈ Ioc a b, 0 ≤ B t)
    (hBi : IntervalIntegrable B volume a b) :
    |h * (∑ k ∈ Finset.range n, f (p (k+1))) - (∫ t in p 0..p n, f t)| ≤
      h*(∫ t in a..b, B t) := by
  have hone (k : ℕ) (hk : k<n) : p k ≤ p (k+1) :=
    sub_nonneg.mp ((hmesh k hk).symm ▸ h₀)
  have hp₀ : p 0≤p n := by
    have hmono (k : ℕ) (hk : k≤n) : p 0≤p k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have hkn : k<n := Nat.lt_of_succ_le hk
        exact (ih hkn.le).trans (hone k hkn)
    exact hmono n le_rfl
  have hcc (k : ℕ) (hk : k<n) : Icc (p k) (p (k+1))⊆Icc a b :=
    Icc_subset_Icc (hp k hk.le).1 (hp (k+1) hk).2
  have hoo (k : ℕ) (hk : k<n) : Ioo (p k) (p (k+1))⊆Ioo a b :=
    Ioo_subset_Ioo (hp k hk.le).1 (hp (k+1) hk).2
  have hoc (k : ℕ) (hk : k<n) : Ioc (p k) (p (k+1))⊆Ioc a b :=
    Ioc_subset_Ioc (hp k hk.le).1 (hp (k+1) hk).2
  have hleft := mesh_right_error h₀ hmesh
    (fun k hk => hcont.mono (hcc k hk)) (fun k hk => hdiff.mono (hoo k hk))
    (fun k hk t ht => hB t (hoo k hk ht)) (fun k hk t ht => hB₀ t (hoc k hk ht))
    (fun k hk => hBi.mono_set (by rw [uIcc_of_le (hone k hk),uIcc_of_le hab]; exact hcc k hk))
  have hB_ae : 0≤ᵐ[volume.restrict (Ioc a b)] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hB₀ t ht
  exact hleft.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    (hp 0 (Nat.zero_le n)).1 hp₀ (hp n le_rfl).2 hB_ae hBi) h₀)

theorem singular_mesh_bound {beta h a b : ℝ} {p : ℕ → ℝ} {n : ℕ}
    (hb : beta ∈ Icc (0:ℝ) (3/4)) (hh : 0<h) (hab : a≤b)
    (h₁ : 1/4≤a) (h₂ : b≤2) (hside : b≤1-h ∨ 1+h≤a)
    (hmesh : ∀ k<n, p (k+1)-p k = h)
    (hp : ∀ k≤n, p k ∈ Icc a b) :
    |h * (∑ k ∈ Finset.range n, powerKernel beta (p (k+1))) -
      (∫ t in p 0..p n, powerKernel beta t)| ≤ (2048/3)*h^(1/4:ℝ) := by
  let B (t : ℝ) := 512*|1-t|^(-(7/4):ℝ)
  have ht (x : ℝ) (hx : x∈Icc a b) : 0<x ∧ x≠1 := by
    have hpos : 0<x := by linarith [hx.1]
    refine ⟨hpos, ?_⟩
    rcases hside with h | h <;> linarith [hx.1,hx.2]
  have hcont : ContinuousOn (powerKernel beta) (Icc a b) :=
    fun x hx => (power_kernel_deriv beta x (ht x hx).1 (ht x hx).2).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (powerKernel beta) (Ioo a b) :=
    fun x hx => ((power_kernel_deriv beta x (ht x (Ioo_subset_Icc_self hx)).1
      (ht x (Ioo_subset_Icc_self hx)).2).differentiableAt).differentiableWithinAt
  have hBd (x : ℝ) (hx : x∈Ioo a b) : ‖deriv (powerKernel beta) x‖≤ B x :=
    power_kernel_middle_deriv_bound beta x hb ⟨h₁.trans hx.1.le,hx.2.le.trans h₂⟩
      (ht x (Ioo_subset_Icc_self hx)).2
  have hB₀ (x : ℝ) (hx : x∈Ioc a b) : 0 ≤ B x := by
    dsimp [B]
    positivity
  have hBc : ContinuousOn B (Icc a b) := by
    have hz (x : ℝ) (hx : x ∈ Icc a b) : |1-x|≠0 :=
      abs_ne_zero.mpr (sub_ne_zero.mpr ((ht x hx).2.symm))
    have hbase : ContinuousOn (fun x : ℝ => |1-x|) (Icc a b) :=
      (continuous_const.sub continuous_id).abs.continuousOn
    exact continuousOn_const.mul (hbase.rpow_const (fun x hx => Or.inl (hz x hx)))
  have hBi : IntervalIntegrable B volume a b := hBc.intervalIntegrable_of_Icc hab
  have hsum := mesh_right_error_interval hab hh.le hmesh hp hcont hdiff hBd hB₀ hBi
  have hInt : (∫ t in a..b, B t) ≤ (2048/3)*h^(-(3/4):ℝ) := by
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul]
    rcases hside with hleft | hright
    · have heq : (∫ t in a..b, |1-t|^(-(7/4):ℝ)) =
          ∫ t in a..b, (1-t)^(-(7/4):ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        dsimp only
        rw [abs_of_nonneg (by linarith [hx.2] : 0≤1-x)]
      rw [heq, intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(-(7/4):ℝ))]
      have hbound := integral_singular_derivative_weight hh
        (by linarith : h≤1-b) (by linarith : 1-b≤1-a)
      linarith
    · have heq : (∫ t in a..b, |1-t|^(-(7/4):ℝ)) =
          ∫ t in a..b, (t-1)^(-(7/4):ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab] at hx
        dsimp only
        rw [abs_of_nonpos (by linarith [hx.1] : 1-x≤0), neg_sub]
      rw [heq, intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^(-(7/4):ℝ))]
      have hbound := integral_singular_derivative_weight hh
        (by linarith : h≤a-1) (by linarith : a-1≤b-1)
      linarith
  refine (hsum.trans (mul_le_mul_of_nonneg_left hInt hh.le)).trans_eq ?_
  calc
    _ = (2048/3)*(h^(1:ℝ)*h^(-(3/4):ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hh]; congr 1; norm_num

theorem far_mesh_bound {beta h a b : ℝ} {p : ℕ → ℝ} {n : ℕ}
    (hb : beta ∈ Icc (0:ℝ) 1) (h₀ : 0≤h) (hab : a≤b) (ha : 2≤a)
    (hmesh : ∀ k<n, p (k+1)-p k = h) (hp : ∀ k≤n, p k ∈ Icc a b) :
    |h * (∑ k ∈ Finset.range n, powerKernel beta (p (k+1))) -
      (∫ t in p 0..p n, powerKernel beta t)| ≤ 10*h := by
  let B (t : ℝ) := 5*t^(-(3/2):ℝ)
  have ht (x : ℝ) (hx : x∈Icc a b) : 0<x ∧ x≠1 := by
    constructor <;> linarith [hx.1]
  have hcont : ContinuousOn (powerKernel beta) (Icc a b) :=
    fun x hx => (power_kernel_deriv beta x (ht x hx).1 (ht x hx).2).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (powerKernel beta) (Ioo a b) :=
    fun x hx => ((power_kernel_deriv beta x (ht x (Ioo_subset_Icc_self hx)).1
      (ht x (Ioo_subset_Icc_self hx)).2).differentiableAt).differentiableWithinAt
  have hBd (x : ℝ) (hx : x∈Ioo a b) : ‖deriv (powerKernel beta) x‖≤ B x :=
    power_kernel_far_deriv_bound beta x hb (ha.trans hx.1.le)
  have hB₀ (x : ℝ) (hx : x∈Ioc a b) : 0 ≤ B x := by
    dsimp [B]
    have hx₀ : 0≤x := by linarith [hx.1]
    positivity
  have hBc : ContinuousOn B (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx => Or.inl (ht x hx).1.ne'))
  have hBi : IntervalIntegrable B volume a b := hBc.intervalIntegrable_of_Icc hab
  have hsum := mesh_right_error_interval hab h₀ hmesh hp hcont hdiff hBd hB₀ hBi
  have hInt : (∫ t in a..b, B t) ≤ 10 := by
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, by rw [uIcc_of_le hab]; intro hx; linarith [hx.1]⟩),
      show -(3/2:ℝ)+1 = -(1/2) by norm_num]
    have hA : a^(-(1/2):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hB : 0≤b^(-(1/2):ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  exact (hsum.trans (mul_le_mul_of_nonneg_left hInt h₀)).trans_eq (mul_comm _ _)

open Filter Set MeasureTheory

noncomputable def symmetricPowers (beta t : ℝ) : ℝ :=
  (1+t)^(-beta)+(1-t)^(-beta)-2
noncomputable def symmetricPowerDeriv (beta t : ℝ) : ℝ :=
  -beta*(1+t)^(-beta-1) + beta*(1-t)^(-beta-1)
noncomputable def symmetricPowerSecond (beta t : ℝ) : ℝ :=
  beta*(beta+1)*((1+t)^(-beta-2)+(1-t)^(-beta-2))

theorem symmetric_powers_deriv (beta t : ℝ) (ht₁ : -1<t) (ht₂ : t<1) :
    HasDerivAt (symmetricPowers beta) (symmetricPowerDeriv beta t) t := by
  have hplus : 1+t ≠ 0 := by linarith
  have hminus : 1-t ≠ 0 := by linarith
  have hl := ((hasDerivAt_id t).const_add 1).rpow_const (p := -beta) (Or.inl hplus)
  have hr := ((hasDerivAt_id t).const_sub 1).rpow_const (p := -beta) (Or.inl hminus)
  convert (hl.add hr).sub_const 2 using 1
  · rfl
  · simp [symmetricPowerDeriv, id]

theorem symmetric_powers_second (beta t : ℝ) (ht₁ : -1<t) (ht₂ : t<1) :
    HasDerivAt (symmetricPowerDeriv beta) (symmetricPowerSecond beta t) t := by
  have hplus : 1+t ≠ 0 := by linarith
  have hminus : 1-t ≠ 0 := by linarith
  have hl := ((hasDerivAt_id t).const_add 1).rpow_const (p := -beta-1) (Or.inl hplus)
  have hr := ((hasDerivAt_id t).const_sub 1).rpow_const (p := -beta-1) (Or.inl hminus)
  convert (hl.const_mul (-beta)).add (hr.const_mul beta) using 1
  · rfl
  · simp [symmetricPowerSecond, id]
    ring_nf

theorem negative_rpow_bounded (b y : ℝ) (hb : b∈Icc (0:ℝ) 1) (hy : 1/2≤y) :
    y^(-b-2) ≤ 8 := by
  have hy₀ : 0<y := by linarith
  by_cases hy₁ : y≤1
  · calc
      _ ≤ y^(-3:ℝ) := Real.rpow_le_rpow_of_exponent_ge hy₀ hy₁ (by linarith [hb.2])
      _ ≤ (1/2:ℝ)^(-3:ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hy (by norm_num)
      _ = 8 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  · have hge : 1≤y := le_of_not_ge hy₁
    exact (Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith [hb.1])).trans (by norm_num)

theorem symmetric_powers_second_bound (beta t : ℝ)
    (hb : beta∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) (1/2)) :
    ‖symmetricPowerSecond beta t‖ ≤ 32 := by
  have hp : 1/2≤1+t := by linarith [ht.1]
  have hm : 1/2≤1-t := by linarith [ht.2]
  have hq : 0≤beta*(beta+1) := mul_nonneg hb.1 (by linarith [hb.1])
  have hq' : beta*(beta+1) ≤ 2 := by
    calc
      beta*(beta+1) ≤ 1*(1+1) := mul_le_mul hb.2 (by linarith [hb.2])
        (by linarith [hb.1]) (by norm_num)
      _ = _ := by norm_num
  unfold symmetricPowerSecond
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq (by positivity))]
  calc
    _ ≤ 2*(8+8) := mul_le_mul hq' (add_le_add (negative_rpow_bounded beta _ hb hp)
      (negative_rpow_bounded beta _ hb hm)) (by positivity) (by norm_num)
    _ = _ := by norm_num

theorem symmetric_power_deriv_bound (beta t : ℝ)
    (hb : beta∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) (1/2)) :
    ‖symmetricPowerDeriv beta t‖ ≤ 32*t := by
  have hct {x : ℝ} (hx : x∈Icc 0 t) :
      HasDerivAt (symmetricPowerDeriv beta) (symmetricPowerSecond beta x) x :=
    symmetric_powers_second _ _ (by linarith [hx.1]) (by linarith [hx.2,ht.2])
  have hcont : ContinuousOn (symmetricPowerDeriv beta) (Icc 0 t) :=
    fun _ hx => (hct hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (symmetricPowerDeriv beta) (Ioo 0 t) :=
    fun _ hx => (hct (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  have hnorm : ∀ᵐ x : ℝ, x ∈ Ioo 0 t → ‖deriv (symmetricPowerDeriv beta) x‖ ≤ (fun _ => 32) x :=
    Eventually.of_forall fun x hx => by
      rw [(hct (Ioo_subset_Icc_self hx)).deriv]
      exact symmetric_powers_second_bound _ _ hb ⟨hx.1.le,hx.2.le.trans ht.2⟩
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 hcont hdiff hnorm intervalIntegrable_const
  have hzero : symmetricPowerDeriv beta 0 = 0 := by simp [symmetricPowerDeriv]
  rw [hzero, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at h
  exact h

theorem symmetric_power_bound (beta t : ℝ)
    (hb : beta∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) (1/2)) :
    ‖symmetricPowers beta t‖ ≤ 16*t^2 := by
  have hct {x : ℝ} (hx : x∈Icc 0 t) :
      HasDerivAt (symmetricPowers beta) (symmetricPowerDeriv beta x) x :=
    symmetric_powers_deriv _ _ (by linarith [hx.1]) (by linarith [hx.2,ht.2])
  have hcont : ContinuousOn (symmetricPowers beta) (Icc 0 t) :=
    fun _ hx => (hct hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (symmetricPowers beta) (Ioo 0 t) :=
    fun _ hx => (hct (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  have hnorm : ∀ᵐ x : ℝ, x ∈ Ioo 0 t → ‖deriv (symmetricPowers beta) x‖ ≤ (fun y => 32*y) x :=
    Eventually.of_forall fun x hx => by
      rw [(hct (Ioo_subset_Icc_self hx)).deriv]
      exact symmetric_power_deriv_bound _ _ hb ⟨hx.1.le,hx.2.le.trans ht.2⟩
  have hint : IntervalIntegrable (fun y : ℝ => 32*y) volume 0 t :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 hcont hdiff hnorm hint
  have hzero : symmetricPowers beta 0 = 0 := by norm_num [symmetricPowers]
  rw [hzero, sub_zero, intervalIntegral.integral_const_mul, integral_id] at h
  linarith

noncomputable def weightedSymmetricPowers (beta t : ℝ) : ℝ :=
  t ^ (-(3/2):ℝ) * symmetricPowers beta t

theorem weighted_symmetric_deriv (beta t : ℝ) (ht : 0<t) (ht₁ : t<1) :
    HasDerivAt (weightedSymmetricPowers beta)
      (-(3/2)*t^(-(5/2):ℝ)*symmetricPowers beta t +
        t^(-(3/2):ℝ)*symmetricPowerDeriv beta t) t := by
  have hx := Real.hasDerivAt_rpow_const (p := -(3/2)) (Or.inl ht.ne')
  have hy := symmetric_powers_deriv beta t (by linarith) ht₁
  convert hx.mul hy using 1
  · rfl
  · rw [show (-(3/2:ℝ))-1 = -(5/2) by norm_num]

theorem weighted_symmetric_local_bound (beta t : ℝ)
    (hb : beta∈Icc (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) (1/2)) :
    ‖weightedSymmetricPowers beta t‖ ≤ 16 * t ^ (1/2:ℝ) := by
  have ht₀ : 0<t := ht.1
  have hx : 0≤t ^ (-(3/2):ℝ) := Real.rpow_nonneg ht₀.le _
  unfold weightedSymmetricPowers
  rw [norm_mul, Real.norm_eq_abs (t ^ (-(3/2):ℝ)), abs_of_nonneg hx]
  calc
    _ ≤ t ^ (-(3/2):ℝ) * (16*t^2) :=
      mul_le_mul_of_nonneg_left (symmetric_power_bound beta t hb ⟨ht.1.le,ht.2⟩) hx
    _ = 16*t ^ (1/2:ℝ) := by
      rw [← Real.rpow_natCast t 2]
      calc
        _ = 16*(t ^ (-(3/2):ℝ)*t^(2:ℝ)) := by push_cast; ring
        _ = _ := by rw [← Real.rpow_add ht₀]; congr 1; norm_num

theorem weighted_symmetric_deriv_local_bound (beta t : ℝ)
    (hb : beta∈Icc (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) (1/2)) :
    ‖deriv (weightedSymmetricPowers beta) t‖ ≤ 56*t ^ (-(1/2):ℝ) := by
  have ht₀ : 0<t := ht.1
  have hthree := Real.rpow_nonneg ht₀.le (-(3/2):ℝ)
  have hfive := Real.rpow_nonneg ht₀.le (-(5/2):ℝ)
  rw [(weighted_symmetric_deriv beta t ht₀ (by linarith [ht.2])).deriv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (t^(-(3/2):ℝ)), abs_of_nonneg hthree,
    Real.norm_eq_abs (t^(-(5/2):ℝ)), abs_of_nonneg hfive]
  have hconst : ‖(-(3/2):ℝ)‖ = 3/2 := by norm_num [Real.norm_eq_abs]
  rw [hconst]
  have hA := mul_le_mul_of_nonneg_left
    (symmetric_power_bound beta t hb ⟨ht.1.le,ht.2⟩)
    (by positivity : 0 ≤ (3/2:ℝ)* t^(-(5/2):ℝ))
  have hB := mul_le_mul_of_nonneg_left
    (symmetric_power_deriv_bound beta t hb ⟨ht.1.le,ht.2⟩) hthree
  refine (add_le_add hA hB).trans_eq ?_
  have hpow₁ : t^(-(5/2):ℝ)*t^2 = t^(-(1/2):ℝ) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht₀]
    norm_num
  have hpow₂ : t^(-(3/2):ℝ)*t = t^(-(1/2):ℝ) := by
    calc
      _ = t^(-(3/2):ℝ)*t^(1:ℝ) := by simp only [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht₀]; norm_num
  calc
    _ = 24*(t^(-(5/2):ℝ)*t^2)+32*(t^(-(3/2):ℝ)*t) := by ring
    _ = _ := by rw [hpow₁,hpow₂]; ring

theorem local_power_kernel_eq (beta t : ℝ) (ht : t<1) :
    powerKernel beta t = weightedSymmetricPowers beta t := by
  unfold powerKernel weightedSymmetricPowers symmetricPowers
  rw [abs_of_nonneg (by linarith : 0≤1-t)]

theorem local_power_kernel_left_bound {beta h a b : ℝ} {p : ℕ → ℝ} {n : ℕ}
    (hb : beta∈Icc (0:ℝ) 1) (h₀ : 0≤h) (hab : a≤b)
    (ha : 0<a) (hbnd : b≤1/2)
    (hmesh : ∀k<n, p (k+1)-p k = h) (hp : ∀k≤n, p k∈Icc a b) :
    |h*(∑ k ∈ Finset.range n, powerKernel beta (p (k+1))) -
     (∫ t in p 0..p n, powerKernel beta t)| ≤ 112*h := by
  let B (t : ℝ) := 56*t^(-(1/2):ℝ)
  have ht (x : ℝ) (hx : x∈Icc a b) : 0<x ∧ x<1 := by
    exact ⟨ha.trans_le hx.1,lt_of_le_of_lt (hx.2.trans hbnd) (by norm_num)⟩
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (powerKernel beta)
        (deriv (weightedSymmetricPowers beta) x) x := by
    have hx₀ := ht x hx
    have hder := (weighted_symmetric_deriv beta x hx₀.1 hx₀.2)
    rw [hder.deriv]
    apply hder.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx₀.2] with z hz
    exact local_power_kernel_eq beta z hz
  have hcont : ContinuousOn (powerKernel beta) (Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (powerKernel beta) (Ioo a b) :=
    fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  have hBd (x : ℝ) (hx : x∈Ioo a b) : ‖deriv (powerKernel beta) x‖ ≤ B x := by
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
    exact weighted_symmetric_deriv_local_bound beta x hb ⟨ha.trans hx.1,hx.2.le.trans hbnd⟩
  have hB₀ (x : ℝ) (hx : x∈Ioc a b) : 0≤B x :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (ha.le.trans hx.1.le) _)
  have hBi : IntervalIntegrable B volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2))).const_mul 56
  have hsum := mesh_right_error_interval hab h₀ hmesh hp hcont hdiff hBd hB₀ hBi
  have hInt : (∫ t in a..b, B t) ≤ 112 := by
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      show -(1/2:ℝ)+1=1/2 by norm_num]
    have hA : 0≤a^(1/2:ℝ) := Real.rpow_nonneg ha.le _
    have hB : b^(1/2:ℝ)≤1 := Real.rpow_le_one (ha.le.trans hab)
      (hbnd.trans (by norm_num)) (by norm_num)
    linarith
  exact (hsum.trans (mul_le_mul_of_nonneg_left hInt h₀)).trans_eq (mul_comm _ _)
