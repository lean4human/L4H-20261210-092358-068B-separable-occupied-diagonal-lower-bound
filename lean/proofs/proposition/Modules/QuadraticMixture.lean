import ProfileSummability
import DiscreteKernelError

open Filter
open scoped Topology

noncomputable def occupiedMixture (e : ℤ) : ℝ := powerMixture (2+(e.natAbs:ℝ))

theorem occupied_mixture_nonneg (e : ℤ) : 0 ≤ occupiedMixture e := by
  have hx : (2:ℝ) ≤ 2+(e.natAbs:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hl := Real.log_pos (show 1<2+(e.natAbs:ℝ) by linarith)
  exact (div_nonneg power_mixture_lower_numerator_pos.le (by positivity)).trans
    (power_mixture_bounds _ hx).1

theorem int_natAbs_real (e : ℤ) : (e.natAbs:ℝ) = |(e:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem logarithmic_square_bound_far (x y : ℝ) (hx : 4 ≤ x) (hy : x/2 ≤ y) :
    logarithmicSquareBound y ≤ 8*logarithmicSquareBound x := by
  have hx₀ : 0<x := by linarith
  have hy₀ : 0<y := by linarith
  have hlogx := Real.log_pos (show 1<x by linarith)
  have hlogy := Real.log_pos (show 1<y by linarith)
  have H₁ := mul_nonneg (show 0≤y-x/2 by linarith) (show 0≤y+x/2 by linarith)
  have H₂ := mul_nonneg (show 0≤x-4 by linarith) hx₀.le
  have hxy : x ≤ y^2 := by nlinarith
  have hlog := Real.log_le_log hx₀ hxy
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hsq := pow_le_pow_left₀ (show 0 ≤ Real.log x/2 by positivity)
    (show Real.log x/2 ≤ Real.log y by linarith) 2
  have hprod := mul_le_mul hy hsq (by positivity : 0 ≤ (Real.log x/2)^2) hy₀.le
  have H : x*(Real.log x)^2/8 ≤ y*(Real.log y)^2 := by linarith
  have hi := one_div_le_one_div_of_le (by positivity : 0 < x*(Real.log x)^2/8) H
  unfold logarithmicSquareBound
  convert hi using 1
  field_simp

theorem occupied_mixture_far (x : ℝ) (hx : 4 ≤ x) (e : ℤ) (he : x/2 ≤ (e.natAbs:ℝ)) :
    (occupiedMixture e)^2 ≤ 8*logarithmicSquareBound x := by
  unfold occupiedMixture
  exact (power_mixture_square_le _ (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
    (logarithmic_square_bound_far x _ hx (by linarith))

theorem mixture_weighted_squares (R : ℕ → ℝ) (hS : Summable R) (hR₀ : ∀ n, 0≤R n)
    (C : ℝ) (hC : 0≤C) (hR : ∀ n, R n ≤ C*((n:ℝ)+1)^(-(3/2):ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
      (∑' n : ℕ, R n*((occupiedMixture ((N:ℤ)+((n:ℤ)+1)))^2 +
        (occupiedMixture ((N:ℤ)-((n:ℤ)+1)))^2)) ≤ M*logarithmicSquareBound (N:ℝ) := by
  let w (e : ℤ) := (occupiedMixture e)^2
  have hw : Summable w := power_mixture_integer_squares_summable
  have hw₀ (e : ℤ) : 0≤w e := sq_nonneg _
  let A := ∑' n, R n
  let T := ∑' e, w e
  have hA : 0≤A := tsum_nonneg hR₀
  have hT : 0≤T := tsum_nonneg hw₀
  have hdec : ∀ᶠ x : ℝ in atTop, (Real.log x)^2 * x^(-(1/2):ℝ) ≤ 1 := by
    have H := decay_logarithmic_power 2 (1/2) (by norm_num)
    rw [show (fun x : ℝ => (Real.log x)^(2:ℝ)*x^(-(1/2):ℝ)) =
      (fun x : ℝ => (Real.log x)^2*x^(-(1/2):ℝ)) from funext (fun _ => by rw [Real.rpow_two])] at H
    exact (H.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono (fun _ h => h.le)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨16*A+3*C*T,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),lim.eventually hdec] with N hN hsmall
  let x : ℝ := N
  have hx : 4≤x := by dsimp [x]; exact_mod_cast hN
  have hx₀ : 0<x := by linarith
  have hl := Real.log_pos (show 1<x by linarith)
  let jp (n : ℕ) := (N:ℤ)+((n:ℤ)+1)
  let jm (n : ℕ) := (N:ℤ)-((n:ℤ)+1)
  have hj : Function.Injective jm := by intro a b hab; dsimp [jm] at hab; omega
  have hsum : Summable (fun n => w (jm n)) := hw.comp_injective hj
  have hT' : (∑' n, w (jm n)) ≤ T := tsum_comp_le_tsum_of_inj hw hw₀ hj
  have hnabs (n : ℕ) : ((jp n).natAbs:ℝ) = x+((n:ℝ)+1) := by
    rw [int_natAbs_real]
    simp [jp,x,abs_of_nonneg (show 0 ≤ (N:ℝ)+((n:ℝ)+1) by positivity)]
  have hnabs' (n : ℕ) : ((jm n).natAbs:ℝ) = |x-((n:ℝ)+1)| := by
    rw [int_natAbs_real]
    simp [jm,x]
  have hpoint (n : ℕ) :
      R n*(w (jp n)+w (jm n)) ≤
        (16*logarithmicSquareBound x)*R n +
          (3*C*x^(-(3/2):ℝ))*w (jm n) := by
    have hp : w (jp n) ≤ 8*logarithmicSquareBound x :=
      occupied_mixture_far x hx _ (by rw [hnabs]; linarith [Nat.cast_nonneg (α:=ℝ) n])
    by_cases hfar : x/2 ≤ ((jm n).natAbs:ℝ)
    · have hm : w (jm n) ≤ 8*logarithmicSquareBound x := occupied_mixture_far x hx _ hfar
      have HH := mul_le_mul_of_nonneg_left (add_le_add hp hm) (hR₀ n)
      have H₀ : 0 ≤ (3*C*x^(-(3/2):ℝ))*w (jm n) := by positivity
      linarith
    · have hnear : x/2 ≤ (n:ℝ)+1 := by
        rw [hnabs'] at hfar
        have H := le_abs_self (x-((n:ℝ)+1))
        linarith
      have hb := (Real.rpow_le_rpow_of_nonpos (by linarith : 0<x/2) hnear
        (by norm_num : (-(3/2):ℝ)≤0)).trans (half_power_scale x hx₀)
      have hr : R n ≤ 3*C*x^(-(3/2):ℝ) := (hR n).trans (by
        have H := mul_le_mul_of_nonneg_left hb hC
        linarith)
      have H₁ := mul_le_mul_of_nonneg_left hp (hR₀ n)
      have H₂ := mul_le_mul_of_nonneg_right hr (hw₀ (jm n))
      have H₃ := mul_nonneg (hR₀ n) (logarithmic_square_bound_nonneg x (by linarith))
      linarith
  have hcomp : x^(-(3/2):ℝ) ≤ logarithmicSquareBound x := by
    unfold logarithmicSquareBound
    rw [le_div_iff₀ (by positivity)]
    have hcoef : x^(-(3/2):ℝ)*x = x^(-(1/2):ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx₀]
      norm_num
    rw [← mul_assoc,hcoef,mul_comm]
    exact hsmall
  let f n := R n*(w (jp n)+w (jm n))
  let g n := (16*logarithmicSquareBound x)*R n + (3*C*x^(-(3/2):ℝ))*w (jm n)
  have hg : Summable g := (hS.mul_left _).add (hsum.mul_left _)
  have hf : Summable f := hg.of_nonneg_of_le (fun n =>
    mul_nonneg (hR₀ n) (add_nonneg (hw₀ _) (hw₀ _))) hpoint
  change (∑' n, f n) ≤ _
  calc
    _ ≤ ∑' n, g n := hf.tsum_le_tsum hpoint hg
    _ = (16*logarithmicSquareBound x)*A + (3*C*x^(-(3/2):ℝ))*(∑' n, w (jm n)) := by
      dsimp [g,A]
      rw [(hS.mul_left _).tsum_add (hsum.mul_left _),tsum_mul_left,tsum_mul_left]
    _ ≤ (16*A+3*C*T)*logarithmicSquareBound x := by
      have H₁ := mul_le_mul_of_nonneg_left hT' (show 0≤3*C*x^(-(3/2):ℝ) by positivity)
      have H₂ := mul_le_mul_of_nonneg_left hcomp (show 0≤3*C*T by positivity)
      linarith
