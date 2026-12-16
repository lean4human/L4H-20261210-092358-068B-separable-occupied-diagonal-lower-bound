import Mathlib

noncomputable def ratioModel (n : ℕ) : ℝ := 1 - (3/2) / ((n : ℝ) + 2)

noncomputable def normalizedAdvance (t : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  1 - ((3/2) * (1 - t) + t * n * (1 / q - 1)) / ((n : ℝ) + 3)

theorem ratio_model_lower (n : ℕ) : 1/4 ≤ ratioModel n := by
  unfold ratioModel
  have hn : 0 < (n : ℝ) + 2 := by positivity
  have h : (3/2 : ℝ) / ((n : ℝ) + 2) ≤ 3/4 :=
    (div_le_iff₀ hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

theorem normalized_advance_model_error (t : ℝ) (n : ℕ) :
    normalizedAdvance t n (ratioModel n) - ratioModel (n+1) =
      3*t / (2*(2*(n : ℝ)+1)*((n : ℝ)+3)) := by
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have h4 : 2*(n : ℝ)+1 ≠ 0 := by positivity
  have hp : ratioModel n = (2*(n : ℝ)+1)/(2*((n : ℝ)+2)) := by
    unfold ratioModel
    field_simp
    ring
  unfold normalizedAdvance
  rw [hp]
  unfold ratioModel
  push_cast
  field_simp
  ring

theorem normalized_advance_contraction (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/25)
    (n : ℕ) (q : ℝ) (hq : 1/3 ≤ q) :
    |normalizedAdvance t n q - normalizedAdvance t n (ratioModel n)| ≤
      (12/25) * |q - ratioModel n| := by
  let p := ratioModel n
  have hp : 1/4 ≤ p := ratio_model_lower n
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  have hn₀ : 0 < (n : ℝ) + 3 := by positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  change |normalizedAdvance t n q - normalizedAdvance t n p| ≤ (12/25) * |q-p|
  have hid : normalizedAdvance t n q - normalizedAdvance t n p =
      (t * ((n : ℝ)/((n : ℝ)+3)) / (q*p)) * (q-p) := by
    unfold normalizedAdvance
    field_simp
    ring
  have hcoeff₀ : 0 ≤ t * ((n : ℝ)/((n : ℝ)+3)) / (q*p) := by positivity
  rw [hid, abs_mul, abs_of_nonneg hcoeff₀]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hfrac : (n : ℝ)/((n : ℝ)+3) ≤ 1 :=
    (div_le_iff₀ hn₀).2 (by linarith)
  have htop : t * ((n : ℝ)/((n : ℝ)+3)) ≤ 1/25 := by
    calc
      t * ((n : ℝ)/((n : ℝ)+3)) ≤ t * 1 := mul_le_mul_of_nonneg_left hfrac ht₀
      _ ≤ 1/25 := by simpa only [mul_one] using ht₁
  have hbot : 1/12 ≤ q*p := by
    calc
      (1/12 : ℝ) = (1/3)*(1/4) := by norm_num
      _ ≤ q*p := mul_le_mul hq hp (by norm_num) hq₀.le
  apply (div_le_iff₀ (mul_pos hq₀ hp₀)).2
  linarith

theorem normalized_ratio_error (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/25)
    (q : ℕ → ℝ) (hlow : ∀ n, 1/3 ≤ q n) (hhigh : q 0 ≤ 1)
    (hstep : ∀ n, q (n + 1) = normalizedAdvance t n (q n)) (n : ℕ) :
    |q n - ratioModel n| ≤ 16 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  induction n with
  | zero =>
    have hlow₀ := hlow 0
    norm_num [ratioModel, abs_le]
    constructor <;> linarith
  | succ n ih =>
    rw [hstep]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    let D := ((n : ℝ) + 3) * ((n : ℝ) + 4)
    have hD : 0 < D := by dsimp [D]; positivity
    have hD₀ : 0 < ((n : ℝ)+2)*((n : ℝ)+3) := by positivity
    have hDle : D ≤ 2 * (((n : ℝ)+2)*((n : ℝ)+3)) := by
      dsimp [D]
      nlinarith [sq_nonneg (n : ℝ)]
    have hcomp : 16 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤ 32 / D := by
      apply (div_le_div_iff₀ hD₀ hD).2
      linarith
    have herr : 3*t / (2*(2*(n : ℝ)+1)*((n : ℝ)+3)) ≤ (6/25) / D := by
      have hpos : 0 < 2*(2*(n : ℝ)+1)*((n : ℝ)+3) := by positivity
      apply (div_le_div_iff₀ hpos hD).2
      have htop : 3*t*D ≤ (3/25)*D :=
        mul_le_mul_of_nonneg_right (by linarith) hD.le
      have hden : D ≤ 4*(2*(n : ℝ)+1)*((n : ℝ)+3) := by
        dsimp [D]
        nlinarith [sq_nonneg (n : ℝ)]
      linarith
    rw [Nat.cast_succ,
      show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring,
      show (n : ℝ) + 1 + 3 = (n : ℝ) + 4 by ring]
    change |normalizedAdvance t n (q n) - ratioModel (n + 1)| ≤ 16 / D
    have htri := abs_add_le
      (normalizedAdvance t n (q n) - normalizedAdvance t n (ratioModel n))
      (normalizedAdvance t n (ratioModel n) - ratioModel (n + 1))
    rw [sub_add_sub_cancel] at htri
    have hmod := normalized_advance_contraction t ht₀ ht₁ n (q n) (hlow n)
    have hnonneg : 0 ≤ 3*t / (2*(2*(n : ℝ)+1)*((n : ℝ)+3)) := by positivity
    rw [normalized_advance_model_error, abs_of_nonneg hnonneg] at htri
    calc
      _ ≤ (12/25) * (32/D) + (6/25)/D :=
        htri.trans (add_le_add (hmod.trans (mul_le_mul_of_nonneg_left (ih.trans hcomp)
          (by norm_num))) herr)
      _ ≤ 16/D := by
        rw [← mul_div_assoc, ← add_div]
        apply div_le_div_of_nonneg_right _ hD.le
        norm_num

theorem normalize_ratio_recurrence (rho : ℝ) (hρ : 0 < rho)
    (hroot : 6 * rho = 1 + rho^2) (r : ℕ → ℝ) (hpos : ∀ n, 0 < r n)
    (hstep : ∀ n, r (n+1) = (6*(n : ℝ)+9)/((n : ℝ)+3) -
      (n : ℝ)/(((n : ℝ)+3)*r n)) (n : ℕ) :
    rho * r (n+1) = normalizedAdvance (rho^2) n (rho*r n) := by
  rw [hstep, normalizedAdvance]
  have hn : (n : ℝ)+3 ≠ 0 := by positivity
  have hr : r n ≠ 0 := (hpos n).ne'
  field_simp
  ring_nf
  linear_combination (2*(n : ℝ)+3)*r n*hroot

theorem schroder_ratio_quantitative (rho : ℝ) (hρsmall : 1/6 ≤ rho)
    (hρlarge : rho ≤ 1/5) (hroot : 6 * rho = 1 + rho^2)
    (r : ℕ → ℝ) (hpos : ∀ n, 2 ≤ r n) (hbase : r 0 = 2)
    (hstep : ∀ n, r (n+1) = (6*(n : ℝ)+9)/((n : ℝ)+3) -
      (n : ℝ)/(((n : ℝ)+3)*r n)) (n : ℕ) :
    |rho * r n - ratioModel n| ≤ 16/(((n : ℝ)+2)*((n : ℝ)+3)) := by
  have hρ : 0 < rho := by linarith
  refine normalized_ratio_error (rho^2) (sq_nonneg rho) ?_ (fun k => rho * r k)
    ?_ ?_ (normalize_ratio_recurrence rho hρ hroot r (fun k => by linarith [hpos k]) hstep) n
  · exact (sq_le_sq₀ hρ.le (by norm_num : (0 : ℝ) ≤ 1/5)).2 hρlarge |>.trans (by norm_num)
  · intro k
    calc
      (1/3 : ℝ) = (1/6)*2 := by norm_num
      _ ≤ rho*r k := mul_le_mul hρsmall (hpos k) (by norm_num) hρ.le
  · rw [hbase]
    linarith

namespace SchroderWeight

open Filter Topology PowerSeries
open scoped BigOperators

private noncomputable def series : PowerSeries ℝ :=
  PowerSeries.largeSchroderSeries.map (Nat.castRingHom ℝ)

private theorem series_equation : series = 1 + PowerSeries.X * series +
    PowerSeries.X * series ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℝ))
    largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simpa only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow, series] using h

private theorem schroder_recurrence (n : ℕ) :
    ((n : ℝ) + 3) * (Nat.largeSchroder (n + 2) : ℝ) =
      (6 * n + 9) * (Nat.largeSchroder (n + 1) : ℝ) -
        n * (Nat.largeSchroder n : ℝ) := by
  let x : PowerSeries ℝ := PowerSeries.X
  let f := series
  have eq : (1 - x) * f - x * f ^ 2 - 1 = 0 := by
    dsimp [x, f]
    linear_combination series_equation
  have deq : (1 - x - 2 * x * f) * PowerSeries.derivative (R := ℝ) f - f - f ^ 2 = 0 := by
    have h := congrArg (PowerSeries.derivative (R := ℝ)) eq
    dsimp [x] at h ⊢
    simp only [map_sub, Derivation.leibniz, PowerSeries.derivative_one,
      PowerSeries.derivative_X, PowerSeries.derivative_pow, map_zero,
      smul_eq_mul, Nat.cast_ofNat, sub_zero] at h
    linear_combination h
  have differential : x * ((1 - 6 * x + x ^ 2) * PowerSeries.derivative (R := ℝ) f) +
      f - 3 * (x * f) = 1 + x := by
    linear_combination
      x * (1 - x - 2 * x * f) * deq +
        (1 + x + 2 * x * f + 4 * x ^ 2 * PowerSeries.derivative (R := ℝ) f) * eq
  have expanded : x * PowerSeries.derivative (R := ℝ) f -
      PowerSeries.C 6 * (x * (x * PowerSeries.derivative (R := ℝ) f)) +
      x * (x * (x * PowerSeries.derivative (R := ℝ) f)) + f -
        PowerSeries.C 3 * (x * f) = 1 + x := by
    change _ - (6 : PowerSeries ℝ) * _ + _ + _ - (3 : PowerSeries ℝ) * _ = _
    linear_combination differential
  have xd (k : ℕ) : PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative (R := ℝ) f) =
      (k : ℝ) * PowerSeries.coeff k f := by
    cases k with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
  have coeff (k : ℕ) : PowerSeries.coeff k f = (Nat.largeSchroder k : ℝ) := by
    simp [f, series]
  have h := congrArg (PowerSeries.coeff (n + 2)) expanded
  dsimp only [x] at h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul,
    xd, PowerSeries.coeff_succ_X_mul, coeff, PowerSeries.coeff_one, PowerSeries.coeff_X,
    show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ite_false, zero_add,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  linear_combination h

private theorem schroder_positive (n : ℕ) : 0 < (Nat.largeSchroder n : ℝ) := by
  have natural : 0 < Nat.largeSchroder n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.largeSchroder_succ]; omega
  exact_mod_cast natural

private noncomputable def ratio (n : ℕ) : ℝ :=
  (Nat.largeSchroder (n + 1) : ℝ) / Nat.largeSchroder n

private theorem ratio_recurrence (n : ℕ) :
    ratio (n + 1) = (6 * n + 9) / (n + 3) -
      (n : ℝ) / ((n + 3) * ratio n) := by
  have h := schroder_recurrence n
  have hn := (schroder_positive n).ne'
  have hn' := (schroder_positive (n + 1)).ne'
  have nn : (n : ℝ) + 3 ≠ 0 := by positivity
  dsimp [ratio]
  field_simp
  nlinarith

private noncomputable def growth : ℝ := 3 + 2 * Real.sqrt 2

private theorem growth_bounds : 5 < growth ∧ growth < 6 ∧
    growth ^ 2 - 6 * growth + 1 = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  dsimp [growth]
  constructor
  · nlinarith
  constructor <;> nlinarith

private noncomputable def advance (n : ℕ) (x : ℝ) : ℝ :=
  (6 * n + 9) / (n + 3) - (n : ℝ) / ((n + 3) * x)

private theorem advance_lower (n : ℕ) {x : ℝ} (hx : 2 ≤ x) : 2 ≤ advance n x := by
  have hp : 0 < x := by linarith
  have hn : 0 < (n : ℝ) + 3 := by positivity
  have eq : advance n x = ((6 * n + 9) * x - n) / (((n : ℝ) + 3) * x) := by
    dsimp [advance]
    field_simp
  rw [eq, le_div_iff₀ (mul_pos hn hp)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hx)]

private theorem advance_upper (n : ℕ) {x : ℝ} (hx : 2 ≤ x)
    (hu : x ≤ growth) : advance n x ≤ growth := by
  have hp : 0 < x := by linarith
  have hn : 0 < (n : ℝ) + 3 := by positivity
  have hg := growth_bounds
  have hprod : (6 - growth) * x ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg.2.1.le) (sub_nonneg.mpr hu)]
  have hneg : 9 - 3 * growth < 0 := by linarith
  have first := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
    (sub_nonpos.mpr hprod)
  have last := mul_nonpos_of_nonpos_of_nonneg hneg.le hp.le
  have eq : advance n x = ((6 * n + 9) * x - n) / (((n : ℝ) + 3) * x) := by
    dsimp [advance]
    field_simp
  rw [eq, div_le_iff₀ (mul_pos hn hp)]
  nlinarith

private theorem advance_mono (n : ℕ) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    advance n x ≤ advance n y := by
  have hn : 0 < (n : ℝ) + 3 := by positivity
  exact sub_le_sub_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (mul_pos hn (by linarith))
      (mul_le_mul_of_nonneg_left hxy hn.le)) _

private theorem advance_step (n : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    advance n x ≤ advance (n + 1) x := by
  have hp : 0 < x := by linarith
  have hn : 0 < (n : ℝ) + 3 := by positivity
  have hn' : 0 < (n : ℝ) + 4 := by positivity
  have difference : advance (n + 1) x - advance n x =
      (9 * x - 3) / (((n : ℝ) + 3) * (n + 4) * x) := by
    dsimp [advance]
    push_cast
    field_simp
    ring
  have : 0 ≤ advance (n + 1) x - advance n x := by
    rw [difference]
    exact div_nonneg (by linarith) (by positivity)
  linarith

private theorem ratio_bounds (n : ℕ) :
    2 ≤ ratio n ∧ ratio n ≤ growth ∧ ratio n ≤ ratio (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by norm_num [ratio], ?_, by norm_num [ratio]⟩
    have := growth_bounds.1
    norm_num [ratio]
    linarith
  | succ n ih =>
    have eq : ratio (n + 1) = advance n (ratio n) := ratio_recurrence n
    refine ⟨?_, ?_, ?_⟩
    · rw [eq]
      exact advance_lower n ih.1
    · rw [eq]
      exact advance_upper n ih.1 ih.2.1
    · rw [ratio_recurrence (n + 1)]
      change ratio (n + 1) ≤ advance (n + 1) (ratio (n + 1))
      calc
        ratio (n + 1) = advance n (ratio n) := eq
        _ ≤ advance (n + 1) (ratio n) := advance_step n ih.1
        _ ≤ advance (n + 1) (ratio (n + 1)) := advance_mono _ ih.1 ih.2.2


noncomputable def rho : ℝ := (Real.sqrt 2-1)^2

theorem rho_bounds : 1/6 ≤ rho ∧ rho ≤ 1/5 ∧ 6*rho=1+rho^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlo : (7/5 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hhi : Real.sqrt 2 ≤ (17/12 : ℝ) := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have he : rho = 3-2*Real.sqrt 2 := by unfold rho; linarith
  rw [he]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

theorem normalized_schroder_ratio_error (n : ℕ) :
    |rho * ((Nat.largeSchroder (n+1) : ℝ) / Nat.largeSchroder n) - ratioModel n| ≤
      16/(((n : ℝ)+2)*((n : ℝ)+3)) := by
  exact schroder_ratio_quantitative rho rho_bounds.1 rho_bounds.2.1 rho_bounds.2.2
    ratio (fun k => (ratio_bounds k).1) (by norm_num [ratio]) ratio_recurrence n

end SchroderWeight


open Filter Topology

theorem abs_log_sub_le_of_lower_bound {x y : ℝ} (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) :
    |Real.log x - Real.log y| ≤ 4 * |x-y| := by
  have bound {a b : ℝ} (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) :
      Real.log a - Real.log b ≤ 4 * |a-b| := by
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [← Real.log_div ha'.ne' hb'.ne']
    calc
      Real.log (a/b) ≤ a/b-1 := Real.log_le_sub_one_of_pos (div_pos ha' hb')
      _ = (a-b)/b := by rw [sub_div, div_self hb'.ne']
      _ ≤ |a-b|/b := div_le_div_of_nonneg_right (le_abs_self _) hb'.le
      _ ≤ 4*|a-b| := by
        apply (div_le_iff₀ hb').2
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (abs_nonneg (a-b))]
  rw [abs_le]
  refine ⟨?_, bound hx hy⟩
  linarith [bound hy hx, abs_sub_comm x y]

theorem summable_log_increments_limit (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hstep : ∀ n : ℕ, |a (n+1) - a n| ≤ K / (((n:ℝ)+2)*((n:ℝ)+3))) :
    ∃ l : ℝ, Tendsto a atTop (𝓝 l) ∧
      ∀ n : ℕ, |l-a n| ≤ K / ((n:ℝ)+2) := by
  let b (n : ℕ) : ℝ := K / ((n:ℝ)+2)
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b, div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  have hb_step (n : ℕ) :
      b n-b (n+1) = K / (((n:ℝ)+2)*((n:ℝ)+3)) := by
    dsimp [b]
    push_cast
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    have h3 : (n:ℝ)+3 ≠ 0 := by positivity
    have h3' : (n:ℝ)+1+2 = (n:ℝ)+3 := by ring
    rw [h3']
    field_simp
    ring
  have hab_step (n : ℕ) : |a (n+1) - a n| ≤ b n - b (n+1) := by
    rw [hb_step]
    exact hstep n
  have hinterval (n m : ℕ) (hnm : n ≤ m) : |a m - a n| ≤ b n - b m := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have htri := abs_add_le (a (m+1)-a m) (a m-a n)
      rw [sub_add_sub_cancel] at htri
      linarith [hab_step m]
  have hb_nonneg (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with h | h
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (le_trans (hinterval m n h) (sub_le_self _ (hb_nonneg n))) (hN m hm)
    · exact lt_of_le_of_lt (le_trans (hinterval n m h) (sub_le_self _ (hb_nonneg m))) (hN n hn)
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, hl, fun n => ?_⟩
  have hleft : Tendsto (fun m => |a m - a n|) atTop (𝓝 |l - a n|) :=
    (hl.sub tendsto_const_nhds).abs
  have hright : Tendsto (fun m => b n - b m) atTop (𝓝 (b n)) := by
    simpa using (tendsto_const_nhds (x := b n)).sub hb
  apply le_of_tendsto_of_tendsto hleft hright
  exact eventually_atTop.2 ⟨n, fun m hm => hinterval n m hm⟩

noncomputable def idealRatio (n : ℕ) : ℝ :=
  let a := ((n : ℝ)+2)/((n : ℝ)+3)
  a * Real.sqrt a

theorem ideal_ratio_comparison (n : ℕ) :
    1/4 ≤ idealRatio n ∧
      |idealRatio n - ratioModel n| ≤ 3/(((n:ℝ)+2)*((n:ℝ)+3)) := by
  let x := 1/((n:ℝ)+3)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd₂ : 0 < (n:ℝ)+2 := by positivity
  have hd₃ : 0 < (n:ℝ)+3 := by positivity
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1/3 := by
    dsimp [x]
    exact (div_le_div_iff₀ hd₃ (by norm_num : (0:ℝ)<3)).2 (by linarith)
  have ha : ((n:ℝ)+2)/((n:ℝ)+3) = 1-x := by
    dsimp [x]
    field_simp
    ring
  let s := Real.sqrt (1-x)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = 1-x := Real.sq_sqrt (by linarith)
  have hs₁ : s ≤ 1 := by nlinarith
  have hdecr : 1-s ≤ x := by
    nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hs₁)]
  have hR : idealRatio n = s^3 := by
    unfold idealRatio
    rw [ha]
    change (1-x)*s=s^3
    rw [← hs₂]
    ring
  have hshape : s^3-(1-(3/2)*x) = ((1-s)^2)*(s+1/2) := by
    rw [show x=1-s^2 by linarith]
    ring
  have herr₀ : 0 ≤ s^3-(1-(3/2)*x) := by
    rw [hshape]
    positivity
  have herr₁ : s^3-(1-(3/2)*x) ≤ (3/2)*x^2 := by
    rw [hshape]
    have hsq := (sq_le_sq₀ (sub_nonneg.mpr hs₁) hx₀).2 hdecr
    calc
      (1-s)^2*(s+1/2) ≤ x^2 * (3/2) :=
        mul_le_mul hsq (by linarith) (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have hshift : (1-(3/2)*x)-ratioModel n = (3/2)/(((n:ℝ)+2)*((n:ℝ)+3)) := by
    unfold ratioModel
    dsimp [x]
    field_simp
    ring
  have hx_sq : x^2 ≤ 1/(((n:ℝ)+2)*((n:ℝ)+3)) := by
    dsimp [x]
    rw [div_pow, one_pow]
    exact (div_le_div_iff₀ (by positivity) (mul_pos hd₂ hd₃)).2 (by nlinarith)
  constructor
  · rw [hR]
    linarith
  · rw [hR, abs_of_nonneg (by
      have hshift₀ : 0 ≤ (3/2:ℝ)/(((n:ℝ)+2)*((n:ℝ)+3)) := by positivity
      linarith)]
    have hx_sq' := mul_le_mul_of_nonneg_left hx_sq (by norm_num : (0:ℝ)≤3/2)
    rw [mul_one_div] at hx_sq'
    rw [show (3:ℝ)=3/2+3/2 by norm_num, add_div]
    linarith

noncomputable def normalizedSchroderWeight (n : ℕ) : ℝ :=
  SchroderWeight.rho ^ n * (Nat.largeSchroder n : ℝ) *
    (((n : ℝ)+2) * Real.sqrt ((n : ℝ)+2))

theorem normalized_schroder_weight_pos (n : ℕ) : 0 < normalizedSchroderWeight n := by
  unfold normalizedSchroderWeight
  have hrho : 0 < SchroderWeight.rho := by linarith [SchroderWeight.rho_bounds.1]
  have hS := SchroderWeight.schroder_positive n
  positivity

theorem normalized_schroder_weight_step (n : ℕ) :
    normalizedSchroderWeight (n+1) / normalizedSchroderWeight n =
      (SchroderWeight.rho * ((Nat.largeSchroder (n+1) : ℝ) / Nat.largeSchroder n)) /
        idealRatio n := by
  unfold normalizedSchroderWeight idealRatio
  dsimp only
  rw [Nat.cast_succ, show (n:ℝ)+1+2=(n:ℝ)+3 by ring,
    Real.sqrt_div (by positivity : 0 ≤ (n : ℝ)+2), pow_succ]
  have hrho : 0 < SchroderWeight.rho := by linarith [SchroderWeight.rho_bounds.1]
  have hn₂ : 0 < (n : ℝ)+2 := by positivity
  have hn₃ : 0 < (n : ℝ)+3 := by positivity
  have hS := SchroderWeight.schroder_positive n
  field_simp

theorem log_schroder_weight_limit :
    ∃ l : ℝ, Tendsto (fun n => Real.log (normalizedSchroderWeight n)) atTop (𝓝 l) ∧
      ∀ n, |l-Real.log (normalizedSchroderWeight n)| ≤ 76/((n:ℝ)+2) := by
  apply summable_log_increments_limit _ 76 (by norm_num)
  intro n
  let q := SchroderWeight.rho * ((Nat.largeSchroder (n+1) : ℝ) / Nat.largeSchroder n)
  let p := idealRatio n
  have hp : 1/4 ≤ p := (ideal_ratio_comparison n).1
  have hq : 1/4 ≤ q := by
    have hlow := (SchroderWeight.ratio_bounds n).1
    have hrho : 0 < SchroderWeight.rho := by linarith [SchroderWeight.rho_bounds.1]
    have hq' := mul_le_mul SchroderWeight.rho_bounds.1 hlow (by norm_num) hrho.le
    change (1/6:ℝ)*2 ≤ q at hq'
    linarith
  have hdiff : |q-p| ≤ 19/(((n:ℝ)+2)*((n:ℝ)+3)) := by
    have h₁ := SchroderWeight.normalized_schroder_ratio_error n
    have h₂ := (ideal_ratio_comparison n).2
    have h := abs_add_le (q - ratioModel n) (ratioModel n - p)
    rw [sub_add_sub_cancel, abs_sub_comm (ratioModel n) p] at h
    change |q-ratioModel n| ≤ _ at h₁
    change |p-ratioModel n| ≤ _ at h₂
    apply h.trans
    rw [show (19:ℝ)=16+3 by norm_num, add_div]
    exact add_le_add h₁ h₂
  rw [← Real.log_div (normalized_schroder_weight_pos (n+1)).ne'
    (normalized_schroder_weight_pos n).ne', normalized_schroder_weight_step n]
  change |Real.log (q/p)| ≤ _
  rw [Real.log_div (by linarith : q ≠ 0) (by linarith : p ≠ 0)]
  apply (abs_log_sub_le_of_lower_bound hq hp).trans
  calc
    _ ≤ 4 * (19/(((n:ℝ)+2)*((n:ℝ)+3))) :=
      mul_le_mul_of_nonneg_left hdiff (by norm_num)
    _ = _ := by rw [← mul_div_assoc]; norm_num

theorem schroder_weight_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 74 ≤ n →
      |normalizedSchroderWeight n-c| ≤ (152*c)/((n:ℝ)+2) := by
  obtain ⟨l,_,hl⟩ := log_schroder_weight_limit
  refine ⟨Real.exp l, Real.exp_pos _, fun n hn => ?_⟩
  let x := Real.log (normalizedSchroderWeight n)-l
  have hx : |x| ≤ 76/((n:ℝ)+2) := by
    dsimp [x]
    rw [abs_sub_comm]
    exact hl n
  have hx₁ : |x| ≤ 1 := by
    apply hx.trans
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+2)).2
    have hn' : (74:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hexp : |Real.exp x-1-x| ≤ |x|^2 := by
    simpa only [Real.norm_eq_abs] using Real.norm_exp_sub_one_sub_id_le
      (by simpa only [Real.norm_eq_abs] using hx₁ : ‖x‖ ≤ 1)
  have hlin : |Real.exp x-1| ≤ 2*|x| := by
    have htri := abs_add_le (Real.exp x-1-x) x
    rw [sub_add_cancel] at htri
    nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx₁)]
  have heq : normalizedSchroderWeight n - Real.exp l =
      Real.exp l * (Real.exp x-1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    have hsum : l+x = Real.log (normalizedSchroderWeight n) := by dsimp [x]; ring
    rw [hsum, Real.exp_log (normalized_schroder_weight_pos n)]
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp l*(2*(76/((n:ℝ)+2))) :=
      mul_le_mul_of_nonneg_left (hlin.trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
        (Real.exp_pos _).le
    _ = _ := by ring

theorem weighted_schroder_coefficient :
    ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, 74 ≤ n →
      |SchroderWeight.rho^(n+1) * (Nat.largeSchroder n : ℝ) -
        k/(((n:ℝ)+2)*Real.sqrt ((n:ℝ)+2))| ≤
      (152*k)/(((n:ℝ)+2)^2*Real.sqrt ((n:ℝ)+2)) := by
  obtain ⟨c,hc,hc_rate⟩ := schroder_weight_rate
  have hρ : 0 < SchroderWeight.rho := by linarith [SchroderWeight.rho_bounds.1]
  refine ⟨SchroderWeight.rho*c,mul_pos hρ hc,fun n hn => ?_⟩
  let W := ((n:ℝ)+2)*Real.sqrt ((n:ℝ)+2)
  have hW : 0 < W := by dsimp [W]; positivity
  have hD : (n:ℝ)+2 > 0 := by positivity
  have hfactor : SchroderWeight.rho^(n+1) * (Nat.largeSchroder n : ℝ) -
       SchroderWeight.rho*c/W =
      (SchroderWeight.rho/W)*(normalizedSchroderWeight n-c) := by
    unfold normalizedSchroderWeight
    rw [pow_succ]
    change _ = (SchroderWeight.rho/W)*
      (SchroderWeight.rho^n*(Nat.largeSchroder n : ℝ)*W-c)
    field_simp
  rw [hfactor,abs_mul,abs_of_pos (div_pos hρ hW)]
  calc
    _ ≤ (SchroderWeight.rho/W)*((152*c)/((n:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left (hc_rate n hn) (div_pos hρ hW).le
    _ = _ := by
      dsimp [W]
      have hs : Real.sqrt ((n:ℝ)+2) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
      field_simp
