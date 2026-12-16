import DiscreteKernelApproximation
import ProfileSummability

open Set Filter MeasureTheory
open scoped Topology Interval

theorem continuous_power_in_exponent (x : ℝ) (hx : 0 < x) :
    Continuous (fun beta : ℝ => x^(-beta)) :=
  (Real.continuous_const_rpow hx.ne').comp continuous_neg

theorem continuous_shifted_power_bracket (x n : ℝ) (hx : 0 ≤ x) (hn : 0 ≤ n) :
    Continuous (fun beta : ℝ => shiftedPowerBracket beta x n) := by
  unfold shiftedPowerBracket
  exact ((continuous_power_in_exponent _ (by linarith)).add
    (continuous_power_in_exponent _ (by linarith [abs_nonneg (x-n)]))).sub
      ((continuous_power_in_exponent _ (by linarith)).const_mul 2)

theorem kernel_mixture_integral (K : ℕ → ℝ) (hK : Summable K)
    (K_nonneg : ∀ n, 0 ≤ K n) (x : ℝ) (hx : 0 ≤ x) :
    let f n beta := K n * shiftedPowerBracket beta x ((n:ℝ)+1)
    HasSum (fun n => ∫ beta in (1/2:ℝ)..3/4, f n beta)
      (∫ beta in (1/2:ℝ)..3/4, ∑' n, f n beta) := by
  dsimp only
  let f (n : ℕ) (beta : ℝ) := K n * shiftedPowerBracket beta x ((n:ℝ)+1)
  let bound (n : ℕ) (_ : ℝ) := 2*K n
  have hcont (n : ℕ) : Continuous (f n) :=
    (continuous_shifted_power_bracket x ((n:ℝ)+1) hx (by positivity)).const_mul (K n)
  have hg : Summable (fun n => 2*K n) := hK.mul_left 2
  have hpt (beta : ℝ) (hb : beta ∈ Set.uIoc (1/2:ℝ) (3/4)) (n : ℕ) :
      ‖f n beta‖ ≤ bound n beta := by
    rw [uIoc_of_le (by norm_num : (1/2:ℝ)≤3/4)] at hb
    dsimp [f,bound]
    rw [abs_mul,abs_of_nonneg (K_nonneg n),mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (K_nonneg n)
    exact shifted_power_bracket_bound beta x ((n:ℝ)+1) (by linarith [hb.1]) hx (by positivity)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence bound
  · exact fun n => (hcont n).aestronglyMeasurable
  · intro n
    exact ae_of_all _ (fun beta hb => hpt beta hb n)
  · exact ae_of_all _ (fun _ _ => hg)
  · have H : IntervalIntegrable (fun _ : ℝ => ∑' n, 2*K n) volume (1/2) (3/4) := intervalIntegrable_const
    exact H
  · apply ae_of_all
    intro beta hb
    exact (Summable.of_norm_bounded hg (hpt beta hb)).hasSum

theorem shifted_power_bracket_integral (x n : ℝ) (hx : 0 ≤ x) (hn : 0 ≤ n) :
    (∫ beta in (1/2:ℝ)..3/4, shiftedPowerBracket beta x n) =
      powerMixture (2+(x+n)) + powerMixture (2+|x-n|) - 2*powerMixture (2+x) := by
  unfold shiftedPowerBracket powerMixture
  have hi (y : ℝ) (hy : 0 ≤ y) :
      IntervalIntegrable (fun beta : ℝ => (2+y)^(-beta)) volume (1/2) (3/4) :=
    (continuous_power_in_exponent _ (by linarith)).intervalIntegrable _ _
  have h₁ := hi (x+n) (by positivity)
  have h₂ := hi |x-n| (abs_nonneg _)
  have h₃ := hi x hx
  rw [intervalIntegral.integral_sub (h₁.add h₂) (h₃.const_mul 2),
    intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul]

noncomputable def mixtureLinearResidual (K : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, K n * (powerMixture (2+(x+((n:ℝ)+1))) +
    powerMixture (2+|x-((n:ℝ)+1)|) - 2*powerMixture (2+x))

theorem mixture_linear_residual_integral (K : ℕ → ℝ) (hK : Summable K)
    (K_nonneg : ∀ n, 0 ≤ K n) (x : ℝ) (hx : 0 ≤ x) :
    mixtureLinearResidual K x =
      ∫ beta in (1/2:ℝ)..3/4, ∑' n : ℕ, K n*shiftedPowerBracket beta x ((n:ℝ)+1) := by
  have H := (kernel_mixture_integral K hK K_nonneg x hx).tsum_eq
  unfold mixtureLinearResidual
  rw [← H]
  congr 1
  funext n
  rw [intervalIntegral.integral_const_mul,shifted_power_bracket_integral x _ hx (by positivity)]

theorem mixture_linear_eventual_lower (K : ℕ → ℝ) (hS : Summable K)
    (hK₀ : ∀ n, 0 ≤ K n) (k C : ℝ) (hk : 0<k) (hC : 0≤C)
    (hK : ∀ n, |K n - k*stepPower (-(3/2)) n| ≤ C*stepPower (-(5/2)) n) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop,
      c*logarithmicSquareBound (N:ℝ) ≤ mixtureLinearResidual K (N:ℝ) := by
  obtain ⟨s,hs,hslope⟩ := continuum_coefficient_lower_slope
  let B := 4000*k + k*(12*(∑' n, stepPower (-(3/2)) n)+3*(∑' j, centeredPowerMajorant j)) +
      8*C*(∑' n, stepPower (-(9/8)) n)
  have hp (r : ℝ) (n : ℕ) : 0 ≤ stepPower r n := by unfold stepPower; positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    have H₁ : 0 ≤ ∑' n, stepPower (-(3/2)) n := tsum_nonneg (hp _)
    have H₂ : 0 ≤ ∑' n, stepPower (-(9/8)) n := tsum_nonneg (hp _)
    have H₃ : 0 ≤ ∑' j, centeredPowerMajorant j := tsum_nonneg centered_power_majorant_nonneg
    positivity
  let d := k*s
  have hd : 0<d := mul_pos hk hs
  have limit : Tendsto (fun x : ℝ => (B/4)*((Real.log x)^2*x^(-(1/8):ℝ))) atTop (𝓝 0) := by
    have H := (decay_logarithmic_power 2 (1/8) (by norm_num)).const_mul (B/4)
    simpa only [Real.rpow_two,mul_zero] using H
  have small : ∀ᶠ x : ℝ in atTop, (B/4)*((Real.log x)^2*x^(-(1/8):ℝ)) < d/4 :=
    limit.eventually_lt_const (by positivity)
  have natlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨d/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),natlim.eventually mixture_moment_factor_eventually,
    natlim.eventually small] with N hN hmoment hsmall
  let x : ℝ := N
  have hx : 4≤x := by dsimp [x]; exact_mod_cast hN
  have hx₀ : 0<x := by linarith
  have hl := Real.log_pos (show 1<x by linarith)
  let F beta := ∑' n : ℕ, K n * shiftedPowerBracket beta x ((n:ℝ)+1)
  let G beta := (beta-1/2)*x^(-(beta+1/2))
  have hab : (1/2:ℝ)≤3/4 := by norm_num
  have hf : IntervalIntegrable F volume (1/2) (3/4) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply continuousOn_tsum
      (fun (n : ℕ) => ((continuous_shifted_power_bracket x ((n:ℝ)+1) hx₀.le
        (by positivity)).const_mul (K n)).continuousOn) (hS.mul_left 2)
    intro n beta hb
    dsimp
    rw [abs_mul,abs_of_nonneg (hK₀ n),mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      (shifted_power_bracket_bound beta x ((n:ℝ)+1) (by linarith [hb.1]) hx₀.le
        (by positivity)) (hK₀ n)
  have hg : Continuous G :=
    (continuous_id.sub continuous_const).mul
      ((Real.continuous_const_rpow hx₀.ne').comp (continuous_id.add continuous_const).neg)
  have hdom : (∫ beta in (1/2:ℝ)..3/4, d*G beta - B*x^(-(9/8):ℝ)) ≤
      ∫ beta in (1/2:ℝ)..3/4, F beta := by
    apply intervalIntegral.integral_mono_on hab
      (((hg.const_mul d).sub continuous_const).intervalIntegrable _ _) hf
    intro beta hb
    have H := (approximate_kernel_sum K k C hk.le hC hK beta hb N hN).2
    change |F beta - k*x^(-(beta+1/2))*continuumCoefficient beta| ≤
      B*x^(-(beta+5/8)) at H
    have hpow : x^(-(beta+5/8)) ≤ x^(-(9/8):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hb.1])
    have hi := mul_le_mul_of_nonneg_left (hslope beta hb)
      (show 0≤k*x^(-(beta+1/2)) by positivity)
    have herr := mul_le_mul_of_nonneg_left hpow hB
    have H' := (abs_le.mp H).1
    change (k*s)*((beta-1/2)*x^(-(beta+1/2))) - B*x^(-(9/8):ℝ) ≤ F beta
    linarith
  have hint : (∫ beta in (1/2:ℝ)..3/4, d*G beta - B*x^(-(9/8):ℝ)) =
      d*(x⁻¹ * (1-(1+Real.log x/4)*x^(-(1/4):ℝ))/(Real.log x)^2) -
        B/4*x^(-(9/8):ℝ) := by
    rw [intervalIntegral.integral_sub ((hg.const_mul d).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    unfold G
    rw [power_mixture_first_moment x (by linarith)]
    simp only [smul_eq_mul]
    ring
  have hb_eq : logarithmicSquareBound x = x⁻¹/(Real.log x)^2 := by
    unfold logarithmicSquareBound
    field_simp
  have hgood : d/2*logarithmicSquareBound x ≤
      d*(x⁻¹*(1-(1+Real.log x/4)*x^(-(1/4):ℝ))/(Real.log x)^2) := by
    rw [hb_eq]
    change (1/2:ℝ) ≤ 1-(1+Real.log x/4)*x^(-(1/4):ℝ) at hmoment
    let a := d*x⁻¹/(Real.log x)^2
    let m := 1-(1+Real.log x/4)*x^(-(1/4):ℝ)
    calc
      _ = a*(1/2) := by dsimp [a]; ring
      _ ≤ a*m := mul_le_mul_of_nonneg_left hmoment (by dsimp [a]; positivity)
      _ = _ := by dsimp [a,m]; ring
  have hxpow : x^(-(9/8):ℝ) = x⁻¹*x^(-(1/8):ℝ) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hx₀]
    congr 1
    norm_num
  have hfine : B/4*x^(-(9/8):ℝ) ≤ d/4*logarithmicSquareBound x := by
    rw [hb_eq,hxpow]
    have H := mul_le_mul_of_nonneg_right (le_of_lt hsmall)
      (show 0≤x⁻¹/(Real.log x)^2 by positivity)
    have H₁ : (B/4*((Real.log x)^2*x^(-(1/8):ℝ)))*(x⁻¹/(Real.log x)^2) =
        B/4*(x⁻¹*x^(-(1/8):ℝ)) := by field_simp
    exact H₁ ▸ H
  rw [mixture_linear_residual_integral K hS hK₀ _ hx₀.le]
  change d/4*logarithmicSquareBound x ≤ ∫ beta in (1/2:ℝ)..3/4, F beta
  rw [hint] at hdom
  linarith
