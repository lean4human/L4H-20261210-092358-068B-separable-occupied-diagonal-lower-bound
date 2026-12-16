import OccupiedMapEstimate
import OccupiedKernelWeights
import SubsolutionScale

open Filter
open scoped Topology
open D5.S1.Words.Patterns.Separable.OccupiedComparison

theorem occupied_raw_uniform_lower_bound :
    ∃ c : ℝ, 0<c ∧ ∀ e : ℤ,
      c/(Real.sqrt (2+(e.natAbs:ℝ))*Real.log (2+(e.natAbs:ℝ))) ≤ rawOccupation e := by
  classical
  obtain ⟨hshape,_,hKtot,_,_,_,_,_,_,_,_,hcompare⟩ := actual_occupation_subsolution_comparison
  obtain ⟨k,C,hk,hC,hkernel⟩ := occupied_kernel_asymptotic
  have hsqrt : 1<Real.sqrt (2:ℝ) ∧ Real.sqrt (2:ℝ)<2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    constructor <;> nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hrho : 0<rho := pow_pos (sub_pos.mpr hsqrt.1) 2
  have hh : 0<h := by unfold h b; linarith [hsqrt.1]
  have hceiling : 0<ceiling := by unfold ceiling a b; linarith [hsqrt.2]
  have hsc (n : ℕ) : 0<Nat.largeSchroder n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.largeSchroder_succ]
      omega
  have hshape_pos (n : ℕ) : 0<shapeWeight n := by
    rw [occupied_shape_weight_formula]
    exact mul_pos (pow_pos hrho _) (by exact_mod_cast hsc n)
  have hforcing (e : ℤ) : 0<forcing e := by
    unfold forcing
    split_ifs
    · exact hrho
    · exact mul_pos (by positivity) (hshape_pos _)
  have hsingle : Summable (fun n : ℕ => if n=0 then rho/2 else (0:ℝ)) :=
    (hasSum_ite_eq 0 (rho/2)).summable
  have hK : Summable kernelWeight := hshape.add hsingle
  have hR : Summable lossWeight := (hshape.mul_left (3/2)).add hsingle
  have hs₀ (n : ℕ) : 0 ≤ (if n=0 then rho/2 else (0:ℝ)) := by split_ifs <;> positivity
  have hK₀ (n : ℕ) : 0≤kernelWeight n := add_nonneg (hshape_pos n).le (hs₀ n)
  have hR₀ (n : ℕ) : 0≤lossWeight n :=
    add_nonneg (mul_nonneg (by norm_num) (hshape_pos n).le) (hs₀ n)
  have hRbound (n : ℕ) : lossWeight n ≤ (3/2*(k+C))*((n:ℝ)+1)^(-(3/2):ℝ) := by
    have H : lossWeight n ≤ (3/2)*kernelWeight n := by
      unfold lossWeight kernelWeight
      linarith [hs₀ n]
    have HA := (abs_le.mp (hkernel n)).2
    unfold stepPower at HA
    have HB := Real.rpow_le_rpow_of_exponent_le (show 1≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
      (by norm_num : (-(5/2):ℝ)≤ -(3/2))
    have HC := mul_le_mul_of_nonneg_left HB hC
    have HD := mul_le_mul_of_nonneg_left (by linarith [HA,HC] :
      kernelWeight n ≤ (k+C)*((n:ℝ)+1)^(-(3/2):ℝ)) (by norm_num : (0:ℝ)≤3/2)
    linarith
  obtain ⟨c,hc,hL⟩ := mixture_linear_eventual_lower kernelWeight hK hK₀ k C hk hC hkernel
  obtain ⟨M,hM,hQ⟩ := mixture_weighted_squares lossWeight hR hR₀ (3/2*(k+C))
    (by positivity) hRbound
  have hBoth : ∀ᶠ N : ℕ in atTop, 4≤N ∧
      c*logarithmicSquareBound (N:ℝ) ≤ integerMixtureResidual kernelWeight (N:ℤ) ∧
        integerQuadraticLoss lossWeight (N:ℤ) ≤ M*logarithmicSquareBound (N:ℝ) := by
    filter_upwards [eventually_ge_atTop (4:ℕ),hL,hQ] with N hN hL hQ
    refine ⟨hN,?_,hQ⟩
    rwa [occupied_mixture_residual_on_nat]
  obtain ⟨N,hBeyond⟩ := hBoth.exists_forall_of_atTop
  let core := (finite_abs_core N).toFinset
  let cap := min ceiling (c/(M/h+1))
  have hpden : 0 < M/h+1 := by positivity
  have hcap : 0 < cap := lt_min hceiling (div_pos hc hpden)
  have hcapc : cap*(M/h) ≤ c := by
    have H := (le_div_iff₀ hpden).mp (min_le_right ceiling (c/(M/h+1)))
    dsimp [cap]
    linarith [hcap.le]
  let lossBound (e : ℤ) := integerQuadraticLoss lossWeight e / h
  have loss_pos (e : ℤ) : 0≤lossBound e := by
    unfold lossBound integerQuadraticLoss
    exact div_nonneg (tsum_nonneg (fun n => mul_nonneg (hR₀ n)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))) hh.le
  have houtside (e : ℤ) (he : e∉core) :
      cap*lossBound e ≤ integerMixtureResidual kernelWeight e := by
    have hn : N≤e.natAbs := by
      by_contra! hbad
      exact he ((Set.Finite.mem_toFinset _).2 hbad)
    let x := (e.natAbs:ℝ)
    obtain ⟨hx,hLin,hQuad⟩ := hBeyond _ hn
    have hx' : (4:ℝ) ≤ x := by
      dsimp [x]
      exact_mod_cast hx
    have hp : 0 ≤ logarithmicSquareBound x :=
      logarithmic_square_bound_nonneg _ (by linarith)
    have H₁ : integerMixtureResidual kernelWeight (e.natAbs:ℤ) =
        integerMixtureResidual kernelWeight e := by
      rcases Int.natAbs_eq e with H|H
      · exact congrArg (integerMixtureResidual kernelWeight) H.symm
      · exact (integer_mixture_residual_even kernelWeight (e.natAbs:ℤ)).symm.trans
          (congrArg (integerMixtureResidual kernelWeight) H.symm)
    have H₂ : integerQuadraticLoss lossWeight (e.natAbs:ℤ) =
        integerQuadraticLoss lossWeight e := by
      rcases Int.natAbs_eq e with H|H
      · exact congrArg (integerQuadraticLoss lossWeight) H.symm
      · exact (integer_quadratic_loss_even lossWeight (e.natAbs:ℤ)).symm.trans
          (congrArg (integerQuadraticLoss lossWeight) H.symm)
    rw [H₁] at hLin
    rw [H₂] at hQuad
    refine le_trans ?_ hLin
    dsimp [lossBound]
    calc
      _ ≤ cap*((M*logarithmicSquareBound x)/h) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hQuad hh.le) hcap.le
      _ = (cap*(M/h))*logarithmicSquareBound x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcapc hp
  obtain ⟨scale,hscale,hscale_cap,hineq⟩ := subsolution_scale core forcing
    (integerMixtureResidual kernelWeight) lossBound cap hcap (fun e => (hforcing e).le)
    (fun e _ => hforcing e) loss_pos houtside
  have hW : ∀ e : ℤ, scale*occupiedMixture e ≤ rawOccupation e := by
    apply hcompare
    · intro e
      refine ⟨mul_nonneg hscale.le (occupied_mixture_nonneg e),?_⟩
      have H := mul_le_mul_of_nonneg_left (occupied_mixture_unit_bound e) hscale.le
      rw [mul_one] at H
      exact H.trans (hscale_cap.trans (min_le_left ..))
    · intro ε hε
      exact occupied_mixture_vanishes scale ε hscale hε
    · intro e
      have hI := scaled_occupation_linear_lower hK hKtot hK₀ hR hR₀ hh scale hscale e
      exact (le_add_of_nonneg_right (hineq e)).trans hI
  let v := 1-(2:ℝ)^(-(1/4):ℝ)
  refine ⟨scale*v,mul_pos hscale power_mixture_lower_numerator_pos,fun e => ?_⟩
  rw [mul_div_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hscale.le) (hW e)
  exact (power_mixture_bounds _ (le_add_of_nonneg_right (Nat.cast_nonneg e.natAbs))).1
