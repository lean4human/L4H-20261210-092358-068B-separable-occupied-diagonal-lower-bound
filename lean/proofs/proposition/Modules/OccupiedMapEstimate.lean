import OccupiedResidual
import D5.S1.Words.Patterns.Separable.OccupiedComparison

open D5.S1.Words.Patterns.Separable.OccupiedComparison

theorem scaled_occupation_linear_lower
    (hK : Summable kernelWeight) (hKt : (∑' n, kernelWeight n) = (1/2:ℝ))
    (hK₀ : ∀ n, 0≤kernelWeight n)
    (hR : Summable lossWeight) (hR₀ : ∀ n, 0≤lossWeight n)
    (hh : 0<h) (scale : ℝ) (hs : 0<scale) (e : ℤ) :
    scale*occupiedMixture e + (forcing e +
      scale*integerMixtureResidual kernelWeight e -
      scale^2*(integerQuadraticLoss lossWeight e / h)) ≤
        occupationMap (fun j => scale*occupiedMixture j) e := by
  let wp (n : ℕ) := occupiedMixture (e+((n:ℤ)+1))
  let wm (n : ℕ) := occupiedMixture (e-((n:ℤ)+1))
  let w := occupiedMixture e
  let F n := kernelWeight n*(wp n+wm n)
  let Q n := lossWeight n*((wp n)^2+(wm n)^2)
  let A n := neighborTerm n (scale*wp n)+neighborTerm n (scale*wm n)
  have w_pos (j : ℤ) : 0 ≤ occupiedMixture j := occupied_mixture_nonneg j
  have hiF (n : ℕ) : 0 ≤ F n ∧ F n ≤ 2*kernelWeight n := by
    dsimp [F,wp,wm]
    have hS := add_le_add (occupied_mixture_unit_bound (e+((n:ℤ)+1)))
      (occupied_mixture_unit_bound (e-((n:ℤ)+1)))
    exact ⟨mul_nonneg (hK₀ n) (add_nonneg (w_pos _) (w_pos _)),
      by linarith [mul_le_mul_of_nonneg_left hS (hK₀ n)]⟩
  have hFs : Summable F := (hK.mul_left 2).of_nonneg_of_le (fun n => (hiF n).1) (fun n => (hiF n).2)
  have hiQ (n : ℕ) : 0 ≤ Q n ∧ Q n ≤ 2*lossWeight n := by
    dsimp [Q,wp,wm]
    have hS (j : ℤ) : (occupiedMixture j)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (w_pos j) (occupied_mixture_unit_bound j) 2
    have H := add_le_add (hS (e+((n:ℤ)+1))) (hS (e-((n:ℤ)+1)))
    exact ⟨mul_nonneg (hR₀ n) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      by linarith [mul_le_mul_of_nonneg_left H (hR₀ n)]⟩
  have hQs : Summable Q := (hR.mul_left 2).of_nonneg_of_le (fun n => (hiQ n).1) (fun n => (hiQ n).2)
  have loss_le (j : ℤ) : 0 ≤ loss (scale*occupiedMixture j) ∧
      loss (scale*occupiedMixture j) ≤ (scale^2/h)*(occupiedMixture j)^2 := by
    unfold loss
    have hp : 0 ≤ scale*occupiedMixture j := mul_nonneg hs.le (w_pos j)
    constructor
    · exact div_nonneg (sq_nonneg _) (by linarith)
    · have H := div_le_div_of_nonneg_left (sq_nonneg (scale*occupiedMixture j)) hh
        (le_add_of_nonneg_right hp)
      refine H.trans_eq ?_
      rw [mul_pow]
      ring
  have hbound (n : ℕ) : scale*F n - (scale^2/h)*Q n ≤ A n ∧ A n ≤ scale*F n := by
    unfold A F Q neighborTerm
    have hp := mul_le_mul_of_nonneg_left (loss_le (e+((n:ℤ)+1))).2 (hR₀ n)
    have hm := mul_le_mul_of_nonneg_left (loss_le (e-((n:ℤ)+1))).2 (hR₀ n)
    have hp₀ := mul_nonneg (hR₀ n) (loss_le (e+((n:ℤ)+1))).1
    have hm₀ := mul_nonneg (hR₀ n) (loss_le (e-((n:ℤ)+1))).1
    change _ ≤ _ ∧ _ ≤ _
    dsimp [wp,wm]
    constructor <;> linarith
  have hneg : 0 ≤ scale^2/h := div_nonneg (sq_nonneg _) hh.le
  have hAs : Summable A := by
    apply Summable.of_norm_bounded ((hFs.mul_left scale).add (hQs.mul_left (scale^2/h)))
    intro n
    rw [Real.norm_eq_abs,abs_le]
    have hF₀ := mul_nonneg hs.le (hiF n).1
    have hQ₀ := mul_nonneg hneg (hiQ n).1
    exact ⟨by linarith [(hbound n).1],by linarith [(hbound n).2]⟩
  have hineq := ((hFs.mul_left scale).sub (hQs.mul_left (scale^2/h))).tsum_le_tsum
    (fun n => (hbound n).1) hAs
  rw [(hFs.mul_left scale).tsum_sub (hQs.mul_left (scale^2/h)),tsum_mul_left,tsum_mul_left] at hineq
  have Hres : integerMixtureResidual kernelWeight e = (∑' n, F n) - w := by
    unfold integerMixtureResidual
    have he : (fun n : ℕ => kernelWeight n*(wp n+wm n-2*w)) =
        (fun n : ℕ => F n - (2*w)*kernelWeight n) := by funext n; dsimp [F]; ring
    change (∑' n : ℕ, kernelWeight n*(wp n+wm n-2*w)) = _
    rw [he,hFs.tsum_sub (hK.mul_left (2*w)),tsum_mul_left,hKt]
    ring
  rw [Hres]
  change scale*w+(forcing e+scale*((∑' n, F n)-w)-
    scale^2*((∑' n, Q n)/h)) ≤ forcing e+∑' n, A n
  calc
    _ = forcing e + (scale*(∑' n, F n) - (scale^2/h)*(∑' n, Q n)) := by ring
    _ ≤ _ := add_le_add_right hineq _
