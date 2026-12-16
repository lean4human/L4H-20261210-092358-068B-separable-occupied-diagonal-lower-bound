import Mathlib

open Set

noncomputable def shiftedPowerBracket (beta N n : ℝ) : ℝ :=
  (2 + (N+n))^(-beta) + (2 + |N-n|)^(-beta) - 2*(2+N)^(-beta)

noncomputable def unshiftedPowerBracket (beta N n : ℝ) : ℝ :=
  (N+n)^(-beta) + |N-n|^(-beta) - 2*N^(-beta)

theorem inverse_power_lipschitz (beta a x y : ℝ) (hb : beta ∈ Icc (1/2:ℝ) (3/4))
    (ha : 1 ≤ a) (hx : a ≤ x) (hy : a ≤ y) :
    |y^(-beta) - x^(-beta)| ≤ a^(-(3/2):ℝ)*|y-x| := by
  have hd (t : ℝ) (ht : t ∈ Ici a) :
      HasDerivAt (fun z : ℝ => z^(-beta)) ((-beta)*t^(-beta-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl (by linarith [mem_Ici.mp ht]))
  have hb₀ : 0 ≤ beta := by linarith [hb.1]
  have hB (t : ℝ) (ht : t ∈ Ici a) :
      ‖deriv (fun z : ℝ => z^(-beta)) t‖ ≤ a^(-(3/2):ℝ) := by
    have ht₁ : 1 ≤ t := ha.trans ht
    rw [(hd t ht).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hb₀,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc
      _ ≤ 1*t^(-beta-1) := mul_le_mul_of_nonneg_right (by linarith [hb.2])
        (Real.rpow_nonneg (by linarith) _)
      _ ≤ t^(-(3/2):ℝ) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith [hb.1])
      _ ≤ a^(-(3/2):ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) ht (by norm_num)
  simpa only [Real.norm_eq_abs] using
    (convex_Ici a).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hd t ht).differentiableAt) hB hx hy

theorem half_power_scale (N : ℝ) (hN : 0 < N) :
    (N/2)^(-(3/2):ℝ) ≤ 3*N^(-(3/2):ℝ) := by
  rw [Real.div_rpow hN.le (by norm_num)]
  have htwo : (1:ℝ)/2^(-(3/2):ℝ) ≤ 3 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), one_div, inv_inv]
    have hs : ((2:ℝ)^(3/2:ℝ)) ^ (2:ℝ) = 8 := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num [show (3/2 : ℝ)*2=3 by norm_num, Real.rpow_natCast _ 3]
    rw [Real.rpow_two] at hs
    nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (3/2:ℝ)]
  rw [div_eq_mul_inv, inv_eq_one_div]
  exact mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hN.le _) |>.trans_eq (mul_comm _ _)

noncomputable def centeredPowerMajorant (j : ℤ) : ℝ :=
  2*|(j:ℝ)|^(-(3/2):ℝ) + if j=0 then 1 else 0

theorem centered_power_majorant_nonneg (j : ℤ) : 0 ≤ centeredPowerMajorant j := by
  unfold centeredPowerMajorant
  split_ifs <;> positivity

theorem centered_power_majorant_summable : Summable centeredPowerMajorant := by
  unfold centeredPowerMajorant
  apply ((Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<3/2)).mul_left 2).add
  exact (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable

theorem positive_step_power_summable : Summable (fun k : ℕ => ((k:ℝ)+1)^(-(3/2):ℝ)) := by
  exact_mod_cast (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ)< -1))

theorem power_shift_at_int (beta : ℝ) (hb : beta ∈ Icc (1/2:ℝ) (3/4)) (j : ℤ) :
    |(2 + |(j:ℝ)|)^(-beta) - |(j:ℝ)|^(-beta)| ≤ centeredPowerMajorant j := by
  by_cases hj : j = 0
  · subst j
    have hb₀ : 0 < beta := by linarith [hb.1]
    simp only [centeredPowerMajorant, Int.cast_zero, abs_zero, add_zero, ite_eq_left,
      Real.zero_rpow (show -beta ≠ 0 by linarith), Real.zero_rpow
        (by norm_num : (-(3/2):ℝ) ≠ 0), mul_zero, zero_add, sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  · have ha : (1:ℝ) ≤ |(j:ℝ)| := by
      exact_mod_cast (Int.one_le_abs hj)
    have h := inverse_power_lipschitz beta |(j:ℝ)| |(j:ℝ)| (2+|(j:ℝ)|) hb ha
      le_rfl (by linarith)
    rw [add_sub_cancel_right, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    simpa only [centeredPowerMajorant, ite_eq_right hj, add_zero, mul_comm _ (2:ℝ)] using h

theorem weighted_shift_pointwise (beta : ℝ) (hb : beta ∈ Icc (1/2:ℝ) (3/4))
    (N k : ℕ) (hN : 4 ≤ N) :
    let n := (k:ℝ)+1
    n^(-(3/2):ℝ)*|shiftedPowerBracket beta N n - unshiftedPowerBracket beta N n| ≤
      (N:ℝ)^(-(3/2):ℝ) *
        (12*n^(-(3/2):ℝ) + 3*centeredPowerMajorant ((N:ℤ)-((k:ℤ)+1))) := by
  dsimp only
  let n : ℝ := (k:ℝ)+1
  let x : ℝ := N
  let j : ℤ := (N:ℤ)-((k:ℤ)+1)
  change n^(-(3/2):ℝ)*|shiftedPowerBracket beta x n - unshiftedPowerBracket beta x n| ≤
    x^(-(3/2):ℝ) * (12*n^(-(3/2):ℝ) + 3*centeredPowerMajorant j)
  have hn : 0 < n := by dsimp [n]; positivity
  have hx : 4 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hcast : (j:ℝ)=x-n := by simp [j,x,n]
  have hnx (u : ℝ) (hu : x ≤ u) :
      |(2+u)^(-beta)-u^(-beta)| ≤ 2*x^(-(3/2):ℝ) := by
    have H := inverse_power_lipschitz beta x u (2+u) hb (by linarith) hu (by linarith)
    simpa only [add_sub_cancel_right, abs_of_nonneg (by norm_num : (0:ℝ)≤2),mul_comm _ (2:ℝ)] using H
  have hplus := hnx (x+n) (by linarith)
  have hzero := hnx x le_rfl
  have hminus :
      n^(-(3/2):ℝ)*|(2+|x-n|)^(-beta)-|x-n|^(-beta)| ≤
        x^(-(3/2):ℝ) * (6*n^(-(3/2):ℝ)+3*centeredPowerMajorant j) := by
    by_cases hnear : x/2 ≤ n
    · have hn' := (Real.rpow_le_rpow_of_nonpos (by linarith : 0<x/2) hnear
        (by norm_num : (-(3/2):ℝ)≤0)).trans (half_power_scale x (by linarith))
      have hshift := power_shift_at_int beta hb j
      rw [hcast] at hshift
      calc
        _ ≤ (3*x^(-(3/2):ℝ))*centeredPowerMajorant j :=
          mul_le_mul hn' hshift (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [mul_add]
          have h := mul_nonneg (Real.rpow_nonneg (by linarith : 0≤x) (-(3/2):ℝ))
            (show 0≤6*n^(-(3/2):ℝ) by positivity)
          linarith
    · rw [abs_of_pos (by linarith : 0<x-n)]
      have H := inverse_power_lipschitz beta (x/2) (x-n) (2+(x-n)) hb
        (by linarith) (by linarith) (by linarith)
      rw [add_sub_cancel_right, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
      have HS := mul_le_mul_of_nonneg_right (half_power_scale x (by linarith)) (by norm_num : (0:ℝ)≤2)
      have H' : |(2+(x-n))^(-beta)-(x-n)^(-beta)| ≤ 6*x^(-(3/2):ℝ) := by linarith
      calc
        _ ≤ n^(-(3/2):ℝ)*(6*x^(-(3/2):ℝ)) :=
          mul_le_mul_of_nonneg_left H' (by positivity)
        _ ≤ _ := by
          rw [mul_add]
          have h := mul_nonneg (Real.rpow_nonneg (by linarith : 0≤x) (-(3/2):ℝ))
            (show 0≤3*centeredPowerMajorant j by positivity [centered_power_majorant_nonneg j])
          linarith
  have heq : shiftedPowerBracket beta x n - unshiftedPowerBracket beta x n =
      ((2+(x+n))^(-beta)-(x+n)^(-beta)) +
      ((2+|x-n|)^(-beta)-|x-n|^(-beta)) - 2*((2+x)^(-beta)-x^(-beta)) := by
    unfold shiftedPowerBracket unshiftedPowerBracket
    ring
  rw [heq]
  calc
    _ ≤ n^(-(3/2):ℝ) * (|(2+(x+n))^(-beta)-(x+n)^(-beta)| +
        |(2+|x-n|)^(-beta)-|x-n|^(-beta)| + 2*|(2+x)^(-beta)-x^(-beta)|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H (a b c : ℝ) : |a+b-c| ≤ |a|+|b|+|c| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le (a+b) (-c)).trans (by rw [abs_neg]; linarith [abs_add_le a b])
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] using H
        ((2+(x+n))^(-beta)-(x+n)^(-beta))
        ((2+|x-n|)^(-beta)-|x-n|^(-beta))
        (2*((2+x)^(-beta)-x^(-beta)))
    _ ≤ _ := by
      rw [mul_add,mul_add]
      have hp := mul_le_mul_of_nonneg_left hplus (Real.rpow_nonneg hn.le (-(3/2):ℝ))
      have hz₀ : 0 ≤ n^(-(3/2):ℝ)*2 := by positivity
      have hh := mul_le_mul_of_nonneg_left hzero hz₀
      linarith [hp,hminus,hh]

theorem shifted_power_bracket_bound (beta N n : ℝ) (hb : 0 ≤ beta)
    (hN : 0 ≤ N) (hn : 0 ≤ n) : |shiftedPowerBracket beta N n| ≤ 2 := by
  have hp (u : ℝ) (hu : 0 ≤ u) : 0 ≤ (2+u)^(-beta) ∧ (2+u)^(-beta) ≤ 1 :=
    ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (neg_nonpos.mpr hb)⟩
  have h₁ := hp (N+n) (by positivity)
  have h₂ := hp |N-n| (abs_nonneg _)
  have h₃ := hp N hN
  unfold shiftedPowerBracket
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem positive_step_rpow_summable {r : ℝ} (hr : r < -1) :
    Summable (fun k : ℕ => ((k:ℝ)+1)^r) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr hr)

theorem weighted_remainder_pointwise (beta N n : ℝ) (hb : beta ∈ Icc (1/2:ℝ) (3/4))
    (hN : 4 ≤ N) (hn : 1 ≤ n) :
    n^(-(5/2):ℝ)*|shiftedPowerBracket beta N n| ≤
      8*N^(-(11/8):ℝ)*n^(-(9/8):ℝ) := by
  have hN₀ : 0<N := by linarith
  have hn₀ : 0<n := by linarith
  by_cases hnear : N/2 ≤ n
  · have hs : (N/2)^(-(11/8):ℝ) ≤ 4*N^(-(11/8):ℝ) := by
      rw [Real.div_rpow hN₀.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ)≤2),
        div_inv_eq_mul]
      have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by norm_num : (11/8:ℝ)≤2)
      rw [Real.rpow_two] at ht
      have hm := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hN₀.le (-(11/8):ℝ))
      linarith
    have hg := (Real.rpow_le_rpow_of_nonpos (by linarith : 0<N/2) hnear
      (by norm_num : (-(11/8):ℝ)≤0)).trans hs
    have hh := shifted_power_bracket_bound beta N n (by linarith [hb.1]) hN₀.le hn₀.le
    have he : n^(-(5/2):ℝ) = n^(-(11/8):ℝ) * n^(-(9/8):ℝ) := by
      rw [← Real.rpow_add hn₀]
      norm_num
    rw [he]
    calc
      _ ≤ (4*N^(-(11/8):ℝ)*n^(-(9/8):ℝ))*2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hg (by positivity)) hh (abs_nonneg _)
          (by positivity)
      _ = _ := by ring
  · have hplus := inverse_power_lipschitz beta (N/2) (2+N) (2+(N+n)) hb
      (by linarith) (by linarith) (by linarith)
    have hminus := inverse_power_lipschitz beta (N/2) (2+N) (2+(N-n)) hb
      (by linarith) (by linarith) (by linarith)
    have h₁ : 2+(N+n)-(2+N)=n := by ring
    have h₂ : 2+(N-n)-(2+N) = -n := by ring
    rw [h₁,abs_of_pos hn₀] at hplus
    rw [h₂,abs_neg,abs_of_pos hn₀] at hminus
    have he : shiftedPowerBracket beta N n =
        ((2+(N+n))^(-beta)-(2+N)^(-beta)) +
        ((2+(N-n))^(-beta)-(2+N)^(-beta)) := by
      unfold shiftedPowerBracket
      rw [abs_of_pos (by linarith : 0<N-n)]
      ring
    have hh : |shiftedPowerBracket beta N n| ≤ 6*N^(-(3/2):ℝ)*n := by
      rw [he]
      have hm := mul_le_mul_of_nonneg_right (half_power_scale N hN₀) hn₀.le
      linarith [abs_add_le ((2+(N+n))^(-beta)-(2+N)^(-beta))
        ((2+(N-n))^(-beta)-(2+N)^(-beta))]
    have hs : n^(-(5/2):ℝ)*n = n^(-(3/2):ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one n]
      rw [← Real.rpow_add hn₀]
      norm_num
    calc
      _ ≤ n^(-(5/2):ℝ)*(6*N^(-(3/2):ℝ)*n) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 6*N^(-(3/2):ℝ)*n^(-(3/2):ℝ) := by rw [← hs]; ring
      _ ≤ _ := by
        have hx := Real.rpow_le_rpow_of_exponent_le (show 1≤N by linarith)
          (by norm_num : (-(3/2):ℝ)≤ -(11/8))
        have hy := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-(3/2):ℝ)≤ -(9/8))
        apply mul_le_mul (mul_le_mul (by norm_num) hx (by positivity) (by norm_num)) hy <;> positivity
