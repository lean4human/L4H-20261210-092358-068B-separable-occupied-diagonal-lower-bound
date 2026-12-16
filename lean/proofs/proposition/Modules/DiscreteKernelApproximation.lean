import DiscreteKernelError
import FiniteMesh

open Set

noncomputable def stepPower (r : ℝ) (k : ℕ) : ℝ := ((k:ℝ)+1)^r

theorem unshifted_mesh_rescale (beta : ℝ) (N k : ℕ) (hN : 0 < N) :
    let x : ℝ := N
    let n : ℝ := (k:ℝ)+1
    stepPower (-(3/2)) k * unshiftedPowerBracket beta x n =
      x^(-(beta+1/2))*x⁻¹ * powerKernel beta (n*x⁻¹) := by
  dsimp only [stepPower, unshiftedPowerBracket, powerKernel]
  let x : ℝ := N
  let n : ℝ := (k:ℝ)+1
  have hx : 0<x := by dsimp [x]; exact_mod_cast hN
  have hn : 0<n := by dsimp [n]; positivity
  have hu : 0≤n*x⁻¹ := mul_nonneg hn.le (inv_nonneg.mpr hx.le)
  change n^(-(3/2):ℝ)*((x+n)^(-beta)+|x-n|^(-beta)-2*x^(-beta)) =
    x^(-(beta+1/2))*x⁻¹*((n*x⁻¹)^(-(3/2):ℝ)*
      ((1+n*x⁻¹)^(-beta)+|1-n*x⁻¹|^(-beta)-2))
  have h₁ : x+n=x*(1+n*x⁻¹) := by field_simp
  have h₂ : |x-n|=x*|1-n*x⁻¹| := by
    have h : x-n=x*(1-n*x⁻¹) := by field_simp
    calc
      |x-n| = |x*(1-n*x⁻¹)| := congrArg abs h
      _ = _ := by rw [abs_mul,abs_of_pos hx]
  have hfac : x^(-(beta+1/2))*x⁻¹ * (n*x⁻¹)^(-(3/2):ℝ) =
      n^(-(3/2):ℝ)*x^(-beta) := by
    rw [Real.mul_rpow hn.le (inv_nonneg.mpr hx.le),Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      ← Real.rpow_neg_one]
    calc
      _ = n^(-(3/2):ℝ) *
          (x^(-(beta+1/2))*x^(-1:ℝ)*x^(-(-(3/2):ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx,← Real.rpow_add hx]
        congr 2
        ring
  conv_rhs => rw [← mul_assoc]
  rw [hfac,h₁,h₂,Real.mul_rpow hx.le (by linarith : 0≤1+n*x⁻¹),
    Real.mul_rpow hx.le (abs_nonneg (1-n*x⁻¹))]
  ring

theorem unshifted_kernel_sum (beta : ℝ) (hb : beta ∈ Icc (0:ℝ) (3/4)) (N : ℕ) (hN : 4 ≤ N) :
    let f k := stepPower (-(3/2)) k * unshiftedPowerBracket beta N ((k:ℝ)+1)
    Summable f ∧
      |(∑' k, f k) - (N:ℝ)^(-(beta+1/2))*continuumCoefficient beta| ≤
         4000*(N:ℝ)^(-(beta+3/4)) := by
  dsimp only
  let x : ℝ := N
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<N by omega)
  let h : ℝ := x⁻¹
  let F k := powerKernel beta (((k+1:ℕ):ℝ)*h)
  let f k := stepPower (-(3/2)) k * unshiftedPowerBracket beta N ((k:ℝ)+1)
  have he : f = fun k => (x^(-(beta+1/2))*h) * F k := by
    funext k
    simpa only [h,x,f,F,Nat.cast_add,Nat.cast_one] using unshifted_mesh_rescale beta N k
      (by omega : 0<N)
  change Summable f ∧ |(∑' k, f k) - x^(-(beta+1/2))*continuumCoefficient beta| ≤ _
  rw [he]
  refine ⟨(power_kernel_mesh_summable beta h hb.1 (inv_pos.mpr hx)).mul_left _, ?_⟩
  rw [tsum_mul_left, mul_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  have hi := infinite_power_mesh_bound beta hb N hN
  calc
    _ ≤ x^(-(beta+1/2))*(4000*h^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hx.le _)
    _ = _ := by
      dsimp [h]
      rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
      rw [mul_left_comm,← Real.rpow_add hx]
      congr 2
      ring

theorem kernel_shift_tail (beta : ℝ) (hb : beta ∈ Icc (1/2:ℝ) (3/4))
    (N : ℕ) (hN : 4 ≤ N) :
    let f k := stepPower (-(3/2)) k *
      (shiftedPowerBracket beta N ((k:ℝ)+1) - unshiftedPowerBracket beta N ((k:ℝ)+1))
    Summable f ∧
    |∑' k, f k| ≤ (N:ℝ)^(-(3/2):ℝ) *
      (12*(∑' k, stepPower (-(3/2)) k)+3*(∑' j, centeredPowerMajorant j)) := by
  dsimp only
  let x : ℝ := N
  let p := stepPower (-(3/2))
  let f k := p k*(shiftedPowerBracket beta x ((k:ℝ)+1) -
    unshiftedPowerBracket beta x ((k:ℝ)+1))
  let j (k : ℕ) : ℤ := (N:ℤ)-((k:ℤ)+1)
  let m k := centeredPowerMajorant (j k)
  have hj : Function.Injective j := by intro a b h; dsimp [j] at h; omega
  have hm : Summable m := centered_power_majorant_summable.comp_injective hj
  have hp : Summable p := positive_step_power_summable
  let g k := x^(-(3/2):ℝ)*(12*p k+3*m k)
  have hg : Summable g := ((hp.mul_left 12).add (hm.mul_left 3)).mul_left _
  have hfg (k : ℕ) : ‖f k‖ ≤ g k := by
    dsimp [f,g,m,p,stepPower,j]
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((k:ℝ)+1)^(-(3/2):ℝ))]
    exact weighted_shift_pointwise beta hb N k hN
  have hs := Summable.of_norm_bounded hg hfg
  change Summable f ∧ |∑' k, f k| ≤ _
  refine ⟨hs, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k, g k := hs.norm.tsum_le_tsum hfg hg
    _ ≤ _ := by
      have hM : (∑' k, m k) ≤ ∑' j, centeredPowerMajorant j :=
        tsum_comp_le_tsum_of_inj centered_power_majorant_summable centered_power_majorant_nonneg hj
      dsimp [g]
      rw [tsum_mul_left,(hp.mul_left 12).tsum_add (hm.mul_left 3),tsum_mul_left,tsum_mul_left]
      gcongr

theorem approximate_kernel_sum (K : ℕ → ℝ) (k C : ℝ) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hK : ∀ n, |K n - k*stepPower (-(3/2)) n| ≤ C*stepPower (-(5/2)) n)
    (beta : ℝ) (hb : beta ∈ Icc (1/2:ℝ) (3/4)) (N : ℕ) (hN : 4 ≤ N) :
    let f n := K n * shiftedPowerBracket beta N ((n:ℝ)+1)
    let B := 4000*k + k*(12*(∑' n, stepPower (-(3/2)) n)+3*(∑' j, centeredPowerMajorant j)) +
      8*C*(∑' n, stepPower (-(9/8)) n)
    Summable f ∧
      |(∑' n, f n) - k*(N:ℝ)^(-(beta+1/2))*continuumCoefficient beta| ≤
        B*(N:ℝ)^(-(beta+5/8)) := by
  dsimp only
  let x : ℝ := N
  have hx : 4 ≤ x := by dsimp [x]; exact_mod_cast hN
  let U n := unshiftedPowerBracket beta x ((n:ℝ)+1)
  let V n := shiftedPowerBracket beta x ((n:ℝ)+1)
  let p := stepPower (-(3/2))
  let f n := K n * V n
  let s n := p n * (V n - U n)
  let u n := p n * U n
  let r n := (K n-k*p n)*V n
  let M := 12*(∑' n, p n)+3*(∑' j, centeredPowerMajorant j)
  let T := ∑' n, stepPower (-(9/8)) n
  have hM : 0 ≤ M := by
    dsimp [M,p]
    refine add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg (fun n => ?_)))
      (mul_nonneg (by norm_num) (tsum_nonneg centered_power_majorant_nonneg))
    unfold stepPower
    positivity
  have hT : 0 ≤ T := tsum_nonneg (fun n => by dsimp [stepPower]; positivity)
  have hs : Summable s ∧ |∑' n, s n| ≤ x^(-(3/2):ℝ)*M :=
    kernel_shift_tail beta hb N hN
  have hu := unshifted_kernel_sum beta ⟨by linarith [hb.1],hb.2⟩ N hN
  change Summable u ∧ |(∑' n, u n) - x^(-(beta+1/2))*continuumCoefficient beta| ≤
    4000*x^(-(beta+3/4)) at hu
  let g n := (8*C*x^(-(11/8):ℝ))*stepPower (-(9/8)) n
  have hg : Summable g := (positive_step_rpow_summable
    (by norm_num : (-(9/8):ℝ)< -1)).mul_left _
  have hrg (n : ℕ) : ‖r n‖ ≤ g n := by
    have H := weighted_remainder_pointwise beta x ((n:ℝ)+1) hb hx
      (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    rw [Real.norm_eq_abs]
    dsimp [r]
    rw [abs_mul]
    calc
      _ ≤ (C*stepPower (-(5/2)) n)*|V n| :=
        mul_le_mul_of_nonneg_right (hK n) (abs_nonneg _)
      _ ≤ _ := by
        dsimp [g,stepPower,V]
        linear_combination C * H
  have hr := Summable.of_norm_bounded hg hrg
  have hrb : |∑' n, r n| ≤ 8*C*x^(-(11/8):ℝ)*T := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑' n, ‖r n‖ := norm_tsum_le_tsum_norm hr.norm
      _ ≤ ∑' n, g n := hr.norm.tsum_le_tsum hrg hg
      _ = _ := by rw [show g = _ from rfl,tsum_mul_left]
  have hf : f = fun n => k*u n + k*s n + r n := by
    funext n
    dsimp [f,u,s,r]
    ring
  have hpow {a : ℝ} (ha : -(a:ℝ) ≤ -(beta+5/8)) :
      x^(-a) ≤ x^(-(beta+5/8)) := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have hu' := mul_le_mul_of_nonneg_left (hu.2.trans
    (mul_le_mul_of_nonneg_left (hpow (by linarith)) (by norm_num : (0:ℝ)≤4000))) hk
  have hs' := mul_le_mul_of_nonneg_left (hs.2.trans
    (mul_le_mul_of_nonneg_right (hpow (by linarith [hb.2])) hM)) hk
  have hr' : |∑' n, r n| ≤ 8*C*x^(-(beta+5/8))*T := hrb.trans (by
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow (a := 11/8) (by linarith [hb.2])) (by positivity : 0≤8*C)) hT
    exact H)
  change Summable f ∧ |(∑' n, f n) - k*x^(-(beta+1/2))*continuumCoefficient beta| ≤
    (4000*k+k*M+8*C*T)*x^(-(beta+5/8))
  rw [hf]
  have huₖ := hu.1.mul_left k
  have hsₖ := hs.1.mul_left k
  refine ⟨(huₖ.add hsₖ).add hr, ?_⟩
  rw [(huₖ.add hsₖ).tsum_add hr, huₖ.tsum_add hsₖ, tsum_mul_left, tsum_mul_left]
  let A := (∑' n, u n)-x^(-(beta+1/2))*continuumCoefficient beta
  let S := ∑' n, s n
  let R := ∑' n, r n
  have he : (k*(∑' n, u n)+k*S+R) - k*x^(-(beta+1/2))*continuumCoefficient beta =
      (k*A + k*S) + R := by dsimp [A]; ring
  rw [he]
  have H : |(k*A+k*S)+R| ≤ |k*A|+|k*S|+|R| := (abs_add_le (k*A+k*S) R).trans (by
    have H' := abs_add_le (k*A) (k*S)
    linarith)
  rw [abs_mul,abs_of_nonneg hk,abs_mul,abs_of_nonneg hk] at H
  dsimp [A,S,R] at H
  linarith [hu',hs',hr',H]
