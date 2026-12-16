import ExcludedCells

open Filter Set MeasureTheory
open scoped Interval BigOperators Topology

noncomputable def rightMeshDefect (f : ℝ → ℝ) (p : ℕ → ℝ) (h : ℝ) (start len : ℕ) : ℝ :=
  h*(∑ k ∈ Finset.range len, f (p (start+k+1))) -
    (∫ t in p start..p (start+len), f t)

theorem right_mesh_split (f : ℝ → ℝ) (p : ℕ → ℝ) (h : ℝ) (a m n : ℕ)
    (h₁ : IntervalIntegrable f volume (p a) (p (a+m)))
    (h₂ : IntervalIntegrable f volume (p (a+m)) (p (a+m+n))) :
    rightMeshDefect f p h a (m+n) =
      rightMeshDefect f p h a m + rightMeshDefect f p h (a+m) n := by
  unfold rightMeshDefect
  rw [Finset.sum_range_add, ← Nat.add_assoc a m n,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hs : (∑ k ∈ Finset.range n, f (p (a+(m+k)+1))) =
      ∑ k ∈ Finset.range n, f (p (a+m+k+1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.add_assoc a m k]
  rw [hs, mul_add]
  abel

theorem finite_power_mesh_bound (beta : ℝ) (hb : beta∈Icc (0:ℝ) (3/4))
    (N m : ℕ) (hN : 4≤N) :
    let h := (N:ℝ)⁻¹
    |h*(∑ k ∈ Finset.range (2*N+m), powerKernel beta (((k+1:ℕ):ℝ)*h)) -
      (∫ t in (0:ℝ)..(((2*N+m:ℕ):ℝ)*h), powerKernel beta t)| ≤
        4000*h^(1/4:ℝ) := by
  dsimp only
  let h : ℝ := (N:ℝ)⁻¹
  let p : ℕ → ℝ := fun k => (k:ℝ)*h
  let f := powerKernel beta
  let j : ℕ := N/2
  have hNreal : (4:ℝ)≤N := by exact_mod_cast hN
  have hNpos : 0 < (N:ℝ) := by linarith
  have hh : 0<h := inv_pos.mpr hNpos
  have hh₁ : h≤1/2 := by
    dsimp [h]
    rw [← one_div]
    exact (div_le_iff₀ hNpos).2 (by linarith)
  have hp0 : p 0=0 := by simp [p]
  have hp1 : p 1=h := by simp [p]
  have hpN : p N=1 := by dsimp [p,h]; exact mul_inv_cancel₀ hNpos.ne'
  have hpstep (k : ℕ) : p (k+1)-p k=h := by dsimp [p]; push_cast; ring
  have hpNm : p (N-1)=1-h := by
    have e : N-1+1=N := by omega
    have hs := hpstep (N-1)
    rw [e,hpN] at hs
    linarith
  have hpNp : p (N+1)=1+h := by linarith [hpstep N,hpN]
  have hp2N : p (2*N)=2 := by
    unfold p
    push_cast
    change 2*(N:ℝ)*h=2
    have hn : (N:ℝ)*h=1 := hpN
    rw [mul_assoc, hn, mul_one]
  have hpmono : Monotone p := by
    intro a b hab
    dsimp [p]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh.le
  have hj : 1≤j := by dsimp [j]; omega
  have hjN : j≤N-1 := by dsimp [j]; omega
  have hjlow : 1/4≤p j := by
    have hj' : N≤2*j+1 := by dsimp [j]; omega
    have hjr : (N:ℝ)≤2*(j:ℝ)+1 := by exact_mod_cast hj'
    have hq : (N:ℝ)/4≤j := by linarith
    dsimp [p,h]
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hNpos).2 (by linarith)
  have hjhigh : p j≤1/2 := by
    have hj' : 2*j≤N := by dsimp [j]; omega
    have hjr : 2*(j:ℝ)≤N := by exact_mod_cast hj'
    dsimp [p,h]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hNpos).2 (by linarith)
  have hfi {a b : ℕ} (hab : a≤b) : IntervalIntegrable f volume (p a) (p b) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hpmono hab)).2
    exact (power_kernel_integrable beta hb).mono_set (fun t ht => by
      have ht' := (mem_Ioc.mp ht).1
      exact (show 0≤p a by dsimp [p]; positivity).trans_lt ht')
  have hb' : beta∈Icc (0:ℝ) 1 := ⟨hb.1,hb.2.trans (by norm_num)⟩
  let E := rightMeshDefect f p h
  have shift (a k : ℕ) : p (a+(k+1))-p (a+k)=h := by
    rw [← Nat.add_assoc]
    exact hpstep _
  have range (a b k : ℕ) (hab : a≤b) (hk : k≤b-a) :
      p (a+k)∈Icc (p a) (p b) := by
    exact ⟨hpmono (by omega),hpmono (by omega)⟩
  have e0 : |E 0 1| ≤ 32*h*h^(1/2:ℝ) := by
    change |rightMeshDefect f p h 0 1| ≤ _
    simp only [rightMeshDefect, Finset.sum_range_one, Nat.zero_add,hp0,hp1]
    exact zero_cell_error beta h hb' hh hh₁
  have e1 : |E 1 (j-1)| ≤ 112*h := by
    have e := local_power_kernel_left_bound (p := fun k => p (1+k)) (n := j-1)
      hb' hh.le (hpmono hj) (hp1 ▸ hh) hjhigh
      (fun k _ => shift 1 k) (fun k hk => range 1 j k hj hk)
    change |rightMeshDefect f p h 1 (j-1)| ≤ _
    simpa only [rightMeshDefect, ← Nat.add_assoc, Nat.add_sub_of_le hj, Nat.add_zero] using e
  have e2 : |E j (N-1-j)| ≤ (2048/3)*h^(1/4:ℝ) := by
    have e := singular_mesh_bound (a := p j) (b := p (N-1)) (p := fun k => p (j+k)) (n := N-1-j)
      hb hh (hpmono hjN) hjlow (by rw [hpNm]; linarith) (Or.inl (le_of_eq hpNm))
      (fun k _ => shift j k) (fun k hk => range j (N-1) k hjN hk)
    change |rightMeshDefect f p h j (N-1-j)| ≤ _
    simpa only [rightMeshDefect, ← Nat.add_assoc, Nat.add_sub_of_le hjN, Nat.add_zero] using e
  have e3 : |E (N-1) 2| ≤ 2307*h^(1/4:ℝ) := by
    change |rightMeshDefect f p h (N-1) 2| ≤ _
    have hs : N-1+1=N := by omega
    have ht : N-1+2=N+1 := by omega
    simp only [rightMeshDefect, Finset.sum_range_succ, Finset.sum_range_zero,zero_add,
      Nat.add_zero,hs,ht,hpN,hpNm,hpNp]
    exact singular_cells_mesh_error beta h hb hh hh₁
  have e4 : |E (N+1) (2*N-(N+1))| ≤ (2048/3)*h^(1/4:ℝ) := by
    have hn : N+1≤2*N := by omega
    have e := singular_mesh_bound (a := p (N+1)) (b := p (2*N))
      (p := fun k => p (N+1+k)) (n := 2*N-(N+1))
      hb hh (hpmono hn) (by rw [hpNp]; linarith) (le_of_eq hp2N) (Or.inr (le_of_eq hpNp.symm))
      (fun k _ => shift (N+1) k) (fun k hk => range _ _ k hn hk)
    change |rightMeshDefect f p h (N+1) (2*N-(N+1))| ≤ _
    simpa only [rightMeshDefect, ← Nat.add_assoc, Nat.add_sub_of_le hn, Nat.add_zero] using e
  have e5 : |E (2*N) m| ≤ 10*h := by
    have hn : 2*N≤2*N+m := by omega
    have e := far_mesh_bound (a := p (2*N)) (b := p (2*N+m)) (p := fun k => p (2*N+k))
      (n := m) hb' hh.le (hpmono hn) (le_of_eq hp2N.symm)
      (fun k _ => shift (2*N) k) (fun k hk => range _ _ k hn (by omega))
    change |rightMeshDefect f p h (2*N) m| ≤ _
    simpa only [rightMeshDefect, ← Nat.add_assoc, Nat.add_zero] using e
  have split (a b c : ℕ) (hab : a≤b) (hbc : b≤c) :
      E a (c-a) = E a (b-a) + E b (c-b) := by
    have e₁ : a+(b-a)=b := by omega
    have e₂ : b+(c-b)=c := by omega
    have e₃ : (b-a)+(c-b)=c-a := by omega
    have H := right_mesh_split f p h a (b-a) (c-b) (by rw [e₁]; exact hfi hab)
      (by rw [e₁,e₂]; exact hfi hbc)
    simpa only [e₁,e₃] using H
  have e : E 0 (2*N+m) = E 0 1 + E 1 (j-1) + E j (N-1-j) + E (N-1) 2 +
      E (N+1) (2*N-(N+1)) + E (2*N) m := by
    have h0 := split 0 (2*N) (2*N+m) (by omega) (by omega)
    have h1 := split 0 (N+1) (2*N) (by omega) (by omega)
    have h2 := split 0 (N-1) (N+1) (by omega) (by omega)
    have h3 := split 0 j (N-1) (by omega) hjN
    have h4 := split 0 1 j (by omega) hj
    have hr : N+1-(N-1)=2 := by omega
    simp only [Nat.sub_zero,Nat.add_sub_cancel_left,hr] at h0 h1 h2 h3 h4
    rw [h0,h1,h2,h3,h4]
  have hsmall : h≤h^(1/4:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh
      (hh₁.trans (by norm_num)) (by norm_num : (1/4:ℝ)≤1)
  have hsqrt : h^(1/2:ℝ) ≤ 1 := Real.rpow_le_one hh.le (hh₁.trans (by norm_num)) (by norm_num)
  have hfirst : 32*h*h^(1/2:ℝ) ≤ 32*h := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt (by positivity : (0:ℝ)≤32*h)
  have hn : |E 0 (2*N+m)| ≤ 4000*h^(1/4:ℝ) := by
    rw [e]
    have htri (a b : ℝ) := abs_add_le a b
    have u := abs_add_le (E 0 1 + E 1 (j-1) + E j (N-1-j) + E (N-1) 2 +
      E (N+1) (2*N-(N+1))) (E (2*N) m)
    have v := abs_add_le (E 0 1 + E 1 (j-1) + E j (N-1-j) + E (N-1) 2)
      (E (N+1) (2*N-(N+1)))
    have w := abs_add_le (E 0 1 + E 1 (j-1) + E j (N-1-j)) (E (N-1) 2)
    have x := abs_add_le (E 0 1 + E 1 (j-1)) (E j (N-1-j))
    have y := abs_add_le (E 0 1) (E 1 (j-1))
    linarith [Real.rpow_nonneg hh.le (1/4:ℝ)]
  simpa only [E,rightMeshDefect,Nat.zero_add,hp0,p,f,h] using hn

theorem power_kernel_far_value (beta t : ℝ) (hb : 0≤beta) (ht : 2≤t) :
    ‖powerKernel beta t‖ ≤ 2*t^(-(3/2):ℝ) := by
  have ht₀ : 0<t := by linarith
  have hr : 1 ≤ |1-t| := by rw [abs_of_nonpos (by linarith), neg_sub]; linarith
  have hA := Real.rpow_le_one_of_one_le_of_nonpos (show 1≤1+t by linarith) (neg_nonpos.mpr hb)
  have hB := Real.rpow_le_one_of_one_le_of_nonpos hr (neg_nonpos.mpr hb)
  have hp := Real.rpow_nonneg (by linarith : 0≤1+t) (-beta)
  have hq := Real.rpow_nonneg (abs_nonneg (1-t)) (-beta)
  have hbracket : ‖(1+t)^(-beta)+|1-t|^(-beta)-2‖ ≤ 2 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  unfold powerKernel
  rw [norm_mul, Real.norm_eq_abs (t^(-(3/2):ℝ)),abs_of_nonneg (Real.rpow_nonneg ht₀.le _)]
  exact (mul_le_mul_of_nonneg_left hbracket (Real.rpow_nonneg ht₀.le _)).trans_eq (mul_comm _ _)

theorem power_kernel_mesh_summable (beta h : ℝ) (hb : 0≤beta) (hh : 0<h) :
    Summable (fun k : ℕ => powerKernel beta (((k+1:ℕ):ℝ)*h)) := by
  let n : ℕ := Nat.ceil (2/h)
  have hn : 2/h≤(n:ℝ) := Nat.le_ceil _
  apply (summable_nat_add_iff n).1
  let g (k : ℕ) := (2*h^(-(3/2):ℝ)) * (1/|(k:ℝ)+((n:ℝ)+1)|^(3/2:ℝ))
  have hg : Summable g :=
    ((Real.summable_one_div_nat_add_rpow ((n:ℝ)+1) (3/2)).2 (by norm_num)).mul_left _
  apply Summable.of_norm_bounded hg
  intro k
  let u := (k:ℝ)+((n:ℝ)+1)
  have hu : 0<u := by dsimp [u]; positivity
  have h₂ : 2 ≤ u*h := by
    apply (div_le_iff₀ hh).1
    dsimp [u]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hc : ((k+n+1:ℕ):ℝ) = u := by dsimp [u]; push_cast; ring
  have hmain := power_kernel_far_value beta (u*h) hb h₂
  change ‖powerKernel beta (((k+n+1:ℕ):ℝ)*h)‖≤g k
  rw [hc]
  refine hmain.trans_eq ?_
  change 2*(u*h)^(-(3/2):ℝ) = (2*h^(-(3/2):ℝ))*(1/|u|^(3/2:ℝ))
  rw [Real.mul_rpow hu.le hh.le, abs_of_pos hu, Real.rpow_neg hu.le, one_div]
  ring

theorem infinite_power_mesh_bound (beta : ℝ) (hb : beta∈Icc (0:ℝ) (3/4))
    (N : ℕ) (hN : 4≤N) :
    let h := (N:ℝ)⁻¹
    |h*(∑' k : ℕ, powerKernel beta (((k+1:ℕ):ℝ)*h)) - continuumCoefficient beta| ≤
      4000*h^(1/4:ℝ) := by
  dsimp only
  let h := (N:ℝ)⁻¹
  let f (k : ℕ) := powerKernel beta (((k+1:ℕ):ℝ)*h)
  let endpoint (m : ℕ) := ((2*N+m:ℕ):ℝ)*h
  have hN' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh : 0<h := inv_pos.mpr hN'
  have hsum := (power_kernel_mesh_summable beta h hb.1 hh).hasSum
  have hshift : Tendsto (fun m : ℕ => 2*N+m) atTop atTop := by
    simpa only [Nat.add_comm (2*N)] using tendsto_add_atTop_nat (2*N)
  have hs : Tendsto (fun m => h*(∑ k ∈ Finset.range (2*N+m), f k)) atTop
      (𝓝 (h*(∑' k : ℕ, f k))) :=
    tendsto_const_nhds.mul (hsum.tendsto_sum_nat.comp hshift)
  have he : Tendsto endpoint atTop atTop := by
    exact Tendsto.atTop_mul_const hh
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp hshift)
  have hi := intervalIntegral_tendsto_integral_Ioi 0 (power_kernel_integrable beta hb) he
  rw [power_kernel_integral] at hi
  apply le_of_tendsto (hs.sub hi).abs
  exact Eventually.of_forall (fun m => finite_power_mesh_bound beta hb N m hN)
