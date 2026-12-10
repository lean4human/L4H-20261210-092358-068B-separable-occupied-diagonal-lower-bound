import Mathlib

open scoped BigOperators

private def occupiedContains {n : ℕ} (pat : Fin 4 → Fin 4)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin 4 ↪o Fin n, ∀ i j : Fin 4, pat i < pat j ↔ σ (f i) < σ (f j)

private def occupiedHasDirectCut {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < n ∧
    ∀ i j : Fin n, i.val < m → m ≤ j.val → σ i < σ j

private noncomputable def occupiedCount (n : ℕ) (e : ℤ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) //
    ¬occupiedContains (![1, 3, 0, 2]) σ ∧
    ¬occupiedContains (![2, 0, 3, 1]) σ ∧
    ¬occupiedHasDirectCut σ ∧
    ∃ j : Fin n, (j.val : ℤ) - ((σ j).val : ℤ) = e}

private noncomputable def occupiedB : ℝ := Real.sqrt 2 - 1
private noncomputable def occupiedRho : ℝ := occupiedB ^ 2
private noncomputable def occupiedA : ℝ := 1 - occupiedB

private noncomputable def normalizedOccupation (e : ℤ) : ℝ :=
  (2 / occupiedA) *
    (∑' k : ℕ, occupiedRho ^ (k + 1) * (occupiedCount (k + 1) e : ℝ))

def wishpool_target_prop : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ e : ℤ,
    c / (Real.sqrt (2 + (e.natAbs : ℝ)) * Real.log (2 + (e.natAbs : ℝ))) ≤
      normalizedOccupation e
