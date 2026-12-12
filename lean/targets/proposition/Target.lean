import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℝ), 0 < n → (∀ i, 0 < lam i) →
    ∀ (t r : ℝ), -2 ≤ t → t ≤ 0 → 0 ≤ r → r ≤ 1 →
      let A : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        Real.rpow (lam i ^ 2 + t * lam i * lam j + lam j ^ 2) r
      ∀ c : Fin n → ℝ, Finset.univ.sum c = 0 →
        Finset.univ.sum (fun i =>
          Finset.univ.sum (fun j => c i * A i j * c j)) ≤ 0
