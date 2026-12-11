import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d →
    let multiplicity (w : Fin d → Fin n) (i : Fin n) : ℕ :=
      Multiset.count i (List.ofFn w : Multiset (Fin n))
    let gram : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ := fun u v =>
      (Finset.univ.prod fun i : Fin n =>
        (Nat.factorial (multiplicity u i + multiplicity v i) : ℝ)) /
        (Nat.factorial (2 * d) : ℝ)
    ∃ (r : ℕ) (S : Matrix (Fin r) (Fin d → Fin n) ℝ),
      (∀ k w, 0 ≤ S k w) ∧ S.transpose * S = gram
