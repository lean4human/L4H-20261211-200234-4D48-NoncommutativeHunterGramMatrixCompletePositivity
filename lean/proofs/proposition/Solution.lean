import Target

private theorem choose_sum (a b : ℕ) :
    (∑ k ∈ Finset.range (a + 1), a.choose k * b.choose k) =
      (a + b).choose a := by
  have hv := Nat.add_choose_eq b a a
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  calc
    (∑ k ∈ Finset.range (a + 1), a.choose k * b.choose k) =
        ∑ k ∈ Finset.range (a + 1), b.choose k * a.choose (a - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Nat.choose_symm hka]
          ring
    _ = (b + a).choose a := hv.symm
    _ = (a + b).choose a := by rw [add_comm]

private theorem factorial_choose_sum (a b : ℕ) :
    (∑ k ∈ Finset.range (a + 1),
      (a.factorial * a.choose k) * (b.factorial * b.choose k)) = (a + b).factorial := by
  calc
    (∑ k ∈ Finset.range (a + 1),
      (a.factorial * a.choose k) * (b.factorial * b.choose k)) =
        a.factorial * b.factorial *
          (∑ k ∈ Finset.range (a + 1), a.choose k * b.choose k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = a.factorial * b.factorial * (a + b).choose a := by rw [choose_sum]
    _ = (a + b).factorial := by
      simpa [Nat.add_comm, mul_comm, mul_left_comm, mul_assoc] using
        (Nat.add_choose_mul_factorial_mul_factorial b a)

private theorem fin_factorial_sum (d a b : ℕ) (ha : a ≤ d) :
    (∑ k : Fin (d + 1),
      ((a.factorial * a.choose k : ℕ) : ℝ) *
        ((b.factorial * b.choose k : ℕ) : ℝ)) =
      ((a + b).factorial : ℝ) := by
  have hfin :
      (∑ k : Fin (d + 1),
        ((a.factorial * a.choose k : ℕ) : ℝ) *
          ((b.factorial * b.choose k : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (d + 1),
          ((a.factorial * a.choose k : ℕ) : ℝ) *
            ((b.factorial * b.choose k : ℕ) : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ((a.factorial * a.choose k : ℕ) : ℝ) *
        ((b.factorial * b.choose k : ℕ) : ℝ)) (d + 1)
  rw [hfin]
  have hsub : Finset.range (a + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (by omega)
  have hzero : ∀ k ∈ Finset.range (d + 1), k ∉ Finset.range (a + 1) →
      ((a.factorial * a.choose k : ℕ) : ℝ) *
        ((b.factorial * b.choose k : ℕ) : ℝ) = 0 := by
    intro k hk hk'
    have hlt : a < k := by
      have hnot : ¬ k < a + 1 := by simpa using hk'
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  calc
    (∑ k ∈ Finset.range (d + 1),
      ((a.factorial * a.choose k : ℕ) : ℝ) *
        ((b.factorial * b.choose k : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (a + 1),
          ((a.factorial * a.choose k : ℕ) : ℝ) *
            ((b.factorial * b.choose k : ℕ) : ℝ) :=
              (Finset.sum_subset hsub hzero).symm
    _ = ((a + b).factorial : ℝ) := by exact_mod_cast (factorial_choose_sum a b)

theorem wishpool_solution : wishpool_target_prop := by
  intro n d hn hd
  let multiplicity (w : Fin d → Fin n) (i : Fin n) : ℕ :=
    Multiset.count i (List.ofFn w : Multiset (Fin n))
  let gram : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ := fun u v =>
    (∏ i : Fin n, ((multiplicity u i + multiplicity v i).factorial : ℝ)) /
      ((2 * d).factorial : ℝ)
  change ∃ (r : ℕ) (S : Matrix (Fin r) (Fin d → Fin n) ℝ),
    (∀ k w, 0 ≤ S k w) ∧ S.transpose * S = gram
  let K := Fin n → Fin (d + 1)
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let D : ℝ := ((2 * d).factorial : ℝ)
  let c : ℝ := (Real.sqrt D)⁻¹
  let A (k : K) (w : Fin d → Fin n) : ℝ :=
    ∏ i : Fin n, ((multiplicity w i).factorial *
      (multiplicity w i).choose (k i) : ℕ)
  let S : Matrix (Fin (Fintype.card K)) (Fin d → Fin n) ℝ :=
    fun k w => c * A (e k) w
  have hmult (w : Fin d → Fin n) (i : Fin n) : multiplicity w i ≤ d := by
    dsimp [multiplicity]
    simpa using (Multiset.count_le_card i (List.ofFn w : Multiset (Fin n)))
  have hA (u v : Fin d → Fin n) :
      (∑ k : K, A k u * A k v) =
        ∏ i : Fin n, ((multiplicity u i + multiplicity v i).factorial : ℝ) := by
    calc
      (∑ k : K, A k u * A k v) =
          ∑ k : K, ∏ i : Fin n,
            (((multiplicity u i).factorial * (multiplicity u i).choose (k i) : ℕ) : ℝ) *
              (((multiplicity v i).factorial * (multiplicity v i).choose (k i) : ℕ) : ℝ) := by
                simp only [A, Finset.prod_mul_distrib]
      _ = ∏ i : Fin n, ∑ j : Fin (d + 1),
            (((multiplicity u i).factorial * (multiplicity u i).choose j : ℕ) : ℝ) *
              (((multiplicity v i).factorial * (multiplicity v i).choose j : ℕ) : ℝ) := by
                exact (Fintype.prod_sum (fun i (j : Fin (d + 1)) =>
                  (((multiplicity u i).factorial * (multiplicity u i).choose j : ℕ) : ℝ) *
                    (((multiplicity v i).factorial * (multiplicity v i).choose j : ℕ) : ℝ))).symm
      _ = ∏ i : Fin n, ((multiplicity u i + multiplicity v i).factorial : ℝ) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact fin_factorial_sum d (multiplicity u i) (multiplicity v i) (hmult u i)
  have hD : 0 < D := by dsimp [D]; positivity
  have hc : c * c = 1 / D := by
    calc
      c * c = (Real.sqrt D * Real.sqrt D)⁻¹ := by simp [c, mul_inv_rev]
      _ = D⁻¹ := by rw [← pow_two, Real.sq_sqrt hD.le]
      _ = 1 / D := by simp
  refine ⟨Fintype.card K, S, ?_, ?_⟩
  · intro k w
    dsimp [S, c, A]
    positivity
  · ext u v
    change (∑ k : Fin (Fintype.card K), S k u * S k v) = gram u v
    calc
      (∑ k : Fin (Fintype.card K), S k u * S k v) =
          (c * c) * ∑ k : Fin (Fintype.card K), A (e k) u * A (e k) v := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            dsimp [S]
            ring
      _ = (c * c) * ∑ k : K, A k u * A k v := by
            exact congrArg ((c * c) * ·) (e.sum_comp (fun k => A k u * A k v))
      _ = (∏ i : Fin n, ((multiplicity u i + multiplicity v i).factorial : ℝ)) / D := by
            rw [hA u v, hc]
            simp [div_eq_mul_inv, mul_comm]
      _ = gram u v := by rfl
