-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Analytic.Hunter.NCHunterPositivity

open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro n d hn hd
  let rows := Fin n → Fin (d + 1)
  let rowIndex : rows ≃ Fin (Fintype.card rows) := Fintype.equivFin rows
  let degree (w : Fin d → Fin n) := (GVHunter.wordDegree w).val
  let shift : Fin n → ℕ := fun _ => 0
  let denominator : ℝ := Nat.factorial (2 * d)
  let entry (k : rows) (w : Fin d → Fin n) : ℝ :=
    Real.sqrt (GVHunter.factorialWeight shift k / denominator) *
      GVHunter.factorialFeature shift (degree w) k
  let S : Matrix (Fin (Fintype.card rows)) (Fin d → Fin n) ℝ :=
    fun k w => entry (rowIndex.symm k) w
  have denominator_nonneg : 0 ≤ denominator := Nat.cast_nonneg _
  refine ⟨Fintype.card rows, S, ?_, ?_⟩
  · intro k w
    change 0 ≤ Real.sqrt _ * _
    apply mul_nonneg (Real.sqrt_nonneg _)
    unfold GVHunter.factorialFeature
    exact Finset.prod_nonneg (fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    change (∑ k : Fin (Fintype.card rows),
      entry (rowIndex.symm k) u * entry (rowIndex.symm k) v) = _
    calc
      _ = ∑ k : rows, entry k u * entry k v :=
        rowIndex.symm.sum_comp (fun k : rows => entry k u * entry k v)
      _ = ∑ k : rows,
          (GVHunter.factorialWeight shift k * GVHunter.factorialFeature shift (degree u) k *
            GVHunter.factorialFeature shift (degree v) k) / denominator := by
        apply Finset.sum_congr rfl
        intro k _
        have weight_nonneg : 0 ≤ GVHunter.factorialWeight shift k / denominator :=
          div_nonneg (GVHunter.factorial_weight_pos shift k).le denominator_nonneg
        dsimp only [entry]
        calc
          _ = (Real.sqrt (GVHunter.factorialWeight shift k / denominator)) ^ 2 *
                GVHunter.factorialFeature shift (degree u) k *
                GVHunter.factorialFeature shift (degree v) k := by ring
          _ = _ := by rw [Real.sq_sqrt weight_nonneg] <;> ring
      _ = GVHunter.factorialMoment shift (degree u) (degree v) / denominator := by
        simp only [GVHunter.factorial_moment_gram, Finset.sum_div]
      _ = _ := by
        change GVHunter.factorialMoment shift (degree u) (degree v) / denominator =
          _ / denominator
        apply congrArg (fun x : ℝ => x / denominator)
        unfold GVHunter.factorialMoment
        refine Finset.prod_congr ?_ ?_
        · ext i
          simp only [Finset.mem_univ]
        · intro i _
          simp only [degree, GVHunter.wordDegree, shift, Nat.add_zero,
            D5.S3.Quantum.Entanglement.OccupancyWordSectors.occupation] <;>
            exact congrArg
              (fun decEq : DecidableEq (Fin n) =>
                (Nat.factorial
                  (@Multiset.count (Fin n) decEq i (List.ofFn u) +
                    @Multiset.count (Fin n) decEq i (List.ofFn v)) : ℝ))
              (Subsingleton.elim _ _)
