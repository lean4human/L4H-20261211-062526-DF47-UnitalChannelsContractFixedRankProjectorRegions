import Target

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

abbrev MatROC (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d : ℕ}

/-- Trace-pairing representation of a complex-linear functional on matrices. -/
noncomputable def traceDualROC (f : MatROC d→ₗ[ℂ] ℂ) : MatROC d :=
  Matrix.of (fun i j=>f (Matrix.single j i 1))

theorem traceDual_pairROC (f : MatROC d→ₗ[ℂ] ℂ) (A : MatROC d) :
    ((traceDualROC f)*A).trace=f A := by
  classical
  have eq : A=∑ i : Fin d, ∑ j : Fin d, A i j • Matrix.single i j (1:ℂ) := by
    ext i j
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and,eq_comm]
  conv_rhs => rw [eq]
  simp only [map_sum,map_smul,smul_eq_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    traceDualROC,Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem traceDual_uniqueROC (A B : MatROC d)
    (h : ∀ R : MatROC d, (A*R).trace=(B*R).trace) : A=B := by
  ext i j
  have e := h (Matrix.single j i 1)
  simpa [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.single_apply,ite_and,eq_comm] using e
