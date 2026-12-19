import PositiveTrace

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}

theorem projection_psdROC (Q : MatROC d) (hH : Q.IsHermitian) (hI : Q*Q=Q) : Q.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Q
  rwa [hH.eq,hI] at h

theorem projection_complement_psdROC (Q : MatROC d) (hH : Q.IsHermitian) (hI : Q*Q=Q) :
    (1-Q).PosSemidef := by
  apply projection_psdROC
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hH.eq]
  · calc
      (1-Q)*(1-Q)=1-Q-Q+Q*Q := by noncomm_ring
      _=1-Q := by rw [hI]; abel

theorem dual_effectROC (Φ : MatROC d→ₗ[ℂ] MatROC d)
    (hPos : ∀ A, A.PosSemidef→(Φ A).PosSemidef)
    (hTrace : ∀ A, (Φ A).trace=A.trace) (hUnital : Φ 1=1)
    (Q : MatROC d) (hH : Q.IsHermitian) (hI : Q*Q=Q) :
    ∃ E : MatROC d, E.PosSemidef ∧ (1-E).PosSemidef ∧ E.trace=Q.trace ∧
      ∀ A, (E*A).trace=(Q*Φ A).trace := by
  let f : MatROC d→ₗ[ℂ] ℂ :=
    { toFun := fun A=>(Q*Φ A).trace
      map_add' := by intro a b; rw [map_add,Matrix.mul_add,Matrix.trace_add]
      map_smul' := by
        intro r a
        rw [map_smul,Matrix.mul_smul,Matrix.trace_smul]
        rfl }
  let E := traceDualROC f
  have hp (A : MatROC d) : (E*A).trace=(Q*Φ A).trace := traceDual_pairROC f A
  refine ⟨E,?_,?_,?_,hp⟩
  · apply psd_from_trace_functionalROC
    intro A hA
    rw [hp]
    exact trace_mul_positiveROC _ _ (projection_psdROC Q hH hI) (hPos A hA)
  · apply psd_from_trace_functionalROC
    intro A hA
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,hp,←hTrace A]
    have hEq : (Φ A).trace-(Q*Φ A).trace=((1-Q)*Φ A).trace := by simp [Matrix.sub_mul,Matrix.trace_sub]
    rw [hEq]
    exact trace_mul_positiveROC _ _ (projection_complement_psdROC Q hH hI) (hPos A hA)
  · have h := hp 1
    simpa [hUnital] using h
