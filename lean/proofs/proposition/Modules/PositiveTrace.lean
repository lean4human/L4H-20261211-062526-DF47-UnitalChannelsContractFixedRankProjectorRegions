import TraceDual

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}

theorem trace_mul_positiveROC (A B : MatROC d) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0≤(A*B).trace := by
  obtain ⟨Q,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change 0≤(A*(Qᴴ*Q)).trace
  have eq : (A*(Qᴴ*Q)).trace=(Q*A*Qᴴ).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_comm,←Matrix.mul_assoc]
  rw [eq]
  exact (hA.mul_mul_conjTranspose_same Q).trace_nonneg

theorem trace_rankoneROC (E : MatROC d) (v : Fin d→ℂ) :
    (E*Matrix.vecMulVec v (star v)).trace=star v ⬝ᵥ (E*ᵥv) := by
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.vecMulVec,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem hermitian_from_real_quadraticROC (E : MatROC d)
    (h : ∀ v : Fin d→ℂ, (star v ⬝ᵥ (E*ᵥv)).im=0) : E.IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  by_cases hij : i=j
  · subst j
    have e := h (Pi.single i 1)
    simp [dotProduct,Matrix.mulVec,Pi.single_apply] at e
    apply Complex.ext <;> simp [e]
  · have hi := h (Pi.single i 1)
    have hj := h (Pi.single j 1)
    simp [dotProduct,Matrix.mulVec,Pi.single_apply] at hi hj
    have h1 := h (Pi.single i 1+Pi.single j 1)
    have h2 := h (Pi.single i 1+Pi.single j Complex.I)
    simp [dotProduct,Matrix.mulVec,Pi.single_apply,add_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,hij,Ne.symm hij,Complex.mul_im,Complex.mul_re,hi,hj] at h1 h2
    simp [apply_ite] at h2
    apply Complex.ext
    · simp only [Complex.star_def,Complex.conj_re]
      linarith
    · simp only [Complex.star_def,Complex.conj_im]
      linarith

theorem psd_from_trace_functionalROC (E : MatROC d)
    (h : ∀ A : MatROC d, A.PosSemidef → 0≤(E*A).trace) : E.PosSemidef := by
  have hq (v : Fin d→ℂ) : 0 ≤ star v ⬝ᵥ (E *ᵥ v) := by
    rw [←trace_rankoneROC E v]
    exact h _ (Matrix.posSemidef_vecMulVec_self_star v)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨hermitian_from_real_quadraticROC E (fun v=>(Complex.nonneg_iff.mp (hq v)).2.symm),hq⟩
