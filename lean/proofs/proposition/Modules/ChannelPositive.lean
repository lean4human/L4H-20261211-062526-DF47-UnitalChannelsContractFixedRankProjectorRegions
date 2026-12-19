import DualEffect

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}

def sourcePositiveROC {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  A.conjTranspose=A ∧ ∀ v : ι→ℂ, 0≤Complex.re (∑ i, star (v i)*(A*ᵥv) i)

theorem sourcePositive_iffROC {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    sourcePositiveROC A ↔ A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH,h⟩
    refine ⟨hH,?_⟩
    intro v
    have hr := h v
    have hstar : star (star v ⬝ᵥ (A*ᵥv))=star v ⬝ᵥ (A*ᵥv) :=
      (show A.IsHermitian from hH).star_dotProduct_mulVec_comm v v
    have hi := congrArg Complex.im hstar
    simp at hi
    exact Complex.nonneg_iff.mpr ⟨hr,by linarith⟩
  · rintro ⟨hH,h⟩
    exact ⟨hH,fun v=>(Complex.nonneg_iff.mp (h v)).1⟩

def sourceCPROC (Φ : MatROC d→ₗ[ℂ] MatROC d) : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin m×Fin d) (Fin m×Fin d) ℂ),
    sourcePositiveROC A →
      let amplified : Matrix (Fin m×Fin d) (Fin m×Fin d) ℂ :=
        fun i j=>Φ (fun s t=>A (i.1,s) (j.1,t)) i.2 j.2
      sourcePositiveROC amplified

theorem sourceCP_positiveROC (Φ : MatROC d→ₗ[ℂ] MatROC d) (h : sourceCPROC Φ) :
    ∀ A : MatROC d, A.PosSemidef → (Φ A).PosSemidef := by
  intro A hA
  let B : Matrix (Fin 1×Fin d) (Fin 1×Fin d) ℂ := fun i j=>A i.2 j.2
  have hB : sourcePositiveROC B := by
    have hA' := (sourcePositive_iffROC A).mpr hA
    refine ⟨?_,?_⟩
    · ext i j
      have e := congrArg (fun M : MatROC d=>M i.2 j.2) hA'.1
      exact e
    · intro v
      have e := hA'.2 (fun i=>v (0,i))
      simpa [B,Fintype.sum_prod_type,Matrix.mulVec,dotProduct] using e
  have hc := h 1 B hB
  have h' : sourcePositiveROC (Φ A) := by
    refine ⟨?_,?_⟩
    · ext i j
      have e := congrArg (fun M : Matrix (Fin 1×Fin d) (Fin 1×Fin d) ℂ=>M (0,i) (0,j)) hc.1
      exact e
    · intro v
      have e := hc.2 (fun i=>v i.2)
      simpa [B,Fintype.sum_prod_type,Matrix.mulVec,dotProduct] using e
  exact (sourcePositive_iffROC _).mp h'
