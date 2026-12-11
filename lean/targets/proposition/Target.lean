import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 0 < d →
    let M := Matrix (Fin d) (Fin d) ℂ
    let isPositive {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
      Matrix.conjTranspose A = A ∧
        ∀ v : ι → ℂ,
          0 ≤ Complex.re (Finset.sum Finset.univ (fun i => star (v i) * (Matrix.mulVec A v) i))
    let isDensity (ρ : M) : Prop :=
      isPositive ρ ∧ Matrix.trace ρ = 1
    let isProjectionOfRank (k : ℕ) (P : M) : Prop :=
      Matrix.conjTranspose P = P ∧ P * P = P ∧ Matrix.trace P = (k : ℂ)
    let isCompletelyPositive (Φ : M →ₗ[ℂ] M) : Prop :=
      ∀ (m : ℕ) (A : Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ),
        isPositive A →
          let amplified : Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ :=
            fun i j => Φ (fun s t => A (i.1, s) (j.1, t)) i.2 j.2
          isPositive amplified
    let coordinate (P ρ : M) : ℝ :=
      Complex.re (Matrix.trace (P * ρ))
    ∀ (ρN ρP : M) (Φ : M →ₗ[ℂ] M),
      isDensity ρN → isDensity ρP → isCompletelyPositive Φ →
      (∀ A : M, Matrix.trace (Φ A) = Matrix.trace A) → Φ 1 = 1 →
      ∀ (k : ℕ), k ≤ d → ∀ Q : M, isProjectionOfRank k Q →
        ∃ P : M, isProjectionOfRank k P ∧
          coordinate P ρN = coordinate Q (Φ ρN) ∧
          coordinate P ρP = coordinate Q (Φ ρP)
