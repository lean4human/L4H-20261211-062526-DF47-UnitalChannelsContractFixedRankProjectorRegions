import PositiveTrace

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

variable {d : ℕ}

def rateROC (R E : MatROC d) : ℝ := (E*R).trace.re

noncomputable def squareMassROC (E : MatROC d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖E i j‖^2

theorem continuous_rateROC (R : MatROC d) : Continuous (rateROC R) := by
  unfold rateROC
  rw [show (fun E : MatROC d=>(E*R).trace.re) =
    fun E=>∑ i : Fin d, ∑ j : Fin d, (E i j*R j i).re by
      funext E; simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]]
  fun_prop

theorem continuous_squareMassROC : Continuous (squareMassROC (d:=d)) := by
  unfold squareMassROC
  fun_prop

def feasibleEffectsROC (R S : MatROC d) (k : ℕ) (a b : ℝ) : Set (MatROC d) :=
  {E | 0≤E ∧ E≤1 ∧ E.trace=(k:ℂ) ∧ rateROC R E=a ∧ rateROC S E=b}

theorem feasibleEffects_closedROC (R S : MatROC d) (k : ℕ) (a b : ℝ) :
    IsClosed (feasibleEffectsROC R S k a b) := by
  unfold feasibleEffectsROC
  refine (isClosed_le continuous_const continuous_id).inter ?_
  refine (isClosed_le continuous_id continuous_const).inter ?_
  refine (isClosed_eq ?_ continuous_const).inter ?_
  · unfold Matrix.trace
    fun_prop
  · exact (isClosed_eq (continuous_rateROC R) continuous_const).inter
      (isClosed_eq (continuous_rateROC S) continuous_const)

theorem feasibleEffects_compactROC (R S : MatROC d) (k : ℕ) (a b : ℝ) :
    IsCompact (feasibleEffectsROC R S k a b) := by
  have sub : feasibleEffectsROC R S k a b⊆Metric.closedBall 0 1 := by
    intro E he
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg E he.1).mpr he.2.1
  exact (isCompact_closedBall (0 : MatROC d) 1).of_isClosed_subset
    (feasibleEffects_closedROC R S k a b) sub

theorem exists_max_effectROC (R S : MatROC d) (k : ℕ) (a b : ℝ)
    (h : (feasibleEffectsROC R S k a b).Nonempty) :
    ∃ E∈feasibleEffectsROC R S k a b, ∀ F∈feasibleEffectsROC R S k a b,
      squareMassROC F ≤ squareMassROC E := by
  obtain ⟨E,hE,hmax⟩ := (feasibleEffects_compactROC R S k a b).exists_isMaxOn h
    continuous_squareMassROC.continuousOn
  exact ⟨E,hE,hmax⟩
