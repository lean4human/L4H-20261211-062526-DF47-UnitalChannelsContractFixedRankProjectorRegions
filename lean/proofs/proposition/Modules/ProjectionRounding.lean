import EffectPerturbation

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset

variable {d : ℕ}

theorem squareMass_parallelogramROC (E V : MatROC d) :
    squareMassROC (E+V)+squareMassROC (E-V)=2*(squareMassROC E+squareMassROC V) := by
  unfold squareMassROC
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

theorem squareMass_posROC (V : MatROC d) (hV : V≠0) : 0<squareMassROC V := by
  classical
  have h : ∃ i j, V i j≠0 := by
    by_contra! hn
    apply hV
    ext i j
    exact hn i j
  obtain ⟨i,j,hij⟩ := h
  have pos : 0<‖V i j‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
  have ub : ‖V i j‖^2 ≤ squareMassROC V := by
    unfold squareMassROC
    calc
      ‖V i j‖^2 ≤ ∑ r : Fin d, ‖V i r‖^2 := Finset.single_le_sum (fun r _=>sq_nonneg ‖V i r‖) (Finset.mem_univ j)
      _ ≤ ∑ s : Fin d, ∑ r : Fin d, ‖V s r‖^2 :=
        Finset.single_le_sum (fun s _=>Finset.sum_nonneg (fun r _=>sq_nonneg ‖V s r‖)) (Finset.mem_univ i)
  exact pos.trans_le ub

theorem project_effectROC (R S E : MatROC d) (k : ℕ)
    (h0 : 0≤E) (h1 : E≤1) (htrace : E.trace=(k:ℂ)) :
    ∃ P : MatROC d, P.IsHermitian ∧ P*P=P ∧ P.trace=(k:ℂ) ∧
      rateROC R P=rateROC R E ∧ rateROC S P=rateROC S E := by
  have hfeas : E∈feasibleEffectsROC R S k (rateROC R E) (rateROC S E) :=
    ⟨h0,h1,htrace,rfl,rfl⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_effectROC R S k (rateROC R E) (rateROC S E) ⟨E,hfeas⟩
  have proj : P*P=P := by
    by_contra hne
    obtain ⟨V,hV,hp,hm⟩ := effect_has_nonzero_perturbationROC R S P k
      (rateROC R E) (rateROC S E) hP hne
    have h1 := hmax _ hp
    have h2 := hmax _ hm
    have eq := squareMass_parallelogramROC P V
    have pos := squareMass_posROC V hV
    linarith
  exact ⟨P,(Matrix.nonneg_iff_posSemidef.mp hP.1).isHermitian,proj,hP.2.2.1,hP.2.2.2.1,hP.2.2.2.2⟩
