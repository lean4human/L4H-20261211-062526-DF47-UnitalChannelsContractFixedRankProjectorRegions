import FractionalEigenvalues

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset

variable {d : ℕ}

/-- A general traceless Hermitian matrix supported on two coordinates. -/
noncomputable def pairHROC (i j : Fin d) (c : Fin 3→ℝ) : MatROC d :=
  Matrix.single i i (c 0 : ℂ) - Matrix.single j j (c 0 : ℂ) +
    Matrix.single i j (c 1 + Complex.I*c 2) +
    Matrix.single j i (c 1 - Complex.I*c 2)

theorem pairH_hermitianROC (i j : Fin d) (c : Fin 3→ℝ) : (pairHROC i j c).IsHermitian := by
  classical
  unfold Matrix.IsHermitian pairHROC
  simp [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_single,sub_eq_add_neg]
  abel

theorem pairH_traceROC (i j : Fin d) (hne : i≠j) (c : Fin 3→ℝ) : (pairHROC i j c).trace=0 := by
  simp only [pairHROC,Matrix.trace_add,Matrix.trace_sub]
  have tr (a b : Fin d) (x : ℂ) : (Matrix.single a b x).trace = if a=b then x else 0 := by
    by_cases h : a=b
    · subst b; simp [Matrix.trace,Matrix.diag,Matrix.single_apply]
    · rw [if_neg h,Matrix.trace]
      apply Finset.sum_eq_zero
      intro r _
      simp [Matrix.diag,Matrix.single_apply]
      exact fun e f=> (h (e.trans f.symm)).elim
  rw [tr,tr,tr,tr]
  simp [hne,Ne.symm hne]

theorem pairH_zero_outsideROC (i j r s : Fin d) (c : Fin 3→ℝ)
    (h : (r≠i ∧ r≠j) ∨ (s≠i ∧ s≠j)) : pairHROC i j c r s=0 := by
  rcases h with ⟨hr,hr'⟩|⟨hs,hs'⟩
  · simp [pairHROC,Matrix.single_apply,Ne.symm hr,Ne.symm hr']
  · simp [pairHROC,Matrix.single_apply,Ne.symm hs,Ne.symm hs']

theorem pairH_nonzeroROC (i j : Fin d) (hne : i≠j) (c : Fin 3→ℝ) (h : ∃ a, c a≠0) :
    pairHROC i j c≠0 := by
  intro he
  have h0 := congrArg (fun M : MatROC d=>M i i) he
  have h12 := congrArg (fun M : MatROC d=>M i j) he
  simp [pairHROC,Matrix.single_apply,hne,Ne.symm hne] at h0 h12
  have h1 := congrArg Complex.re h12
  have h2 := congrArg Complex.im h12
  simp at h1 h2
  obtain ⟨a,ha⟩ := h
  fin_cases a <;> simp_all

theorem pairH_realCombinationROC (i j : Fin d) (c : Fin 3→ℝ) :
    pairHROC i j c = ∑ a : Fin 3, c a • pairHROC i j (Pi.single a 1) := by
  classical
  ext r s
  simp [pairHROC,Matrix.sum_apply,Matrix.single_apply,Fin.sum_univ_three,Pi.single_apply,
    Matrix.smul_apply,Complex.real_smul]
  by_cases hri : i=r <;> by_cases hrj : j=r <;> by_cases hsi : i=s <;> by_cases hsj : j=s <;> simp_all <;> ring

theorem two_rates_kernelROC (f : MatROC d→ₗ[ℝ] ℝ) (g : MatROC d→ₗ[ℝ] ℝ)
    (i j : Fin d) :
    ∃ c : Fin 3→ℝ, (∃ a, c a≠0) ∧ f (pairHROC i j c)=0 ∧ g (pairHROC i j c)=0 := by
  classical
  let v (a : Fin 3) := (f (pairHROC i j (Pi.single a 1)),g (pairHROC i j (Pi.single a 1)))
  have h : ¬LinearIndependent ℝ v := by
    intro h
    have hc := h.fintype_card_le_finrank
    have hd : Module.finrank ℝ (ℝ×ℝ)=2 := by simp
    rw [Fintype.card_fin,hd] at hc
    omega
  obtain ⟨c,hc,hne⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨c,hne,?_,?_⟩
  · have h1 := congrArg Prod.fst hc
    rw [pairH_realCombinationROC,map_sum]
    simpa [v,Prod.fst_sum,Prod.smul_fst,map_smul] using h1
  · have h2 := congrArg Prod.snd hc
    rw [pairH_realCombinationROC,map_sum]
    simpa [v,Prod.snd_sum,Prod.smul_snd,map_smul] using h2
