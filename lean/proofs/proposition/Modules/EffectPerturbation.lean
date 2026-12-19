import SmallPerturbation

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset Unitary

variable {d : ℕ}

theorem unitary_conjugation_traceROC (U : unitary (MatROC d)) (A : MatROC d) :
    ((U : MatROC d)*A*(U : MatROC d)ᴴ).trace=A.trace := by
  rw [Matrix.trace_mul_cycle,←Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self,Matrix.one_mul]

theorem unitary_conjugation_injectiveROC (U : unitary (MatROC d)) :
    Function.Injective (fun A : MatROC d=>(U : MatROC d)*A*(U : MatROC d)ᴴ) := by
  intro A B h
  exact (conjStarAlgAut ℂ _ U).injective h

noncomputable def pullRateROC (U : unitary (MatROC d)) (R : MatROC d) : MatROC d→ₗ[ℝ] ℝ where
  toFun A := rateROC R ((U : MatROC d)*A*(U : MatROC d)ᴴ)
  map_add' A B := by simp [rateROC,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  map_smul' t A := by simp [rateROC,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul]

theorem effect_has_nonzero_perturbationROC (R S E : MatROC d) (k : ℕ) (a b : ℝ)
    (hE : E∈feasibleEffectsROC R S k a b)
    (hNot : E*E≠E) :
    ∃ V : MatROC d, V≠0 ∧
      E+V∈feasibleEffectsROC R S k a b ∧ E-V∈feasibleEffectsROC R S k a b := by
  classical
  obtain ⟨h0,h1,htr,hR,hS⟩ := hE
  have hp := Matrix.nonneg_iff_posSemidef.mp h0
  let U := hp.isHermitian.eigenvectorUnitary
  let v := hp.isHermitian.eigenvalues
  let D : MatROC d := Matrix.diagonal (fun i=>(v i:ℂ))
  let C (A : MatROC d) : MatROC d := (U : MatROC d)*A*(U : MatROC d)ᴴ
  have Ceq : C D=E := by
    simpa [C,D,U,v,Function.comp_def,Matrix.star_eq_conjTranspose] using hp.isHermitian.spectral_theorem.symm
  have C_one : C 1=1 := by simp [C,←Matrix.star_eq_conjTranspose,Unitary.coe_mul_star_self]
  have Cadd (A B : MatROC d) : C (A+B)=C A+C B := by simp [C,Matrix.mul_add,Matrix.add_mul]
  have Csub (A B : MatROC d) : C (A-B)=C A-C B := by simp [C,Matrix.mul_sub,Matrix.sub_mul]
  have Csmul (t : ℝ) (A : MatROC d) : C (t • A)=t • C A := by simp [C,Matrix.mul_smul,Matrix.smul_mul]
  have Cpos (A : MatROC d) (h : A.PosSemidef) : (C A).PosSemidef :=
    h.mul_mul_conjTranspose_same _
  have diag : (U : MatROC d)ᴴ*E*(U : MatROC d)=D := by
    simpa [D,U,v,Function.comp_def,Matrix.star_eq_conjTranspose] using hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hv (i : Fin d) : 0≤v i ∧ v i≤1 := by
    refine ⟨hp.eigenvalues_nonneg i,?_⟩
    have ep : (1-E).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
    have ep' := ep.conjTranspose_mul_mul_same (U : MatROC d)
    have eq : (U : MatROC d)ᴴ*(1-E)*(U : MatROC d)=Matrix.diagonal (fun i=>((1-v i:ℝ):ℂ)) := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,←Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self]
      rw [Matrix.star_eq_conjTranspose,diag]
      ext a b
      by_cases h : a=b <;> simp [D,h]
    rw [eq] at ep'
    have h := (Matrix.posSemidef_diagonal_iff.mp ep') i
    exact sub_nonneg.mp (by exact_mod_cast h)
  have vsum : (∑ i, v i)=(k:ℝ) := by
    have ee := hp.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at ee
    have hr := congrArg Complex.re ee.symm
    simpa [Complex.re_sum,v] using hr
  obtain ⟨i,j,hij,hi0,hi1,hj0,hj1⟩ :=
    two_fractionalROC v hv k vsum (nonprojection_fractionalROC E hp h1 hNot)
  obtain ⟨c,hc,hf,hg⟩ := two_rates_kernelROC (pullRateROC U R) (pullRateROC U S) i j
  let H := pairHROC i j c
  have Hne : H≠0 := pairH_nonzeroROC i j hij c hc
  let e := min (min (v i) (v j)) (min (1-v i) (1-v j))
  have epos : 0<e := by dsimp [e]; exact lt_min (lt_min hi0 hj0) (lt_min (sub_pos.mpr hi1) (sub_pos.mpr hj1))
  have esl : e≤v i ∧ e≤v j ∧ e≤1-v i ∧ e≤1-v j := by
    dsimp [e]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨t,ht,hplus,hminus⟩ := compressed_perturbation_positiveROC (pairProjROC i j) H
    (pairProj_hermitianROC i j) (pairProj_idemROC i j) (pairH_hermitianROC i j c)
    (pairH_compressROC i j c) e epos
  obtain ⟨sl1,sl2⟩ := diag_slackROC v hv i j e esl
  have hDp : (D+t • H).PosSemidef := by
    have h := sl1.add hplus
    change (D-e • pairProjROC i j+(e • pairProjROC i j+t • H)).PosSemidef at h
    convert h using 1 <;> abel
  have hDm : (D-t • H).PosSemidef := by
    have h := sl1.add hminus
    change (D-e • pairProjROC i j+(e • pairProjROC i j-t • H)).PosSemidef at h
    convert h using 1 <;> abel
  have hCp : (1-(D+t • H)).PosSemidef := by
    have h := sl2.add hminus
    change (1-D-e • pairProjROC i j+(e • pairProjROC i j-t • H)).PosSemidef at h
    convert h using 1 <;> abel
  have hCm : (1-(D-t • H)).PosSemidef := by
    have h := sl2.add hplus
    change (1-D-e • pairProjROC i j+(e • pairProjROC i j+t • H)).PosSemidef at h
    convert h using 1 <;> abel
  let V := C (t • H)
  have Vne : V≠0 := by
    intro ev
    have h : C (t • H)=C 0 := by simpa [C,V] using ev
    have hz := unitary_conjugation_injectiveROC U h
    exact Hne ((smul_eq_zero.mp hz).resolve_left (ne_of_gt ht))
  have Vtr : V.trace=0 := by
    unfold V C
    rw [unitary_conjugation_traceROC,Matrix.trace_smul,pairH_traceROC i j hij c,smul_zero]
  have VR : rateROC R V=0 := by
    change pullRateROC U R (t • H)=0
    rw [map_smul]
    change t • pullRateROC U R (pairHROC i j c)=0
    rw [hf,smul_zero]
  have VS : rateROC S V=0 := by
    change pullRateROC U S (t • H)=0
    rw [map_smul]
    change t • pullRateROC U S (pairHROC i j c)=0
    rw [hg,smul_zero]
  have p1 := Cpos _ hDp
  have p2 := Cpos _ hDm
  have p3 := Cpos _ hCp
  have p4 := Cpos _ hCm
  rw [Cadd,Ceq] at p1
  rw [Csub,Ceq] at p2
  rw [Csub,C_one,Cadd,Ceq] at p3
  rw [Csub,C_one,Csub,Ceq] at p4
  refine ⟨V,Vne,?_,?_⟩
  · exact ⟨p1.nonneg,sub_nonneg.mp p3.nonneg,
      by rw [Matrix.trace_add,htr,Vtr,add_zero],
      by rw [show rateROC R (E+V)=rateROC R E+rateROC R V by simp [rateROC,Matrix.add_mul,Matrix.trace_add],hR,VR,add_zero],
      by rw [show rateROC S (E+V)=rateROC S E+rateROC S V by simp [rateROC,Matrix.add_mul,Matrix.trace_add],hS,VS,add_zero]⟩
  · exact ⟨p2.nonneg,sub_nonneg.mp p4.nonneg,
      by rw [Matrix.trace_sub,htr,Vtr,sub_zero],
      by rw [show rateROC R (E-V)=rateROC R E-rateROC R V by simp [rateROC,Matrix.sub_mul,Matrix.trace_sub],hR,VR,sub_zero],
      by rw [show rateROC S (E-V)=rateROC S E-rateROC S V by simp [rateROC,Matrix.sub_mul,Matrix.trace_sub],hS,VS,sub_zero]⟩
