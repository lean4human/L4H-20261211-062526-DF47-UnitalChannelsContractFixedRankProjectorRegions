import PairPerturbation

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset

variable {d : ℕ}

noncomputable def pairProjROC (i j : Fin d) : MatROC d :=
  Matrix.diagonal (fun r=>if r=i ∨ r=j then 1 else 0)

theorem pairProj_hermitianROC (i j : Fin d) : (pairProjROC i j).IsHermitian := by
  rw [pairProjROC,Matrix.isHermitian_diagonal_iff]
  intro r
  split <;> simp

theorem pairProj_idemROC (i j : Fin d) :
    pairProjROC i j*pairProjROC i j=pairProjROC i j := by
  rw [pairProjROC,Matrix.diagonal_mul_diagonal]
  congr 1
  funext r
  split <;> simp

theorem pairH_compressROC (i j : Fin d) (c : Fin 3→ℝ) :
    pairProjROC i j*pairHROC i j c*pairProjROC i j=pairHROC i j c := by
  ext r s
  simp only [pairProjROC,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hr : r=i ∨ r=j
  · by_cases hs : s=i ∨ s=j
    · simp [hr,hs]
    · push_neg at hs
      simp [hr,not_or.mpr hs,pairH_zero_outsideROC i j r s c (Or.inr hs)]
  · push_neg at hr
    simp [not_or.mpr hr,pairH_zero_outsideROC i j r s c (Or.inl hr)]

theorem diag_slackROC (v : Fin d→ℝ) (h : ∀ r, 0≤v r ∧ v r≤1)
    (i j : Fin d) (e : ℝ)
    (he : e≤v i ∧ e≤v j ∧ e≤1-v i ∧ e≤1-v j) :
    (Matrix.diagonal (fun r=>(v r:ℂ)) - e • pairProjROC i j).PosSemidef ∧
      (1-Matrix.diagonal (fun r=>(v r:ℂ)) - e • pairProjROC i j).PosSemidef := by
  have eq1 : (Matrix.diagonal (fun r=>(v r:ℂ)) - e • pairProjROC i j : MatROC d) =
      Matrix.diagonal (fun r=>((v r - if r=i∨r=j then e else 0:ℝ):ℂ)) := by
    ext a b
    by_cases h : a=b
    · subst b; by_cases hh : a=i∨a=j <;> simp [pairProjROC,hh,Complex.real_smul]
    · simp [pairProjROC,h,Complex.real_smul]
  have eq2 : (1-Matrix.diagonal (fun r=>(v r:ℂ)) - e • pairProjROC i j : MatROC d) =
      Matrix.diagonal (fun r=>((1-v r - if r=i∨r=j then e else 0:ℝ):ℂ)) := by
    ext a b
    by_cases h : a=b
    · subst b; by_cases hh : a=i∨a=j <;> simp [pairProjROC,hh,Complex.real_smul]
    · simp [pairProjROC,h,Complex.real_smul,Matrix.one_apply]
  rw [eq1,eq2,Matrix.posSemidef_diagonal_iff,Matrix.posSemidef_diagonal_iff]
  constructor
  · intro r
    apply Complex.nonneg_iff.mpr
    refine ⟨?_,by simp⟩
    simp only [Complex.ofReal_re]
    by_cases hh : r=i∨r=j
    · rw [if_pos hh]
      rcases hh with rfl|rfl <;> linarith
    · simpa [hh] using (h r).1
  · intro r
    apply Complex.nonneg_iff.mpr
    refine ⟨?_,by simp⟩
    simp only [Complex.ofReal_re]
    by_cases hh : r=i∨r=j
    · rw [if_pos hh]
      rcases hh with rfl|rfl <;> linarith
    · simpa [hh] using sub_nonneg.mpr (h r).2

theorem compressed_perturbation_positiveROC (P H : MatROC d)
    (hP : P.IsHermitian) (hPi : P*P=P) (hH : H.IsHermitian) (hComp : P*H*P=H)
    (e : ℝ) (he : 0<e) :
    ∃ t : ℝ, 0<t ∧ (e • P + t • H).PosSemidef ∧ (e • P - t • H).PosSemidef := by
  let t := e/(‖H‖+1)
  have ht : 0<t := div_pos he (by positivity)
  have hsmall : ‖t • H‖≤e := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    have hn : 0≤‖H‖ := norm_nonneg _
    have hpos : 0<‖H‖+1 := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  have hT : IsSelfAdjoint (t • H) := by
    change IsSelfAdjoint (t • H)
    apply Matrix.isHermitian_iff_isSelfAdjoint.mp
    unfold Matrix.IsHermitian
    simp [Matrix.conjTranspose_smul,hH.eq]
  have map_le : algebraMap ℝ (MatROC d) ‖t • H‖ ≤ algebraMap ℝ (MatROC d) e := by
    rw [←sub_nonneg,←map_sub,Matrix.nonneg_iff_posSemidef,Matrix.algebraMap_eq_diagonal]
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ ((e-‖t • H‖:ℝ):ℂ)
    exact Complex.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hsmall,by simp⟩
  have u : t • H≤algebraMap ℝ (MatROC d) e := by
    exact hT.le_algebraMap_norm_self (t • H) |>.trans map_le
  have v : -(t • H)≤algebraMap ℝ (MatROC d) e := by
    have h := hT.neg.le_algebraMap_norm_self (-(t • H))
    rw [norm_neg] at h
    exact h.trans map_le
  have pos (sign : Bool) : (algebraMap ℝ (MatROC d) e + (if sign then t • H else -(t • H))).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    cases sign
    · simpa [sub_eq_add_neg] using sub_nonneg.mpr u
    · have h := sub_nonneg.mpr v
      simpa [sub_neg_eq_add] using h
  have eq (K : MatROC d) (hK : P*K*P=K) :
      P*(algebraMap ℝ (MatROC d) e+K)*P=e • P+K := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,hPi,hK]
  have hplus := (pos true).conjTranspose_mul_mul_same P
  have hminus := (pos false).conjTranspose_mul_mul_same P
  simp only [ite_true,hP.eq] at hplus
  simp only [Bool.false_eq_true,ite_false,hP.eq] at hminus
  have hcomp : P*(t • H)*P=t • H := by rw [Matrix.mul_smul,Matrix.smul_mul,hComp]
  have hcomp' : P*(-(t • H))*P=-(t • H) := by rw [Matrix.mul_neg,Matrix.neg_mul,hcomp]
  rw [eq (t • H) hcomp] at hplus
  rw [eq (-(t • H)) hcomp'] at hminus
  exact ⟨t,ht,hplus,by simpa [sub_eq_add_neg] using hminus⟩
