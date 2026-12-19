import EffectCompactness

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset Unitary

variable {d : ℕ}

/-- An integer sum of numbers in [0,1] cannot have exactly one strictly
fractional summand. -/
theorem two_fractionalROC (v : Fin d→ℝ) (h : ∀ i, 0≤v i ∧ v i≤1)
    (k : ℕ) (hsum : (∑ i, v i)=(k:ℝ))
    (hfrac : ∃ i, 0<v i ∧ v i<1) :
    ∃ i j, i≠j ∧ 0<v i ∧ v i<1 ∧ 0<v j ∧ v j<1 := by
  classical
  obtain ⟨i,hi0,hi1⟩ := hfrac
  by_contra! hn
  have endpoints (j : Fin d) (hj : j≠i) : v j=0 ∨ v j=1 := by
    by_contra! he
    have j0 : 0<v j := lt_of_le_of_ne (h j).1 he.1.symm
    have j1 : v j<1 := lt_of_le_of_ne (h j).2 he.2
    exact (not_le_of_gt j1) (hn i j hj.symm hi0 hi1 j0)
  let W := (Finset.univ.erase i).filter (fun j=>v j=1)
  have eq : (∑ j ∈ Finset.univ.erase i, v j)=(W.card:ℝ) := by
    have eq' : (∑ j ∈ Finset.univ.erase i, v j)=
        ∑ j ∈ Finset.univ.erase i, if v j=1 then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rcases endpoints j (Finset.mem_erase.mp hj).1 with e|e <;> simp [e]
    rw [eq',←Finset.sum_filter]
    simp [W]
  have es := Finset.sum_erase_add (s:=Finset.univ) (f:=v) (Finset.mem_univ i)
  rw [eq,hsum] at es
  have hlow : (W.card:ℝ)<(k:ℝ) := by linarith
  have hhigh : (k:ℝ)<(W.card:ℝ)+1 := by linarith
  have hnat : W.card<k := by exact_mod_cast hlow
  have hnat' : k<W.card+1 := by exact_mod_cast hhigh
  omega

/-- At least one eigenvalue of an effect is fractional unless it is a projection. -/
theorem nonprojection_fractionalROC (E : MatROC d) (hp : E.PosSemidef)
    (h1 : E≤1) (hne : E*E≠E) :
    ∃ i, 0<hp.isHermitian.eigenvalues i ∧ hp.isHermitian.eigenvalues i<1 := by
  classical
  let U := hp.isHermitian.eigenvectorUnitary
  let v := hp.isHermitian.eigenvalues
  have diag : (U : MatROC d)ᴴ*E*(U : MatROC d)=Matrix.diagonal (fun i=>(v i:ℂ)) := by
    have he := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, U, v] using he
  have le1 (i : Fin d) : v i≤1 := by
    have ep : (1-E).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
    have hpos := ep.conjTranspose_mul_mul_same (U : MatROC d)
    have eq : (U : MatROC d)ᴴ*(1-E)*(U : MatROC d)=Matrix.diagonal (fun i=>((1-v i:ℝ):ℂ)) := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,←Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self]
      rw [Matrix.star_eq_conjTranspose,diag]
      ext a b
      by_cases h : a=b <;> simp [h,Matrix.one_apply]
    rw [eq] at hpos
    have h := (Matrix.posSemidef_diagonal_iff.mp hpos) i
    exact sub_nonneg.mp (by exact_mod_cast h)
  by_contra! h
  have binary (i : Fin d) : v i=0 ∨ v i=1 := by
    have hp := hp.eigenvalues_nonneg i
    rcases eq_or_lt_of_le hp with e|e
    · exact Or.inl e.symm
    · exact Or.inr (le_antisymm (le1 i) (h i e))
  apply hne
  have ed : E=conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i=>(v i:ℂ))) :=
    hp.isHermitian.spectral_theorem
  rw [ed,←map_mul]
  congr 1
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rcases binary i with e|e <;> simp [e]
