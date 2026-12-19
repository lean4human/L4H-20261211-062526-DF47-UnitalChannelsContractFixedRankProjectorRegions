import Target
import ProjectionRounding
import ChannelPositive

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  dsimp only
  intro ρN ρP Φ hN hP hCP hTrace hUnital k hk Q hQ
  have hcp : sourceCPROC Φ := hCP
  obtain ⟨E,hE,hEc,hEt,hDual⟩ := dual_effectROC Φ (sourceCP_positiveROC Φ hcp)
    hTrace hUnital Q hQ.1 hQ.2.1
  have h0 := hE.nonneg
  have h1 := sub_nonneg.mp hEc.nonneg
  have ht := hEt.trans hQ.2.2
  obtain ⟨P,hH,hI,hT,hRN,hRP⟩ := project_effectROC ρN ρP E k h0 h1 ht
  refine ⟨P,⟨hH,hI,hT⟩,?_,?_⟩
  · change rateROC ρN P=(Q*Φ ρN).trace.re
    rw [hRN,rateROC,hDual]
  · change rateROC ρP P=(Q*Φ ρP).trace.re
    rw [hRP,rateROC,hDual]
