import OMAReductions.R_oeis_a133411_R1

/-! Both sequences start with `1` at index `1`, by definition. -/

open OMA.S_oeis_a133411

theorem OMA.solution : OMA.R_oeis_a133411_R1.H1 := by
  unfold OMA.R_oeis_a133411_R1.H1
  simp only [a, b]
