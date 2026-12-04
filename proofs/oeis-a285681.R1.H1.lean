import OMAReductions.R_oeis_a285681_R1

/-!
With `s = √5`: `1/t = (15 - s)/22`, `1/u = (8 - 2s)/22` and `1/v = (3s - 1)/22`, which sum to `1`.
-/

theorem OMA.solution : OMA.R_oeis_a285681_R1.H1 := by
  unfold OMA.R_oeis_a285681_R1.H1 OMA.S_oeis_a285681.t OMA.S_oeis_a285681.u OMA.S_oeis_a285681.v
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (15 + Real.sqrt 5) / 10 ≠ 0 := by positivity
  have h2 : (4 + Real.sqrt 5) ≠ 0 := by positivity
  have h3 : (1 + 3 * Real.sqrt 5) / 2 ≠ 0 := by positivity
  field_simp
  linear_combination (-3 * Real.sqrt 5 - 23) * h5
