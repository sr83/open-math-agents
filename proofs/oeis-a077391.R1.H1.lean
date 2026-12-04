import OMAReductions.R_oeis_a077391_R1
import Mathlib

/-! The smallest good primes with one and two digits are `2` and `11`, so both values are nonzero. -/

open OMA.S_oeis_a077391

theorem OMA.solution : OMA.R_oeis_a077391_R1.H1 := by
  unfold OMA.R_oeis_a077391_R1.H1
  decide
