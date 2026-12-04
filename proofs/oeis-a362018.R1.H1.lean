import OMAReductions.R_oeis_a362018_R1
import Mathlib

/-! `327 ^ 2 = 106929`. Its decimal digits (least significant first) are not a subsequence of those
of `2 ^ 327`: the digit lists are computed by `norm_num` and the sublist test by `decide`. -/

open OMA.S_oeis_a362018

theorem OMA.solution : OMA.R_oeis_a362018_R1.H1 := by
  unfold OMA.R_oeis_a362018_R1.H1 IsTerm
  have hp : (2 : ℕ) ^ 327 =
      273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728 := by
    decide +kernel
  rw [hp]
  rw [show Nat.digits 10 (327 ^ 2) = [9, 2, 9, 6, 0, 1] by norm_num,
    show Nat.digits 10 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728 =
      [8, 2, 7, 1, 8, 8, 7, 2, 1, 7, 4, 1, 9, 3, 9, 2, 0, 4, 0, 9, 9, 1, 2, 9, 9, 9, 8, 4, 2, 1, 4, 4, 2, 1, 0, 8, 5, 2, 3, 1, 2, 2, 3, 5, 5, 4, 5, 5, 1, 5, 6, 1, 6, 8, 8, 7, 1, 6, 4, 1, 9, 6, 6, 0, 7, 6, 2, 0, 7, 9, 8, 3, 8, 7, 7, 2, 6, 5, 6, 4, 5, 0, 9, 4, 6, 7, 8, 7, 9, 5, 0, 4, 3, 6, 0, 4, 3, 7, 2] by norm_num]
  decide
