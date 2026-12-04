import OMAReductions.R_oeis_a168253_R1
import Mathlib

/-! `5` is prime, its neighbours are `3` and `7`, and `(5 - 3) / (7 - 5) = 1` has denominator `1`. -/

open OMA.S_oeis_a168253

theorem OMA.solution : OMA.R_oeis_a168253_R1.H1 := by
  unfold OMA.R_oeis_a168253_R1.H1 good
  have hc : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hc, show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_three_eq_seven]
  norm_num
