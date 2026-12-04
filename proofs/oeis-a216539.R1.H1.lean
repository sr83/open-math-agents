import OMAReductions.R_oeis_a216539_R1
import Mathlib

/-! No `d > 0` makes `37`, `37 - d` and `37 - 2 d` all prime: for `d ≥ 19` the last is `0`, and the
cases `d ≤ 18` are checked one by one. -/

open OMA.S_oeis_a216539

theorem OMA.solution : OMA.R_oeis_a216539_R1.H1 := by
  unfold OMA.R_oeis_a216539_R1.H1 NoAPPrimes
  show Nat.Prime 37 ∧ ¬ HasAP 3 37
  refine ⟨by norm_num, ?_⟩
  rintro ⟨d, hd, h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  by_cases hd' : d ≤ 18
  · interval_cases d <;> first | (norm_num at h1; done) | (norm_num at h2; done)
  · have h0 : 37 - d * 2 = 0 := by omega
    rw [h0] at h2
    exact Nat.not_prime_zero h2
