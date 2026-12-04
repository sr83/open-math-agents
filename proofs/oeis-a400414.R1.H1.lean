import OMAReductions.R_oeis_a400414_R1

/-!
The cycle of `advance` through `11`: each step is checked directly. For a prime `p` the
count of smaller primes is computed by the kernel, which fixes the parity branch and the
bound, and the next prime after the bound is certified by primality and the absence of
primes in the short gap. Thirteen steps return to `11`, visiting exactly `cycle`.
-/

open OMA.S_oeis_a400414

theorem A400414Cycle.sInf_next {b q : ℕ} (hq : q.Prime) (hbq : b < q)
    (hmin : ∀ r, b < r → r < q → ¬ r.Prime) :
    sInf {r : ℕ | r.Prime ∧ b < r} = q := by
  apply le_antisymm
  · exact Nat.sInf_le (show q ∈ {r : ℕ | r.Prime ∧ b < r} from ⟨hq, hbq⟩)
  · apply le_csInf (show ({r : ℕ | r.Prime ∧ b < r} : Set ℕ).Nonempty from ⟨q, hq, hbq⟩)
    rintro r ⟨hr, hbr⟩
    by_contra h
    exact hmin r hbr (by omega) hr

theorem A400414Cycle.step {p c b q : ℕ} (hc : Nat.count Nat.Prime p = c)
    (hb : (if Odd (c + 1) then 2 * p else p / 2) = b)
    (hq : q.Prime) (hbq : b < q) (hmin : ∀ r, b < r → r < q → ¬ r.Prime) :
    advance p = q := by
  show sInf {r : ℕ | r.Prime ∧ (if Odd (Nat.count Nat.Prime p + 1) then 2 * p else p / 2) < r} = q
  rw [hc, hb]
  exact A400414Cycle.sInf_next hq hbq hmin

theorem OMA.solution : OMA.R_oeis_a400414_R1.H1 := by
  unfold OMA.R_oeis_a400414_R1.H1
  have s1 : advance 11 = 23 :=
    A400414Cycle.step (c := 4) (b := 22) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (fun r h1 h2 => absurd h2 (by omega))
  have s2 : advance 23 = 47 :=
    A400414Cycle.step (c := 8) (b := 46) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (fun r h1 h2 => absurd h2 (by omega))
  have s3 : advance 47 = 97 :=
    A400414Cycle.step (c := 14) (b := 94) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have s4 : advance 97 = 197 :=
    A400414Cycle.step (c := 24) (b := 194) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have s5 : advance 197 = 397 :=
    A400414Cycle.step (c := 44) (b := 394) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have s6 : advance 397 = 199 :=
    A400414Cycle.step (c := 77) (b := 198) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (fun r h1 h2 => absurd h2 (by omega))
  have s7 : advance 199 = 101 :=
    A400414Cycle.step (c := 45) (b := 99) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have s8 : advance 101 = 53 :=
    A400414Cycle.step (c := 25) (b := 50) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have s9 : advance 53 = 29 :=
    A400414Cycle.step (c := 15) (b := 26) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have s10 : advance 29 = 17 :=
    A400414Cycle.step (c := 9) (b := 14) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have s11 : advance 17 = 37 :=
    A400414Cycle.step (c := 6) (b := 34) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have s12 : advance 37 = 19 :=
    A400414Cycle.step (c := 11) (b := 18) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (fun r h1 h2 => absurd h2 (by omega))
  have s13 : advance 19 = 11 :=
    A400414Cycle.step (c := 7) (b := 9) (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by intro r h1 h2; interval_cases r <;> norm_num)
  have h1 : advance^[1] 11 = 23 := by rw [Function.iterate_one]; exact s1
  have h2 : advance^[2] 11 = 47 :=
    (Function.iterate_succ_apply' advance 1 11).trans (by rw [h1]; exact s2)
  have h3 : advance^[3] 11 = 97 :=
    (Function.iterate_succ_apply' advance 2 11).trans (by rw [h2]; exact s3)
  have h4 : advance^[4] 11 = 197 :=
    (Function.iterate_succ_apply' advance 3 11).trans (by rw [h3]; exact s4)
  have h5 : advance^[5] 11 = 397 :=
    (Function.iterate_succ_apply' advance 4 11).trans (by rw [h4]; exact s5)
  have h6 : advance^[6] 11 = 199 :=
    (Function.iterate_succ_apply' advance 5 11).trans (by rw [h5]; exact s6)
  have h7 : advance^[7] 11 = 101 :=
    (Function.iterate_succ_apply' advance 6 11).trans (by rw [h6]; exact s7)
  have h8 : advance^[8] 11 = 53 :=
    (Function.iterate_succ_apply' advance 7 11).trans (by rw [h7]; exact s8)
  have h9 : advance^[9] 11 = 29 :=
    (Function.iterate_succ_apply' advance 8 11).trans (by rw [h8]; exact s9)
  have h10 : advance^[10] 11 = 17 :=
    (Function.iterate_succ_apply' advance 9 11).trans (by rw [h9]; exact s10)
  have h11 : advance^[11] 11 = 37 :=
    (Function.iterate_succ_apply' advance 10 11).trans (by rw [h10]; exact s11)
  have h12 : advance^[12] 11 = 19 :=
    (Function.iterate_succ_apply' advance 11 11).trans (by rw [h11]; exact s12)
  have h13 : advance^[13] 11 = 11 :=
    (Function.iterate_succ_apply' advance 12 11).trans (by rw [h12]; exact s13)
  refine ⟨h13, ?_⟩
  have hr : Finset.range 13 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [hr]
  simp only [Finset.image_insert, Finset.image_singleton, Function.iterate_zero_apply,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  unfold cycle
  decide
