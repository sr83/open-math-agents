import OMAReductions.R_oeis_a293659_R1

/-!
`211` has base-6 digits `[1,5,5]` (least significant first). All of its digit rotations are prime,
and its digits are not all equal.
-/

theorem OMA.solution : OMA.R_oeis_a293659_R1.H1 := by
  unfold OMA.R_oeis_a293659_R1.H1 OMA.S_oeis_a293659.IsCircularPrime OMA.S_oeis_a293659.HasEqualDigits
  simp only [Set.mem_ofPred_eq]
  have hd : Nat.digits 6 211 = [1,5,5] := by norm_num
  rw [hd]
  refine ⟨fun k => ?_, fun h => ?_⟩
  · rw [← List.rotate_mod]
    have hm : k % ([1,5,5] : List ℕ).length < 3 := Nat.mod_lt _ (by simp)
    generalize k % ([1,5,5] : List ℕ).length = m at hm ⊢
    interval_cases m <;> norm_num [List.rotate, Nat.ofDigits]
  · exact absurd (h 1 (by simp) 5 (by simp)) (by decide)
