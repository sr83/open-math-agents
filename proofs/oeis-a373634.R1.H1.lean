import OMAReductions.R_oeis_a373634_R1

/-!
`9314` is not a practical number plus a 17-gonal number `k * (15 * k - 13) / 2`.

For `k ≥ 36` the 17-gonal number exceeds `9314`. For each `k ≤ 35`, the number `p = 9314 - P(k)` is not
practical: some `m ≤ p` is not a sum of distinct divisors of `p`. Only divisors at most `m` can occur in such
a sum, so it suffices to check the subsets of the divisors of `p` in `[1, m]`. For odd `p` the witness is
`m = 2` (the only divisor at most `2` is `1`); for even `p` the witnesses are small and found by search.
-/

open OMA.S_oeis_a373634

/-- If no set of divisors of `n` in `[1, m]` sums to `m ≤ n`, then `n` is not practical. -/
theorem a373634_not_practical (n m : ℕ) (hm : m ≤ n)
    (h : ∀ s ∈ ((Finset.Icc 1 m).filter (· ∣ n)).powerset, ∑ i ∈ s, i ≠ m) : ¬ IsPractical n := by
  rintro ⟨-, hP⟩
  obtain ⟨s, hs, hsum⟩ := hP m hm
  refine h s ?_ hsum
  rw [Finset.mem_powerset]
  intro i hi
  have hdiv := Nat.mem_divisors.mp (hs hi)
  have hle : i ≤ m := hsum ▸ Finset.single_le_sum (fun j _ => Nat.zero_le j) hi
  have hpos : 1 ≤ i := Nat.pos_of_dvd_of_pos hdiv.1 (Nat.pos_of_ne_zero hdiv.2)
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hpos, hle⟩, hdiv.1⟩

theorem a373634_polygonal_big (k : ℕ) (hk : 36 ≤ k) : 9314 < polygonal k := by
  unfold polygonal
  have h1 : 36 * 527 ≤ k * (15 * k - 13) := Nat.mul_le_mul hk (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a373634_R1.H1 := by
  unfold OMA.R_oeis_a373634_R1.H1
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, hp, hpk⟩
  have hk : k < 36 := by
    by_contra hk
    have := a373634_polygonal_big k (by omega)
    omega
  obtain rfl : p = 9314 - polygonal k := by omega
  interval_cases k
  · exact a373634_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp  -- k = 0, p = 9314
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 1, p = 9313
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 2, p = 9297
  · exact a373634_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp  -- k = 3, p = 9266
  · exact a373634_not_practical _ 43 (by decide +kernel) (by decide +kernel) hp  -- k = 4, p = 9220
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 5, p = 9159
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 6, p = 9083
  · exact a373634_not_practical _ 64 (by decide +kernel) (by decide +kernel) hp  -- k = 7, p = 8992
  · exact a373634_not_practical _ 13 (by decide +kernel) (by decide +kernel) hp  -- k = 8, p = 8886
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 9, p = 8765
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 10, p = 8629
  · exact a373634_not_practical _ 121 (by decide +kernel) (by decide +kernel) hp  -- k = 11, p = 8478
  · exact a373634_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp  -- k = 12, p = 8312
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 13, p = 8131
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 14, p = 7935
  · exact a373634_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp  -- k = 15, p = 7724
  · exact a373634_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp  -- k = 16, p = 7498
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 17, p = 7257
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 18, p = 7001
  · exact a373634_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp  -- k = 19, p = 6730
  · exact a373634_not_practical _ 92 (by decide +kernel) (by decide +kernel) hp  -- k = 20, p = 6444
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 21, p = 6143
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 22, p = 5827
  · exact a373634_not_practical _ 61 (by decide +kernel) (by decide +kernel) hp  -- k = 23, p = 5496
  · exact a373634_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp  -- k = 24, p = 5150
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 25, p = 4789
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 26, p = 4413
  · exact a373634_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp  -- k = 27, p = 4022
  · exact a373634_not_practical _ 64 (by decide +kernel) (by decide +kernel) hp  -- k = 28, p = 3616
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 29, p = 3195
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 30, p = 2759
  · exact a373634_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp  -- k = 31, p = 2308
  · exact a373634_not_practical _ 13 (by decide +kernel) (by decide +kernel) hp  -- k = 32, p = 1842
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 33, p = 1361
  · exact a373634_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp  -- k = 34, p = 865
  · exact a373634_not_practical _ 13 (by decide +kernel) (by decide +kernel) hp  -- k = 35, p = 354
