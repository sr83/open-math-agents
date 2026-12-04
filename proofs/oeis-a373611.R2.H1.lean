import OMAReductions.R_oeis_a373611_R2

/-!
`325808` is not a practical number plus a nonagonal number `k * (7 * k - 5) / 2`.

For `k ≥ 306` the nonagonal number exceeds `325808`. For each `k ≤ 305`, the number
`p = 325808 - P(k)` is not practical: some `m ≤ p` is not a sum of distinct divisors of `p`. Only divisors at
most `m` can occur in such a sum. The witness `m` is the first gap in the running sums of the sorted
divisors (Stewart's criterion), so the divisors of `p` in `[1, m]` sum to `m - 1 < m`, and no set of them
sums to `m`.
-/

open OMA.S_oeis_a373611

/-- If the divisors of `n` in `[1, m]` sum to less than `m ≤ n`, then no set of divisors of `n` sums to
`m`, so `n` is not practical. -/
theorem a373611_not_practical (n m : ℕ) (hm : m ≤ n)
    (h : ∑ i ∈ (Finset.Icc 1 m).filter (· ∣ n), i < m) : ¬ IsPractical n := by
  rintro ⟨-, hP⟩
  obtain ⟨s, hs, hsum⟩ := hP m hm
  have hsub : s ⊆ (Finset.Icc 1 m).filter (· ∣ n) := by
    intro i hi
    have hdiv := Nat.mem_divisors.mp (hs hi)
    have hle : i ≤ m := hsum ▸ Finset.single_le_sum (fun j _ => Nat.zero_le j) hi
    have hpos : 1 ≤ i := Nat.pos_of_dvd_of_pos hdiv.1 (Nat.pos_of_ne_zero hdiv.2)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpos, hle⟩, hdiv.1⟩
  have h2 : ∑ i ∈ s, i ≤ ∑ i ∈ (Finset.Icc 1 m).filter (· ∣ n), i :=
    Finset.sum_le_sum_of_subset hsub
  omega

theorem a373611_polygonal_big (k : ℕ) (hk : 306 ≤ k) : 325808 < polygonal k := by
  unfold polygonal
  have h1 : 306 * 2137 ≤ k * (7 * k - 5) := Nat.mul_le_mul hk (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a373611_R2.H1 := by
  unfold OMA.R_oeis_a373611_R2.H1
  rintro ⟨p, k, hp, hpk⟩
  have hk : k < 306 := by
    by_contra hk
    have := a373611_polygonal_big k (by omega)
    omega
  obtain rfl : p = 325808 - polygonal k := by omega
  interval_cases k
  · exact a373611_not_practical _ 249 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 32 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 512 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 121 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 64 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 400 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 32 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 32 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 57 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 64 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 121 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 512 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 32 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 249 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 128 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 57 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 64 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 32 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 400 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 32 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 505 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 128 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 32 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 121 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 32 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 57 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 256 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 8 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 4 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 16 (by decide +kernel) (by decide +kernel) hp
  · exact a373611_not_practical _ 2 (by decide +kernel) (by decide +kernel) hp
