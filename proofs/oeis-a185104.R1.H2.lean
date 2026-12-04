import OMAReductions.R_oeis_a185104_R1

/-!
The repunit `R23 = 11111111111111111111111` is prime, by the Lucas test with witness `11`.

`R23 - 1 = 2 * 5 * 11 ^ 2 * 23 * 4093 * 8779 * 21649 * 513239`, with every factor prime (checked by
`norm_num`). Modulo `R23`, `11 ^ (R23 - 1) ≡ 1` while `11 ^ ((R23 - 1) / q) ≢ 1` for each prime factor `q`
(modular powers evaluated by `reduce_mod_char`), so `11` has order `R23 - 1` and `R23` is prime.
-/

open OMA.S_oeis_a185104

theorem a185104_mem_of_dvd_prod (q : ℕ) (hq : q.Prime) (L : List ℕ) (hL : ∀ r ∈ L, r.Prime)
    (h : q ∣ L.prod) : q ∈ L := by
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hL r hr)).mp hqr]

theorem OMA.solution : OMA.R_oeis_a185104_R1.H2 := by
  unfold OMA.R_oeis_a185104_R1.H2
  rw [show repunit 23 = 11111111111111111111111 by norm_num [repunit]]
  refine lucas_primality 11111111111111111111111 11 (by reduce_mod_char) ?_
  intro q hq hdvd
  have hmem : q ∈ [2, 5, 11, 11, 23, 4093, 8779, 21649, 513239] := by
    apply a185104_mem_of_dvd_prod q hq
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · have e : (11111111111111111111111 - 1 : ℕ) = [2, 5, 11, 11, 23, 4093, 8779, 21649, 513239].prod := by
        norm_num
      rw [← e]
      exact hdvd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (reduce_mod_char; decide)
