import OMAReductions.R_Erdos156_erdos_156_R1
import Mathlib

/-!
# Erdős 156, reduction R1, hypothesis H1

Assume `C ≥ 1`, `N₀` and, for every `N ≥ N₀`, a Sidon set `A ⊆ [1, N]` with
`|A| ^ 3 ≤ C ^ 3 * N` that blocks every `x ∈ [1, N] \ A` via `x + a = b + c` or
`2 * x = a + b` (`a, b, c ∈ A`).

1. The reduction's Sidon condition `a + b = c + d → a = c ∨ a = d` gives `IsSidon A`
   (cancel the matching summand).
2. Every blocking relation breaks the Sidon property of `A ∪ {x}`: the trivial
   coincidences would force `x ∈ A`. Hence `A` is a maximal Sidon set in `[1, N]`, so
   `minMaximalSidonSet N ≤ |A|` by `Nat.sInf_le`.
3. With `t = N ^ (1 / 3)` we have `t ^ 3 = N`, so `|A| ^ 3 ≤ (C * t) ^ 3` and therefore
   `|A| ≤ C * t` (`le_of_pow_le_pow_left₀`).
4. `Asymptotics.IsBigO.of_bound C` with the eventual bound for `N ≥ N₀` finishes.
-/

open Filter

/-- The reduction's Sidon condition implies `IsSidon`. -/
theorem erdos156_isSidon_of_cond (A : Finset ℕ)
    (hS : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d) :
    IsSidon (A : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
  rcases hS i₁ (Finset.mem_coe.1 hi₁) i₂ (Finset.mem_coe.1 hi₂) j₁ (Finset.mem_coe.1 hj₁)
      j₂ (Finset.mem_coe.1 hj₂) h with h1 | h1
  · left
    exact ⟨h1, by omega⟩
  · right
    exact ⟨h1, by omega⟩

/-- A Sidon set blocking every external element of `[1, N]` is a maximal Sidon set. -/
theorem erdos156_isMaximal (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hS : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d)
    (hblock : ∀ x ∈ Finset.Icc 1 N, x ∉ A →
      (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x + a = b + c) ∨
      (∃ a ∈ A, ∃ b ∈ A, 2 * x = a + b)) :
    Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
  refine ⟨?_, erdos156_isSidon_of_cond A hS, ?_⟩
  · intro x hx
    have hx' := hsub (Finset.mem_coe.1 hx)
    rw [Finset.mem_Icc] at hx'
    exact Set.mem_Icc.2 hx'
  · intro x hx hxA hSid
    have hx' : x ∈ Finset.Icc 1 N := Finset.mem_Icc.2 (Set.mem_Icc.1 hx)
    have hxA' : x ∉ A := fun h => hxA (Finset.mem_coe.2 h)
    have hxU : x ∈ (A : Set ℕ) ∪ {x} := Set.mem_union_right _ (Set.mem_singleton x)
    have hU : ∀ y ∈ A, y ∈ (A : Set ℕ) ∪ {x} :=
      fun y hy => Set.mem_union_left _ (Finset.mem_coe.2 hy)
    rcases hblock x hx' hxA' with ⟨a, ha, b, hb, c, hc, h⟩ | ⟨a, ha, b, hb, h⟩
    · rcases hSid x hxU b (hU b hb) a (hU a ha) c (hU c hc) h with h1 | h1
      · apply hxA'
        rw [h1.1]
        exact hb
      · apply hxA'
        rw [h1.1]
        exact hc
    · have h' : x + x = a + b := by omega
      rcases hSid x hxU a (hU a ha) x hxU b (hU b hb) h' with h1 | h1
      · apply hxA'
        rw [h1.1]
        exact ha
      · apply hxA'
        rw [h1.1]
        exact hb

/-- The minimum size of a maximal Sidon set is at most the size of any maximal Sidon set. -/
theorem erdos156_minMax_le (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.Icc 1 N)
    (hmax : Set.IsMaximalSidonSetIn (A : Set ℕ) N) :
    Erdos156.minMaximalSidonSet N ≤ A.card := by
  unfold Erdos156.minMaximalSidonSet
  apply Nat.sInf_le
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_powerset]
  exact ⟨A, ⟨hsub, hmax⟩, rfl⟩

/-- Cube-root bound: `m ^ 3 ≤ C ^ 3 * N` gives `m ≤ C * N ^ (1 / 3)`. -/
theorem erdos156_le_mul_rpow (m C N : ℕ) (h : m ^ 3 ≤ C ^ 3 * N) :
    (m : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  have ht : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h3 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (mul_nonneg (Nat.cast_nonneg C) ht)
  rw [mul_pow, h3]
  exact_mod_cast h

theorem OMA.solution : OMA.R_Erdos156_erdos_156_R1.H1 := by
  unfold OMA.R_Erdos156_erdos_156_R1.H1
  intro hH
  obtain ⟨C, N₀, _, h⟩ := hH
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨A, hsub, hcard, hS, hblock⟩ := h N hN
  have hle : Erdos156.minMaximalSidonSet N ≤ A.card :=
    erdos156_minMax_le N A hsub (erdos156_isMaximal N A hsub hS hblock)
  have hb := erdos156_le_mul_rpow A.card C N hcard
  have ht : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [Real.norm_natCast, Real.norm_of_nonneg ht]
  calc (Erdos156.minMaximalSidonSet N : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hle
    _ ≤ (C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := hb
