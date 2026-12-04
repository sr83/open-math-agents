import OMAReductions.R_oeis_a389835_R2
import Mathlib

/-!
`4366 ∈ S`: the binary weight of `Nat.fib 4366` is `1611`, and `4366 < 1611 * e`
because `e > 2.7182818283` gives `1611 * e > 4379`.

The weight is computed by `a389835_pc`, a fuel-bounded popcount that agrees with
`(Nat.digits 2 x).sum` whenever `x < 2 ^ fuel`, and is then evaluated by the kernel.
-/

open OMA.S_oeis_a389835

/-- Sum of the low `fuel` binary digits of `x`. -/
def a389835_pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => x % 2 + a389835_pc f (x / 2)

theorem a389835_pc_eq : ∀ f x, x < 2 ^ f → a389835_pc f x = (Nat.digits 2 x).sum := by
  intro f
  induction f with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp [a389835_pc]
  | succ f ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos x with hx0 | hpos
    · subst hx0
      rw [a389835_pc, ih 0 (by positivity)]
      simp
    · have hlt : x / 2 < 2 ^ f := by
        rw [pow_succ] at hx
        omega
      rw [a389835_pc, Nat.digits_def' (by norm_num) hpos, List.sum_cons, ih (x / 2) hlt]

theorem a389835_wt : wt (Nat.fib 4366) = 1611 := by
  unfold wt
  rw [← a389835_pc_eq 3100 (Nat.fib 4366) (by decide +kernel)]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a389835_R2.H1 := by
  unfold OMA.R_oeis_a389835_R2.H1 S
  rw [Set.mem_setOf_eq]
  refine ⟨by norm_num, ?_⟩
  rw [a389835_wt]
  have he := Real.exp_one_gt_d9
  push_cast
  nlinarith
