import OMAReductions.R_oeis_a188861_R1
import Mathlib

/-! With a single row there is no next row, so no `1 X 4` array has the pattern, and all
`2 ^ 4 = 16` arrays count. -/

open OMA.S_oeis_a188861

theorem OMA.solution : OMA.R_oeis_a188861_R1.H1 := by
  unfold OMA.R_oeis_a188861_R1.H1 a
  have h : ∀ x : Fin 1 → Fin 4 → Fin 2, ¬ HasPattern x := by
    rintro x ⟨i, j, hij, -⟩
    have hi := i.isLt
    have hj := j.isLt
    omega
  rw [Finset.filter_true_of_mem (fun x _ => h x), Finset.card_univ]
  simp [Fintype.card_fun]
