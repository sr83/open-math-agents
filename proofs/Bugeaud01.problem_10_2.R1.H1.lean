import OMAReductions.R_Bugeaud01_problem_10_2_R1
import Mathlib

/-!
# Kronecker's Hankel-determinant theorem (`H1`)

Proof idea (works over any integral domain; here directly over `ℤ`, no Desnanot–Jacobi).
Write `res_L(c, n) = ∑_{k < L} c k * u (n + k)`. A vanishing `(L × L)` Hankel determinant at `n`
is the same as a nonzero `c` (supported on `[0, L)`) with `res_L(c, n + i) = 0` for `i < L`.
We prove by induction on `e` that eventual singularity of the `(e+1)`-windows gives a nonzero `c`
of length `e + 1` with `res_{e+1}(c, n) = 0` eventually.
* If the `(e+1)`-windows are eventually singular, use the induction hypothesis (pad `c` by `0`).
* Otherwise pick a large `n0` where the `(e+1)`-window is invertible and all `(e+2)`-windows from
  `n0 - 1` on are singular. A kernel vector `c` of the `(e+2)`-window at `n0` has top coefficient
  `c (e+1) ≠ 0`. Invertibility of the `(e+1)`-window at `m` forces every length-`(e+2)` vector
  annihilating `[m, m+e]` to be proportional to `c`; this lets the relation `res(c, ·) = 0` extend
  one step backwards and forwards, and a shift argument shows invertibility passes from `m` to
  `m + 1` (if `c 0 = 0`, then `c` shifted down would be a nonzero kernel vector at `m`).
  By induction, `res(c, x) = 0` for all `x ≥ n0 - 1`.
-/

open Filter Finset

namespace OMA.BugeaudHankelH1

/-- Residual of the linear form with coefficients `c` (length `L`) at position `n`. -/
def bugeaud_hres (u : ℕ → ℤ) (L : ℕ) (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range L, c k * u (n + k)

/-- The `L × L` Hankel window at `n` has a nonzero kernel vector. -/
def bugeaud_hsing (u : ℕ → ℤ) (L n : ℕ) : Prop :=
  ∃ c : ℕ → ℤ, (∃ j < L, c j ≠ 0) ∧ ∀ i < L, bugeaud_hres u L c (n + i) = 0

/-- The `L × L` Hankel window at `n` has trivial kernel. -/
def bugeaud_hinv (u : ℕ → ℤ) (L n : ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i < L, bugeaud_hres u L c (n + i) = 0) → ∀ j < L, c j = 0

lemma bugeaud_hres_succ (u : ℕ → ℤ) (L : ℕ) (c : ℕ → ℤ) (n : ℕ) :
    bugeaud_hres u (L + 1) c n = bugeaud_hres u L c n + c L * u (n + L) := by
  unfold bugeaud_hres
  rw [Finset.sum_range_succ]

lemma bugeaud_hres_shift (u : ℕ → ℤ) (L : ℕ) (c : ℕ → ℤ) (n : ℕ) :
    bugeaud_hres u (L + 1) c n = c 0 * u n + bugeaud_hres u L (fun j => c (j + 1)) (n + 1) := by
  unfold bugeaud_hres
  rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show n + (j + 1) = n + 1 + j by omega]

lemma bugeaud_hres_lin (u : ℕ → ℤ) (L : ℕ) (a b : ℤ) (c c' : ℕ → ℤ) (n : ℕ) :
    bugeaud_hres u L (fun j => a * c j - b * c' j) n
      = a * bugeaud_hres u L c n - b * bugeaud_hres u L c' n := by
  unfold bugeaud_hres
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma bugeaud_hres_congr (u : ℕ → ℤ) (L : ℕ) (c c' : ℕ → ℤ) (n : ℕ)
    (h : ∀ j < L, c j = c' j) : bugeaud_hres u L c n = bugeaud_hres u L c' n := by
  unfold bugeaud_hres
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h j (Finset.mem_range.mp hj)]

lemma bugeaud_hres_smul (u : ℕ → ℤ) (L : ℕ) (a : ℤ) (c : ℕ → ℤ) (n : ℕ) :
    bugeaud_hres u L (fun j => a * c j) n = a * bugeaud_hres u L c n := by
  unfold bugeaud_hres
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma bugeaud_hres_succ_of_zero (u : ℕ → ℤ) (L : ℕ) (c c' : ℕ → ℤ) (n : ℕ)
    (h : ∀ j < L, c' j = c j) (hL : c' L = 0) :
    bugeaud_hres u (L + 1) c' n = bugeaud_hres u L c n := by
  rw [bugeaud_hres_succ, hL, zero_mul, add_zero]
  exact bugeaud_hres_congr u L c' c n h

lemma bugeaud_hinv_of_not_hsing (u : ℕ → ℤ) (L n : ℕ) (h : ¬ bugeaud_hsing u L n) :
    bugeaud_hinv u L n := by
  intro c hc j hj
  by_contra hne
  exact h ⟨c, ⟨j, hj, hne⟩, hc⟩

/-- Uniqueness: if the `L`-window at `m` is invertible, two length-`(L+1)` vectors annihilating
`[m, m + L)` are proportional (cross-multiplied by their top coefficients). -/
lemma bugeaud_hank_unique (u : ℕ → ℤ) (L m : ℕ) (hinv : bugeaud_hinv u L m)
    (c c' : ℕ → ℤ)
    (hc : ∀ i < L, bugeaud_hres u (L + 1) c (m + i) = 0)
    (hc' : ∀ i < L, bugeaud_hres u (L + 1) c' (m + i) = 0) :
    ∀ j < L + 1, c L * c' j = c' L * c j := by
  have hres : ∀ i < L,
      bugeaud_hres u L (fun j => c L * c' j - c' L * c j) (m + i) = 0 := by
    intro i hi
    have h1 : bugeaud_hres u (L + 1) (fun j => c L * c' j - c' L * c j) (m + i) = 0 := by
      rw [bugeaud_hres_lin, hc' i hi, hc i hi]
      ring
    rw [bugeaud_hres_succ] at h1
    have h2 : c L * c' L - c' L * c L = 0 := by ring
    rw [h2, zero_mul, add_zero] at h1
    exact h1
  intro j hj
  have hd : c L * c' j - c' L * c j = 0 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact hinv _ hres j hlt
    · rw [heq]
      ring
  linarith

/-- Extension: under invertibility of the `L`-window at `m`, any point where some nonzero
annihilator of `[m, m + L)` vanishes is also a zero of `c` (when `c L ≠ 0`). -/
lemma bugeaud_hank_ext (u : ℕ → ℤ) (L m : ℕ) (hinv : bugeaud_hinv u L m)
    (c : ℕ → ℤ) (htop : c L ≠ 0)
    (hc : ∀ i < L, bugeaud_hres u (L + 1) c (m + i) = 0)
    (c' : ℕ → ℤ) (hnz : ∃ j < L + 1, c' j ≠ 0)
    (hc' : ∀ i < L, bugeaud_hres u (L + 1) c' (m + i) = 0)
    (x : ℕ) (hx : bugeaud_hres u (L + 1) c' x = 0) :
    bugeaud_hres u (L + 1) c x = 0 := by
  have hprop := bugeaud_hank_unique u L m hinv c c' hc hc'
  have htop' : c' L ≠ 0 := by
    intro h0
    obtain ⟨j, hj, hcj⟩ := hnz
    have := hprop j hj
    rw [h0, zero_mul] at this
    rcases mul_eq_zero.mp this with h | h
    · exact htop h
    · exact hcj h
  have h1 : c L * bugeaud_hres u (L + 1) c' x = c' L * bugeaud_hres u (L + 1) c x := by
    rw [← bugeaud_hres_smul, ← bugeaud_hres_smul]
    exact bugeaud_hres_congr u (L + 1) _ _ x hprop
  rw [hx, mul_zero] at h1
  rcases mul_eq_zero.mp h1.symm with h | h
  · exact absurd h htop'
  · exact h

/-- Propagation of invertibility of the `(e+1)`-window from `m + 1` to `m + 2`. -/
lemma bugeaud_hinv_step (u : ℕ → ℤ) (e m : ℕ) (hinv : bugeaud_hinv u (e + 1) (m + 1))
    (c : ℕ → ℤ) (htop : c (e + 1) ≠ 0)
    (hc : ∀ x, m ≤ x → x ≤ m + e + 2 → bugeaud_hres u (e + 1 + 1) c x = 0) :
    bugeaud_hinv u (e + 1) (m + 2) := by
  intro c' hc' j hj
  -- the shifted vector `s = X * c'`
  set s : ℕ → ℤ := fun k => if k = 0 then 0 else c' (k - 1) with hs
  have hs_res : ∀ x, bugeaud_hres u (e + 1 + 1) s x = bugeaud_hres u (e + 1) c' (x + 1) := by
    intro x
    rw [bugeaud_hres_shift]
    have h0 : s 0 = 0 := by simp [hs]
    rw [h0, zero_mul, zero_add]
    exact bugeaud_hres_congr u (e + 1) _ _ (x + 1) (fun k _ => by simp [hs])
  have hsA : ∀ i < e + 1, bugeaud_hres u (e + 1 + 1) s (m + 1 + i) = 0 := by
    intro i hi
    rw [hs_res, show m + 1 + i + 1 = m + 2 + i by omega]
    exact hc' i hi
  have hcA : ∀ i < e + 1, bugeaud_hres u (e + 1 + 1) c (m + 1 + i) = 0 := by
    intro i hi
    exact hc _ (by omega) (by omega)
  have hprop := bugeaud_hank_unique u (e + 1) (m + 1) hinv c s hcA hsA
  have hs_top : s (e + 1) = c' e := by simp [hs]
  have hs0 : s 0 = 0 := by simp [hs]
  have hzero := hprop 0 (by omega)
  rw [hs0, mul_zero, hs_top] at hzero
  rcases mul_eq_zero.mp hzero.symm with h | h
  · -- `c' e = 0`: then `s` vanishes, hence `c'` vanishes
    have hsj := hprop (j + 1) (by omega)
    rw [hs_top, h, zero_mul] at hsj
    have : s (j + 1) = 0 := by
      rcases mul_eq_zero.mp hsj with h' | h'
      · exact absurd h' htop
      · exact h'
    simpa [hs] using this
  · -- `c 0 = 0`: then `c` shifted down is a nonzero kernel vector at `m + 1`
    exfalso
    have hb : ∀ i < e + 1, bugeaud_hres u (e + 1) (fun k => c (k + 1)) (m + 1 + i) = 0 := by
      intro i hi
      have := hc (m + i) (by omega) (by omega)
      rw [bugeaud_hres_shift, h, zero_mul, zero_add,
        show m + i + 1 = m + 1 + i by omega] at this
      exact this
    exact htop (hinv _ hb e (by omega))

/-- The chain argument for the non-degenerate case. -/
lemma bugeaud_chain (u : ℕ → ℤ) (e N n1 : ℕ)
    (hN : ∀ n ≥ N, bugeaud_hsing u (e + 1 + 1) n) (hn1 : N ≤ n1)
    (hinv1 : bugeaud_hinv u (e + 1) (n1 + 1)) :
    ∃ c : ℕ → ℤ, c (e + 1) ≠ 0 ∧ ∀ x ≥ n1, bugeaud_hres u (e + 1 + 1) c x = 0 := by
  obtain ⟨c, ⟨j0, hj0, hcj0⟩, hc⟩ := hN (n1 + 1) (by omega)
  have htop : c (e + 1) ≠ 0 := by
    intro h0
    apply hcj0
    have hsm : ∀ i < e + 1, bugeaud_hres u (e + 1) c (n1 + 1 + i) = 0 := by
      intro i hi
      have := hc i (by omega)
      rw [bugeaud_hres_succ, h0, zero_mul, add_zero] at this
      exact this
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj0 with hlt | heq
    · exact hinv1 c hsm j0 hlt
    · rw [heq]
      exact h0
  refine ⟨c, htop, ?_⟩
  have key : ∀ k : ℕ, bugeaud_hinv u (e + 1) (n1 + 1 + k) ∧
      ∀ x, n1 ≤ x → x ≤ n1 + k + e + 2 → bugeaud_hres u (e + 1 + 1) c x = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hinv1, ?_⟩
      intro x hx1 hx2
      rcases eq_or_lt_of_le hx1 with h | h
      · rw [← h]
        obtain ⟨c', hc'nz, hc'⟩ := hN n1 hn1
        refine bugeaud_hank_ext u (e + 1) (n1 + 1) hinv1 c htop
          (fun i hi => hc i (by omega)) c' hc'nz (fun i hi => ?_) n1 ?_
        · have := hc' (i + 1) (by omega)
          rwa [show n1 + (i + 1) = n1 + 1 + i by omega] at this
        · have := hc' 0 (by omega)
          simpa using this
      · have := hc (x - (n1 + 1)) (by omega)
        rwa [show n1 + 1 + (x - (n1 + 1)) = x by omega] at this
    | succ k ih =>
      obtain ⟨hinvk, hck⟩ := ih
      have hinvk' : bugeaud_hinv u (e + 1) (n1 + k + 1) := by
        rwa [show n1 + k + 1 = n1 + 1 + k by omega]
      have hinvk1 : bugeaud_hinv u (e + 1) (n1 + 1 + (k + 1)) := by
        have := bugeaud_hinv_step u e (n1 + k) hinvk' c htop
          (fun x h1 h2 => hck x (by omega) (by omega))
        rwa [show n1 + k + 2 = n1 + 1 + (k + 1) by omega] at this
      refine ⟨hinvk1, ?_⟩
      intro x hx1 hx2
      by_cases hx : x ≤ n1 + k + e + 2
      · exact hck x hx1 hx
      · obtain ⟨c', hc'nz, hc'⟩ := hN (n1 + 1 + (k + 1)) (by omega)
        refine bugeaud_hank_ext u (e + 1) (n1 + 1 + (k + 1)) hinvk1 c htop
          (fun i hi => hck _ (by omega) (by omega)) c' hc'nz (fun i hi => hc' i (by omega)) x ?_
        have := hc' (e + 1) (by omega)
        rwa [show n1 + 1 + (k + 1) + (e + 1) = x by omega] at this
  intro x hx
  exact (key (x - n1)).2 x hx (by omega)

/-- Kronecker's theorem in kernel-vector form, by induction on the window size. -/
lemma bugeaud_kron (u : ℕ → ℤ) : ∀ e : ℕ,
    (∀ᶠ n in atTop, bugeaud_hsing u (e + 1) n) →
    ∃ c : ℕ → ℤ, (∃ j < e + 1, c j ≠ 0) ∧ ∀ᶠ n in atTop, bugeaud_hres u (e + 1) c n = 0 := by
  intro e
  induction e with
  | zero =>
    intro h
    refine ⟨fun _ => 1, ⟨0, by omega, by norm_num⟩, ?_⟩
    filter_upwards [h] with n hn
    obtain ⟨c, ⟨j, hj, hcj⟩, hc⟩ := hn
    have hj0 : j = 0 := by omega
    subst hj0
    have := hc 0 (by omega)
    simp only [bugeaud_hres, zero_add, Finset.sum_range_one, add_zero] at this ⊢
    rw [one_mul]
    exact (mul_eq_zero.mp this).resolve_left hcj
  | succ e ih =>
    intro h
    by_cases h2 : ∀ᶠ n in atTop, bugeaud_hsing u (e + 1) n
    · obtain ⟨c, ⟨j, hj, hcj⟩, hc⟩ := ih h2
      refine ⟨fun k => if k < e + 1 then c k else 0, ⟨j, by omega, by simp [hj, hcj]⟩, ?_⟩
      filter_upwards [hc] with n hn
      exact (bugeaud_hres_succ_of_zero u (e + 1) c (fun k => if k < e + 1 then c k else 0) n
        (fun k hk => by simp [hk]) (by simp)).trans hn
    · rw [Filter.not_eventually] at h2
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
      obtain ⟨n0, hn0, hn0s⟩ := (Filter.frequently_atTop.mp h2) (N + 1)
      have hinv : bugeaud_hinv u (e + 1) n0 := bugeaud_hinv_of_not_hsing u (e + 1) n0 hn0s
      have hinv' : bugeaud_hinv u (e + 1) (n0 - 1 + 1) := by
        rwa [show n0 - 1 + 1 = n0 by omega]
      obtain ⟨c, htop, hc⟩ := bugeaud_chain u e N (n0 - 1) hN (by omega) hinv'
      refine ⟨c, ⟨e + 1, by omega, htop⟩, ?_⟩
      exact Filter.eventually_atTop.mpr ⟨n0 - 1, hc⟩

/-- Bridge: a vanishing integer Hankel determinant gives a nonzero kernel vector. -/
lemma bugeaud_hsing_of_det (u : ℕ → ℤ) (d n : ℕ)
    (h : Matrix.det (fun i j : Fin (d + 1) => u (n + i.val + j.val)) = 0) :
    bugeaud_hsing u (d + 1) n := by
  have h2 : ∃ v ≠ 0, Matrix.mulVec
      (fun i j : Fin (d + 1) => u (n + i.val + j.val) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
      v = 0 := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨v, hv0, hv⟩ := h2
  refine ⟨fun j => if hj : j < d + 1 then v ⟨j, hj⟩ else 0, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    refine ⟨j.val, j.isLt, ?_⟩
    show (if h : j.val < d + 1 then v ⟨j.val, h⟩ else 0) ≠ 0
    rw [dif_pos j.isLt]
    exact hj
  · intro i hi
    have hvi := congrFun hv ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hvi
    unfold bugeaud_hres
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) hvi
    show (if h : j.val < d + 1 then v ⟨j.val, h⟩ else 0) * u (n + i + j.val)
      = u (n + i + j.val) * v j
    rw [dif_pos j.isLt, mul_comm]

end OMA.BugeaudHankelH1

theorem OMA.solution : OMA.R_Bugeaud01_problem_10_2_R1.H1 := by
  intro u d _hd h
  have h' : ∀ᶠ n in atTop, OMA.BugeaudHankelH1.bugeaud_hsing u (d + 1) n := by
    filter_upwards [h] with n hn
    exact OMA.BugeaudHankelH1.bugeaud_hsing_of_det u d n hn
  obtain ⟨c, ⟨j, hj, hcj⟩, hc⟩ := OMA.BugeaudHankelH1.bugeaud_kron u d h'
  refine ⟨c, ⟨j, Finset.mem_range.mpr hj, hcj⟩, ?_⟩
  filter_upwards [hc] with n hn
  exact hn
