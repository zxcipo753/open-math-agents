import OMAStatements.S_arxiv_1905_05986
import Mathlib

/-!
# Small-Parameter Discharge and Single-vs-Multi Caterpillar Packing Split (arxiv-1905.05986)

Unconditionally discharges empty families (`k = 0`), vacuous small vertex counts (`n ≤ 1`),
and the impossible `k ≥ 2, n = 2` leaf-collision case, reducing the conjecture to
single-caterpillar realization (`k = 1, n ≥ 2`) and genuine multi-caterpillar packing
(`k ≥ 2, n ≥ 3`).
-/

namespace OMA.R_arxiv_1905_05986_R2

open OMA.S_arxiv_1905_05986

/-- Realizing a single valid tree degree sequence as a caterpillar on `n ≥ 2` vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Fin 1 → Fin n → ℕ), 2 ≤ n →
    (∀ i j, 0 < D i j) →
    (∀ i, ∑ j, D i j + 2 = 2 * n) →
    ∃ T : Fin 1 → SimpleGraph (Fin n),
      (∀ i, IsCaterpillar (T i)) ∧ (∀ i j, deg (T i) j = D i j)

/-- Edge-disjoint packing of `k ≥ 2` caterpillars on `n ≥ 3` vertices. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), 3 ≤ n → 2 ≤ k →
    (∀ i j, 0 < D i j) →
    (∀ i, ∑ j, D i j + 2 = 2 * n) →
    (∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l) →
    ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i j, deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_05986.main := by
  intro h1 h2 n k D hpos hsum hleaf
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · have hn2 : 2 ≤ n := by
      have hi0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
      have hge : n ≤ ∑ j : Fin n, D hi0 j := by
        calc n = ∑ _j : Fin n, 1 := by simp
          _ ≤ ∑ j : Fin n, D hi0 j := Finset.sum_le_sum (fun j _ => hpos hi0 j)
      have := hsum hi0
      omega
    by_cases hk1 : k = 1
    · subst hk1
      rcases h1 n D hn2 hpos hsum with ⟨T, hcat, hdeg⟩
      refine ⟨T, hcat, hdeg, fun i l hil => ?_⟩
      exact (hil (Subsingleton.elim i l)).elim
    · have hk2 : 2 ≤ k := by omega
      by_cases hn2eq : n = 2
      · subst hn2eq
        exfalso
        let i0 : Fin k := ⟨0, by omega⟩
        let i1 : Fin k := ⟨1, by omega⟩
        have hs0 : D i0 0 + D i0 1 = 2 := by
          have := hsum i0
          rw [Fin.sum_univ_two] at this
          omega
        have hs1 : D i1 0 + D i1 1 = 2 := by
          have := hsum i1
          rw [Fin.sum_univ_two] at this
          omega
        have hd0 : D i0 0 = 1 := by have := hpos i0 0; have := hpos i0 1; omega
        have hd1 : D i1 0 = 1 := by have := hpos i1 0; have := hpos i1 1; omega
        have heq : i0 = i1 := hleaf 0 i0 i1 hd0 hd1
        have : (0 : ℕ) = 1 := congrArg Fin.val heq
        omega
      · exact h2 n k D (by omega) hk2 hpos hsum hleaf

end OMA.R_arxiv_1905_05986_R2
