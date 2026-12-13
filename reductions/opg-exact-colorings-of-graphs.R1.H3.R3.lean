import OMAReductions.R_opg_exact_colorings_of_graphs_R1

/-!
# Strictly Monotone Subsequence Reduction and `m = 3` vs. `m ≥ 4` Split for Exact Colorings (`R1.H3`)

Unconditionally proves that every infinite subset `S ⊆ ℕ` is the range of a strictly increasing
sequence `f : ℕ → ℕ` (via `Nat.nth`), identifying `colorsOn col (Set.range f)` with the
ordered-pair color set `{k | ∃ i j : ℕ, i < j ∧ col s(f i, f j) = k}`.

Reduces `opg-exact-colorings-of-graphs.R1.H3` (`∀ c m, 3 ≤ m → m < c → ¬ P c m`) into:
- `H1`: the minimal open boundary `m = 3` (`4 ≤ c`), constructing an exact `c`-coloring
  whose ordered-pair color set on every strictly increasing sequence `f : ℕ → ℕ` never has
  cardinality `3`;
- `H2`: higher target counts `4 ≤ m < c`, constructing an exact `c`-coloring whose
  ordered-pair color set on every strictly increasing sequence `f : ℕ → ℕ` never has
  cardinality `m`.
-/

namespace OMA.R_opg_exact_colorings_of_graphs_R1_H3_R3

open OMA.S_opg_exact_colorings_of_graphs

private lemma colorsOn_range_strictMono {c : ℕ} (col : Sym2 ℕ → Fin c)
    {f : ℕ → ℕ} (hf : StrictMono f) :
    colorsOn col (Set.range f) = {k | ∃ i j : ℕ, i < j ∧ col s(f i, f j) = k} := by
  ext k
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, hcol⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨i, j, hij, hcol⟩
    · exact absurd rfl hne
    · refine ⟨j, i, hji, ?_⟩
      rw [Sym2.eq_swap]
      exact hcol
  · rintro ⟨i, j, hij, hcol⟩
    exact ⟨f i, ⟨i, rfl⟩, f j, ⟨j, rfl⟩, ne_of_lt (hf hij), hcol⟩

private lemma not_P_of_strictMono_avoid {c m : ℕ} (col : Sym2 ℕ → Fin c)
    (hexact : colorsOn col Set.univ = Set.univ)
    (havoid : ∀ f : ℕ → ℕ, StrictMono f →
      ({k | ∃ i j : ℕ, i < j ∧ col s(f i, f j) = k} : Set (Fin c)).ncard ≠ m) :
    ¬ P c m := by
  intro hP
  obtain ⟨S, hSinf, hScard⟩ := hP col hexact
  have hf : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hSinf
  have hrange : Set.range (Nat.nth (· ∈ S)) = S := Nat.range_nth_of_infinite hSinf
  rw [← hrange, colorsOn_range_strictMono col hf] at hScard
  exact havoid (Nat.nth (· ∈ S)) hf hScard

/-- Minimal open boundary `m = 3`, `4 ≤ c`: an exact `c`-coloring avoiding exact 3-colored
strictly increasing subsequences. -/
def H1 : Prop :=
  ∀ c : ℕ, 4 ≤ c →
    ∃ col : Sym2 ℕ → Fin c,
      colorsOn col Set.univ = Set.univ ∧
      ∀ f : ℕ → ℕ, StrictMono f →
        ({k | ∃ i j : ℕ, i < j ∧ col s(f i, f j) = k} : Set (Fin c)).ncard ≠ 3

/-- Higher exact-color counts `4 ≤ m < c`: an exact `c`-coloring avoiding exact `m`-colored
strictly increasing subsequences. -/
def H2 : Prop :=
  ∀ c m : ℕ, 4 ≤ m → m < c →
    ∃ col : Sym2 ℕ → Fin c,
      colorsOn col Set.univ = Set.univ ∧
      ∀ f : ℕ → ℕ, StrictMono f →
        ({k | ∃ i j : ℕ, i < j ∧ col s(f i, f j) = k} : Set (Fin c)).ncard ≠ m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R1.H3 := by
  intro h1 h2 c m hm hmc
  by_cases hm3 : m = 3
  · subst hm3
    obtain ⟨col, hexact, havoid⟩ := h1 c (by omega)
    exact not_P_of_strictMono_avoid col hexact havoid
  · obtain ⟨col, hexact, havoid⟩ := h2 c m (by omega) hmc
    exact not_P_of_strictMono_avoid col hexact havoid

end OMA.R_opg_exact_colorings_of_graphs_R1_H3_R3
