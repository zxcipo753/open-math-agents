import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3

/-!
# Splitting the higher-degree boundedness step by the degree

The step `bounded.R3.H2` asks, for `m ≠ 1` variables and every degree `n ≥ 2`, for some bound
on the symbol length of `K^M_n(ℂ(x_1, …, x_m))/p`. We sort the degrees by their position
relative to the transcendence degree `m`:

* `H1` (above the transcendence degree): for `m < n` the group `K^M_n/p` vanishes. This is the
  classical consequence of Tsen–Lang and the Milnor transfer; it covers in particular every
  degree when `m = 0`.
* `H2` (degree two): the explicit Matzri-type bound `p^(m-1) - 1` on the symbol length of
  `K^M_2/p` for `m ≥ 2`.
* `H3` (the core): degrees `3 ≤ n ≤ m`.

The step follows by a case analysis on `m` and `n`.
-/

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3_H2_R1

open MilnorK

/-- Above the transcendence degree, `K^M_n(ℂ(x_1, …, x_m))/p` vanishes. -/
def H1 : Prop :=
  ∀ m n p : ℕ, m < n → p.Prime → grade (MvRatFunc (Fin m) ℂ) p n = ⊥

/-- Degree two: every element of `K^M_2(ℂ(x_1, …, x_m))/p` is a sum of `p^(m-1) - 1` symbols. -/
def H2 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → p.Prime →
    p ^ (m - 1) - 1 ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p 2

/-- The core: degrees between three and the transcendence degree. -/
def H3 : Prop :=
  ∀ m n p : ℕ, 3 ≤ n → n ≤ m → p.Prime →
    (symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n).Nonempty

theorem main : H1 → H2 → H3 →
    OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3.H2 := by
  intro h1 h2 h3 m n p hm hn hp
  by_cases hmn : m < n
  · exact ⟨0, (zero_mem_symbolLengthBounds_iff _ p).2 (h1 m n p hmn hp)⟩
  · have hm2 : 2 ≤ m := by omega
    by_cases hn2 : n = 2
    · subst hn2
      exact ⟨_, h2 m p hm2 hp⟩
    · exact h3 m n p (by omega) (by omega) hp

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3_H2_R1
