import FormalConjectures.ErdosProblems.«1072»

/-!
# Reduction for Erdős Problem 1072, Part (i)

We unconditionally prove that `f p = p - 1` whenever `((p - 1)! + 1) ≡ 0 [MOD p]` and no
smaller `n < p - 1` satisfies `n! + 1 ≡ 0 [MOD p]`. We decompose the infinitude of
Wilson-minimal primes into two stages:
* `H1`: infinitely many primes `p` with `p / 2 ≤ f p`,
* `H2`: upgrading the unbounded-ratio set to infinitely many primes with `f p = p - 1`.
-/

namespace OMA.R_Erdos1072_erdos_1072_parts_i_R3

private lemma f_eq_sub_one_of_min {p : ℕ}
    (hwilson : (p - 1).factorial + 1 ≡ 0 [MOD p])
    (hmin : ∀ n : ℕ, n < p - 1 → ¬ (n.factorial + 1 ≡ 0 [MOD p])) :
    Erdos1072.f p = p - 1 := by
  unfold Erdos1072.f
  apply le_antisymm
  · exact Nat.sInf_le hwilson
  · apply le_csInf ⟨p - 1, hwilson⟩
    intro n hn
    by_contra hlt
    exact hmin n (by omega) hn

def H1 : Prop :=
  Set.Infinite { p : ℕ | p.Prime ∧ p / 2 ≤ Erdos1072.f p }

def H2 : Prop :=
  (Set.Infinite { p : ℕ | p.Prime ∧ p / 2 ≤ Erdos1072.f p }) →
  Set.Infinite { p : ℕ | p.Prime ∧ ((p - 1).factorial + 1 ≡ 0 [MOD p]) ∧
    ∀ n : ℕ, n < p - 1 → ¬ (n.factorial + 1 ≡ 0 [MOD p]) }

theorem main : H1 → H2 → type_of% @Erdos1072.erdos_1072.parts.i := by
  intro h1 h2
  apply (h2 h1).mono
  intro p ⟨hp, hwilson, hmin⟩
  exact ⟨hp, f_eq_sub_one_of_min hwilson hmin⟩

end OMA.R_Erdos1072_erdos_1072_parts_i_R3
