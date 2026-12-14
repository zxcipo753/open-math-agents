import OMAStatements.S_mo_144208

/-!
# Reduce mo-144208 by separating the square exponent b = 2 from higher exponents b ≥ 3

Splits the power-sum Diophantine equation `(∑_{k=1}^n k^a)^b = ∑_{k=1}^n k^c` (`n ≥ 2`) into
the square-exponent regime `b = 2` (`H1`, containing Nicomachus's identity `(1, 2, 3)`) and the
higher-exponent regime `b ≥ 3` (`H2`, which has no solutions).
-/

namespace OMA.R_mo_144208_R2

/-- Square-exponent regime `b = 2`: `(∑_{k=1}^n k^a)^2 = ∑_{k=1}^n k^c` forces `(a, c) = (1, 3)`. -/
def H1 : Prop :=
  ∀ a c n : ℕ, 0 < a → 0 < c → 2 ≤ n →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 2 = ∑ k ∈ Finset.Icc 1 n, k ^ c → a = 1 ∧ c = 3

/-- Higher-exponent regime `b ≥ 3`: no solutions exist for `a, c ≥ 1` and `n ≥ 2`. -/
def H2 : Prop :=
  ∀ a b c n : ℕ, 0 < a → 3 ≤ b → 0 < c → 2 ≤ n →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

theorem main : H1 → H2 → type_of% @OMA.S_mo_144208.main := by
  intro h1 h2 a b c n ha hb hc hn heq
  by_cases hb2 : b = 2
  · subst hb2
    rcases h1 a c n ha hc hn heq with ⟨rfl, rfl⟩
    rfl
  · exact absurd heq (h2 a b c n ha (by omega) hc hn)

end OMA.R_mo_144208_R2
