import FormalConjectures.Wikipedia.DiophantineTuple

/-!
# Minimum-Element Split (`min = 1` vs. `2 ≤ min`) for the Strong Diophantine 5-Tuple Conjecture (`R2`)

Unconditionally proves that every element of an integral Diophantine triple `{a, b, c}` is positive
(since `0 ∈ {a, b, c}` contradicts `IsIntegralDiophantineTuple`), whence `1 ≤ min a (min b c)`.
Splits `DiophantineTuple.hasUniqueExtension_of_forall` into:
- `H1`: triples containing `1` (`min a (min b c) = 1`),
- `H2`: triples with all elements at least `2` (`2 ≤ min a (min b c)`).
-/

namespace OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R2

open DiophantineTuple

/-- Strong Diophantine 5-tuple conjecture for triples with minimum element `1`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 → IsIntegralDiophantineTuple {a, b, c} →
    min a (min b c) = 1 → HasUniqueExtension a b c

/-- Strong Diophantine 5-tuple conjecture for triples with all elements at least `2`. -/
def H2 : Prop :=
  ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 → IsIntegralDiophantineTuple {a, b, c} →
    2 ≤ min a (min b c) → HasUniqueExtension a b c

theorem main : H1 → H2 → type_of% @DiophantineTuple.hasUniqueExtension_of_forall := by
  intro h1 h2 a b c hcard hdt
  have ha : a ≠ 0 := hdt.1 a (by simp)
  have hb : b ≠ 0 := hdt.1 b (by simp)
  have hc : c ≠ 0 := hdt.1 c (by simp)
  have hmin1 : 1 ≤ min a (min b c) := by omega
  by_cases hm : min a (min b c) = 1
  · exact h1 a b c hcard hdt hm
  · exact h2 a b c hcard hdt (by omega)

end OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R2
