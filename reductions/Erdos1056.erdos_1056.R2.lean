import FormalConjectures.ErdosProblems.«1056»

/-!
Unconditional discharge of small interval counts `k = 2` and `k = 3` via explicit prime
and boundary witnesses, paired with an even/odd parity split of the remaining regime `4 ≤ k`.
-/

namespace OMA.R_Erdos1056_erdos_1056_R2

/-- Even-count regime `4 ≤ k` with `Even k`. -/
def H1 : Prop :=
  ∀ k ≥ 4, Even k →
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ) (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries

/-- Odd-count regime `5 ≤ k` with `Odd k`. -/
def H2 : Prop :=
  ∀ k ≥ 5, Odd k →
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ) (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries

theorem main : H1 → H2 → type_of% @Erdos1056.erdos_1056 := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨11, by decide, ![3, 5, 8], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · unfold Erdos1056.AllModProdEqualsOne
      decide
  · by_cases hk3 : k = 3
    · subst hk3
      refine ⟨17, by decide, ![2, 6, 12, 16], ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      · unfold Erdos1056.AllModProdEqualsOne
        decide
    · rcases Nat.even_or_odd k with hev | hodd
      · have ⟨_m_eo, _hm_eo⟩ := hev
        exact h1 k (by omega) hev
      · have ⟨_m_eo, _hm_eo⟩ := hodd
        exact h2 k (by omega) hodd

end OMA.R_Erdos1056_erdos_1056_R2
