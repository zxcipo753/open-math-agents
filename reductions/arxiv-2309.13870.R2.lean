import OMAStatements.S_arxiv_2309_13870

namespace OMA.R_arxiv_2309_13870_R2

open OMA.S_arxiv_2309_13870

/-- Hook-product factorization for shapes of at most 1 row. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s t v : Shape n), n ≤ 1 → Antitone s → Antitone t → Antitone v →
    IsProductCoefficient 1 s t v 1 →
    ∃ U V W : Finset (Fin n × ℕ),
      U ⊆ boxes s ∧ V ⊆ boxes t ∧ W ⊆ boxes v ∧
      U.card + V.card + W.card = size v ∧
      ∀ a c : ℚ, 0 < a → IsProductCoefficient a s t v c →
        hookProduct a s ∅ * hookProduct a t ∅ * hookProduct a v (boxes v) * c =
          hookProduct a s U * hookProduct a t V * hookProduct a v W

/-- Hook-product factorization for shapes of at least 2 rows. -/
def H2 : Prop :=
  ∀ (n : ℕ) (s t v : Shape n), 2 ≤ n → Antitone s → Antitone t → Antitone v →
    IsProductCoefficient 1 s t v 1 →
    ∃ U V W : Finset (Fin n × ℕ),
      U ⊆ boxes s ∧ V ⊆ boxes t ∧ W ⊆ boxes v ∧
      U.card + V.card + W.card = size v ∧
      ∀ a c : ℚ, 0 < a → IsProductCoefficient a s t v c →
        hookProduct a s ∅ * hookProduct a t ∅ * hookProduct a v (boxes v) * c =
          hookProduct a s U * hookProduct a t V * hookProduct a v W

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_13870.main := by
  intro h1 h2 n s t v hs ht hv hcoef
  by_cases hn : n ≤ 1
  · exact h1 n s t v hn hs ht hv hcoef
  · exact h2 n s t v (by omega) hs ht hv hcoef

end OMA.R_arxiv_2309_13870_R2
