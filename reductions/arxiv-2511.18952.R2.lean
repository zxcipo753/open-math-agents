import OMAStatements.S_arxiv_2511_18952

namespace OMA.R_arxiv_2511_18952_R2

open OMA.S_arxiv_2511_18952

def H1 : Prop :=
  ∀ (n e a k : ℕ) (G : MixedGraph n e a), 2 ≤ n →
    (∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
      (k * 1 + (1 - 1)) * (parts.card - 1) < 1 * crossing G parts) →
    ∃ (T : Fin k → Links e a) (F : Links e a),
      (∀ i, spanningTree G (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i, Disjoint (T i) F) ∧ branching G F ∧
      (1 - 1) * (n - 1) < 1 * F.card ∧
      (¬ spanningTree G F → ∃ x, 1 ≤ componentSize G F x)

def H2 : Prop :=
  ∀ (n e a k d : ℕ) (G : MixedGraph n e a), 2 ≤ n → 2 ≤ d →
    (∀ parts : Finset (Finset (Fin n)), subpartition parts → 2 ≤ parts.card →
      (k * d + (d - 1)) * (parts.card - 1) < d * crossing G parts) →
    ∃ (T : Fin k → Links e a) (F : Links e a),
      (∀ i, spanningTree G (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i, Disjoint (T i) F) ∧ branching G F ∧
      (d - 1) * (n - 1) < d * F.card ∧
      (¬ spanningTree G F → ∃ x, d ≤ componentSize G F x)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_18952.main := by
  intro hd1 hd2 n e a k d G hn hd hcr
  by_cases h1 : d = 1
  · subst h1
    exact hd1 n e a k G hn hcr
  · exact hd2 n e a k d G hn (by omega) hcr

end OMA.R_arxiv_2511_18952_R2
