import OMAStatements.S_arxiv_2604_14639

namespace OMA.R_arxiv_2604_14639_R2

open OMA.S_arxiv_2604_14639
open Filter Topology

def H1 : Prop :=
  ∀ m l : ℕ, 0 < m → 0 < l → ∀ a : ℝ, 0 < a → Unimodal (x m l a) m

def H2 : Prop :=
  ∀ l : ℕ, 0 < l → ∀ a : ℝ, 0 < a → ∀ᶠ m in atTop, LogConcave (x m l a) m

def H3 : Prop :=
  ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m →
    ∃ r ≤ m, (∀ s ≤ m, s ≠ r → x m l a s < x m l a r) ∧
      (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧ r ≤ (a * m + a + 2) / (2 * a + 1) + 1

def H4 : Prop :=
  ∀ l : ℕ, 0 < l → ∀ a : ℝ, 0 < a →
    Tendsto (fun m : ℕ => maxValue m l a / asymptotic m l a) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2604_14639.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_arxiv_2604_14639_R2
