import OMAStatements.S_arxiv_2004_00516

/-!
# Reduction for arXiv:2004.00516

We decouple the synchronizing Mealy machine power-core lower bound conjecture into its two
distinct growth assertions:
* `H1`: linear lower bound `m ≤ (A.power m).minCoreSize` for all `m`,
* `H2`: exponential lower bound `c * b ^ m ≤ (A.power m).minCoreSize` (`c > 0, b > 1`).
-/

namespace OMA.R_arxiv_2004_00516_R2

def H1 : Prop :=
  ∀ n s : ℕ, 2 ≤ n → 0 < s → ∀ A : OMA.S_arxiv_2004_00516.Mealy n (Fin s),
    (∀ q, Function.Bijective (A.emit q)) → A.StronglySynchronizing →
    (∀ q, A.Forced q) → A.HasInfiniteOrder →
    ∀ m : ℕ, m ≤ (A.power m).minCoreSize

def H2 : Prop :=
  ∀ n s : ℕ, 2 ≤ n → 0 < s → ∀ A : OMA.S_arxiv_2004_00516.Mealy n (Fin s),
    (∀ q, Function.Bijective (A.emit q)) → A.StronglySynchronizing →
    (∀ q, A.Forced q) → A.HasInfiniteOrder →
    ∃ c b : ℝ, 0 < c ∧ 1 < b ∧
      ∀ m : ℕ, c * b ^ m ≤ ((A.power m).minCoreSize : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_00516.main := by
  intro h1 h2 n s hn hs A hbij hsync hfor hinf
  exact ⟨h1 n s hn hs A hbij hsync hfor hinf, h2 n s hn hs A hbij hsync hfor hinf⟩

end OMA.R_arxiv_2004_00516_R2
