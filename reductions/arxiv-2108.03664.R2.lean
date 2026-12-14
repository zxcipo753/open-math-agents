import OMAStatements.S_arxiv_2108_03664

/-!
Reduction R1 for `arxiv-2108.03664`.

Splits non-existence of simultaneous base-`b` and base-`c` Trott numbers (`b ≠ c`) by parity of `b`:
* `H1`: even base `b`;
* `H2`: odd base `b`.
-/

namespace OMA.R_arxiv_2108_03664_R2

open OMA.S_arxiv_2108_03664

/-- No real number is Trott in both an even base `b` and a distinct base `c`. -/
def H1 : Prop :=
  ∀ (b c : ℕ) (x : ℝ), Even b → b ≠ c → IsTrott b x → IsTrott c x → False

/-- No real number is Trott in both an odd base `b` and a distinct base `c`. -/
def H2 : Prop :=
  ∀ (b c : ℕ) (x : ℝ), Odd b → b ≠ c → IsTrott b x → IsTrott c x → False

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_03664.main := by
  intro h1 h2 b c x hne hb hc
  rcases Nat.even_or_odd b with hev | hodd
  · exact h1 b c x hev hne hb hc
  · exact h2 b c x hodd hne hb hc

end OMA.R_arxiv_2108_03664_R2
