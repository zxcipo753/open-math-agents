import OMAStatements.S_arxiv_2106_03174

/-!
Reduction R1 for `arxiv-2106.03174`.

Splits the `n^(-3/2)` return-probability decay bound for transient vertex-transitive graphs by
finiteness of the vertex set `V`:
* `H1`: finite graphs (`Finite V`);
* `H2`: infinite locally finite vertex-transitive graphs (`Infinite V`).
-/

namespace OMA.R_arxiv_2106_03174_R3

open OMA.S_arxiv_2106_03174

/-- Return-probability decay bound on finite connected vertex-transitive graphs. -/
def H1 : Prop :=
  ∀ (V : Type), Finite V → ∀ (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, Summable (retProb G v) →
      Asymptotics.IsBigO Filter.atTop (retProb G v)
        (fun n : ℕ => specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2))

/-- Return-probability decay bound on infinite connected locally finite vertex-transitive graphs. -/
def H2 : Prop :=
  ∀ (V : Type), Infinite V → ∀ (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, Summable (retProb G v) →
      Asymptotics.IsBigO Filter.atTop (retProb G v)
        (fun n : ℕ => specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_03174.main := by
  intro h1 h2 V G hconn hlf hvt v hsum
  by_cases hfin : Finite V
  · exact h1 V hfin G hconn hlf hvt v hsum
  · exact h2 V (not_finite_iff_infinite.mp hfin) G hconn hlf hvt v hsum

end OMA.R_arxiv_2106_03174_R3
