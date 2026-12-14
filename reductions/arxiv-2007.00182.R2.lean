import OMAStatements.S_arxiv_2007_00182
import Mathlib

/-!
# Pentagon Case and Mod-4 Prime Split of Planar Odd-Cycle Homomorphism (arxiv-2007.00182)

Separates the flagship `p = 5` (pentagon) case from higher primes `p ≥ 7` split into
`p ≡ 1 [MOD 4]` and `p ≡ 3 [MOD 4]`.
-/

namespace OMA.R_arxiv_2007_00182_R2

open SimpleGraph OMA.S_arxiv_2007_00182

/-- Prime `p = 5` (homomorphism into `C_5`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
    G.egirth = (5 : ℕ∞) →
    (∀ (v : V) (w : G.Walk v v), w.IsCycle → 5 < w.length → 15 < w.length) →
      Nonempty (G →g cycleGraph 5)

/-- Primes `p ≥ 7` with `p ≡ 1 [MOD 4]`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 1 →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
      G.egirth = (p : ℕ∞) →
      (∀ (v : V) (w : G.Walk v v), w.IsCycle → p < w.length → p * (p - 2) < w.length) →
        Nonempty (G →g cycleGraph p)

/-- Primes `p ≥ 7` with `p ≡ 3 [MOD 4]`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
      G.egirth = (p : ℕ∞) →
      (∀ (v : V) (w : G.Walk v v), w.IsCycle → p < w.length → p * (p - 2) < w.length) →
        Nonempty (G →g cycleGraph p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2007_00182.main := by
  intro h1 h2 h3 p hp hp5 V _ G hpl hg hcyc
  by_cases h5 : p = 5
  · subst h5
    exact h1 V G hpl hg hcyc
  · have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have hge7 : 7 ≤ p := by rcases hodd with ⟨k, rfl⟩; omega
    rcases hodd with ⟨k, rfl⟩
    by_cases hk : k % 2 = 0
    · exact h2 (2 * k + 1) hp hge7 (by omega) V G hpl hg hcyc
    · exact h3 (2 * k + 1) hp hge7 (by omega) V G hpl hg hcyc

end OMA.R_arxiv_2007_00182_R2
