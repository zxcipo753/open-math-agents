import OMAStatements.S_arxiv_2607_23662
import Mathlib

/-!
# Base-Witness and Inductive-Step Reduction for Powers of Two Starting With Their Exponent (arxiv-2607.23662)

Reduces the infinitude of positive integers `m` whose decimal representation is a prefix of
`2^m` to an initial witness (`H1`) and an unbounded step producing a strictly larger witness
above any given one (`H2`).
-/

namespace OMA.R_arxiv_2607_23662_R1

open OMA.S_arxiv_2607_23662

/-- Initial positive integer `m₀` whose decimal expansion prefixes `2^m₀`. -/
def H1 : Prop :=
  ∃ m₀ k₀ : ℕ, 0 < m₀ ∧ m₀ * 10 ^ k₀ ≤ 2 ^ m₀ ∧ 2 ^ m₀ < (m₀ + 1) * 10 ^ k₀

/-- Inductive step: above every such `m`, there is a strictly larger one `m'`. -/
def H2 : Prop :=
  ∀ m : ℕ, (0 < m ∧ ∃ k : ℕ, m * 10 ^ k ≤ 2 ^ m ∧ 2 ^ m < (m + 1) * 10 ^ k) →
    ∃ m' : ℕ, m < m' ∧ 0 < m' ∧ ∃ k' : ℕ, m' * 10 ^ k' ≤ 2 ^ m' ∧ 2 ^ m' < (m' + 1) * 10 ^ k'

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_23662.main := by
  intro h1 h2
  rcases h1 with ⟨m₀, k₀, hm0, hlo0, hhi0⟩
  choose next hlt hpos hmem using h2
  let seq : ℕ → {m : ℕ // 0 < m ∧ ∃ k : ℕ, m * 10 ^ k ≤ 2 ^ m ∧ 2 ^ m < (m + 1) * 10 ^ k} :=
    Nat.rec ⟨m₀, hm0, k₀, hlo0, hhi0⟩ (fun _ x => ⟨next x.1 x.2, hpos x.1 x.2, hmem x.1 x.2⟩)
  have hmono : StrictMono (fun n => (seq n).1) :=
    strictMono_nat_of_lt_succ (fun n => hlt (seq n).1 (seq n).2)
  exact Set.infinite_of_injective_forall_mem hmono.injective (fun n => (seq n).2)

end OMA.R_arxiv_2607_23662_R1
