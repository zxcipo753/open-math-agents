import OMAStatements.S_arxiv_2006_11634

/-!
# Reduction for arXiv:2006.11634

We unconditionally prove `step 0 = 0` and hence `(step^[n]) 0 = 0 → 0`, discharging the
fixed point `x = 0`. Nonzero real seeds are split by sign into negative (`H1`) and
positive (`H2`) real numbers.
-/

namespace OMA.R_arxiv_2006_11634_R3

open Filter
open scoped Topology

private lemma step_zero : OMA.S_arxiv_2006_11634.step 0 = 0 := by
  unfold OMA.S_arxiv_2006_11634.step
  norm_num

private lemma iter_step_zero (n : ℕ) : (OMA.S_arxiv_2006_11634.step^[n]) 0 = 0 :=
  Function.iterate_fixed step_zero n

def H1 : Prop :=
  ∀ x : ℝ, x < 0 →
    Tendsto (fun n : ℕ => (OMA.S_arxiv_2006_11634.step^[n]) x) atTop (𝓝 0) ∨
    ∃ N : ℕ, ∀ m : ℕ,
      Int.floor ((OMA.S_arxiv_2006_11634.step^[N + m]) x) =
        OMA.S_arxiv_2006_11634.floorCycle ⟨m % 29, Nat.mod_lt m (by decide)⟩

def H2 : Prop :=
  ∀ x : ℝ, 0 < x →
    Tendsto (fun n : ℕ => (OMA.S_arxiv_2006_11634.step^[n]) x) atTop (𝓝 0) ∨
    ∃ N : ℕ, ∀ m : ℕ,
      Int.floor ((OMA.S_arxiv_2006_11634.step^[N + m]) x) =
        OMA.S_arxiv_2006_11634.floorCycle ⟨m % 29, Nat.mod_lt m (by decide)⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2006_11634.main := by
  intro h1 h2 x
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · exact h1 x hneg
  · left
    simp [iter_step_zero]
  · exact h2 x hpos

end OMA.R_arxiv_2006_11634_R3
