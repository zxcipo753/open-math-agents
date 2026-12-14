import OMAStatements.S_arxiv_2412_08399
import Mathlib

/-!
# Enumeration Existence and Coordinate-Limit Decomposition (arxiv-2412.08399)

Decouples the existence of a Mex enumeration (`H1`) from the existence of asymptotic
slopes for its first coordinate (`H2`) and its second and third coordinates (`H3`),
assembling product convergence in `ℝ × ℝ × ℝ`.
-/

namespace OMA.R_arxiv_2412_08399_R2

open OMA.S_arxiv_2412_08399

/-- Existence of a Mex enumeration `v : ℕ → Position`. -/
def H1 : Prop :=
  ∃ v : ℕ → Position, IsMexEnumeration v

/-- First-coordinate slope convergence for every Mex enumeration. -/
def H2 : Prop :=
  ∀ v : ℕ → Position, IsMexEnumeration v →
    ∃ a : ℝ, Filter.Tendsto (fun n : ℕ => (v n).1 / (n : ℝ)) Filter.atTop (nhds a)

/-- Second- and third-coordinate slope convergence for every Mex enumeration. -/
def H3 : Prop :=
  ∀ v : ℕ → Position, IsMexEnumeration v →
    (∃ b : ℝ, Filter.Tendsto (fun n : ℕ => (v n).2.1 / (n : ℝ)) Filter.atTop (nhds b)) ∧
    (∃ c : ℝ, Filter.Tendsto (fun n : ℕ => (v n).2.2 / (n : ℝ)) Filter.atTop (nhds c))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2412_08399.main := by
  intro h1 h2 h3
  rcases h1 with ⟨v, hv⟩
  rcases h2 v hv with ⟨a, ha⟩
  rcases h3 v hv with ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
  exact ⟨v, hv, a, b, c, ha.prodMk_nhds (hb.prodMk_nhds hc)⟩

end OMA.R_arxiv_2412_08399_R2
