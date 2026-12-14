import FormalConjectures.ErdosProblems.«168»

/-!
# Limit Existence (Graham–Spencer–Witsenhausen) and Limit Irrationality Split for Erdős 168 Part (ii) (`R2`)

Splits `Erdos168.erdos_168.parts.ii` (`Irrational (atTop.limsup (fun N => (F N / N : ℝ)))`) into:
- `H1`: Existence of the limit `lim_{N → ∞} F(N) / N` (Graham–Spencer–Witsenhausen).
- `H2`: Irrationality of any limit `x` of `F(N) / N`.

Uses `Filter.Tendsto.limsup_eq` unconditionally to identify `limsup` with `x`.
-/

namespace OMA.R_Erdos168_erdos_168_parts_ii_R2

open Filter Topology Erdos168

/-- Existence of the limit `F(N) / N` as `N → ∞`. -/
def H1 : Prop :=
  ∃ x : ℝ, Tendsto (fun N => (F N / N : ℝ)) atTop (𝓝 x)

/-- Any limit of `F(N) / N` is irrational. -/
def H2 : Prop :=
  ∀ x : ℝ, Tendsto (fun N => (F N / N : ℝ)) atTop (𝓝 x) → Irrational x

theorem main : H1 → H2 → type_of% @Erdos168.erdos_168.parts.ii := by
  intro h1 h2
  rcases h1 with ⟨x, hx⟩
  rw [hx.limsup_eq]
  exact h2 x hx

end OMA.R_Erdos168_erdos_168_parts_ii_R2
