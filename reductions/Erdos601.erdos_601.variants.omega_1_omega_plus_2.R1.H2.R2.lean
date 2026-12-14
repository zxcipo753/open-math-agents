import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1

/-!
# Triangle-Free vs. Triangle-Containing Split for `Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1.H2`

Splits the independent-set extraction core for ray-free, `K_{ℵ₀}`-free, `K_{ℵ₀, ℵ₀}`-free graphs
on `(ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType` cleanly by triangle-freeness:
- `H1`: triangle-free graphs (`G.CliqueFree 3`);
- `H2`: graphs containing a triangle (`¬ G.CliqueFree 3`).
-/

namespace OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R2

open Ordinal

/-- Triangle-free ray-free graphs on `(ω_ 1 ^ (ω + 2)).ToType`. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
    G.CliqueFree 3 →
    (¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) →
    (∀ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType, Function.Injective f →
      ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)) →
    (∀ f g : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f → Function.Injective g →
      (∀ i j, f i ≠ g j) → ¬ ∀ i j, G.Adj (f i) (g j)) →
    ∃ s : Set (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      G.IsIndepSet s ∧ typeLT s = (ω_ 1 ^ (ω + 2) : Ordinal.{0})

/-- Triangle-containing ray-free graphs on `(ω_ 1 ^ (ω + 2)).ToType`. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
    ¬ G.CliqueFree 3 →
    (¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) →
    (∀ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType, Function.Injective f →
      ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)) →
    (∀ f g : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f → Function.Injective g →
      (∀ i j, f i ≠ g j) → ¬ ∀ i j, G.Adj (f i) (g j)) →
    ∃ s : Set (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      G.IsIndepSet s ∧ typeLT s = (ω_ 1 ^ (ω + 2) : Ordinal.{0})

theorem main :
    H1 → H2 → OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1.H2 := by
  intro h1 h2 G hray hclq hbip
  by_cases htf : G.CliqueFree 3
  · exact h1 G htf hray hclq hbip
  · exact h2 G htf hray hclq hbip

end OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H2_R2
