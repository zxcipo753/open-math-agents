import OMAStatements.S_mo_120211

/-!
# Reduce mo-120211 by splitting Mac Lane's planarity criterion into necessity and sufficiency

Decomposes Mac Lane's planarity equivalence for finite simple graphs into the forward direction
(every planar graph admits a 2-basis of its mod-2 cycle space, `H1`) and the reverse direction
(existence of a 2-basis implies planarity, `H2`).
-/

namespace OMA.R_mo_120211_R2

open OMA.S_mo_120211

/-- Necessity: every finite planar graph admits a 2-basis of its `ZMod 2` cycle space. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Planar G →
    ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2),
      (∀ i, IsFlow (b i)) ∧
      (∀ x : Edge G → ZMod 2, IsFlow x →
        ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
      ∀ e, Nat.card {i : Fin k // b i e ≠ 0} ≤ 2

/-- Sufficiency: existence of a 2-basis of the `ZMod 2` cycle space implies planarity. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2),
      (∀ i, IsFlow (b i)) ∧
      (∀ x : Edge G → ZMod 2, IsFlow x →
        ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
      ∀ e, Nat.card {i : Fin k // b i e ≠ 0} ≤ 2) →
    Planar G

theorem main : H1 → H2 → type_of% @OMA.S_mo_120211.main := by
  intro h1 h2 n G
  exact ⟨h1 n G, h2 n G⟩

end OMA.R_mo_120211_R2
