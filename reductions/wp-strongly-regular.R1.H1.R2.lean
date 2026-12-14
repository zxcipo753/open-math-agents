import OMAReductions.R_wp_strongly_regular_R1

/-!
# Reduction of Strongly Regular Geodetic Graphs (`μ = 1, λ ≥ 1`) to Partial Linear Spaces

By the Blokhuis-Brouwer clique decomposition, every non-complete strongly regular graph with
`μ = 1` and `λ ≥ 1` has maximal cliques of uniform size `s = λ + 2 ≥ 3` forming a partial
linear space of uniform point degree `r ≥ 2` on `n = 1 + r(s - 1) + r(r - 1)(s - 1)^2` points
in which every non-collinear pair has a unique common collinear neighbor:

- `H1`: Existence of such a partial linear space `(s, r, ℬ)` with `s ≥ 3` and `r ≥ 2`.
- `H2`: Collinearity-graph theorem: the collinearity graph of any such partial linear space
  is a non-complete strongly regular graph with parameters `(n, r(s - 1), s - 2, 1)`.
-/

namespace OMA.R_wp_strongly_regular_R1_H1_R2

open OMA.S_wp_strongly_regular
open scoped Classical

/-- Subgoal 1: Existence of a partial linear space on `n = 1 + r(s - 1) + r(r - 1)(s - 1)^2`
points (`s ≥ 3`, `r ≥ 2`) with `s`-element blocks, uniform point degree `r`, pairwise block
intersections of size at most `1`, and unique two-block paths between non-collinear points. -/
def H1 : Prop :=
  ∃ (s r : ℕ), 3 ≤ s ∧ 2 ≤ r ∧
    let n := 1 + r * (s - 1) + r * (r - 1) * (s - 1) ^ 2
    ∃ (ℬ : Finset (Finset (Fin n))),
      (∀ B ∈ ℬ, B.card = s) ∧
      (∀ v : Fin n, (ℬ.filter (fun B => v ∈ B)).card = r) ∧
      (∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) ∧
      (∀ u v : Fin n, u ≠ v → (∀ B ∈ ℬ, ¬ (u ∈ B ∧ v ∈ B)) →
        ∃! w : Fin n,
          (u ≠ w ∧ ∃ B₁ ∈ ℬ, u ∈ B₁ ∧ w ∈ B₁) ∧
          (v ≠ w ∧ ∃ B₂ ∈ ℬ, v ∈ B₂ ∧ w ∈ B₂))

/-- Subgoal 2: The collinearity graph of any partial linear space satisfying the four
conditions of `H1` is a non-complete strongly regular graph with parameters
`(n, r(s - 1), s - 2, 1)`. -/
def H2 : Prop :=
  ∀ (s r : ℕ), 3 ≤ s → 2 ≤ r →
    let n := 1 + r * (s - 1) + r * (r - 1) * (s - 1) ^ 2
    ∀ (ℬ : Finset (Finset (Fin n))),
      (∀ B ∈ ℬ, B.card = s) →
      (∀ v : Fin n, (ℬ.filter (fun B => v ∈ B)).card = r) →
      (∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → (B₁ ∩ B₂).card ≤ 1) →
      (∀ u v : Fin n, u ≠ v → (∀ B ∈ ℬ, ¬ (u ∈ B ∧ v ∈ B)) →
        ∃! w : Fin n,
          (u ≠ w ∧ ∃ B₁ ∈ ℬ, u ∈ B₁ ∧ w ∈ B₁) ∧
          (v ≠ w ∧ ∃ B₂ ∈ ℬ, v ∈ B₂ ∧ w ∈ B₂)) →
      let G : SimpleGraph (Fin n) :=
        { Adj := fun u v => u ≠ v ∧ ∃ B ∈ ℬ, u ∈ B ∧ v ∈ B
          symm := ⟨fun _ _ ⟨hne, B, hB, hu, hv⟩ => ⟨hne.symm, B, hB, hv, hu⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
      G.IsSRGWith n (r * (s - 1)) (s - 2) 1 ∧ G ≠ ⊤

theorem main : H1 → H2 → OMA.R_wp_strongly_regular_R1.H1 := by
  intro h1 h2
  rcases h1 with ⟨s, r, hs, hr, ℬ, hcard, hdeg, hinter, huniq⟩
  let n := 1 + r * (s - 1) + r * (r - 1) * (s - 1) ^ 2
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ ∃ B ∈ ℬ, u ∈ B ∧ v ∈ B
      symm := ⟨fun _ _ ⟨hne, B, hB, hu, hv⟩ => ⟨hne.symm, B, hB, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  obtain ⟨hsrg, hne⟩ := h2 s r hs hr ℬ hcard hdeg hinter huniq
  exact ⟨Fin n, inferInstance, G, inferInstance, n, r * (s - 1), s - 2,
    hsrg, by omega, hne⟩

end OMA.R_wp_strongly_regular_R1_H1_R2
