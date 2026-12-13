import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1
import Mathlib

/-! # Topological recognition in dimensions five and six via the Stallings route

The parent step `H3` asks: a compact, path-connected, second-countable smooth `n`-manifold `M`
(`n = 5, 6`) that is homotopy equivalent to the unit sphere `S^n` is homeomorphic to `S^n`.

We follow the classical proof of the generalized Poincare conjecture through open manifolds
(Stallings 1960, Zeeman 1961; Newman 1966 and Connell 1967 in the topological category):

- `H1` (punctured homotopy spheres): for every point `p` of such an `M`, the open manifold
  `M \ {p}` is contractible (Hurewicz and Whitehead, since removing a point kills the top
  homology and keeps `π₁` trivial when `n ≥ 3`) and simply connected at infinity (a small
  punctured coordinate ball is `S^{n-1} × (0,1)`, which is simply connected).
- `H2` (Stallings / Newman / Connell recognition of `ℝⁿ`): a Hausdorff, second-countable,
  contractible topological `n`-manifold (`n = 5, 6`) which is simply connected at infinity
  is homeomorphic to `ℝⁿ`.

`main` assembles them: `M` is non-empty (it receives a map from the sphere), so pick `p : M`.
By `H1` and `H2`, the open subset `M \ {p}` (with its induced charts) is homeomorphic to
`ℝⁿ`, so `ℝⁿ` embeds into the compact Hausdorff space `M` with complement exactly `{p}`.
Uniqueness of the one-point compactification gives `M ≃ₜ OnePoint ℝⁿ`, and stereographic
projection gives `OnePoint ℝⁿ ≃ₜ S^n`.

Simple connectivity at infinity of a space `N` is written out explicitly: every compact `K`
lies in a compact `L` such that each loop in `N \ L` contracts, relative to its base point,
inside `N \ K`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H3_R1

open Metric Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval

/-- Punctured homotopy spheres of dimension five or six are contractible and simply
connected at infinity. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ∈ ({5, 6} : Set ℕ) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M],
      let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      M ≃ₕ S → ∀ p : M,
        ContractibleSpace ↥({p}ᶜ : Set M) ∧
        ∀ K : Set ↥({p}ᶜ : Set M), IsCompact K →
          ∃ L : Set ↥({p}ᶜ : Set M), IsCompact L ∧ K ⊆ L ∧
            ∀ (x : ↥({p}ᶜ : Set M)) (γ : Path x x), (∀ t, γ t ∉ L) →
              ∃ H : C(I × I, ↥({p}ᶜ : Set M)), (∀ z, H z ∉ K) ∧
                (∀ t, H (0, t) = γ t) ∧ (∀ t, H (1, t) = x) ∧
                ∀ s, H (s, 0) = x ∧ H (s, 1) = x

/-- Stallings / Newman / Connell: a contractible topological manifold of dimension five or
six which is simply connected at infinity is homeomorphic to Euclidean space. -/
def H2 : Prop :=
  ∀ (n : ℕ), n ∈ ({5, 6} : Set ℕ) →
    ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [SecondCountableTopology N],
      ContractibleSpace N →
      (∀ K : Set N, IsCompact K →
        ∃ L : Set N, IsCompact L ∧ K ⊆ L ∧
          ∀ (x : N) (γ : Path x x), (∀ t, γ t ∉ L) →
            ∃ H : C(I × I, N), (∀ z, H z ∉ K) ∧
              (∀ t, H (0, t) = γ t) ∧ (∀ t, H (1, t) = x) ∧
              ∀ s, H (s, 0) = x ∧ H (s, 1) = x) →
      Nonempty (N ≃ₜ EuclideanSpace ℝ (Fin n))

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1.H3 := by
  intro h1 h2 n hn M _ _ _ _ _ _ _ S hequiv
  obtain ⟨p⟩ : Nonempty M :=
    ⟨hequiv.invFun ⟨EuclideanSpace.single 0 1, by
      show _ ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      simp⟩⟩
  obtain ⟨hc, hs⟩ := h1 n hn M hequiv p
  let U : Opens M := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  obtain ⟨e⟩ := h2 n hn U hc hs
  let f : EuclideanSpace ℝ (Fin n) → M := fun z => ((e.symm z : U) : M)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hr : range f = {p}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (e.symm z).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [f]⟩
  exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq p f hf hr).symm.trans
    (onePointEquivSphereOfFinrankEq (by simp))⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H3_R1
