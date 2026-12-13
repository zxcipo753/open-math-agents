import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H1_R1
import Mathlib

/-!
# Cyclicity, Unit-Circle Normalization, and Quadratic vs. Higher-Order Split for 1D Artin L-Functions

Refines `wp-artin-conjecture-l-functions.R1.H1.R1.H2` (Hecke's theorem for faithful 1-dimensional
Galois characters `χ : (M ≃ₐ[K] M) →* ℂ`) by unconditionally proving:
1. Every faithful character `χ` embeds the finite Galois group `M ≃ₐ[K] M` into `ℂˣ`, so
   `IsCyclic (M ≃ₐ[K] M)`.
2. By Lagrange's theorem, `(χ g) ^ (Nat.card (M ≃ₐ[K] M)) = 1` and `‖χ g‖ = 1` for every
   `g : M ≃ₐ[K] M`.
3. Nontriviality `∃ g, χ g ≠ 1` forces `2 ≤ Nat.card (M ≃ₐ[K] M)`.
4. When `Nat.card (M ≃ₐ[K] M) = 2`, every value `χ g` satisfies `χ g = 1 ∨ χ g = -1` (quadratic
   characters, `H1`), separated from higher-order cyclic characters `3 ≤ Nat.card (M ≃ₐ[K] M)` (`H2`).
-/

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1_H2_R1

private lemma isCyclic_of_injective_monoidHom_complex {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂ) (hinj : Function.Injective χ) : IsCyclic G := by
  have : Fintype G := Fintype.ofFinite G
  exact isCyclic_of_injective_ringHom χ hinj

private lemma char_pow_card_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂ) (g : G) : χ g ^ Nat.card G = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]

private lemma char_norm_eq_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂ) (g : G) : ‖χ g‖ = 1 := by
  have : Fintype G := Fintype.ofFinite G
  have hpow : ‖χ g‖ ^ Nat.card G = 1 := by
    rw [← norm_pow, char_pow_card_eq_one, norm_one]
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hnn : 0 ≤ ‖χ g‖ := norm_nonneg _
  rcases lt_trichotomy ‖χ g‖ 1 with hlt | heq | hgt
  · have : ‖χ g‖ ^ Nat.card G < 1 := pow_lt_one₀ hnn hlt hpos.ne'
    linarith
  · exact heq
  · have : 1 < ‖χ g‖ ^ Nat.card G := one_lt_pow₀ hgt hpos.ne'
    linarith

/-- Quadratic (`[M : K] = 2`) real-valued faithful Galois characters (`χ g = 1 ∨ χ g = -1`). -/
def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (χ : (M ≃ₐ[K] M) →* ℂ),
    Function.Injective χ → Nat.card (M ≃ₐ[K] M) = 2 →
    (∀ g : M ≃ₐ[K] M, χ g = 1 ∨ χ g = -1) → (∃ g, χ g = -1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s : ℂ,
          ((∀ τ : M ≃ₐ[K] M, IsInInertia τ q → τ = 1) →
            f p s = (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
          ((∃ τ : M ≃ₐ[K] M, IsInInertia τ q ∧ τ ≠ 1) →
            f p s = 1)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

/-- Higher-order (`3 ≤ [M : K]`) cyclic faithful unit-circle Galois characters. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (χ : (M ≃ₐ[K] M) →* ℂ),
    Function.Injective χ → IsCyclic (M ≃ₐ[K] M) → 3 ≤ Nat.card (M ≃ₐ[K] M) →
    (∀ g : M ≃ₐ[K] M, (χ g) ^ Nat.card (M ≃ₐ[K] M) = 1 ∧ ‖χ g‖ = 1) →
    (∃ g, χ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s : ℂ,
          ((∀ τ : M ≃ₐ[K] M, IsInInertia τ q → τ = 1) →
            f p s = (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
          ((∃ τ : M ≃ₐ[K] M, IsInInertia τ q ∧ τ ≠ 1) →
            f p s = 1)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1.H2 := by
  intro h1 h2 K M _ _ _ _ _ _ _ χ hinj _ hnt f hf
  have hcyc : IsCyclic (M ≃ₐ[K] M) := isCyclic_of_injective_monoidHom_complex χ hinj
  have hcard2 : 2 ≤ Nat.card (M ≃ₐ[K] M) := by
    obtain ⟨g, hg⟩ := hnt
    have hg1 : g ≠ 1 := fun h => hg (h ▸ map_one χ)
    have : Fintype (M ≃ₐ[K] M) := Fintype.ofFinite (M ≃ₐ[K] M)
    rw [Nat.card_eq_fintype_card]
    have : Nontrivial (M ≃ₐ[K] M) := ⟨⟨g, 1, hg1⟩⟩
    exact Fintype.one_lt_card
  rcases eq_or_lt_of_le hcard2 with h2eq | h3ge
  · have hpm : ∀ g : M ≃ₐ[K] M, χ g = 1 ∨ χ g = -1 := by
      intro g
      have hsq : (χ g) ^ 2 = 1 := by
        simpa [h2eq] using char_pow_card_eq_one χ g
      exact sq_eq_one_iff.mp hsq
    have hneg : ∃ g : M ≃ₐ[K] M, χ g = -1 := by
      obtain ⟨g, hg⟩ := hnt
      refine ⟨g, (hpm g).resolve_left hg⟩
    exact h1 K M χ hinj h2eq.symm hpm hneg f hf
  · refine h2 K M χ hinj hcyc h3ge (fun g => ⟨char_pow_card_eq_one χ g, char_norm_eq_one χ g⟩) hnt f hf

end OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1_H2_R1
