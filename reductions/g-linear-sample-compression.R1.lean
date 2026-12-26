import OMAStatements.S_g_linear_sample_compression

/-!
# Low-VC-Dimension (`d ≤ 1`) vs. General-VC-Dimension (`2 ≤ d`) Split for Linear Sample Compression

Splits the linear-size sample compression conjecture into:
1. `H1`: Concept classes of VC dimension at most `1`.
2. `H2`: Concept classes of VC dimension at least `2`.

Monotonicity of `compressible H k` in the size budget `k` combines the two constants via `max`.
-/

namespace OMA.R_g_linear_sample_compression_R1

open OMA.S_g_linear_sample_compression

private lemma compressible_mono {X : Type} {H : Set (X → Bool)} {k1 k2 : Nat}
    (hle : k1 ≤ k2) (hc : compressible H k1) : compressible H k2 := by
  obtain ⟨enc, dec, h⟩ := hc
  refine ⟨enc, dec, fun S hS => ?_⟩
  obtain ⟨hsub, hcard, hag⟩ := h S hS
  exact ⟨hsub, le_trans hcard hle, hag⟩

def H1 : Prop :=
  ∃ C : Nat, ∀ (X : Type) (H : Set (X → Bool)) (d : Nat),
    d ≤ 1 → (∀ A : Finset X, shatters H A → A.card ≤ d) → compressible H (C * d)

def H2 : Prop :=
  ∃ C : Nat, ∀ (X : Type) (H : Set (X → Bool)) (d : Nat),
    2 ≤ d → (∀ A : Finset X, shatters H A → A.card ≤ d) → compressible H (C * d)

theorem main : H1 → H2 → type_of% @OMA.S_g_linear_sample_compression.main := by
  intro h1 h2
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨max C1 C2, fun X H d hvc => ?_⟩
  by_cases hd : d ≤ 1
  · exact compressible_mono (Nat.mul_le_mul_right d (Nat.le_max_left C1 C2)) (hC1 X H d hd hvc)
  · exact compressible_mono (Nat.mul_le_mul_right d (Nat.le_max_right C1 C2))
      (hC2 X H d (by omega) hvc)

end OMA.R_g_linear_sample_compression_R1
