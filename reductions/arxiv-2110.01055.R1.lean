import OMAStatements.S_arxiv_2110_01055

/-!
# Small-Block vs. General Foulkes Reduction for `arxiv-2110.01055`

In `main`, we settle the boundary cases `a = b` (using the `S_{a^2}`-invariant identity kernel)
and `a = 1` (where both `uniformPartitions b 1` and `uniformPartitions b b` are singletons,
settled by the constant-`1` kernel). The remaining strict cases `2 ≤ a < b` are split into:
- `H1`: small block sizes `2 ≤ a ≤ 5`, `a < b` (the classically settled cases),
- `H2`: general open Foulkes regime `6 ≤ a`, `a < b`.
-/

open OMA.S_arxiv_2110_01055

namespace OMA.R_arxiv_2110_01055_R1

private lemma permAct_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (P Q : Finset (Finset (Fin n))) :
    permAct σ P = permAct σ Q ↔ P = Q := by
  constructor
  · intro h
    have hinv : permAct σ⁻¹ (permAct σ P) = permAct σ⁻¹ (permAct σ Q) := congrArg (permAct σ⁻¹) h
    have hcancel : ∀ R : Finset (Finset (Fin n)), permAct σ⁻¹ (permAct σ R) = R := by
      intro R
      ext B
      simp only [permAct, Finset.mem_image]
      constructor
      · rintro ⟨B', ⟨B'', hB'', rfl⟩, rfl⟩
        have : (B''.map σ.toEmbedding).map σ⁻¹.toEmbedding = B'' := by
          ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
            have : z = x := by simpa using hy
            rwa [← this]
          · intro hx
            exact ⟨σ x, ⟨x, hx, rfl⟩, by simp⟩
        rwa [this]
      · intro hB
        refine ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
          have : z = x := by simpa using hy
          rwa [← this]
        · intro hx
          exact ⟨σ x, ⟨x, hx, rfl⟩, by simp⟩
    rwa [hcancel P, hcancel Q] at hinv
  · rintro rfl; rfl

private lemma uniformPartitions_one_nonempty (b : ℕ) :
    (uniformPartitions (1 * b) 1).Nonempty := by
  classical
  let P : Finset (Finset (Fin (1 * b))) := Finset.univ.image (fun x : Fin (1 * b) => ({x} : Finset (Fin (1 * b))))
  refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨x, -, rfl⟩
    simp
  · intro x
    refine ⟨{x}, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, Finset.mem_singleton_self x⟩, ?_⟩
    rintro B ⟨hB, hxB⟩
    rcases Finset.mem_image.mp hB with ⟨y, -, rfl⟩
    rw [Finset.mem_singleton.mp hxB]

private lemma uniformPartitions_full_subsingleton (b : ℕ) (hb : 0 < b) :
    ∀ Q₁ Q₂, Q₁ ∈ uniformPartitions (1 * b) b → Q₂ ∈ uniformPartitions (1 * b) b → Q₁ = Q₂ := by
  classical
  intro Q₁ Q₂ hQ₁ hQ₂
  have huniq : ∀ Q, Q ∈ uniformPartitions (1 * b) b → Q = {Finset.univ} := by
    intro Q hQ
    have hU := (Finset.mem_filter.mp hQ).2
    have hcard_univ : (Finset.univ : Finset (Fin (1 * b))).card = b := by simp
    have hmem_univ : Finset.univ ∈ Q := by
      obtain ⟨B, ⟨hBQ, _⟩, _⟩ := hU.2 ⟨0, by omega⟩
      have hBeq : B = Finset.univ := Finset.eq_univ_of_card B (by rw [hU.1 B hBQ, Fintype.card_fin, one_mul])
      rwa [← hBeq]
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hBQ
      exact Finset.eq_univ_of_card B (by rw [hU.1 B hBQ, Fintype.card_fin, one_mul])
    · rintro rfl
      exact hmem_univ
  rw [huniq Q₁ hQ₁, huniq Q₂ hQ₂]

/-- Small-block regime (`2 ≤ a ≤ 5`, `a < b`) of Foulkes' conjecture. -/
def H1 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ 5 → a < b →
    ∃ K : Finset (Finset (Fin (a * b))) → Finset (Finset (Fin (a * b))) → ℂ,
      (∀ σ : Equiv.Perm (Fin (a * b)), ∀ P Q, K (permAct σ P) (permAct σ Q) = K P Q) ∧
      ∀ f : Finset (Finset (Fin (a * b))) → ℂ,
        (∀ P ∈ uniformPartitions (a * b) a,
          ∑ Q ∈ uniformPartitions (a * b) b, K P Q * f Q = 0) →
        ∀ Q ∈ uniformPartitions (a * b) b, f Q = 0

/-- General open Foulkes regime (`6 ≤ a`, `a < b`). -/
def H2 : Prop :=
  ∀ a b : ℕ, 6 ≤ a → a < b →
    ∃ K : Finset (Finset (Fin (a * b))) → Finset (Finset (Fin (a * b))) → ℂ,
      (∀ σ : Equiv.Perm (Fin (a * b)), ∀ P Q, K (permAct σ P) (permAct σ Q) = K P Q) ∧
      ∀ f : Finset (Finset (Fin (a * b))) → ℂ,
        (∀ P ∈ uniformPartitions (a * b) a,
          ∑ Q ∈ uniformPartitions (a * b) b, K P Q * f Q = 0) →
        ∀ Q ∈ uniformPartitions (a * b) b, f Q = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2110_01055.main := by
  intro h1 h2 a b ha hab
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun P Q => if P = Q then 1 else 0, ?_, ?_⟩
    · intro σ P Q
      simp [permAct_eq_iff]
    · intro f hf Q hQ
      have hQ0 := hf Q hQ
      simpa [hQ] using hQ0
  · by_cases ha1 : a = 1
    · subst ha1
      refine ⟨fun _ _ => 1, fun _ _ _ => rfl, ?_⟩
      intro f hf Q hQ
      obtain ⟨P₀, hP₀⟩ := uniformPartitions_one_nonempty b
      have h0 := hf P₀ hP₀
      have hsingle : uniformPartitions (1 * b) b = {Q} := by
        ext R
        simp only [Finset.mem_singleton]
        exact ⟨fun hR => uniformPartitions_full_subsingleton b (by omega) R Q hR hQ,
               fun hR => hR ▸ hQ⟩
      rw [hsingle] at h0
      simpa using h0
    · by_cases ha5 : a ≤ 5
      · exact h1 a b (by omega) ha5 hlt
      · exact h2 a b (by omega) hlt

end OMA.R_arxiv_2110_01055_R1
