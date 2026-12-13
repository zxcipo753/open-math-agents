import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R4

/-!
# Unconditional Double-Counting Discharge of Super-`√N` Sets and Even-Support Split for `Erdos40.erdos_40.variants.weaker.R4.H2`

Unconditionally proves by exact fiberwise double counting on `(A ∩ [1, M]) × (A ∩ [1, M])` that
`(|A ∩ [1, M]|)^2 ≤ ∑_{n ≤ 2M} r_A(n)`, where `r_A(n) = |{a ≤ n | a ∈ A ∧ n - a ∈ A}|`.
Consequently, any set `A : Set ℕ` with unbounded `|A ∩ [1, M]|^2 / (2M + 1)` automatically has
unbounded additive representations `r_A(n)` (for every `K`, pick `M` with `K * (2M + 1) < |A ∩ [1, M]|^2`
and apply pigeonhole over `n ∈ [0, 2M]`).

Using pointwise minimum `g n = min (g₁ n) (g₂ n)` to combine diverging weights across complementary
classes of sets, this reduces `Erdos40.erdos_40.variants.weaker.R4.H2` to `O(√M)`-sparse sets
(`∃ B, ∀ M, |A ∩ [1, M]|^2 ≤ B * (2 * M + 1)`), split cleanly into:
- `H1`: `O(√M)`-sparse sets meeting infinitely many even integers (`(A ∩ {n | Even n}).Infinite`);
- `H2`: `O(√M)`-sparse sets meeting only finitely many even integers (`(A ∩ {n | Even n}).Finite`).
-/

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R4_H2_R2

open scoped Classical

private lemma card_sq_le_sum_rep (A : Set ℕ) (M : ℕ) :
    ((Finset.Icc 1 M).filter (· ∈ A)).card ^ 2 ≤
      ∑ n ∈ Finset.range (2 * M + 1),
        ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card := by
  set S := (Finset.Icc 1 M).filter (· ∈ A)
  have hprod : S.card ^ 2 = (S ×ˢ S).card := by rw [sq, Finset.card_product]
  rw [hprod]
  have hmaps : ∀ p ∈ S ×ˢ S, p.1 + p.2 ∈ Finset.range (2 * M + 1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have h1M := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have h2M := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun n _ => ?_
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    obtain ⟨hpS, hsum⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpS
    have haA : p.1 ∈ A := (Finset.mem_filter.mp h1).2
    have hbA : p.2 ∈ A := (Finset.mem_filter.mp h2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haA, ?_⟩
    have hsub : n - p.1 = p.2 := by omega
    rw [hsub]
    exact hbA
  · intro p hp q hq heq
    obtain ⟨_, hpsum⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hqsum⟩ := Finset.mem_filter.mp hq
    exact Prod.ext heq (by omega)

private lemma unbounded_rep_of_not_sqrt_sparse (A : Set ℕ)
    (hns : ¬ ∃ B : ℕ, ∀ M : ℕ, ((Finset.Icc 1 M).filter (· ∈ A)).card ^ 2 ≤ B * (2 * M + 1)) :
    ∀ K : ℕ, ∃ n : ℕ, K ≤ ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card := by
  intro K
  push Not at hns
  obtain ⟨M, hM⟩ := hns K
  by_contra hlt
  push Not at hlt
  have hsum : ∑ n ∈ Finset.range (2 * M + 1),
      ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card ≤ (2 * M + 1) * K := by
    calc ∑ n ∈ Finset.range (2 * M + 1),
            ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card
        ≤ ∑ _n ∈ Finset.range (2 * M + 1), K :=
          Finset.sum_le_sum fun n _ => Nat.le_of_lt (hlt n)
      _ = (2 * M + 1) * K := by simp
  have hsq := card_sq_le_sum_rep A M
  rw [mul_comm (2 * M + 1) K] at hsum
  omega

/-- `O(√M)`-sparse sets meeting infinitely many even integers. -/
def H1 : Prop :=
  ∃ g : ℕ → ℕ, (∀ n, 1 ≤ g n) ∧ (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ g n) ∧
    ∀ A : Set ℕ,
      (∃ B : ℕ, ∀ M : ℕ, ((Finset.Icc 1 M).filter (· ∈ A)).card ^ 2 ≤ B * (2 * M + 1)) →
      (A ∩ {n : ℕ | Even n}).Infinite →
      (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀,
        N ≤ (C * g N * ((Finset.Icc 1 N).filter (· ∈ A)).card) ^ 2) →
      ∀ K : ℕ, ∃ n : ℕ, K ≤ ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card

/-- `O(√M)`-sparse sets meeting only finitely many even integers. -/
def H2 : Prop :=
  ∃ g : ℕ → ℕ, (∀ n, 1 ≤ g n) ∧ (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ g n) ∧
    ∀ A : Set ℕ,
      (∃ B : ℕ, ∀ M : ℕ, ((Finset.Icc 1 M).filter (· ∈ A)).card ^ 2 ≤ B * (2 * M + 1)) →
      (A ∩ {n : ℕ | Even n}).Finite →
      (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀,
        N ≤ (C * g N * ((Finset.Icc 1 N).filter (· ∈ A)).card) ^ 2) →
      ∀ K : ℕ, ∃ n : ℕ, K ≤ ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R4.H2 := by
  rintro ⟨g₁, hg₁_pos, hg₁_div, h₁⟩ ⟨g₂, hg₂_pos, hg₂_div, h₂⟩
  refine ⟨fun n => min (g₁ n) (g₂ n),
    fun n => le_min (hg₁_pos n) (hg₂_pos n), ?_, ?_⟩
  · intro M
    obtain ⟨N₁, hN₁⟩ := hg₁_div M
    obtain ⟨N₂, hN₂⟩ := hg₂_div M
    refine ⟨max N₁ N₂, fun n hn => le_min (hN₁ n (le_trans (le_max_left N₁ N₂) hn))
      (hN₂ n (le_trans (le_max_right N₁ N₂) hn))⟩
  · intro A hdens
    by_cases hsp : ∃ B : ℕ, ∀ M : ℕ, ((Finset.Icc 1 M).filter (· ∈ A)).card ^ 2 ≤ B * (2 * M + 1)
    · obtain ⟨C, N₀, hC, hN₀⟩ := hdens
      by_cases hfin : (A ∩ {n : ℕ | Even n}).Finite
      · refine h₂ A hsp hfin ⟨C, N₀, hC, fun N hN => (hN₀ N hN).trans ?_⟩
        exact Nat.pow_le_pow_left
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (min_le_right _ _))) 2
      · refine h₁ A hsp hfin ⟨C, N₀, hC, fun N hN => (hN₀ N hN).trans ?_⟩
        exact Nat.pow_le_pow_left
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (min_le_left _ _))) 2
    · exact unbounded_rep_of_not_sqrt_sparse A hsp

end OMA.R_Erdos40_erdos_40_variants_weaker_R4_H2_R2
