import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1

/-!
# A two-stage sieve for the quadratic logarithmic bound

Sift first by primes up to half the cutoff. Charge one survivor to each
remaining prime for free, then count each hit with an earlier hit in the same class.
The two estimates below concern the survivor count and this collision
budget. No disjointness between the selected classes is required.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1_H1_R1

open Finset Filter Asymptotics

private theorem charge (s : Finset ℕ) : s.card ≤ 1 + (s.filter fun m => ∃ n ∈ s, n < m).card := by
  by_cases h : s.Nonempty
  · have sub : s.erase (s.min' h) ⊆ s.filter (fun m => ∃ n ∈ s, n < m) := by
      intro m hm
      obtain ⟨hne, hmem⟩ := mem_erase.mp hm
      exact mem_filter.mpr ⟨hmem, _, min'_mem s h, lt_of_le_of_ne (min'_le s m hmem) hne.symm⟩
    have hc := card_le_card sub
    rw [card_erase_of_mem (min'_mem s h)] at hc
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem cover_cost {x y : ℕ} {a : ℕ → ℕ}
    (ha : ∀ m ∈ Icc 1 y, ∃ p ≤ x, Nat.Prime p ∧ m ≡ a p [MOD p]) :
    let S := Icc 1 y \ (((range (x / 2 + 1)).filter Nat.Prime).biUnion fun p =>
      (Icc 1 y).filter fun m => m ≡ a p [MOD p])
    let T := (Ioc (x / 2) x).filter Nat.Prime
    let F := fun p : ℕ => S.filter fun m => m ≡ a p [MOD p]
    S.card ≤ T.card + ∑ p ∈ T, ((F p).filter fun m => ∃ n ∈ F p, n < m).card := by
  intro S T F
  have sub : S ⊆ T.biUnion F := by
    intro m hm
    obtain ⟨hi, hs⟩ := mem_sdiff.mp hm
    obtain ⟨p, hp, hprime, hres⟩ := ha m hi
    have hlarge : x / 2 < p := by
      by_contra! h
      exact hs (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩,
        mem_filter.mpr ⟨hi, hres⟩⟩)
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlarge, hp⟩, hprime⟩,
      mem_filter.mpr ⟨hm, hres⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ p ∈ T, (F p).card := card_biUnion_le
    _ ≤ ∑ p ∈ T, (1 + ((F p).filter fun m => ∃ n ∈ F p, n < m).card) :=
      sum_le_sum fun _ _ => charge _
    _ = _ := by simp [sum_add_distrib]

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
    C * (x * Real.log x ^ 2) < y → ∀ a : ℕ → ℕ,
    let S := Icc 1 y \ (((range (x / 2 + 1)).filter Nat.Prime).biUnion fun p =>
      (Icc 1 y).filter fun m => m ≡ a p [MOD p])
    (y : ℝ) < 8 * Real.log x * S.card

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
    C * (x * Real.log x ^ 2) < y → ∀ a : ℕ → ℕ,
    let S := Icc 1 y \ (((range (x / 2 + 1)).filter Nat.Prime).biUnion fun p =>
      (Icc 1 y).filter fun m => m ≡ a p [MOD p])
    let T := (Ioc (x / 2) x).filter Nat.Prime
    let F := fun p : ℕ => S.filter fun m => m ≡ a p [MOD p]
    let B := T.card + ∑ p ∈ T, ((F p).filter fun m => ∃ n ∈ F p, n < m).card
    8 * Real.log x * B ≤ (y : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1.H1 := by
  rintro ⟨C, _, hC⟩ ⟨D, _, hD⟩
  refine isBigO_iff.mpr ⟨max C D, ?_⟩
  filter_upwards [hC, hD, eventually_ge_atTop 1] with x hc hd hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have ht : 0 ≤ (x : ℝ) * Real.log x ^ 2 := by positivity
  simp only [Real.rpow_two, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg ht]
  have hcov : Green46.IsCoveredByResidues x (Erdos687.Y x) := by
    refine Nat.sSup_mem (s := {y : ℕ | Green46.IsCoveredByResidues x y}) ?_ ?_
    · exact ⟨0, fun _ => 0, by simp⟩
    · exact ⟨_, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
  obtain ⟨a, ha⟩ := hcov
  by_contra! h
  have lo := hc _ (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C D) ht) h) a
  have hi := hd _ (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right C D) ht) h) a
  exact (not_lt_of_ge hi) (lo.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (cover_cost ha)) (by positivity)))

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1_H1_R1
