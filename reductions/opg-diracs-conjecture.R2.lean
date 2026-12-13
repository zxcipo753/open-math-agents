import OMAStatements.S_opg_diracs_conjecture

/-!
# Reduction `opg-diracs-conjecture.R2`

Proves unconditionally (with `c = 0`):
1. Every non-collinear finite planar point set `P` satisfies `3 ≤ P.card`.
2. **General-position discharge**: if no three distinct points of `P` are collinear, then every
   `p ∈ P` lies on `P.card - 1 ≥ (P.card : ℝ) / 2` distinct determined lines.
3. **Heavy-line discharge**: if some line `L = affineSpan ℝ {a, b}` (`a ≠ b`) contains at least
   `P.card / 2` points of `P` (i.e., `P.card ≤ 2 * (P.filter (· ∈ L)).card`), then any point
   `p ∈ P \ L` determines pairwise distinct lines to all points of `P ∩ L`, giving
   `linesThrough P p ≥ (P.card : ℝ) / 2`.

This forces every remaining instance to have a collinear triple while every line contains strictly
fewer than `P.card / 2` points (hence `7 ≤ P.card`), and splits cleanly into:
- `H1`: no 4 collinear points (`7 ≤ P.card`, max collinearity `= 3`), and
- `H2`: at least 4 collinear points on some line (`9 ≤ P.card`, every line `< P.card / 2`).
-/

namespace OMA.R_opg_diracs_conjecture_R2

open OMA.S_opg_diracs_conjecture
open Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma mem_span_pair_iff {p q x : Plane} :
    x ∈ affineSpan ℝ ({p, q} : Set Plane) ↔ ∃ r : ℝ, x = r • (q - p) + p := by
  have hp : p ∈ affineSpan ℝ ({p, q} : Set Plane) := subset_affineSpan ℝ _ (by simp)
  have hdir : (affineSpan ℝ ({p, q} : Set Plane)).direction = Submodule.span ℝ {q - p} := by
    rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub]
  constructor
  · intro hx
    have hv : x -ᵥ p ∈ (affineSpan ℝ ({p, q} : Set Plane)).direction :=
      AffineSubspace.vsub_mem_direction hx hp
    rw [hdir, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [vsub_eq_sub] at hr
    rw [hr, sub_add_cancel]
  · rintro ⟨r, rfl⟩
    have hv : r • (q - p) ∈ (affineSpan ℝ ({p, q} : Set Plane)).direction := by
      rw [hdir, Submodule.mem_span_singleton]
      exact ⟨r, rfl⟩
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hp

private lemma span_pair_ne_of_not_mem {L : AffineSubspace ℝ Plane} {p q₁ q₂ : Plane}
    (hp : p ∉ L) (hq₁ : q₁ ∈ L) (hq₂ : q₂ ∈ L) (hne : q₁ ≠ q₂) :
    affineSpan ℝ ({p, q₁} : Set Plane) ≠ affineSpan ℝ ({p, q₂} : Set Plane) := by
  intro heq
  have hmem : q₂ ∈ affineSpan ℝ ({p, q₁} : Set Plane) := by
    rw [heq]
    exact subset_affineSpan ℝ _ (by simp)
  rcases mem_span_pair_iff.mp hmem with ⟨r, hr⟩
  have hr1 : r ≠ 1 := by
    intro h1
    rw [h1, one_smul, sub_add_cancel] at hr
    exact hne hr.symm
  have h1r : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hsub : q₂ - q₁ = (1 - r) • (p - q₁) := by
    rw [hr, sub_smul, one_smul, smul_sub, smul_sub]
    abel
  have hv_mem : q₂ -ᵥ q₁ ∈ L.direction := AffineSubspace.vsub_mem_direction hq₂ hq₁
  have hpv_mem : p -ᵥ q₁ ∈ L.direction := by
    have hsmul : (1 - r)⁻¹ • (q₂ -ᵥ q₁) ∈ L.direction := L.direction.smul_mem _ hv_mem
    have heq_v : (1 - r)⁻¹ • (q₂ -ᵥ q₁) = p -ᵥ q₁ := by
      rw [vsub_eq_sub, vsub_eq_sub, hsub, smul_smul, inv_mul_cancel₀ h1r, one_smul]
    rwa [heq_v] at hsmul
  have hpL : p ∈ L := by
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hpv_mem hq₁
  exact hp hpL

private lemma card_le_linesThrough_of_inj {P Q : Finset Plane} {p : Plane}
    (hsub : Q ⊆ P) (hpQ : p ∉ Q)
    (hinj : Set.InjOn (fun q => affineSpan ℝ ({p, q} : Set Plane)) (Q : Set Plane)) :
    Q.card ≤ linesThrough P p := by
  let S : Set (AffineSubspace ℝ Plane) :=
    {L : AffineSubspace ℝ Plane | ∃ q ∈ P, q ≠ p ∧ L = affineSpan ℝ {p, q}}
  have hfin : S.Finite := by
    have hsubS : S ⊆ (fun q => affineSpan ℝ ({p, q} : Set Plane)) '' (P : Set Plane) := by
      rintro L ⟨q, hqP, _, rfl⟩
      exact ⟨q, hqP, rfl⟩
    exact (P.finite_toSet.image _).subset hsubS
  have himg_sub : (fun q => affineSpan ℝ ({p, q} : Set Plane)) '' (Q : Set Plane) ⊆ S := by
    rintro L ⟨q, hqQ, rfl⟩
    refine ⟨q, hsub hqQ, ?_, rfl⟩
    rintro rfl
    exact hpQ hqQ
  have hle : ((fun q => affineSpan ℝ ({p, q} : Set Plane)) '' (Q : Set Plane)).ncard ≤ S.ncard :=
    Set.ncard_le_ncard himg_sub hfin
  rw [hinj.ncard_image, Set.ncard_coe_finset] at hle
  exact hle

private lemma card_ge_three_of_not_collinear {P : Finset Plane}
    (hnc : ¬ Collinear ℝ (P : Set Plane)) : 3 ≤ P.card := by
  by_contra hlt
  have hle : P.card ≤ 2 := by omega
  rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : P.card ≤ 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty] at hnc
      exact hnc (collinear_empty ℝ Plane)
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.coe_singleton] at hnc
      exact hnc (collinear_singleton ℝ a)
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp heq2
    exact hnc (by simpa only [Finset.coe_insert, Finset.coe_singleton] using collinear_pair ℝ a b)

private lemma general_position_case {P : Finset Plane}
    (hnc : ¬ Collinear ℝ (P : Set Plane))
    (hgp : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    ∃ p ∈ P, (P.card : ℝ) / 2 ≤ (linesThrough P p : ℝ) := by
  have h3 : 3 ≤ P.card := card_ge_three_of_not_collinear hnc
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  refine ⟨p, hp, ?_⟩
  have hcard : (P.erase p).card ≤ linesThrough P p := by
    refine card_le_linesThrough_of_inj (Finset.erase_subset p P) (Finset.notMem_erase p P) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    rw [Finset.mem_coe, Finset.mem_erase] at hq₁ hq₂
    have hcol : Collinear ℝ ({p, q₁, q₂} : Set Plane) := by
      rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨q₁ -ᵥ p, ?_⟩
      intro x hx
      have hx_span : x ∈ affineSpan ℝ ({p, q₁} : Set Plane) := by
        rcases hx with rfl | rfl | rfl
        · exact subset_affineSpan ℝ _ (by simp)
        · exact subset_affineSpan ℝ _ (by simp)
        · dsimp only at heq
          rw [heq]
          exact subset_affineSpan ℝ _ (by simp)
      rcases mem_span_pair_iff.mp hx_span with ⟨r, rfl⟩
      exact ⟨r, by simp [vadd_eq_add, vsub_eq_sub]⟩
    exact hgp p hp q₁ hq₁.2 q₂ hq₂.2 hq₁.1.symm hne hq₂.1.symm hcol
  rw [Finset.card_erase_of_mem hp] at hcard
  have hle_r : ((P.card - 1 : ℕ) : ℝ) ≤ (linesThrough P p : ℝ) := by exact_mod_cast hcard
  have hcast : ((P.card - 1 : ℕ) : ℝ) = (P.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one]
  have h3r : (3 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast h3
  linarith

private lemma heavy_line_case {P : Finset Plane}
    (hnc : ¬ Collinear ℝ (P : Set Plane))
    {a b : Plane} (_hab : a ≠ b)
    (hheavy : P.card ≤ 2 * (P.filter (fun q => q ∈ affineSpan ℝ ({a, b} : Set Plane))).card) :
    ∃ p ∈ P, (P.card : ℝ) / 2 ≤ (linesThrough P p : ℝ) := by
  let L : AffineSubspace ℝ Plane := affineSpan ℝ ({a, b} : Set Plane)
  have hex : ∃ p ∈ P, p ∉ L := by
    by_contra hall
    push Not at hall
    have hsub : (P : Set Plane) ⊆ (L : Set Plane) := fun x hx => hall x hx
    have hLcol : Collinear ℝ (L : Set Plane) := by
      rw [collinear_iff_of_mem (subset_affineSpan ℝ _ (Set.mem_insert a _))]
      refine ⟨b -ᵥ a, ?_⟩
      intro x hx
      rcases mem_span_pair_iff.mp hx with ⟨r, rfl⟩
      exact ⟨r, by simp [vadd_eq_add, vsub_eq_sub]⟩
    exact hnc (hLcol.subset hsub)
  obtain ⟨p, hpP, hpL⟩ := hex
  refine ⟨p, hpP, ?_⟩
  let Q : Finset Plane := P.filter (fun q => q ∈ L)
  have hpQ : p ∉ Q := by
    simp [Q, hpL]
  have hcard : Q.card ≤ linesThrough P p := by
    refine card_le_linesThrough_of_inj (Finset.filter_subset _ P) hpQ ?_
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    exact span_pair_ne_of_not_mem hpL hq₁.2 hq₂.2 hne heq
  have h2le : (P.card : ℝ) ≤ 2 * (Q.card : ℝ) := by exact_mod_cast hheavy
  have hQr : (Q.card : ℝ) ≤ (linesThrough P p : ℝ) := by exact_mod_cast hcard
  linarith

/-- Non-collinear sets of `7 ≤ P.card` points with a collinear triple, no line containing `≥ P.card/2`
points, and no 4 collinear points satisfy Dirac's bound. -/
def H1 : Prop :=
  ∃ c : ℝ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    7 ≤ P.card → ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    (∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
      2 * (P.filter (fun q => q ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))))).card <
        P.card) →
    (∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
      (P.filter (fun q => q ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))))).card ≤ 3) →
    ∃ p ∈ P, (P.card : ℝ) / 2 - c ≤ (linesThrough P p : ℝ)

/-- Non-collinear sets of `9 ≤ P.card` points with some line containing `≥ 4` points and every
line containing `< P.card/2` points satisfy Dirac's bound. -/
def H2 : Prop :=
  ∃ c : ℝ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    9 ≤ P.card → ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    (∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
      2 * (P.filter (fun q => q ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))))).card <
        P.card) →
    (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
      4 ≤ (P.filter (fun q => q ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))))).card) →
    ∃ p ∈ P, (P.card : ℝ) / 2 - c ≤ (linesThrough P p : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_opg_diracs_conjecture.main := by
  rintro ⟨c₁, h1⟩ ⟨c₂, h2⟩
  let c : ℝ := max 0 (max c₁ c₂)
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc2 : c₂ ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨c, fun P hnc => ?_⟩
  by_cases hheavy : ∃ a b : Plane, a ≠ b ∧
      P.card ≤ 2 * (P.filter (fun q => q ∈ affineSpan ℝ ({a, b} : Set Plane))).card
  · obtain ⟨a, b, hab, hh⟩ := hheavy
    obtain ⟨p, hp, hbd⟩ := heavy_line_case hnc hab hh
    exact ⟨p, hp, by linarith⟩
  · push Not at hheavy
    by_cases hgp : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
        a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a, b, c} : Set Plane)
    · obtain ⟨p, hp, hbd⟩ := general_position_case hnc hgp
      exact ⟨p, hp, by linarith⟩
    · push Not at hgp
      obtain ⟨a, ha, b, hb, d, hd, hab, hbd, had, hcol⟩ := hgp
      have h3in : 3 ≤ (P.filter (fun q => q ∈ affineSpan ℝ ({a, b} : Set Plane))).card := by
        have hd_span : d ∈ affineSpan ℝ ({a, b} : Set Plane) := by
          rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
          obtain ⟨v, hv⟩ := hcol
          obtain ⟨rb, hrb⟩ := hv b (by simp)
          obtain ⟨rd, hrd⟩ := hv d (by simp)
          have hrb0 : rb ≠ 0 := by
            intro h0
            rw [h0, zero_smul, zero_vadd] at hrb
            exact hab hrb.symm
          refine mem_span_pair_iff.mpr ⟨rd / rb, ?_⟩
          rw [hrb, hrd, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, smul_smul,
            div_mul_cancel₀ _ hrb0]
        have hsub : ({a, b, d} : Finset Plane) ⊆ P.filter (fun q => q ∈ affineSpan ℝ ({a, b} : Set Plane)) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_filter]
          rcases hx with rfl | rfl | rfl
          · exact ⟨ha, subset_affineSpan ℝ _ (by simp)⟩
          · exact ⟨hb, subset_affineSpan ℝ _ (by simp)⟩
          · exact ⟨hd, hd_span⟩
        have hcard3 : ({a, b, d} : Finset Plane).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hbd]
          · simp [hab, had]
        have hle := Finset.card_le_card hsub
        omega
      have h7 : 7 ≤ P.card := by
        have hlt := hheavy a b hab
        omega
      by_cases h4 : ∃ x y : Plane, x ≠ y ∧
          4 ≤ (P.filter (fun q => q ∈ affineSpan ℝ ({x, y} : Set Plane))).card
      · obtain ⟨x, y, hxy, h4xy⟩ := h4
        have h9 : 9 ≤ P.card := by
          have hlt := hheavy x y hxy
          omega
        obtain ⟨p, hp, hbd'⟩ := h2 P h9 hnc hheavy ⟨x, y, hxy, h4xy⟩
        exact ⟨p, hp, by linarith⟩
      · push Not at h4
        have hle3 : ∀ x y : Plane, x ≠ y →
            (P.filter (fun q => q ∈ affineSpan ℝ ({x, y} : Set Plane))).card ≤ 3 :=
          fun x y hxy => by have := h4 x y hxy; omega
        obtain ⟨p, hp, hbd'⟩ := h1 P h7 hnc hheavy hle3
        exact ⟨p, hp, by linarith⟩

end OMA.R_opg_diracs_conjecture_R2
