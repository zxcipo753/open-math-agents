import OMAStatements.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring
import Mathlib

/-!
# Rainbow AP(4) in Almost Equinumerous Colorings: Affine Normalization and Mod-4 Class-Size Dichotomy

Reduces `opg-rainbow-ap-4-in-an-almost-equinumerous-coloring` by proving unconditionally for every
prime `p ≥ 5` and every almost equinumerous 4-coloring `col : ZMod p → Fin 4`:
1. **Affine normalization**: since each color class has size at least `p / 4 ≥ 1`, an invertible
   affine map `y ↦ x₀ + y * (x₁ - x₀)` on the field `ZMod p` preserves `AlmostEquinumerous`,
   preserves rainbow 4-term arithmetic progressions, and normalizes `col 0 = 0` and `col 1 = 1`.
2. **Exact mod-4 class-size structure**: since `p ≥ 5` is prime, either `p % 4 = 1` (in which case
   there is a unique color class of size `p / 4 + 1`, with the other three of size `p / 4`) or
   `p % 4 = 3` (in which case there is a unique color class of size `p / 4`, with the other three
   of size `p / 4 + 1`).

This splits the conjecture into normalized primes `p ≡ 1 (mod 4)` (`H1`) and normalized primes
`p ≡ 3 (mod 4)` (`H2`).
-/

namespace OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R2

open OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

private lemma ncard_color_eq_card_filter {p : ℕ} [NeZero p] (col : ZMod p → Fin 4) (k : Fin 4) :
    Set.ncard {x : ZMod p | col x = k} = (Finset.univ.filter fun x : ZMod p => col x = k).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter fun x : ZMod p => col x = k)]
  congr 1
  ext x
  simp

private lemma sum_ncard_colors {p : ℕ} [NeZero p] (col : ZMod p → Fin 4) :
    ∑ k : Fin 4, Set.ncard {x : ZMod p | col x = k} = p := by
  have hsum : ∑ k : Fin 4, (Finset.univ.filter fun x : ZMod p => col x = k).card =
      (Finset.univ : Finset (ZMod p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hij (hi.symm.trans hj)
  calc ∑ k : Fin 4, Set.ncard {x : ZMod p | col x = k}
      = ∑ k : Fin 4, (Finset.univ.filter fun x : ZMod p => col x = k).card := by
        refine Finset.sum_congr rfl fun k _ => ncard_color_eq_card_filter col k
    _ = (Finset.univ : Finset (ZMod p)).card := hsum
    _ = p := by rw [Finset.card_univ, ZMod.card]

private lemma affine_bijective {p : ℕ} (hp : p.Prime) (x₀ d : ZMod p) (hd : d ≠ 0) :
    Function.Bijective (fun y : ZMod p => x₀ + y * d) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · intro y₁ y₂ h
    have h1 : y₁ * d = y₂ * d := add_left_cancel h
    exact mul_right_cancel₀ hd h1
  · intro z
    refine ⟨(z - x₀) * d⁻¹, ?_⟩
    dsimp only
    rw [mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel]

private lemma almostEquinumerous_comp_bijective {p : ℕ} {col : ZMod p → Fin 4}
    {f : ZMod p → ZMod p} (hf : Function.Bijective f) (hcol : AlmostEquinumerous col) :
    AlmostEquinumerous (col ∘ f) := by
  intro k
  have hset : f '' {y : ZMod p | col (f y) = k} = {x : ZMod p | col x = k} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hf.2 x
      exact ⟨y, hx, rfl⟩
  have hcard : Set.ncard {y : ZMod p | (col ∘ f) y = k} = Set.ncard {x : ZMod p | col x = k} := by
    rw [← hset, Set.ncard_image_of_injective _ hf.1]
    rfl
  simpa only [hcard] using hcol k

private lemma exists_affine_normalized {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (col : ZMod p → Fin 4) (hcol : AlmostEquinumerous col) :
    ∃ (x₀ d : ZMod p), d ≠ 0 ∧
      let col' : ZMod p → Fin 4 := fun y => col (x₀ + y * d)
      AlmostEquinumerous col' ∧ col' 0 = 0 ∧ col' 1 = 1 := by
  have : NeZero p := ⟨by omega⟩
  have hnonempty : ∀ k : Fin 4, ∃ x : ZMod p, col x = k := by
    intro k
    have hpos : 0 < Set.ncard {x : ZMod p | col x = k} := by
      rcases hcol k with h | h <;> omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    exact ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hnonempty 0
  obtain ⟨x₁, hx₁⟩ := hnonempty 1
  have hd : x₁ - x₀ ≠ 0 := by
    intro h
    have hEq : x₁ = x₀ := sub_eq_zero.mp h
    have h01 : (0 : Fin 4) = 1 := hx₀.symm.trans (hEq ▸ hx₁)
    exact (by decide : (0 : Fin 4) ≠ 1) h01
  refine ⟨x₀, x₁ - x₀, hd, ?_, ?_, ?_⟩
  · exact almostEquinumerous_comp_bijective (affine_bijective hp x₀ (x₁ - x₀) hd) hcol
  · simp [hx₀]
  · simp [hx₁]

private lemma prime_mod_four_eq_one_or_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  omega

private lemma unique_large_class_of_mod_four_eq_one {p : ℕ} (hp5 : 5 ≤ p) (hmod : p % 4 = 1)
    (col : ZMod p → Fin 4) (hcol : AlmostEquinumerous col) :
    ∃! k : Fin 4, Set.ncard {x : ZMod p | col x = k} = p / 4 + 1 := by
  have : NeZero p := ⟨by omega⟩
  have hsum := sum_ncard_colors col
  have h3 : (p + 3) / 4 = p / 4 + 1 := by omega
  have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2; have h3c := hcol 3
  dsimp only at h0 h1 h2 h3c
  rw [h3] at h0 h1 h2 h3c
  rw [Fin.sum_univ_four] at hsum
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3c with h3c | h3c
  all_goals
    try omega
  · refine ⟨3, h3c, fun k hk => ?_⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> first | rfl | omega
  · refine ⟨2, h2, fun k hk => ?_⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> first | rfl | omega
  · refine ⟨1, h1, fun k hk => ?_⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> first | rfl | omega
  · refine ⟨0, h0, fun k hk => ?_⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> first | rfl | omega

private lemma unique_small_class_of_mod_four_eq_three {p : ℕ} (hp5 : 5 ≤ p) (hmod : p % 4 = 3)
    (col : ZMod p → Fin 4) (hcol : AlmostEquinumerous col) :
    ∃! k : Fin 4, Set.ncard {x : ZMod p | col x = k} = p / 4 := by
  have : NeZero p := ⟨by omega⟩
  have hsum := sum_ncard_colors col
  have h3 : (p + 3) / 4 = p / 4 + 1 := by omega
  have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2; have h3c := hcol 3
  dsimp only at h0 h1 h2 h3c
  rw [h3] at h0 h1 h2 h3c
  rw [Fin.sum_univ_four] at hsum
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3c with h3c | h3c
  all_goals
    try omega
  · refine ⟨0, h0, fun k hk => ?_⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> first | rfl | omega
  · refine ⟨1, h1, fun k hk => ?_⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> first | rfl | omega
  · refine ⟨2, h2, fun k hk => ?_⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> first | rfl | omega
  · refine ⟨3, h3c, fun k hk => ?_⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> first | rfl | omega

/-- Normalized primes `p ≡ 1 (mod 4)`: one color class of size `p / 4 + 1`, three of size `p / 4`,
with `col 0 = 0` and `col 1 = 1`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → p % 4 = 1 →
    ∀ col : ZMod p → Fin 4, AlmostEquinumerous col →
      col 0 = 0 → col 1 = 1 →
      (∃! k : Fin 4, Set.ncard {x : ZMod p | col x = k} = p / 4 + 1) →
      ∃ a r : ZMod p, r ≠ 0 ∧ Function.Injective (fun i : Fin 4 => col (a + i.val * r))

/-- Normalized primes `p ≡ 3 (mod 4)`: one color class of size `p / 4`, three of size `p / 4 + 1`,
with `col 0 = 0` and `col 1 = 1`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → p % 4 = 3 →
    ∀ col : ZMod p → Fin 4, AlmostEquinumerous col →
      col 0 = 0 → col 1 = 1 →
      (∃! k : Fin 4, Set.ncard {x : ZMod p | col x = k} = p / 4) →
      ∃ a r : ZMod p, r ≠ 0 ∧ Function.Injective (fun i : Fin 4 => col (a + i.val * r))

theorem main :
    H1 → H2 → type_of% @OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring.main := by
  rintro ⟨N₁, h1⟩ ⟨N₂, h2⟩
  refine ⟨max 5 (max N₁ N₂), ?_⟩
  intro p hpN hp col hcol
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hpN
  have hpN₁ : N₁ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hpN₂ : N₂ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, d, hd, hcol', hc0, hc1⟩ := exists_affine_normalized hp hp5 col hcol
  let col' : ZMod p → Fin 4 := fun y => col (x₀ + y * d)
  have hlift : (∃ a r : ZMod p, r ≠ 0 ∧
      Function.Injective (fun i : Fin 4 => col' (a + i.val * r))) →
      ∃ a r : ZMod p, r ≠ 0 ∧
        Function.Injective (fun i : Fin 4 => col (a + i.val * r)) := by
    rintro ⟨a, r, hr, hinj⟩
    refine ⟨x₀ + a * d, r * d, mul_ne_zero hr hd, ?_⟩
    intro i j hij
    apply hinj
    have harg : ∀ k : Fin 4, x₀ + (a + (k.val : ZMod p) * r) * d =
        (x₀ + a * d) + (k.val : ZMod p) * (r * d) := fun k => by ring
    dsimp only [col']
    rw [harg i, harg j]
    exact hij
  rcases prime_mod_four_eq_one_or_three hp hp5 with hmod1 | hmod3
  · exact hlift (h1 p hpN₁ hp hmod1 col' hcol' hc0 hc1
      (unique_large_class_of_mod_four_eq_one hp5 hmod1 col' hcol'))
  · exact hlift (h2 p hpN₂ hp hmod3 col' hcol' hc0 hc1
      (unique_small_class_of_mod_four_eq_three hp5 hmod3 col' hcol'))

end OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R2
