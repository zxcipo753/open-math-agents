import OMAReductions.R_mo_55737_R2

/-!
# Normal-Closure Relator Bridge, Rational Density Discretization, and Parity Split for `mo-55737.R2.H2`

Unconditionally proves:
1. **Finiteness of fixed-length spheres in `F₂`** (`finite_norm_eq`): via injectivity of
   `FreeGroup.toWord` and `List.finite_length_eq`, `{w : F | FreeGroup.norm w = m}` is finite
   for every `m : ℕ`.
2. **Finite relator-set bridge** (`attainable_of_relator_finset`): any finite set `R : Finset F`
   of reduced words of length `n + 1` whose normal closure satisfies `noShort (normalClosure R) n`
   yields `relationCount (normalClosure R) n ∈ attainable n` with
   `R.card ≤ relationCount (normalClosure R) n`. This completely eliminates `attainable`,
   `relationCount`, and explicit normality proofs downstream.
3. **Rational density discretization**: monotonicity of `d ↦ 3^(d * n)` reduces arbitrary real
   `0 < d < 1 / 2` to the discrete sequence `d_k = 1 / 2 - 1 / (k + 3)` (`k : ℕ`).

Splits the remaining finite relator-set existence problem cleanly by length parity:
- `H1`: odd `n` (even relator length `n + 1`), and
- `H2`: even `n` (odd relator length `n + 1`).
-/

namespace OMA.R_mo_55737_R2_H2_R1

open OMA.S_mo_55737 Filter

/-- Eventual existence of dense `noShort` relator finsets at odd `n` (even relator length `n + 1`). -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop, Odd n →
    ∃ R : Finset F,
      (∀ w ∈ R, FreeGroup.norm w = n + 1) ∧
      noShort (Subgroup.normalClosure (R : Set F)) n ∧
      (3 : ℝ) ^ (((1 : ℝ) / 2 - 1 / ((k : ℝ) + 3)) * n) ≤ (R.card : ℝ)

/-- Eventual existence of dense `noShort` relator finsets at even `n` (odd relator length `n + 1`). -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop, Even n →
    ∃ R : Finset F,
      (∀ w ∈ R, FreeGroup.norm w = n + 1) ∧
      noShort (Subgroup.normalClosure (R : Set F)) n ∧
      (3 : ℝ) ^ (((1 : ℝ) / 2 - 1 / ((k : ℝ) + 3)) * n) ≤ (R.card : ℝ)

lemma finite_norm_eq (m : ℕ) : {w : F | FreeGroup.norm w = m}.Finite := by
  have hL : {l : List (Fin 2 × Bool) | l.length = m}.Finite := by
    refine (Set.finite_range (fun f : Fin m → Fin 2 × Bool => List.ofFn f)).subset ?_
    intro l hl
    refine ⟨fun i => l.get ⟨i.val, by rw [hl]; exact i.isLt⟩, ?_⟩
    apply List.ext_getElem (by simpa using hl.symm)
    intro i hi1 hi2
    simp
  exact hL.preimage FreeGroup.toWord_injective.injOn

lemma attainable_of_relator_finset (n : ℕ) (R : Finset F)
    (hlen : ∀ w ∈ R, FreeGroup.norm w = n + 1)
    (hshort : noShort (Subgroup.normalClosure (R : Set F)) n) :
    ∃ m ∈ attainable n, R.card ≤ m := by
  let K : Subgroup F := Subgroup.normalClosure (R : Set F)
  have hK_norm : K.Normal := Subgroup.normalClosure_normal
  refine ⟨relationCount K n, ⟨K, hK_norm, hshort, rfl⟩, ?_⟩
  have hsub : (R : Set F) ⊆ {w : F | w ∈ K ∧ FreeGroup.norm w = n + 1} := by
    intro w hw
    exact ⟨Subgroup.subset_normalClosure hw, hlen w hw⟩
  have hfin : {w : F | w ∈ K ∧ FreeGroup.norm w = n + 1}.Finite :=
    (finite_norm_eq (n + 1)).subset fun _ hw => hw.2
  have hle := Set.ncard_le_ncard hsub hfin
  rwa [Set.ncard_coe_finset] at hle

theorem main : H1 → H2 → OMA.R_mo_55737_R2.H2 := by
  intro h1 h2 d _hd0 hd_half
  have hgap : 0 < 1 / 2 - d := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 / 2 - d))
  have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hd_le : d ≤ (1 : ℝ) / 2 - 1 / ((k : ℝ) + 3) := by
    have hinv : 1 / ((k : ℝ) + 3) < 1 / 2 - d := by
      rw [div_lt_iff₀ hk_pos]
      have h1 : 1 < (k : ℝ) * (1 / 2 - d) := (div_lt_iff₀ hgap).mp hk
      nlinarith
    linarith
  filter_upwards [h1 k, h2 k] with n hn1 hn2
  have hex : ∃ R : Finset F,
      (∀ w ∈ R, FreeGroup.norm w = n + 1) ∧
      noShort (Subgroup.normalClosure (R : Set F)) n ∧
      (3 : ℝ) ^ (((1 : ℝ) / 2 - 1 / ((k : ℝ) + 3)) * n) ≤ (R.card : ℝ) := by
    rcases Nat.even_or_odd n with hev | hodd
    · exact hn2 hev
    · exact hn1 hodd
  rcases hex with ⟨R, hlen, hshort, hcard⟩
  obtain ⟨m, hm_att, hRm⟩ := attainable_of_relator_finset n R hlen hshort
  refine ⟨m, hm_att, ?_⟩
  have hpow : (3 : ℝ) ^ (d * (n : ℝ)) ≤ (3 : ℝ) ^ (((1 : ℝ) / 2 - 1 / ((k : ℝ) + 3)) * (n : ℝ)) := by
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg n))
  have hRm_real : (R.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hRm
  exact le_trans (le_trans hpow hcard) hRm_real

end OMA.R_mo_55737_R2_H2_R1
