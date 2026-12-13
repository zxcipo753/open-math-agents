import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1

/-!
# Wilf's conjecture, bounded-conductor remainder for `3 e < m`, `4 ≤ e`: the type bound

For a numerical semigroup `S` write `c = c(S)` (conductor), `n = n(S)` (number of elements of `S`
below `c`), `e = e(S)` (embedding dimension), `m = m(S)` (multiplicity) and
`PF(S) = {f ∉ S | f + s ∈ S for every positive s ∈ S}` for the set of pseudo-Frobenius numbers,
whose cardinality is the Cohen–Macaulay type `t(S)` of `S`.

This reduction proves Wilf's inequality `c ≤ e * n` in full whenever `t(S) < e(S)`, via the
Fröberg–Gottlieb–Häggkvist type bound

  `c ≤ (t(S) + 1) * n`.

Proof of the bound: send each gap `g < c` to the pair `(g + s, s)` where `s ∈ S` is the largest
element below `c` with `g + s ∉ S`. Maximality forces `g + s ∈ PF(S)`, and `s ∈ S ∩ [0, c)`, so the
map `(f, s) ↦ f - s` from `PF(S) × (S ∩ [0, c))` onto the gaps shows `c - n ≤ t * n`.
(This counting lemma is the "peak count" step of the merged proof of
`wilf_conjecture_embedding_dim_le_three`, reused here verbatim.)

The remaining case `e(S) ≤ t(S)` (still with `3 m < c`, `3 e < m`, `4 ≤ e` and the conductor
bound of the parent leaf) is split at multiplicity `18`:

* `H1`: `m(S) ≤ 18`, which here forces `13 ≤ m ≤ 18` and `e ∈ {4, 5}` (covered by the computer
  verification of Wilf's conjecture for multiplicity at most `18`,
  Bruns–García-Sánchez–O'Neill–Wilburne 2020);
* `H2`: `19 ≤ m(S)` (open).
-/

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R1

open AddSubmonoid WilfNumericalSemigroupConjecture

/-- Bounded-conductor remainder with `e ≤ t(S)` and multiplicity at most `18`. -/
def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    4 ≤ S.embeddingDim →
    S.conductor <
      (1 + 256 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2 *
        (32768 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2) ^ (S.embeddingDim - 1)) ^ S.embeddingDim →
    S.embeddingDim ≤ {f : ℕ | f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S}.ncard →
    sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ 18 →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Bounded-conductor remainder with `e ≤ t(S)` and multiplicity at least `19` (open). -/
def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    4 ≤ S.embeddingDim →
    S.conductor <
      (1 + 256 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2 *
        (32768 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2) ^ (S.embeddingDim - 1)) ^ S.embeddingDim →
    S.embeddingDim ≤ {f : ℕ | f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S}.ncard →
    19 ≤ sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Fröberg–Gottlieb–Häggkvist peak count: if the finset `P` contains every pseudo-Frobenius
number of `S`, then `c(S) ≤ (|P| + 1) * n(S)`. -/
theorem conductor_le_card_add_one_mul {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, (f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S) → f ∈ P) :
    S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bd (x : ℕ) (hx : x ∉ S) : x < S.conductor :=
    lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    let Q s := s ∈ S ∧ g + s ∉ S
    let m := Nat.findGreatest Q S.conductor
    have hm : m ∈ S ∧ g + m ∉ S := Nat.findGreatest_spec (P := Q) (Nat.zero_le _)
      ⟨S.zero_mem, by simpa using (Finset.mem_filter.1 hg).2⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2 ⟨hP _ ⟨hm.2, fun s hs hpos =>
      by_contra fun hbad =>
        Nat.findGreatest_is_greatest (by omega : m < m + s) (by have := bd _ hbad; omega)
          ⟨S.add_mem hm.1 hs, by rwa [← Nat.add_assoc]⟩⟩,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bd _ hm.2; omega), hm.1⟩⟩, by simp⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Wilf's inequality holds whenever the type is smaller than the embedding dimension. -/
theorem wilf_of_type_lt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (ht : {f : ℕ | f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S}.ncard < S.embeddingDim) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set PF := {f : ℕ | f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S} with hPF
  have hfin : PF.Finite := by
    obtain ⟨B, hB⟩ := hS.bddAbove
    exact (Set.finite_Iic B).subset fun f hf => hB (show f ∈ (S : Set ℕ)ᶜ from hf.1)
  have key := conductor_le_card_add_one_mul hS hfin.toFinset
    (fun f hf => (Set.Finite.mem_toFinset hfin).2 hf)
  rw [← Set.ncard_eq_toFinset_card PF hfin] at key
  exact key.trans (Nat.mul_le_mul_right _ (by omega))

theorem main : H1 → H2 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 S hS hc hm he hbig
  by_cases ht : S.embeddingDim ≤ {f : ℕ | f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S}.ncard
  · rcases le_or_gt (sInf {x : ℕ | 0 < x ∧ x ∈ S}) 18 with hm18 | hm18
    · exact h1 S hS hc hm he hbig ht hm18
    · exact h2 S hS hc hm he hbig ht hm18
  · exact wilf_of_type_lt hS (by omega)

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R1
