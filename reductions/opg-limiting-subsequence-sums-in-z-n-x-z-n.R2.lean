import OMAStatements.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

/-!
# Unconditional Prefix-Sum Proof of `t = 0` and `t = 1` vs. `2 ≤ t` Split for Bollobás–Leader (`R2`)

Unconditionally proves the Bollobás–Leader conjecture for `t = 0` and all `n ≥ 1`:
1. Every nonempty subsequence sum of `special n 0` has the form `(k, 0)` with `1 ≤ k ≤ n - 1`, so
   `(subseqSums (special n 0)).card ≤ n - 1`.
2. For any zero-free sequence `a : Fin (n - 1) → ZMod n × ZMod n`, the `n - 1` prefix sums
   `S_i = ∑_{j ≤ i} a j` are pairwise distinct (otherwise the difference over `Ioc i₁ i₂` would be
   a nonempty zero-sum subsequence), giving `n - 1 ≤ (subseqSums a).card`.

Splits the remaining `2 ≤ n` and `1 ≤ t ≤ n - 1` regime into `t = 1` (`H1`) and `2 ≤ t` (`H2`).
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R2

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

private lemma card_subseqSums_special_zero (n : ℕ) :
    (subseqSums (special n 0)).card ≤ n - 1 := by
  have hsub : subseqSums (special n 0) ⊆
      (Finset.Icc 1 (n - 1)).image (fun k : ℕ => ((k : ZMod n), (0 : ZMod n))) := by
    intro g hg
    unfold subseqSums at hg
    rcases Finset.mem_image.mp hg with ⟨I, hI, rfl⟩
    have hne : I.Nonempty := (Finset.mem_filter.mp hI).2
    have hsum : (∑ i ∈ I, special n 0 i) = ((I.card : ZMod n), (0 : ZMod n)) := by
      have hspec : ∀ i ∈ I, special n 0 i = ((1 : ZMod n), (0 : ZMod n)) := by
        intro i _
        have hi : (i : ℕ) < n - 1 := by have := i.isLt; omega
        simp only [special, if_pos hi]
      rw [Finset.sum_congr rfl hspec, Finset.sum_const, nsmul_eq_mul]
      ext <;> simp
    rw [hsum]
    refine Finset.mem_image.mpr ⟨I.card, Finset.mem_Icc.mpr ⟨hne.card_pos, ?_⟩, rfl⟩
    have hle := Finset.card_le_univ I
    simpa [Fintype.card_fin] using hle
  calc
    (subseqSums (special n 0)).card
        ≤ ((Finset.Icc 1 (n - 1)).image (fun k : ℕ => ((k : ZMod n), (0 : ZMod n)))).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_image_le
    _ = n - 1 := by simp [Nat.card_Icc]

private lemma card_subseqSums_ge_of_zero_free (n : ℕ) (a : Fin (n - 1 + 0) → ZMod n × ZMod n)
    (h0 : 0 ∉ subseqSums a) : n - 1 ≤ (subseqSums a).card := by
  let pref : Fin (n - 1 + 0) → ZMod n × ZMod n :=
    fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1 + 0) => j ≤ i), a j
  have hmem : ∀ i, pref i ∈ subseqSums a := by
    intro i
    unfold subseqSums
    refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun j : Fin (n - 1 + 0) => j ≤ i), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hinj : Function.Injective pref := by
    intro i j hij
    by_contra hne
    have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
    have hcontra : ∀ u v : Fin (n - 1 + 0), u < v → pref u = pref v → False := by
      intro u v huv huvEq
      let A := Finset.univ.filter (fun k : Fin (n - 1 + 0) => k ≤ u)
      let B := Finset.univ.filter (fun k : Fin (n - 1 + 0) => k ≤ v)
      let D := Finset.univ.filter (fun k : Fin (n - 1 + 0) => u < k ∧ k ≤ v)
      have hdisj : Disjoint A D := by
        rw [Finset.disjoint_left]
        intro k hkA hkD
        have h1 := (Finset.mem_filter.mp hkA).2
        have h2 := (Finset.mem_filter.mp hkD).2.1
        exact not_lt_of_ge h1 h2
      have hunion : A ∪ D = B := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, D]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact le_trans h huv.le
          · exact h
        · intro h
          by_cases hku : k ≤ u
          · exact Or.inl hku
          · exact Or.inr ⟨lt_of_not_ge hku, h⟩
      have hsumB : pref v = pref u + ∑ k ∈ D, a k := by
        change ∑ k ∈ B, a k = (∑ k ∈ A, a k) + ∑ k ∈ D, a k
        rw [← hunion, Finset.sum_union hdisj]
      have hDzero : ∑ k ∈ D, a k = 0 := by
        have h1 : pref u + ∑ k ∈ D, a k = pref u + 0 :=
          calc
            pref u + ∑ k ∈ D, a k = pref v := hsumB.symm
            _ = pref u := huvEq.symm
            _ = pref u + 0 := (add_zero _).symm
        exact add_left_cancel h1
      have hDne : D.Nonempty :=
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, le_rfl⟩⟩
      apply h0
      unfold subseqSums
      exact Finset.mem_image.mpr
        ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hDne⟩, hDzero⟩
    rcases hlt_or with h | h
    · exact hcontra i j h hij
    · exact hcontra j i h hij.symm
  have hsub : Finset.univ.image pref ⊆ subseqSums a := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
    exact hmem i
  have hcard : (Finset.univ.image pref).card = n - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega
  have hle := Finset.card_le_card hsub
  omega

/-- Bollobás–Leader conjecture for `t = 1` (`2 ≤ n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : Fin (n - 1 + 1) → ZMod n × ZMod n,
    0 ∉ subseqSums a → (subseqSums (special n 1)).card ≤ (subseqSums a).card

/-- Bollobás–Leader conjecture for `2 ≤ t ≤ n - 1` (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ n t : ℕ, 3 ≤ n → 2 ≤ t → t ≤ n - 1 → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ subseqSums a → (subseqSums (special n t)).card ≤ (subseqSums a).card

theorem main : H1 → H2 → type_of% @OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.main := by
  intro h1 h2 n t hn ht a h0
  rcases t with _ | t
  · exact le_trans (card_subseqSums_special_zero n) (card_subseqSums_ge_of_zero_free n a h0)
  · rcases t with _ | t
    · exact h1 n (by omega) a h0
    · exact h2 n (t + 2) (by omega) (by omega) ht a h0

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R2
