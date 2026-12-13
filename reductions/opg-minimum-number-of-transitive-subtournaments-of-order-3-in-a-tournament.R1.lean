import OMAStatements.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament

/-!
# `Fin n` Reduction, Exact `n ≤ 4` Discharges, and Order-Parity Split for `opg-minimum-number-of-transitive-subtournaments-of-order-3-in-a-tournament`

Unconditionally proves:
1. **`Fin n` transport**: replaces the arbitrary finite vertex type `V` by `Fin (Fintype.card V)`.
2. **Exact discharge of `n ≤ 3`**: for `n ∈ {0, 1, 2, 3}`, `n * (n - 1) / 6 - n / 3 ≤ 0`, so the
   ceiling bound is `0` and `Fin.elim0` satisfies the packing trivially.
3. **Exact discharge of `n = 4`**: for `n = 4`, the ceiling bound is `⌈2/3⌉ = 1`, and by
   pigeonhole on the orientations between vertex `0` and `{1, 2, 3}`, every 4-vertex tournament
   contains a transitive triple `TT₃`.

Splits the remaining orders `5 ≤ n` cleanly by parity of `n` into:
- `H1`: even orders `6 ≤ n`, `Even n`;
- `H2`: odd orders `5 ≤ n`, `Odd n`.
-/

namespace OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1

open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament

private lemma adj_or_rev {n : ℕ} {G : Digraph (Fin n)} (ht : IsTournament G)
    {a b : Fin n} (hne : a ≠ b) (hnot : ¬ G.Adj a b) : G.Adj b a := by
  by_contra hba
  exact hnot ((ht.2 a b hne).mpr hba)

private lemma exists_tt3_of_two_out {G : Digraph (Fin 4)} (ht : IsTournament G)
    {a b c : Fin 4} (hbc : b ≠ c) (hab : G.Adj a b) (hac : G.Adj a c) :
    ∃ t : Fin 4 × Fin 4 × Fin 4, IsTT3 G t := by
  by_cases h : G.Adj b c
  · exact ⟨(a, b, c), hab, h, hac⟩
  · exact ⟨(a, c, b), hac, adj_or_rev ht hbc h, hab⟩

private lemma exists_tt3_of_two_in {G : Digraph (Fin 4)} (ht : IsTournament G)
    {a b c : Fin 4} (hbc : b ≠ c) (hba : G.Adj b a) (hca : G.Adj c a) :
    ∃ t : Fin 4 × Fin 4 × Fin 4, IsTT3 G t := by
  by_cases h : G.Adj b c
  · exact ⟨(b, c, a), h, hca, hba⟩
  · exact ⟨(c, b, a), adj_or_rev ht hbc h, hba, hca⟩

private lemma exists_tt3_fin4 {G : Digraph (Fin 4)} (ht : IsTournament G) :
    ∃ t : Fin 4 × Fin 4 × Fin 4, IsTT3 G t := by
  by_cases h01 : G.Adj 0 1
  · by_cases h02 : G.Adj 0 2
    · exact exists_tt3_of_two_out ht (by decide) h01 h02
    · by_cases h03 : G.Adj 0 3
      · exact exists_tt3_of_two_out ht (by decide) h01 h03
      · exact exists_tt3_of_two_in ht (by decide)
          (adj_or_rev ht (by decide) h02) (adj_or_rev ht (by decide) h03)
  · by_cases h02 : G.Adj 0 2
    · by_cases h03 : G.Adj 0 3
      · exact exists_tt3_of_two_out ht (by decide) h02 h03
      · exact exists_tt3_of_two_in ht (by decide)
          (adj_or_rev ht (by decide) h01) (adj_or_rev ht (by decide) h03)
    · exact exists_tt3_of_two_in ht (by decide)
        (adj_or_rev ht (by decide) h01) (adj_or_rev ht (by decide) h02)

private lemma fin_le_four (n : ℕ) (hn : n ≤ 4) (H : Digraph (Fin n)) (hH : IsTournament H) :
    ∃ t : Fin ⌈((n : ℚ) * (n - 1) / 6 - n / 3)⌉₊ → Fin n × Fin n × Fin n,
      (∀ i, IsTT3 H (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
  by_cases hle3 : n ≤ 3
  · have hzero : ⌈((n : ℚ) * ((n : ℚ) - 1) / 6 - (n : ℚ) / 3)⌉₊ = 0 :=
      Nat.ceil_eq_zero.mpr (by interval_cases n <;> norm_num)
    rw [hzero]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hn4 : n = 4 := by omega
    subst hn4
    have hone : ⌈(((4 : ℕ) : ℚ) * (((4 : ℕ) : ℚ) - 1) / 6 - ((4 : ℕ) : ℚ) / 3)⌉₊ = 1 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr (by norm_num)
    rw [hone]
    obtain ⟨t₀, ht₀⟩ := exists_tt3_fin4 hH
    exact ⟨fun _ => t₀, fun _ => ht₀, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- Even-order tournaments (`6 ≤ n`, `Even n`) on `Fin n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Digraph (Fin n)), 6 ≤ n → Even n → IsTournament G →
    ∃ t : Fin ⌈((n : ℚ) * (n - 1) / 6 - n / 3)⌉₊ → Fin n × Fin n × Fin n,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j))

/-- Odd-order tournaments (`5 ≤ n`, `Odd n`) on `Fin n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Digraph (Fin n)), 5 ≤ n → Odd n → IsTournament G →
    ∃ t : Fin ⌈((n : ℚ) * (n - 1) / 6 - n / 3)⌉₊ → Fin n × Fin n × Fin n,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j))

theorem main :
    H1 → H2 →
      type_of% @OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament.main := by
  intro h1 h2 V hV hDec G hG
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let H : Digraph (Fin n) := ⟨fun x y => G.Adj (e.symm x) (e.symm y)⟩
  have hH : IsTournament H :=
    ⟨fun x => hG.1 (e.symm x), fun x y hxy =>
      hG.2 (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h))⟩
  have hexH :
      ∃ t : Fin ⌈((n : ℚ) * (n - 1) / 6 - n / 3)⌉₊ → Fin n × Fin n × Fin n,
        (∀ i, IsTT3 H (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j)) := by
    by_cases hle4 : n ≤ 4
    · exact fin_le_four n hle4 H hH
    · rcases Nat.even_or_odd n with hev | hodd
      · have h6 : 6 ≤ n := by
          obtain ⟨k, hk⟩ := hev
          omega
        exact h1 n H h6 hev hH
      · exact h2 n H (by omega) hodd hH
  obtain ⟨t, htt3, hdisj⟩ := hexH
  refine ⟨fun i => (e.symm (t i).1, e.symm (t i).2.1, e.symm (t i).2.2),
    fun i => htt3 i, fun i j hij => ?_⟩
  rw [Finset.disjoint_left]
  intro p hpi hpj
  have hdisj' := Finset.disjoint_left.mp (hdisj i j hij)
  have hmem_i : (e p.1, e p.2) ∈ arcs (t i) := by
    simp only [arcs, Finset.mem_insert, Finset.mem_singleton] at hpi ⊢
    rcases hpi with h | h | h
    · left; cases h; simp
    · right; left; cases h; simp
    · right; right; cases h; simp
  have hmem_j : (e p.1, e p.2) ∈ arcs (t j) := by
    simp only [arcs, Finset.mem_insert, Finset.mem_singleton] at hpj ⊢
    rcases hpj with h | h | h
    · left; cases h; simp
    · right; left; cases h; simp
    · right; right; cases h; simp
  exact hdisj' hmem_i hmem_j

end OMA.R_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament_R1
