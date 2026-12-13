import OMAStatements.S_opg_coloring_random_subgraphs

/-!
# Unconditional Bounded-Chromatic-Number Discharge and Density-Regime Split (`R3`)

For every finite simple graph `G` with `2 ≤ G.chromaticNumber`, every spanning subgraph has
chromatic number at least `1` (since `V` is nonempty) and `G` itself has chromatic number at
least `2`, whence `expectedChromaticHalf G > 1` strictly.

Consequently, for any threshold `K ≥ 2`, choosing `c' = min c (Real.log 2 / K)` automatically
satisfies `c' * χ(G) / log χ(G) < expectedChromaticHalf G` for all graphs with `χ(G) ≤ K`.
This unconditionally discharges all bounded-chromatic-number graphs and splits the asymptotic
regime `K < χ(G)` into moderate chromatic number (`χ(G) ≤ |V| / 2`, `H1`) and high chromatic
number (`|V| / 2 < χ(G)`, `H2`).
-/

namespace OMA.R_opg_coloring_random_subgraphs_R3

open OMA.S_opg_coloring_random_subgraphs

private lemma chromaticNumber_pos_toNat {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    1 ≤ H.chromaticNumber.toNat := by
  have hfin : H.chromaticNumber ≠ ⊤ := by
    have hle : H.chromaticNumber ≤ (Fintype.card V : ℕ∞) := H.chromaticNumber_le_card
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  have hne0 : H.chromaticNumber ≠ 0 := by
    intro h0
    have hcol : H.Colorable 0 := SimpleGraph.chromaticNumber_le_iff_colorable.mp (by simp [h0])
    rcases hcol with ⟨col⟩
    exact Fin.elim0 (col (Classical.arbitrary V))
  have h1 : (1 : ℕ∞) ≤ H.chromaticNumber := by
    cases h : H.chromaticNumber with
    | top => exact le_top
    | coe k =>
      rcases k with _ | k
      · exact False.elim (hne0 h)
      · exact_mod_cast Nat.succ_pos k
  exact ENat.toNat_le_toNat h1 hfin

private lemma one_lt_expectedChromaticHalf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hchi : 2 ≤ G.chromaticNumber) :
    1 < expectedChromaticHalf G := by
  have hneV : Nonempty V := by
    by_contra h
    have hemp : IsEmpty V := not_nonempty_iff.mp h
    have hcard0 : Fintype.card V = 0 := @Fintype.card_eq_zero V _ hemp
    have hle : G.chromaticNumber ≤ 0 := by
      have h := G.chromaticNumber_le_card
      rw [hcard0] at h
      exact_mod_cast h
    have h20 : (2 : ℕ∞) ≤ 0 := hchi.trans hle
    exact absurd h20 (by decide)
  have hfinG : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have h2toNat : 2 ≤ G.chromaticNumber.toNat := ENat.toNat_le_toNat hchi hfinG
  have hmem : G.edgeFinset ∈ G.edgeFinset.powerset := Finset.mem_powerset_self _
  have hself : SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 V)) = G := by
    simp
  have hterm : ∀ S ∈ G.edgeFinset.powerset,
      (1 : ℝ) ≤ ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat : ℝ) := by
    intro S _
    exact_mod_cast chromaticNumber_pos_toNat (SimpleGraph.fromEdgeSet (S : Set (Sym2 V)))
  have hstrict : (1 : ℝ) <
      ((SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 V))).chromaticNumber.toNat : ℝ) := by
    rw [hself]
    have : (1 : ℝ) < (2 : ℝ) := by norm_num
    have h2R : (2 : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by exact_mod_cast h2toNat
    linarith
  have hsum_lt : (∑ _S ∈ G.edgeFinset.powerset, (1 : ℝ)) <
      ∑ S ∈ G.edgeFinset.powerset,
        ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat : ℝ) :=
    Finset.sum_lt_sum hterm ⟨G.edgeFinset, hmem, hstrict⟩
  have hcard : (∑ _S ∈ G.edgeFinset.powerset, (1 : ℝ)) = (2 : ℝ) ^ G.edgeFinset.card := by
    simp [Finset.card_powerset]
  rw [hcard] at hsum_lt
  unfold expectedChromaticHalf
  have hpow : (0 : ℝ) < (2 : ℝ) ^ G.edgeFinset.card := by positivity
  rw [one_lt_div hpow]
  exact hsum_lt

/-- Asymptotic regime with moderate chromatic number (`K < χ(G) ≤ |V| / 2`). -/
def H1 : Prop :=
  ∃ (c : ℝ) (K : ℕ), 0 < c ∧ 2 ≤ K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      K < G.chromaticNumber.toNat → G.chromaticNumber.toNat ≤ Fintype.card V / 2 →
      c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) <
        expectedChromaticHalf G

/-- Asymptotic regime with high chromatic number (`K < χ(G)` and `|V| / 2 < χ(G)`). -/
def H2 : Prop :=
  ∃ (c : ℝ) (K : ℕ), 0 < c ∧ 2 ≤ K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      K < G.chromaticNumber.toNat → Fintype.card V / 2 < G.chromaticNumber.toNat →
      c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) <
        expectedChromaticHalf G

theorem main : H1 → H2 → type_of% @OMA.S_opg_coloring_random_subgraphs.main := by
  rintro ⟨c1, K1, hc1, hK1, h1⟩ ⟨c2, K2, hc2, hK2, h2⟩
  let K : ℕ := max K1 K2
  have hK : 2 ≤ K := le_trans hK1 (le_max_left _ _)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := min (min c1 c2) (Real.log 2 / (K : ℝ))
  have hc : 0 < c := lt_min (lt_min hc1 hc2) (div_pos hlog2 hKpos)
  refine ⟨c, hc, ?_⟩
  intro V _ _ G _ hchi
  have hfinG : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have h2toNat : 2 ≤ G.chromaticNumber.toNat := ENat.toNat_le_toNat hchi hfinG
  have h2R : (2 : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by exact_mod_cast h2toNat
  have hlogpos : 0 < Real.log (G.chromaticNumber.toNat : ℝ) :=
    Real.log_pos (by linarith)
  have hlogge : Real.log 2 ≤ Real.log (G.chromaticNumber.toNat : ℝ) :=
    Real.log_le_log (by norm_num) h2R
  by_cases hbig : K < G.chromaticNumber.toNat
  · have hbig1 : K1 < G.chromaticNumber.toNat := lt_of_le_of_lt (le_max_left _ _) hbig
    have hbig2 : K2 < G.chromaticNumber.toNat := lt_of_le_of_lt (le_max_right _ _) hbig
    have hcle1 : c ≤ c1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hcle2 : c ≤ c2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hratio : 0 ≤ (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hlogpos.le
    by_cases hmid : G.chromaticNumber.toNat ≤ Fintype.card V / 2
    · calc
        c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ)
            = c * ((G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ)) :=
              mul_div_assoc _ _ _
        _ ≤ c1 * ((G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ)) :=
              mul_le_mul_of_nonneg_right hcle1 hratio
        _ = c1 * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) :=
              (mul_div_assoc _ _ _).symm
        _ < expectedChromaticHalf G := h1 V G hbig1 hmid
    · calc
        c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ)
            = c * ((G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ)) :=
              mul_div_assoc _ _ _
        _ ≤ c2 * ((G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ)) :=
              mul_le_mul_of_nonneg_right hcle2 hratio
        _ = c2 * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) :=
              (mul_div_assoc _ _ _).symm
        _ < expectedChromaticHalf G := h2 V G hbig2 (Nat.lt_of_not_ge hmid)
  · have hleK : (G.chromaticNumber.toNat : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.le_of_not_lt hbig
    have hcleK : c ≤ Real.log 2 / (K : ℝ) := min_le_right _ _
    have hle1 : c * (G.chromaticNumber.toNat : ℝ) / Real.log (G.chromaticNumber.toNat : ℝ) ≤ 1 := by
      rw [div_le_one hlogpos]
      calc
        c * (G.chromaticNumber.toNat : ℝ)
            ≤ (Real.log 2 / (K : ℝ)) * (K : ℝ) :=
              mul_le_mul hcleK hleK (Nat.cast_nonneg _) (div_nonneg hlog2.le hKpos.le)
        _ = Real.log 2 := div_mul_cancel₀ _ hKpos.ne'
        _ ≤ Real.log (G.chromaticNumber.toNat : ℝ) := hlogge
    exact lt_of_le_of_lt hle1 (one_lt_expectedChromaticHalf G hchi)

end OMA.R_opg_coloring_random_subgraphs_R3
