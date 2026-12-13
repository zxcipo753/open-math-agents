import OMAReductions.R_opg_57_regular_moore_graph_R1
import Mathlib

/-!
# 57-Regular Moore Graph: Hoffman–Singleton Matrix Equation to Strongly Regular Graph `SRG(3250, 57, 0, 1)`

Refines `opg-57-regular-moore-graph.R1.H1` by proving unconditionally the algebraic-to-combinatorial
Hoffman–Singleton matrix theorem: every symmetric, zero-diagonal `{0, 1}` matrix
`A : Matrix (Fin 3250) (Fin 3250) ℤ` solving the quadratic matrix equation
`A * A + A = 56 • 1 + J` (where `J` is the all-ones matrix) defines a simple graph on `Fin 3250`
that is strongly regular with parameters `(3250, 57, 0, 1)`:
- every vertex has degree `57` (from the diagonal entries `(A * A + A) i i = 57`),
- every adjacent pair has `0` common neighbors (from `(A * A + A) i j = 1` with `A i j = 1`),
- every distinct non-adjacent pair has exactly `1` common neighbor (from `(A * A + A) i j = 1`
  with `A i j = 0`).

This separates `R1.H1` into:
- `H1`: the open algebraic core (existence of a symmetric zero-diagonal `{0, 1}` solution to
  `A * A + A = 56 • 1 + J` over `Fin 3250`),
- `H2`: the combinatorial bridge from `SRG(3250, 57, 0, 1)` to triangle-freeness and `C_4`-freeness.
-/

namespace OMA.R_opg_57_regular_moore_graph_R1_H1_R1

private lemma sum_eq_card_filter_ones {n : ℕ} (f : Fin n → ℤ) (hf : ∀ k, f k = 0 ∨ f k = 1) :
    ∑ k : Fin n, f k = ((Finset.univ.filter fun k : Fin n => f k = 1).card : ℤ) := by
  have h1 : ∀ k : Fin n, f k = if f k = 1 then (1 : ℤ) else 0 := by
    intro k
    rcases hf k with h0 | h1
    · simp [h0]
    · simp [h1]
  calc ∑ k : Fin n, f k
      = ∑ k : Fin n, (if f k = 1 then (1 : ℤ) else 0) := Finset.sum_congr rfl fun k _ => h1 k
    _ = ((Finset.univ.filter fun k : Fin n => f k = 1).card : ℤ) := by
        simp

private lemma graph_of_hoffman_singleton_matrix (A : Matrix (Fin 3250) (Fin 3250) ℤ)
    (hsym : A.IsSymm) (hdiag : ∀ i, A i i = 0) (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (heq : A * A + A = (56 : ℤ) • (1 : Matrix (Fin 3250) (Fin 3250) ℤ) + Matrix.of fun _ _ => 1) :
    ∃ G : SimpleGraph (Fin 3250),
      (∀ v : Fin 3250, Nat.card { w : Fin 3250 // G.Adj v w } = 57) ∧
      (∀ u v : Fin 3250, G.Adj u v → Nat.card { w : Fin 3250 // G.Adj u w ∧ G.Adj v w } = 0) ∧
      (∀ u v : Fin 3250, u ≠ v → ¬ G.Adj u v →
        Nat.card { w : Fin 3250 // G.Adj u w ∧ G.Adj v w } = 1) := by
  let G : SimpleGraph (Fin 3250) :=
    { Adj := fun i j => A i j = 1
      symm := ⟨fun i j hij => by
        have hs : A j i = A i j := by
          have := congrFun (congrFun hsym j) i
          simpa [Matrix.transpose_apply] using this.symm
        rw [hs, hij]⟩
      loopless := ⟨fun i hi => by have := hdiag i; omega⟩ }
  have hprod01 : ∀ i j k : Fin 3250, A i k * A k j = 0 ∨ A i k * A k j = 1 := by
    intro i j k
    rcases h01 i k with h1 | h1 <;> rcases h01 k j with h2 | h2 <;> simp [h1, h2]
  have hprod_eq_one : ∀ i j k : Fin 3250, A i k * A k j = 1 ↔ A i k = 1 ∧ A k j = 1 := by
    intro i j k
    rcases h01 i k with h1 | h1 <;> rcases h01 k j with h2 | h2 <;> simp [h1, h2]
  have hsym_entry : ∀ i j : Fin 3250, A i j = A j i := fun i j => by
    have := congrFun (congrFun hsym i) j
    simpa [Matrix.transpose_apply] using this.symm
  have hcommon_card : ∀ u v : Fin 3250,
      ((Nat.card { w : Fin 3250 // G.Adj u w ∧ G.Adj v w } : ℕ) : ℤ) = (A * A) u v := by
    intro u v
    rw [Matrix.mul_apply, sum_eq_card_filter_ones _ (hprod01 u v)]
    have hnat : Nat.card { w : Fin 3250 // G.Adj u w ∧ G.Adj v w } =
        (Finset.univ.filter fun k : Fin 3250 => A u k * A k v = 1).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg Finset.card ?_
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprod_eq_one, G, hsym_entry w v]
    exact_mod_cast hnat
  refine ⟨G, ?_, ?_, ?_⟩
  · intro v
    have hdiag_eq := congrFun (congrFun heq v) v
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply,
      smul_eq_mul, mul_one, hdiag v, add_zero] at hdiag_eq
    have hmul : (A * A) v v = 57 := by omega
    have hdeg_eq : Nat.card { w : Fin 3250 // G.Adj v w } =
        Nat.card { w : Fin 3250 // G.Adj v w ∧ G.Adj v w } :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w => (and_self_iff).symm)
    have hz : ((Nat.card { w : Fin 3250 // G.Adj v w } : ℕ) : ℤ) = 57 := by
      rw [hdeg_eq, hcommon_card v v, hmul]
    exact_mod_cast hz
  · intro u v huv
    have hne : u ≠ v := G.ne_of_adj huv
    have hoff := congrFun (congrFun heq u) v
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, Matrix.of_apply,
      smul_eq_mul, mul_zero, zero_add] at hoff
    have hAuv : A u v = 1 := huv
    have hmul : (A * A) u v = 0 := by omega
    have hz : ((Nat.card { w : Fin 3250 // G.Adj u w ∧ G.Adj v w } : ℕ) : ℤ) = 0 := by
      rw [hcommon_card u v, hmul]
    exact_mod_cast hz
  · intro u v hne hnotadj
    have hoff := congrFun (congrFun heq u) v
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, Matrix.of_apply,
      smul_eq_mul, mul_zero, zero_add] at hoff
    have hAuv : A u v = 0 := by
      rcases h01 u v with h0 | h1
      · exact h0
      · exact (hnotadj h1).elim
    have hmul : (A * A) u v = 1 := by omega
    have hz : ((Nat.card { w : Fin 3250 // G.Adj u w ∧ G.Adj v w } : ℕ) : ℤ) = 1 := by
      rw [hcommon_card u v, hmul]
    exact_mod_cast hz

/-- Open algebraic core: existence of a symmetric zero-diagonal `{0, 1}` matrix over `Fin 3250`
satisfying the Hoffman–Singleton equation `A * A + A = 56 • 1 + J`. -/
def H1 : Prop :=
  ∃ A : Matrix (Fin 3250) (Fin 3250) ℤ,
    A.IsSymm ∧ (∀ i, A i i = 0) ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    A * A + A = (56 : ℤ) • (1 : Matrix (Fin 3250) (Fin 3250) ℤ) + Matrix.of fun _ _ => 1

/-- Combinatorial bridge: every strongly regular graph `SRG(3250, 57, 0, 1)` is `57`-regular,
triangle-free, and `C_4`-free. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 3250),
    (∀ v : Fin 3250, Nat.card { w : Fin 3250 // G.Adj v w } = 57) →
    (∀ u v : Fin 3250, G.Adj u v → Nat.card { w : Fin 3250 // G.Adj u w ∧ G.Adj v w } = 0) →
    (∀ u v : Fin 3250, u ≠ v → ¬ G.Adj u v →
      Nat.card { w : Fin 3250 // G.Adj u w ∧ G.Adj v w } = 1) →
    (∀ v : Fin 3250, Nat.card { w : Fin 3250 // G.Adj v w } = 57) ∧
    (∀ a b c : Fin 3250, G.Adj a b → G.Adj b c → ¬ G.Adj c a) ∧
    (∀ a b c d : Fin 3250, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)

theorem main : H1 → H2 → OMA.R_opg_57_regular_moore_graph_R1.H1 := by
  rintro ⟨A, hsym, hdiag, h01, heq⟩ hbridge
  obtain ⟨G, hdeg, hlam, hmu⟩ := graph_of_hoffman_singleton_matrix A hsym hdiag h01 heq
  exact ⟨G, hbridge G hdeg hlam hmu⟩

end OMA.R_opg_57_regular_moore_graph_R1_H1_R1
