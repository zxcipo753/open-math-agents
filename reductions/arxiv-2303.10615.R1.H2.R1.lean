import OMAReductions.R_arxiv_2303_10615_R1

namespace OMA.R_arxiv_2303_10615_R1_H2_R1

open OMA.S_arxiv_2303_10615

/-- The core estimate only needs graphs surviving deletion of any pair. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (g : E → Sym2 V), 2 ≤ Fintype.card V → Loopless g → Cubic g →
    ConnectedWithout g ∅ → (∀ e f, ConnectedWithout g {e,f}) →
    2 ^ (Fintype.card V / 2 - 1) ≤ nu g

/-- Close the two shores separately. Each pair of covers has two distinct
splicings according to the matching of the circuits through the new edges.
The injection requires that both inputs and the matching can be recovered. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (g : E → Sym2 V), Loopless g → Cubic g → ConnectedWithout g ∅ →
    (∀ e, ConnectedWithout g {e}) → ∀ e f, ¬ ConnectedWithout g {e,f} →
    ∃ (a b r s : ℕ) (u : Fin r → Sym2 (Fin a)) (v : Fin s → Sym2 (Fin b)),
      2 ≤ a ∧ 2 ≤ b ∧ Even a ∧ a + b = Fintype.card V ∧
      Loopless u ∧ Cubic u ∧ ConnectedWithout u ∅ ∧ (∀ i, ConnectedWithout u {i}) ∧
      Loopless v ∧ Cubic v ∧ ConnectedWithout v ∅ ∧ (∀ j, ConnectedWithout v {j}) ∧
      Nonempty ((Bool × {C // IsCDC u C} × {D // IsCDC v D}) ↪ {B // IsCDC g B})

/-- Bound a cover by a submultiset of two copies of the whole powerset. -/
lemma finiteCovers {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (g : E → Sym2 V) : Finite {B // IsCDC g B} := by
  let U := (Finset.univ : Finset (Finset E)).val
  suffices h : {B | IsCDC g B} ⊆ (↑(U + U).powerset.toFinset : Set (Multiset (Finset E))) from
    ((U + U).powerset.toFinset.finite_toSet.subset h).to_subtype
  intro B hB
  change IsCDC g B at hB
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro S
  by_cases hs : S ∈ B
  · obtain ⟨e, he⟩ := (hB.1 S hs).1
    calc
      B.count S = (B.filter fun T => e ∈ T).count S := by rw [Multiset.count_filter]; simp [he]
      _ ≤ _ := Multiset.count_le_card _ _
      _ = 2 := hB.2 e
      _ = (U + U).count S := by simp [U]
  · simp [Multiset.count_eq_zero_of_notMem hs]

lemma assemble (core : H1) (splice : H2) (n : ℕ) :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (g : E → Sym2 V), Fintype.card V = n → 2 ≤ n →
      Loopless g → Cubic g → ConnectedWithout g ∅ → (∀ e, ConnectedWithout g {e}) →
      2 ^ (n / 2 - 1) ≤ nu g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ _ g size hn hl hc hconn hb
    by_cases h : ∀ e f, ConnectedWithout g {e,f}
    · rw [← size] at hn ⊢
      exact core V E g hn hl hc hconn h
    push Not at h
    obtain ⟨e,f,cut⟩ := h
    obtain ⟨a,b,r,s,u,v,ha,hb',even,sz,ul,uc,un,ub,vl,vc,vn,vb,⟨inj⟩⟩ :=
      splice V E g hl hc hconn hb e f cut
    have left := ih a (by omega) (Fin a) (Fin r) u (Fintype.card_fin a) ha ul uc un ub
    have right := ih b (by omega) (Fin b) (Fin s) v (Fintype.card_fin b) hb' vl vc vn vb
    have := finiteCovers g
    have count := Nat.card_le_card_of_injective inj inj.injective
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at count
    obtain ⟨k,hk⟩ := even
    have arith : n / 2 - 1 = 1 + ((a / 2 - 1) + (b / 2 - 1)) := by omega
    rw [arith, pow_add, pow_one, pow_add]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul left right)).trans count

theorem main : H1 → H2 → OMA.R_arxiv_2303_10615_R1.H2 := by
  intro core splice V E _ _ _ _ g hn hl hc hconn hb _
  exact assemble core splice _ V E g rfl (by omega) hl hc hconn hb

end OMA.R_arxiv_2303_10615_R1_H2_R1
