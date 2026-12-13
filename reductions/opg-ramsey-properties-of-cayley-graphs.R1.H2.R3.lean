import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R1

namespace OMA.R_opg_ramsey_properties_of_cayley_graphs_R1_H2_R3

open OMA.S_opg_ramsey_properties_of_cayley_graphs
open Finset
open scoped Classical

/-!
Use one bit per unordered difference {d,-d}, indexed by its smaller
member in an auxiliary order. We first bound the number of colourings
which are constant on any one of a collection of coordinate sets.

For a family W of bit strings, the estimate uses only the number of
ordered pairs of strings agreeing on the tested coordinates. The full
cube satisfies the estimate by an injection. For a restricted family
the estimate becomes a question about collisions of two samples.

Write n for the group order and q = (floor(log₂ n) + 1) k + 1.
For d ≥ 4q tested coordinates, a collision probability at most
2^(-floor(d/2)) bounds each constant fibre by 2^(-q) of the family,
since the square of that fibre lies in the collision event. There
are at most 2 n^k < 2^q tests including the choice of colour.
The two open steps concern feasibility on the smaller difference
sets and the loss of collision entropy after imposing those tests.
-/

section

variable {G : Type} [Fintype G] [DecidableEq G]

/-- On the whole cube, overwrite the second string on the tested
coordinates. The first string records all the overwritten values. -/
theorem cube_pairs (D : Finset G) :
    let W := (univ : Finset (G → Bool))
    ((W ×ˢ W).filter (fun p => ∀ d ∈ D, p.1 d = p.2 d)).card * 2 ^ D.card ≤
      W.card ^ 2 := by
  intro W
  let A := (W ×ˢ W).filter (fun p => ∀ d ∈ D, p.1 d = p.2 d)
  let put (g : G → Bool) (u : D → Bool) (x : G) :=
    if h : x ∈ D then u ⟨x,h⟩ else g x
  let f : A × (D → Bool) → (G → Bool) × (G → Bool) :=
    fun p => (p.1.val.1, put p.1.val.2 p.2)
  have inj : Function.Injective f := by
    rintro ⟨⟨⟨a,b⟩,hab⟩,u⟩ ⟨⟨⟨c,d⟩,hcd⟩,v⟩ he
    change (a, put b u) = (c, put d v) at he
    obtain ⟨rfl, hp⟩ := Prod.mk.inj he
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
    · funext x
      by_cases hx : x ∈ D
      · exact ((mem_filter.mp hab).2 x hx).symm.trans ((mem_filter.mp hcd).2 x hx)
      · simpa [put, hx] using congrFun hp x
    · funext x
      simpa [put, x.property] using congrFun hp x.val
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe] at h
  simpa only [W, card_univ, sq] using h

private theorem fiber_bound (W : Finset (G → Bool)) (D : Finset G) (q : ℕ)
    (hc : ((W ×ˢ W).filter (fun p => ∀ d ∈ D, p.1 d = p.2 d)).card *
        2 ^ (2*q) ≤ W.card ^ 2) (b : Bool) :
    (W.filter (fun f => ∀ d ∈ D, f d = b)).card * 2 ^ q ≤ W.card := by
  let B := W.filter (fun f => ∀ d ∈ D, f d = b)
  have hs : B ×ˢ B ⊆ (W ×ˢ W).filter (fun p => ∀ d ∈ D, p.1 d = p.2 d) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc',hd⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc'⟩, fun d h => (hb d h).trans (hd d h).symm⟩
  have h := (Nat.mul_le_mul_right _ (card_le_card hs)).trans hc
  rw [card_product, two_mul, pow_add] at h
  change B.card * 2 ^ q ≤ _
  nlinarith [show (B.card * 2 ^ q)^2 ≤ W.card ^ 2 by
    rw [mul_pow, sq B.card, sq (2^q)]
    exact h]

/-- Simultaneous avoidance for the tests with many coordinates. -/
theorem avoid_large (W : Finset (G → Bool)) (hw : W.Nonempty)
    (k : ℕ) (hk : 0 < k) (D : Finset G → Finset G)
    (q : ℕ) (hq : q = (Nat.log 2 (Fintype.card G) + 1) * k + 1)
    (hc : ∀ t : Finset G, t.card = k → 4*q ≤ (D t).card →
      ((W ×ˢ W).filter (fun p => ∀ d ∈ D t, p.1 d = p.2 d)).card *
        2 ^ ((D t).card / 2) ≤ W.card ^ 2) :
    ∃ f ∈ W, ∀ t : Finset G, t.card = k → 4*q ≤ (D t).card →
      ∀ b : Bool, ¬ ∀ d ∈ D t, f d = b := by
  let T := ((univ : Finset G).powersetCard k).filter (fun t => 4*q ≤ (D t).card)
  let I := T ×ˢ (univ : Finset Bool)
  let bad (p : Finset G × Bool) := W.filter (fun f => ∀ d ∈ D p.1, f d = p.2)
  have hi : I.card < 2 ^ q := by
    have ht := card_filter_le ((univ : Finset G).powersetCard k)
      (fun t => 4*q ≤ (D t).card)
    rw [card_powersetCard, card_univ] at ht
    have hpow := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (Fintype.card G)) hk.ne'
    rw [show I = T ×ˢ (univ : Finset Bool) from rfl, card_product, card_univ,
      Fintype.card_bool, hq, pow_succ, pow_mul]
    exact Nat.mul_lt_mul_of_pos_right ((ht.trans (Nat.choose_le_pow _ _)).trans_lt hpow)
      (by decide)
  have hb (p) (hp : p ∈ I) : (bad p).card * 2 ^ q ≤ W.card := by
    obtain ⟨ht,hd⟩ := mem_filter.mp (mem_product.mp hp).1
    apply fiber_bound W (D p.1) q _ p.2
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*q ≤ (D p.1).card / 2 by omega))).trans
        (hc p.1 (mem_powersetCard.mp ht).2 hd)
  have bound : (I.biUnion bad).card * 2 ^ q < W.card * 2 ^ q := by
    calc
      _ ≤ (∑ p ∈ I, (bad p).card) * 2 ^ q := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ I, (bad p).card * 2 ^ q := sum_mul _ _ _
      _ ≤ ∑ _p ∈ I, W.card := sum_le_sum hb
      _ = I.card * W.card := by simp
      _ < _ := by rw [mul_comm W.card]; exact Nat.mul_lt_mul_of_pos_right hi (card_pos.mpr hw)
  obtain ⟨f,hf,hout⟩ := exists_mem_notMem_of_card_lt_card (lt_of_mul_lt_mul_right bound
    (Nat.zero_le _))
  refine ⟨f,hf,fun t ht hd b hm => hout ?_⟩
  exact mem_biUnion.mpr ⟨(t,b), mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, ht⟩, hd⟩, mem_univ _⟩, mem_filter.mpr ⟨hf,hm⟩⟩

/-- In particular the large tests alone can always be met, regardless
of the geometry of the coordinate sets. -/
theorem unrestricted (k : ℕ) (hk : 0 < k) (D : Finset G → Finset G) :
    let q := (Nat.log 2 (Fintype.card G) + 1) * k + 1
    ∃ f : G → Bool, ∀ t : Finset G, t.card = k → 4*q ≤ (D t).card →
      ∀ b : Bool, ¬ ∀ d ∈ D t, f d = b := by
  intro q
  have hc (t : Finset G) (_ : t.card = k) (_ : 4*q ≤ (D t).card) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_le_self (D t).card 2))).trans (cube_pairs (D t))
  obtain ⟨f, -, hf⟩ := avoid_large univ univ_nonempty k hk D q rfl hc
  exact ⟨f,hf⟩

end

/-- At logarithmic scale, avoid monochromatic sets whose unordered
nonzero differences occupy fewer than four times the counting exponent. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [LinearOrder G],
    2 ≤ Fintype.card G → ∀ k : ℕ, C * Nat.log 2 (Fintype.card G) ≤ k →
    let q := (Nat.log 2 (Fintype.card G) + 1) * k + 1
    let D := fun t : Finset G =>
      t.offDiag.image (fun p => min (p.1 - p.2) (p.2 - p.1))
    ∃ f : G → Bool, ∀ t : Finset G, t.card = k → (D t).card < 4*q →
      ∀ b : Bool, ¬ ∀ d ∈ D t, f d = b

/-- For two independent uniform samples satisfying just the small
difference constraints, agreement on a large difference set has
probability at most 2 to the negative half of its size, rounded down
in the exponent. The count also makes sense for the empty family. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [LinearOrder G],
    2 ≤ Fintype.card G → ∀ k : ℕ, C * Nat.log 2 (Fintype.card G) ≤ k →
    let q := (Nat.log 2 (Fintype.card G) + 1) * k + 1
    let D := fun t : Finset G =>
      t.offDiag.image (fun p => min (p.1 - p.2) (p.2 - p.1))
    let W := (univ : Finset (G → Bool)).filter (fun (f : G → Bool) =>
      ∀ t : Finset G, t.card = k → (D t).card < 4*q →
        ∀ b : Bool, ¬ ∀ d ∈ D t, f d = b)
    ∀ t : Finset G, t.card = k → 4*q ≤ (D t).card →
      ((W ×ˢ W).filter (fun p => ∀ d ∈ D t, p.1 d = p.2 d)).card *
        2 ^ ((D t).card / 2) ≤ W.card ^ 2

theorem main : H1 → H2 → OMA.R_opg_ramsey_properties_of_cayley_graphs_R1.H2 := by
  unfold H1 H2 OMA.R_opg_ramsey_properties_of_cayley_graphs_R1.H2
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B, ?_⟩
  intro G _ _ hn
  let : LinearOrder G := LinearOrder.lift' (Fintype.equivFin G) (Fintype.equivFin G).injective
  let L := Nat.log 2 (Fintype.card G)
  let k := max A B * L + 1
  let q := (L + 1) * k + 1
  let D := fun t : Finset G =>
    t.offDiag.image (fun p => min (p.1 - p.2) (p.2 - p.1))
  let W := (univ : Finset (G → Bool)).filter (fun (f : G → Bool) =>
    ∀ t : Finset G, t.card = k → (D t).card < 4*q →
      ∀ b : Bool, ¬ ∀ d ∈ D t, f d = b)
  have hw : W.Nonempty := by
    obtain ⟨f,hf⟩ := ha G hn k ((Nat.mul_le_mul_right L (le_max_left A B)).trans
      (Nat.le_succ _))
    exact ⟨f, mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨f,hf,hr⟩ := avoid_large W hw k (Nat.succ_pos _) D q rfl
    (hb G hn k ((Nat.mul_le_mul_right L (le_max_right A B)).trans (Nat.le_succ _)))
  have small := (mem_filter.mp hf).2
  have bound (s : Finset G) (b : Bool)
      (hm : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f (min (x-y) (y-x)) = b) :
      s.card ≤ max A B * L := by
    by_contra! h
    have hpos : 0 < (s.powersetCard k).card := by
      rw [card_powersetCard]
      exact Nat.choose_pos h
    obtain ⟨t,ht⟩ := card_pos.mp hpos
    obtain ⟨hst,hk⟩ := mem_powersetCard.mp ht
    have hall : ∀ d ∈ D t, f d = b := by
      intro d hd
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hd
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
      exact hm x (hst hx) y (hst hy) hxy
    rcases lt_or_ge (D t).card (4*q) with hlt|hge
    · exact small t hk hlt b hall
    · exact hr t hk hge b hall
  let S : Set G := {d | f (min d (-d)) = true}
  have neg (d : G) (hd : d ∈ S) : -d ∈ S := by
    change f (min (-d) (- -d)) = true
    rwa [neg_neg, min_comm]
  have adj (x y : G) (hne : x ≠ y) :
      (cayley S).Adj x y ↔ f (min (x-y) (y-x)) = true := by
    rw [cayley, SimpleGraph.fromRel_adj]
    have sub : y-x ∈ S → x-y ∈ S := fun h => by simpa only [neg_sub] using neg (y-x) h
    have key : x-y ∈ S ↔ f (min (x-y) (y-x)) = true := by
      change f (min (x-y) (-(x-y))) = true ↔ _
      rw [neg_sub]
    exact ⟨fun h => key.mp (h.2.elim id sub), fun h => ⟨hne, Or.inl (key.mpr h)⟩⟩
  refine ⟨S,neg,fun s hs => bound s true ?_, fun s hs => bound s false ?_⟩
  · intro x hx y hy hne
    exact (adj x y hne).mp ((SimpleGraph.isClique_iff _).mp hs hx hy hne)
  · intro x hx y hy hne
    exact Bool.eq_false_iff.mpr fun h =>
      (SimpleGraph.isIndepSet_iff _).mp hs hx hy hne ((adj x y hne).mpr h)

end OMA.R_opg_ramsey_properties_of_cayley_graphs_R1_H2_R3

