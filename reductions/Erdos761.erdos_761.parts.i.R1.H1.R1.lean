import OMAReductions.R_Erdos761_erdos_761_parts_i_R1

/-!
For each bit table orient the edges using its strict upper triangle. If every
orientation has an acyclic two-colouring, some fixed cut of any vertex set S
occurs on at least a 2^(-|S|) fraction of the tables. The edges missed by this
cut have to be acyclic together. Restriction to these edges, keeping the
unused bits separately, turns this frequency into a lower bound on the
number of acyclic orientations of the missed edges.

The graph question is thus confined to graphs in which each induced
subgraph can be made bipartite by deleting at most five edges per vertex
on average. The separate counting estimate concerns only a single edge
set. One route to it is to encode acyclic orientations by their indegrees
and bound the product of the degrees plus one by the arithmetic mean.
-/

namespace OMA.R_Erdos761_erdos_761_parts_i_R1_H1_R1

open Finset Erdos761

variable {n : ℕ}

private noncomputable def missed (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (c : Fin n → Fin 2) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun e =>
    e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2 ∧ c e.1 = c e.2

private def arc (E : Finset (Fin n × Fin n)) (b : E → Bool) (x y : Fin n) : Prop :=
  ∃ e : E, (e.val = (x,y) ∧ b e = true) ∨ (e.val = (y,x) ∧ b e = false)

private noncomputable def patterns (E : Finset (Fin n × Fin n)) : Finset (E → Bool) := by
  classical
  exact univ.filter fun b => ∀ x, ¬ Relation.TransGen (arc E b) x x

private abbrev Table (n : ℕ) := Fin n × Fin n → Bool

private def orient (G : SimpleGraph (Fin n)) (b : Table n) : Digraph (Fin n) :=
  ⟨fun x y => G.Adj x y ∧ (if x < y then b (x,y) = true else b (y,x) = false)⟩

private theorem valid (G : SimpleGraph (Fin n)) (b : Table n) :
    (orient G b).IsOrientation G := by
  refine ⟨fun _ _ h => h.1, fun x y h => ?_⟩
  rcases lt_or_gt_of_ne h.ne with hxy | hyx
  · simp [orient, h, h.symm, hxy, hxy.not_gt]
  · simp [orient, h, h.symm, hyx, hyx.not_gt]

private theorem lift_path {V : Type} {D : Digraph V} {R : V → V → Prop}
    {k : ℕ} (c : V → Fin k) (hR : ∀ x y, R x y → D.Adj x y ∧ c x = c y)
    {x y : V} (p : Relation.TransGen R x y) :
    c x = c y ∧ Relation.TransGen
      (fun u v => c u = c x ∧ c v = c x ∧ D.Adj u v) x y := by
  induction p with
  | single h =>
    obtain ⟨ha, he⟩ := hR _ _ h
    exact ⟨he, .single ⟨rfl, he.symm, ha⟩⟩
  | tail _ h ih =>
    obtain ⟨ha, he⟩ := hR _ _ h
    exact ⟨ih.1.trans he, ih.2.tail ⟨ih.1.symm, (ih.1.trans he).symm, ha⟩⟩

private theorem restrict_mem {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {d : Fin n → Fin 2} {b : Table n} {k : ℕ} (hk : k ≤ 2) (c : Fin n → Fin k)
    (hc : ∀ i, IsAcyclicOn (orient G b) {x | c x = i})
    (he : ∀ x ∈ S, Fin.castLE hk (c x) = d x) :
    (fun e : ↥(missed G S d) => b e.val) ∈ patterns (missed G S d) := by
  classical
  let E := missed G S d
  have step : ∀ x y, arc E (fun e => b e.val) x y →
      (orient G b).Adj x y ∧ c x = c y := by
    rintro x y ⟨⟨⟨u,v⟩, huv⟩, h⟩
    obtain ⟨hlt, hu, hv, ha, hd⟩ := (mem_filter.mp huv).2
    have eq : c u = c v := by
      apply Fin.ext
      exact congrArg (@Fin.val 2) ((he u hu).trans (hd.trans (he v hv).symm))
    rcases h with ⟨hxy, hb⟩ | ⟨hyx, hb⟩
    · change (u,v) = (x,y) at hxy
      cases hxy
      exact ⟨⟨ha, by rw [if_pos hlt]; exact hb⟩, eq⟩
    · change (u,v) = (y,x) at hyx
      cases hyx
      exact ⟨⟨ha.symm, by rw [if_neg (not_lt_of_ge hlt.le)]; exact hb⟩, eq.symm⟩
  refine mem_filter.mpr ⟨mem_univ _, fun x p => ?_⟩
  exact hc (c x) x (lift_path c step p).2

private theorem count_restrictions (E : Finset (Fin n × Fin n)) (F : Finset (Table n))
    (h : ∀ b ∈ F, (fun e : E => b e.val) ∈ patterns E) :
    F.card ≤ (patterns E).card * 2 ^ Eᶜ.card := by
  classical
  let split : Table n → (E → Bool) × (↥(Eᶜ) → Bool) :=
    fun b => (fun e => b e.val, fun e => b e.val)
  have hinj : Function.Injective split := by
    intro a b hab
    funext e
    by_cases he : e ∈ E
    · exact congrFun (congrArg Prod.fst hab) ⟨e, he⟩
    · exact congrFun (congrArg Prod.snd hab) ⟨e, mem_compl.mpr he⟩
  have hcard : F.card ≤ ((patterns E) ×ˢ (univ : Finset (↥(Eᶜ) → Bool))).card :=
    card_le_card_of_injOn split
      (fun b hb => mem_product.mpr ⟨h b hb, mem_univ _⟩) hinj.injOn
  simpa only [card_product, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] using hcard

private theorem popular {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    [DecidableEq B] (f : A → B) :
    ∃ y, Fintype.card A ≤ Fintype.card B * (univ.filter fun x => f x = y).card := by
  let size (y : B) := (univ.filter fun x => f x = y).card
  obtain ⟨y, _, hy⟩ := exists_max_image univ size univ_nonempty
  refine ⟨y, ?_⟩
  calc
    Fintype.card A = ∑ z : B, size z := by
      exact card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
        (fun x _ => mem_univ _)
    _ ≤ ∑ _z : B, size y := sum_le_sum hy
    _ = Fintype.card B * size y := by rw [sum_const, card_univ, smul_eq_mul]

open scoped Classical

/-- The bounded clique problem under a hereditary bound on edge deletions. -/
def H1 : Prop :=
  ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (∀ S : Finset (Fin n), ∃ c : Fin n → Fin 2,
      (univ.filter fun e : Fin n × Fin n =>
        e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2 ∧ c e.1 = c e.2).card ≤
          5 * S.card) →
    (m : ℕ∞) ≤ G.chromaticNumber → (3 : ℕ∞) ≤ dichromaticNumber G

/-- Counting on a fixed support, with each undirected edge listed once. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)) (E : Finset (Fin n × Fin n)),
    (∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S) →
    5 * S.card < E.card →
    let R (b : E → Bool) (x y : Fin n) :=
      ∃ e : E, (e.val = (x,y) ∧ b e = true) ∨ (e.val = (y,x) ∧ b e = false)
    2 ^ S.card * (univ.filter fun b => ∀ x, ¬ Relation.TransGen (R b) x x).card < 2 ^ E.card

section

private theorem sparse_cut (hc : H2) {G : SimpleGraph (Fin n)} {k : ℕ}
    (hk : k ≤ 2) (h : Dicolorable G k) (S : Finset (Fin n)) :
    ∃ d : Fin n → Fin 2, (missed G S d).card ≤ 5 * S.card := by
  classical
  choose c hcol using fun b : Table n => h (orient G b) (valid G b)
  let f : Table n → (S → Fin 2) := fun b x => Fin.castLE hk (c b x.val)
  obtain ⟨y, hy⟩ := popular f
  let d : Fin n → Fin 2 := fun x => if hx : x ∈ S then y ⟨x,hx⟩ else 0
  let F := univ.filter fun b => f b = y
  let E := missed G S d
  have hf : F.card ≤ (patterns E).card * 2 ^ Eᶜ.card := by
    apply count_restrictions
    intro b hb
    apply restrict_mem hk (c b) (hcol b)
    intro x hx
    simp only [d, dif_pos hx]
    exact congrFun (mem_filter.mp hb).2 ⟨x,hx⟩
  have hl : 2 ^ Fintype.card (Fin n × Fin n) ≤ 2 ^ S.card * F.card := by
    simpa only [Table, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe, F] using hy
  refine ⟨d, le_of_not_gt fun hmany => ?_⟩
  have hb : 2 ^ S.card * (patterns E).card < 2 ^ E.card := hc n S E (by
    intro e he
    obtain ⟨hlt, hx, hy', _⟩ := (mem_filter.mp he).2
    exact ⟨hlt, hx, hy'⟩) hmany
  apply (not_lt_of_ge hl)
  calc
    2 ^ S.card * F.card ≤ 2 ^ S.card * ((patterns E).card * 2 ^ Eᶜ.card) :=
      Nat.mul_le_mul_left _ hf
    _ = (2 ^ S.card * (patterns E).card) * 2 ^ Eᶜ.card := (mul_assoc _ _ _).symm
    _ < 2 ^ E.card * 2 ^ Eᶜ.card := Nat.mul_lt_mul_of_pos_right hb (by positivity)
    _ = 2 ^ Fintype.card (Fin n × Fin n) := by
      rw [← pow_add, card_compl, Nat.add_sub_of_le (card_le_univ E)]

end

theorem main : H1 → H2 → OMA.R_Erdos761_erdos_761_parts_i_R1.H1 := by
  intro hsmall hc w
  obtain ⟨m, hm⟩ := hsmall w
  refine ⟨m, fun n G hw hχ => ?_⟩
  unfold dichromaticNumber
  refine le_iInf₂ fun k hk => ?_
  by_cases h : 3 ≤ k
  · exact_mod_cast h
  · exact (hm n G hw (sparse_cut hc (by omega : k ≤ 2) hk) hχ).trans
      (dichromaticNumber_le hk)

end OMA.R_Erdos761_erdos_761_parts_i_R1_H1_R1
