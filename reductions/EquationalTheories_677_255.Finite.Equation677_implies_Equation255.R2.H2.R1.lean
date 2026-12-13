import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2

/-!
The automorphism case of Equation 677.
In a least example every nonidentity invariant congruence kills the action
on its quotient. Their intersection is therefore still nonidentity.
On the generator class of this intersection we use both a row and its
inverse. Neither map hits the generator, but the pair of
values determines the row label. This forces two distinct collisions.
-/

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2_H2_R1

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2 (bijective_row)

variable {G : Type} [Magma G] [Finite G]

private lemma no_loop (h : Equation677 G) (z : G)
    (bad : ((z ◇ z) ◇ z) ◇ z ≠ z) (a : G) : a ◇ z ≠ z := by
  intro ha
  have hz : z ◇ (z ◇ a) = z := by
    have he := h z a
    rw [ha] at he
    exact (bijective_row h a).1 (he.symm.trans ha.symm)
  have eq : a = (z ◇ z) ◇ z :=
    (bijective_row h z).1 ((bijective_row h z).1 (hz.trans (h z z)))
  exact bad (eq ▸ ha)

private lemma miss_collision {B : Type} [Finite B] (z : B) (f : B → B)
    (miss : ∀ x, f x ≠ z) : ∃ x y, x ≠ y ∧ f x = f y := by
  by_contra! hn
  have inj : Function.Injective f := fun x y he => by
    by_contra hxy
    exact hn x y hxy he
  obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp inj) z
  exact miss x hx

/-- The two maps use the same row, evaluated forward and backward at z.
The parameter x ranges over the generator class itself. -/
private lemma paired (h : Equation677 G) (z : G)
    (bad : ((z ◇ z) ◇ z) ◇ z ≠ z)
    (r : Setoid G) (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hz : r.r (((z ◇ z) ◇ z) ◇ z) z) :
    let row := fun x => (z ◇ z) ◇ x
    let f := fun x => row x ◇ z
    let g := fun x => z ◇ (f x ◇ row x)
    (∃ x y, r.r x z ∧ r.r y z ∧ f x = f y ∧ g x ≠ g y) ∧
    (∃ x y, r.r x z ∧ r.r y z ∧ g x = g y ∧ f x ≠ f y) ∧
    3 ≤ Nat.card {x // r.r x z} := by
  classical
  let row := fun x => (z ◇ z) ◇ x
  let f := fun x => row x ◇ z
  let g := fun x => z ◇ (f x ◇ row x)
  have back (x : G) : row x ◇ g x = z := (h z (row x)).symm
  have sep (x y : G) (hf : f x = f y) (hg : g x = g y) : x = y := by
    have he : f x ◇ row x = f y ◇ row y := (bijective_row h z).1 hg
    rw [hf] at he
    exact (bijective_row h (z ◇ z)).1 ((bijective_row h (f y)).1 he)
  have stable (x : G) (hx : r.r x z) : r.r (f x) z := by
    exact r.trans (hc _ _ _ _ (hc _ _ _ _ (r.refl (z ◇ z)) hx) (r.refl z)) hz
  have invstable (x : G) (hx : r.r x z) : r.r (g x) z := by
    have he := hc _ _ _ _ (stable x hx)
      (hc _ _ _ _ (hc _ _ _ _ (r.refl (row x)) (stable x hx)) (r.refl (row x)))
    have hi : f x ◇ ((row x ◇ f x) ◇ row x) = z :=
      (bijective_row h (row x)).1 (h (f x) (row x)).symm
    rw [hi] at he
    exact r.symm he
  let B := {x // r.r x z}
  let t : B := ⟨z,r.refl z⟩
  let F : B → B := fun x => ⟨f x.val,stable _ x.property⟩
  let I : B → B := fun x => ⟨g x.val,invstable _ x.property⟩
  have mf (x : B) : F x ≠ t := fun he => no_loop h z bad (row x.val) (congrArg Subtype.val he)
  have mi (x : B) : I x ≠ t := by
    intro he
    have hx : g x.val = z := congrArg Subtype.val he
    exact no_loop h z bad (row x.val) ((congrArg (fun t => row x.val ◇ t) hx.symm).trans (back x.val))
  obtain ⟨a,b,hab,ef⟩ := miss_collision t F mf
  obtain ⟨c,d,hcd,ei⟩ := miss_collision t I mi
  have ne : I a ≠ I b :=
    fun he => hab (Subtype.ext (sep _ _ (congrArg Subtype.val ef) (congrArg Subtype.val he)))
  refine ⟨⟨a.val,b.val,a.property,b.property,congrArg Subtype.val ef,
    fun he => ne (Subtype.ext he)⟩,
    ⟨c.val,d.val,c.property,d.property,congrArg Subtype.val ei,
      fun he => hcd (Subtype.ext (sep _ _ he (congrArg Subtype.val ei)))⟩,?_⟩
  let : Fintype B := Fintype.ofFinite _
  let s : Finset B := {I a, I b, t}
  have card : s.card = 3 := by simp [s, ne, mi]
  exact card ▸ (show s.card ≤ Nat.card B from Finset.card_le_univ s |>.trans_eq
    Fintype.card_eq_nat_card)

/-- Equivariant quotients are strictly smaller and are again generated
by a single point. Injectivity downstairs follows from surjectivity. -/
private lemma descend (h : Equation677 G) (z : G) (e : G → G)
    (gen : ∀ S : Set G, z ∈ S → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ)
    (hom : ∀ a b, e (a ◇ b) = e a ◇ e b)
    (ez : e z = ((z ◇ z) ◇ z) ◇ z) (inj : Function.Injective e)
    (ih : ∀ (A : Type) [Magma A] [Finite A], Nat.card A < Nat.card G →
      ∀ (t : A) (u : A → A), Equation677 A →
      (∀ S : Set A, t ∈ S → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
      (∀ a b, u (a ◇ b) = u a ◇ u b) →
      u t = ((t ◇ t) ◇ t) ◇ t → Function.Injective u → u t = t)
    (r : Setoid G) (hr : r ≠ ⊥)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (he : ∀ a b, r.r a b → r.r (e a) (e b)) : ∀ x, r.r (e x) x := by
  let q := Quotient.mk r
  let : Magma (Quotient r) := ⟨fun x y =>
    Quotient.liftOn₂ x y (fun a b => q (a ◇ b))
      (fun a b c d hac hbd => Quotient.sound (hc a b c d hac hbd))⟩
  let u : Quotient r → Quotient r := Quotient.lift (fun x => q (e x))
    (fun a b hab => Quotient.sound (he a b hab))
  have sur : Function.Surjective q := Quotient.mk_surjective
  have small : Nat.card (Quotient r) < Nat.card G := by
    let : Fintype G := Fintype.ofFinite _
    let : Fintype (Quotient r) := Fintype.ofFinite _
    rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card]
    have hle := Fintype.card_le_of_surjective q sur
    apply lt_of_le_of_ne hle
    intro heq
    have hi := ((Fintype.bijective_iff_surjective_and_card q).2 ⟨sur,heq.symm⟩).injective
    apply hr
    apply Setoid.ext
    intro a b
    exact ⟨fun hab => hi (Quotient.sound hab), fun hab => by
      change a = b at hab
      subst b
      exact r.refl a⟩
  have hu : Function.Surjective u := by
    intro t
    obtain ⟨x,rfl⟩ := sur t
    obtain ⟨y,rfl⟩ := Finite.injective_iff_surjective.mp inj x
    exact ⟨q y,rfl⟩
  have hq : Equation677 (Quotient r) := by
    intro x y
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨b,rfl⟩ := sur y
    exact congrArg q (h a b)
  have qhom : ∀ a b, u (a ◇ b) = u a ◇ u b := by
    intro x y
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨b,rfl⟩ := sur y
    exact congrArg q (hom a b)
  have qgen : ∀ S : Set (Quotient r), q z ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ := by
    intro S h0 hs
    have all := gen (q ⁻¹' S) h0 (fun a ha b hb => hs (q a) ha (q b) hb)
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨x,rfl⟩ := sur t
    change x ∈ q ⁻¹' S
    rw [all]
    exact Set.mem_univ x
  have fixed := ih (Quotient r) small (q z) u hq qgen qhom (congrArg q ez)
    (Finite.injective_iff_surjective.mpr hu)
  have all := gen {x | r.r (e x) x} (Quotient.exact fixed) (by
    intro a ha b hb
    change r.r (e (a ◇ b)) (a ◇ b)
    rw [hom]
    exact hc _ _ _ _ ha hb)
  intro x
  change x ∈ {y | r.r (e y) y}
  rw [all]
  exact Set.mem_univ x

/-- Three rows transport any class to any other. Each inverse is itself a
term with a parameter, so the transport respects the congruence both ways. -/
private lemma uniform (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) (x y : G) :
    Nat.card {t // r.r t x} = Nat.card {t // r.r t y} := by
  have step (a b : G) : Nat.card {t // r.r t b} = Nat.card {t // r.r t (a ◇ b)} := by
    let f : {t // r.r t b} → {t // r.r t (a ◇ b)} :=
      fun t => ⟨a ◇ t.val, hc _ _ _ _ (r.refl a) t.property⟩
    apply Nat.card_congr (Equiv.ofBijective f ?_)
    constructor
    · intro u v he
      exact Subtype.ext ((bijective_row h a).1 (congrArg Subtype.val he))
    · intro w
      have he := hc _ _ _ _ w.property
        (hc _ _ _ _ (hc _ _ _ _ (r.refl a) w.property) (r.refl a))
      have hi : (a ◇ b) ◇ ((a ◇ (a ◇ b)) ◇ a) = b :=
        (bijective_row h a).1 (h (a ◇ b) a).symm
      rw [hi] at he
      exact ⟨⟨_,he⟩,Subtype.ext (h w.val a).symm⟩
  have he := ((step (y ◇ x) y).trans (step x _)).trans (step y _)
  rw [← h x y] at he
  exact he.symm

/-- Rigidity when the magma with the distinguished automorphism is simple. -/
def H1 : Prop :=
  ∀ (A : Type) [Magma A] [Finite A] (z : A) (e : A → A),
    Equation677 A →
    (∀ S : Set A, z ∈ S → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
    (∀ a b, e (a ◇ b) = e a ◇ e b) →
    e z = ((z ◇ z) ◇ z) ◇ z → Function.Injective e →
    (∀ r : Setoid A, r ≠ ⊥ →
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      (∀ a b, r.r a b → r.r (e a) (e b)) → r = ⊤) →
    let row := fun x => (z ◇ z) ◇ x
    let f := fun x => row x ◇ z
    let g := fun x => z ◇ (f x ◇ row x)
    (∃ x y, f x = f y ∧ g x ≠ g y) →
    (∃ x y, g x = g y ∧ f x ≠ f y) → e z = z

/-- Rigidity over a proper least invariant congruence, with both collisions
inside one class and the automorphism trivial on the quotient. -/
def H2 : Prop :=
  ∀ (A : Type) [Magma A] [Finite A] (z : A) (e : A → A),
    Equation677 A →
    (∀ S : Set A, z ∈ S → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
    (∀ a b, e (a ◇ b) = e a ◇ e b) →
    e z = ((z ◇ z) ◇ z) ◇ z → Function.Injective e →
    ∀ r : Setoid A, r ≠ ⊥ → r ≠ ⊤ →
    (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
    (∀ x, r.r (e x) x) →
    (∀ s : Setoid A, s ≠ ⊥ →
      (∀ a b c d, s.r a c → s.r b d → s.r (a ◇ b) (c ◇ d)) →
      (∀ a b, s.r a b → s.r (e a) (e b)) → r ≤ s) →
    (∀ t, 3 ≤ Nat.card {x // r.r x t}) →
    let row := fun x => (z ◇ z) ◇ x
    let f := fun x => row x ◇ z
    let g := fun x => z ◇ (f x ◇ row x)
    (∃ x y, r.r x z ∧ r.r y z ∧ f x = f y ∧ g x ≠ g y) →
    (∃ x y, r.r x z ∧ r.r y z ∧ g x = g y ∧ f x ≠ f y) → e z = z

theorem rigidity (simple : H1) (extension : H2) (n : ℕ) :
    ∀ (A : Type) [Magma A] [Finite A], Nat.card A = n →
      ∀ (z : A) (e : A → A), Equation677 A →
      (∀ S : Set A, z ∈ S → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
      (∀ a b, e (a ◇ b) = e a ◇ e b) →
      e z = ((z ◇ z) ◇ z) ◇ z → Function.Injective e → e z = z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ hcard z e law gen hom ez inj
    by_contra ne
    let good (s : Setoid A) := s ≠ ⊥ ∧
      (∀ a b c d, s.r a c → s.r b d → s.r (a ◇ b) (c ◇ d)) ∧
      (∀ a b, s.r a b → s.r (e a) (e b))
    let r : Setoid A := {
      r := fun x y => ∀ s : Setoid A, good s → s.r x y
      iseqv := ⟨fun x s _ => s.refl x, fun h s hs => s.symm (h s hs),
        fun h k s hs => s.trans (h s hs) (k s hs)⟩ }
    have hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d) :=
      fun a b c d ha hb s hs => hs.2.1 a b c d (ha s hs) (hb s hs)
    have move (x : A) : r.r (e x) x := by
      intro s hs
      apply descend law z e gen hom ez inj _ s hs.1 hs.2.1 hs.2.2 x
      intro B _ _ hlt
      exact ih (Nat.card B) (hlt.trans_eq hcard) B rfl
    have nb : r ≠ ⊥ := by
      intro he
      have hz := move z
      rw [he] at hz
      exact ne hz
    have least : ∀ s : Setoid A, s ≠ ⊥ →
        (∀ a b c d, s.r a c → s.r b d → s.r (a ◇ b) (c ◇ d)) →
        (∀ a b, s.r a b → s.r (e a) (e b)) → r ≤ s :=
      fun s hn hmul he _ _ hab => hab s ⟨hn,hmul,he⟩
    obtain ⟨hf,hg,hs⟩ := paired law z (fun eq => ne (ez.trans eq)) r hc (ez ▸ move z)
    apply ne
    by_cases ht : r = ⊤
    · obtain ⟨a,b,_,_,hab⟩ := hf
      obtain ⟨c,d,_,_,hcd⟩ := hg
      exact simple A z e law gen hom ez inj
        (fun s hn hm he => top_unique (ht ▸ least s hn hm he))
        ⟨a,b,hab⟩ ⟨c,d,hcd⟩
    · exact extension A z e law gen hom ez inj r nb ht hc move least
        (fun t => hs.trans_eq (uniform law r hc z t)) hf hg

theorem main : H1 → H2 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2.H2 := by
  intro simple extension A _ _ z e law gen hom ez inj _ _
  exact rigidity simple extension (Nat.card A) A rfl z e law gen hom ez inj

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2_H2_R1
