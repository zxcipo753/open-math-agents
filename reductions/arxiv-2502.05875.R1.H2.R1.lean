import OMAReductions.R_arxiv_2502_05875_R1

namespace OMA.R_arxiv_2502_05875_R1_H2_R1

open OMA.S_arxiv_2502_05875

/-- Geometric input. Closing an arbitrary union preserves coclosure. -/
def H1 : Prop :=
  ∀ (I : Type) (M : CoxeterMatrix I),
    (∀ i j : I, Relation.ReflTransGen (fun a b => M a b ≠ 2) i j) →
    (∃ i j : I, i ≠ j ∧ M i j ≠ 2) → ∀ S : Set (Biclosed M),
    ClosedInRoots (positiveRoots M) (positiveRoots M \ {v | v ∈ positiveRoots M ∧
      ∀ C : Set (RootSpace I), ClosedInRoots (positiveRoots M) C → (∀ B ∈ S, B.val ⊆ C) → v ∈ C})

/-- Finite separation with the two identities checked only on the finite targets. -/
def H2 : Prop :=
  ∀ (I : Type) (M : CoxeterMatrix I),
    (∀ i j : I, Relation.ReflTransGen (fun a b => M a b ≠ 2) i j) →
    (∃ i j : I, i ≠ j ∧ M i j ≠ 2) →
    ∀ L : CompleteLattice (Biclosed M), (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) →
    letI := L
    ∀ x y : Biclosed M, x ≠ y → ∃ (k : ℕ) (F : CompleteLattice (Fin k)),
      letI := F
      @IsSemidistributive (Fin k) F.toLattice ∧
      ∃ f : CompleteLatticeHom (Biclosed M) (Fin k), Function.Surjective f ∧ f x ≠ f y

lemma liftLaws {X Y : Type} [CompleteLattice X] [CompleteLattice Y]
    (f : CompleteLatticeHom X Y) (laws : IsSemidistributive Y) (x y z : X) :
    (x ⊔ y = x ⊔ z → f (x ⊔ (y ⊓ z)) = f (x ⊔ y)) ∧
    (x ⊓ y = x ⊓ z → f (x ⊓ (y ⊔ z)) = f (x ⊓ y)) := by
  simp only [map_sup, map_inf]
  exact ⟨fun eq => laws.1 _ _ _ (by simpa only [map_sup] using congrArg f eq),
    fun eq => laws.2 _ _ _ (by simpa only [map_inf] using congrArg f eq)⟩

theorem main : H1 → H2 → OMA.R_arxiv_2502_05875_R1.H2 := by
  intro geom finite I M conn edge
  let hull (S : Set (Biclosed M)) : Set (RootSpace I) :=
    {v | v ∈ positiveRoots M ∧
      ∀ C : Set (RootSpace I), ClosedInRoots (positiveRoots M) C → (∀ B ∈ S, B.val ⊆ C) → v ∈ C}
  have closed (S : Set (Biclosed M)) : ClosedInRoots (positiveRoots M) (hull S) := by
    intro u v hu hv a b ha hb hr
    exact ⟨hr, fun C hc sub => hc u v (hu.2 C hc sub) (hv.2 C hc sub) a b ha hb hr⟩
  let supSet : SupSet (Biclosed M) :=
    ⟨fun S => ⟨hull S, fun _ hv => hv.1, closed S, geom I M conn edge S⟩⟩
  have lub (S : Set (Biclosed M)) : IsLUB S (sSup S) := by
    constructor
    · intro B hB v hv
      exact ⟨B.property.1 hv, fun C _ sub => sub B hB hv⟩
    · intro B hB v hv
      exact hv.2 B.val B.property.2.1 hB
  let L := completeLatticeOfSup (Biclosed M) lub
  have inc : ∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val := fun _ _ => Iff.rfl
  have sep := finite I M conn edge L inc
  refine ⟨L, inc, ⟨?_, ?_⟩, ?_⟩
  · intro x y z eq
    by_contra ne
    obtain ⟨k, F, laws, f, _, bad⟩ := sep _ _ ne
    exact bad ((@liftLaws _ _ L F f laws x y z).1 eq)
  · intro x y z eq
    by_contra ne
    obtain ⟨k, F, laws, f, _, bad⟩ := sep _ _ ne
    exact bad ((@liftLaws _ _ L F f laws x y z).2 eq)
  · intro x y ne
    obtain ⟨k, F, _, witness⟩ := sep x y ne
    exact ⟨k, F, witness⟩

end OMA.R_arxiv_2502_05875_R1_H2_R1
