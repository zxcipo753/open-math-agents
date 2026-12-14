import FormalConjectures.GreensOpenProblems.«12»

/-!
# Universe Descent to `Type 0`, Boundary Discharge (`A = ∅` and `A = univ`), and Density Split (`R2`)

Unconditionally proves:
1. Universe descent: every finite abelian group `G : Type u` is isomorphic via `Fintype.equivFin G`
   to an explicit abelian group structure on `Carrier (Fintype.card G) : Type 0` preserving
   `A.card` and `valid_tuples.card`.
2. Boundary cases: when `A = ∅`, the right-hand side is `0 ≤ valid_tuples.card`; when
   `A = Finset.univ`, every `10`-tuple in `G^5 × G^5` is valid, giving `N ^ 10 = 1 ^ 15 * N ^ 10`.

Splits the remaining nontrivial subsets (`0 < A.card < |H|` on `H : Type`) into low density
(`2 * A.card ≤ |H|`, `H1`) and high density (`|H| < 2 * A.card`, `H2`).
-/

namespace OMA.R_Green12_green_12_R2

private structure Carrier (m : ℕ) where
  val : Fin m
  deriving DecidableEq

private def carrierEquiv (m : ℕ) : Fin m ≃ Carrier m where
  toFun := Carrier.mk
  invFun := Carrier.val
  left_inv _ := rfl
  right_inv _ := rfl

private instance (m : ℕ) : Fintype (Carrier m) :=
  Fintype.ofEquiv (Fin m) (carrierEquiv m)

private lemma valid_tuples_card_eq_of_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (A : Finset G) :
    (Finset.univ.filter (fun t : (Fin 5 → G) × (Fin 5 → G) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)).card =
    (Finset.univ.filter (fun t : (Fin 5 → H) × (Fin 5 → H) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)),
        t.1 i + t.2 j ∈ A.image e)).card := by
  refine Finset.card_bij (fun t _ => (fun i => e (t.1 i), fun j => e (t.2 j))) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    intro i j hj
    rw [← map_add]
    exact Finset.mem_image_of_mem e (ht i j hj)
  · intro a _ b _ hab
    have h1 : ∀ i, a.1 i = b.1 i := fun i => e.injective (congrFun (congrArg Prod.fst hab) i)
    have h2 : ∀ j, a.2 j = b.2 j := fun j => e.injective (congrFun (congrArg Prod.snd hab) j)
    exact Prod.ext (funext h1) (funext h2)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨(fun i => e.symm (s.1 i), fun j => e.symm (s.2 j)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hj
      have hmem := hs i j hj
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxEq⟩
      have heq : e.symm (s.1 i) + e.symm (s.2 j) = x := by
        rw [← map_add, ← hxEq]
        exact e.symm_apply_apply x
      rwa [heq]
    · ext i <;> simp

/-- Low-density regime (`0 < A.card`, `2 * A.card ≤ |H|`) in `Type 0`. -/
def H1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (A : Finset H),
    0 < A.card → 2 * A.card ≤ Fintype.card H →
    ((Finset.univ.filter (fun t : (Fin 5 → H) × (Fin 5 → H) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)).card : ℝ) ≥
      ((A.card : ℝ) / (Fintype.card H : ℝ)) ^ 15 * (Fintype.card H : ℝ) ^ 10

/-- High-density regime (`|H| < 2 * A.card`, `A.card < |H|`) in `Type 0`. -/
def H2 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (A : Finset H),
    Fintype.card H < 2 * A.card → A.card < Fintype.card H →
    ((Finset.univ.filter (fun t : (Fin 5 → H) × (Fin 5 → H) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)).card : ℝ) ≥
      ((A.card : ℝ) / (Fintype.card H : ℝ)) ^ 15 * (Fintype.card H : ℝ) ^ 10

theorem main : H1 → H2 → type_of% @Green12.green_12 := by
  intro h1 h2 G _ _ _ A
  dsimp only
  by_cases h0 : A.card = 0
  · simp [h0]
  · by_cases hfull : A.card = Fintype.card G
    · have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A hfull
      have hNpos : (Fintype.card G : ℝ) ≠ 0 := by
        have : 0 < Fintype.card G := by omega
        exact_mod_cast Nat.ne_of_gt this
      have hfilt : (Finset.univ.filter (fun t : (Fin 5 → G) × (Fin 5 → G) =>
          ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)) =
          Finset.univ := by
        ext t
        simp [hAuniv]
      rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        hfull, div_self hNpos, one_pow, one_mul]
      push_cast
      ring_nf
      exact le_rfl
    · have hlt : A.card < Fintype.card G :=
        lt_of_le_of_ne (Finset.card_le_univ A) hfull
      let e0 : G ≃ Carrier (Fintype.card G) :=
        (Fintype.equivFin G).trans (carrierEquiv (Fintype.card G))
      let : AddCommGroup (Carrier (Fintype.card G)) := e0.symm.addCommGroup
      let e : G ≃+ Carrier (Fintype.card G) := e0.symm.addEquiv.symm
      let A' : Finset (Carrier (Fintype.card G)) := A.image e
      have hcardH : Fintype.card (Carrier (Fintype.card G)) = Fintype.card G :=
        (Fintype.card_congr (carrierEquiv (Fintype.card G))).symm.trans (Fintype.card_fin _)
      have hcardA' : A'.card = A.card := Finset.card_image_of_injective A e.injective
      have hvalid := valid_tuples_card_eq_of_equiv e A
      rw [hvalid]
      by_cases hmid : 2 * A'.card ≤ Fintype.card (Carrier (Fintype.card G))
      · have hres := h1 (Carrier (Fintype.card G)) A' (by omega) hmid
        rwa [hcardH, hcardA'] at hres
      · have hres := h2 (Carrier (Fintype.card G)) A' (by omega) (by omega)
        rwa [hcardH, hcardA'] at hres

end OMA.R_Green12_green_12_R2
