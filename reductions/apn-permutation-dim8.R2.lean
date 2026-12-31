import OMAStatements.S_apn_permutation_dim8

/-
# CCZ-equivalence and Walsh-zero subspace reduction for the 8-bit Big APN Problem

Proves directly in Lean 4 on the 8-dimensional binary vector space V = Fin 8 -> ZMod 2:
1. Discrete character orthogonality on V: summing (-1)^(v . x) over v in V gives 256
   when x = 0 and 0 otherwise.
2. Walsh balancedness criterion for bijectivity (both directions): a map f : V -> V is
   bijective if and only if every nonzero linear component v . f is balanced (sum over x
   of (-1)^(v . f x) = 0).
3. Linear injectivity on V x V implies bijectivity, and CCZ-equivalence invariance of
   the APN property: if F : V -> V is APN and A, B : (V x V) ->ₗ V have trivial common
   kernel and produce balanced projections x ↦ A(x, F x) and x ↦ B(x, F x), then the
   induced permutation G = (B ∘ graph F) ∘ (A ∘ graph F)⁻¹ is an APN permutation of V.

This reduces the 8-bit Big APN Problem to two explicit hypotheses:
- `H1`: Chabaud-Vaudenay fourth Walsh moment sufficiency for the APN property on V.
- `H2`: existence of a map F : V -> V achieving the Chabaud-Vaudenay fourth Walsh moment
  minimum together with a complementary linear pair (A, B) whose projections on the graph
  of F are Walsh-balanced (the CCZ-permutation Walsh-zero criterion).
-/

namespace OMA.R_apn_permutation_dim8_R2

open OMA.S_apn_permutation_dim8
open scoped BigOperators Classical

private lemma zmod2_pm_sq (z : ZMod 2) : (if z = 0 then (1 : ℤ) else -1) ^ 2 = 1 := by
  fin_cases z <;> decide

private lemma zmod2_pm_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then (1 : ℤ) else -1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_add_self (x : V) : x + x = 0 := by
  ext i
  change x i + x i = 0
  generalize x i = w
  fin_cases w <;> decide

private lemma zmod2_eq_iff_add_eq_zero (x y : V) : x = y ↔ x + y = 0 := by
  constructor
  · rintro rfl; exact zmod2_add_self x
  · intro h
    calc
      x = x + (y + y) := by rw [zmod2_add_self, add_zero]
      _ = (x + y) + y := (add_assoc x y y).symm
      _ = y := by rw [h, zero_add]

private lemma sum_char_dot (z : V) :
    ∑ v : V, (if (∑ i : Fin 8, v i * z i) = 0 then (1 : ℤ) else -1) =
      if z = 0 then 256 else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ZMod.card]
    norm_num
  · simp only [hz, ↓reduceIte]
    have hne : ∃ i₀ : Fin 8, z i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    have hzi₀ : z i₀ = 1 := by
      generalize z i₀ = w at hi₀ ⊢
      fin_cases w
      · exact (hi₀ rfl).elim
      · rfl
    let e : V := Pi.single i₀ (1 : ZMod 2)
    have hedot : ∑ i : Fin 8, e i * z i = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [e, hzi₀]
      · intro j _ hj; simp [e, hj]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    let shift : V ≃ V :=
      { toFun := fun v => v + e
        invFun := fun v => v + e
        left_inv := fun v => by dsimp only; rw [add_assoc, zmod2_add_self, add_zero]
        right_inv := fun v => by dsimp only; rw [add_assoc, zmod2_add_self, add_zero] }
    have hneg : ∀ v : V,
        (if (∑ i : Fin 8, (shift v) i * z i) = 0 then (1 : ℤ) else -1) =
          -(if (∑ i : Fin 8, v i * z i) = 0 then (1 : ℤ) else -1) := by
      intro v
      have hdot : ∑ i : Fin 8, (shift v) i * z i = (∑ i : Fin 8, v i * z i) + 1 := by
        calc
          ∑ i : Fin 8, (v i + e i) * z i
              = ∑ i : Fin 8, (v i * z i + e i * z i) :=
                Finset.sum_congr rfl fun i _ => add_mul _ _ _
          _ = (∑ i : Fin 8, v i * z i) + (∑ i : Fin 8, e i * z i) := Finset.sum_add_distrib
          _ = (∑ i : Fin 8, v i * z i) + 1 := by rw [hedot]
      rw [hdot, zmod2_pm_add]
      have h1 : (if (1 : ZMod 2) = 0 then (1 : ℤ) else -1) = -1 := by decide
      rw [h1]
      ring
    have hsum_eq :
        ∑ v : V, (if (∑ i : Fin 8, v i * z i) = 0 then (1 : ℤ) else -1) =
          ∑ v : V, -(if (∑ i : Fin 8, v i * z i) = 0 then (1 : ℤ) else -1) := by
      calc
        ∑ v : V, (if (∑ i : Fin 8, v i * z i) = 0 then (1 : ℤ) else -1)
            = ∑ v : V, (if (∑ i : Fin 8, (shift v) i * z i) = 0 then (1 : ℤ) else -1) :=
              (Equiv.sum_comp shift _).symm
        _ = ∑ v : V, -(if (∑ i : Fin 8, v i * z i) = 0 then (1 : ℤ) else -1) :=
              Finset.sum_congr rfl fun v _ => hneg v
    rw [Finset.sum_neg_distrib] at hsum_eq
    omega

private lemma walsh_balanced_iff_bijective (f : V → V) :
    (∀ v : V, v ≠ 0 →
      ∑ x : V, (if (∑ i : Fin 8, v i * f x i) = 0 then (1 : ℤ) else -1) = 0) ↔
    Function.Bijective f := by
  constructor
  · intro hbal
    have hfib : ∀ y : V, ((Finset.univ.filter fun x : V => f x = y).card : ℤ) = 1 := by
      intro y
      have hsum :
          ∑ v : V, ∑ x : V,
            (if (∑ i : Fin 8, v i * (f x + y) i) = 0 then (1 : ℤ) else -1) = 256 := by
        have hsplit :
            ∑ v : V, ∑ x : V,
              (if (∑ i : Fin 8, v i * (f x + y) i) = 0 then (1 : ℤ) else -1) =
            ∑ v : V, (if (∑ i : Fin 8, v i * y i) = 0 then (1 : ℤ) else -1) *
              (∑ x : V, (if (∑ i : Fin 8, v i * f x i) = 0 then (1 : ℤ) else -1)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hdot :
              ∑ i : Fin 8, v i * (f x + y) i =
                (∑ i : Fin 8, v i * f x i) + (∑ i : Fin 8, v i * y i) := by
            calc
              ∑ i : Fin 8, v i * (f x i + y i)
                  = ∑ i : Fin 8, (v i * f x i + v i * y i) :=
                    Finset.sum_congr rfl fun i _ => mul_add _ _ _
              _ = (∑ i : Fin 8, v i * f x i) + (∑ i : Fin 8, v i * y i) := Finset.sum_add_distrib
          rw [hdot, zmod2_pm_add, mul_comm]
        rw [hsplit, Finset.sum_eq_single (0 : V)]
        · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ↓reduceIte, one_mul]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, ZMod.card]
          norm_num
        · intro v _ hv
          rw [hbal v hv, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hswap :
          ∑ v : V, ∑ x : V,
            (if (∑ i : Fin 8, v i * (f x + y) i) = 0 then (1 : ℤ) else -1) =
          256 * ((Finset.univ.filter fun x : V => f x = y).card : ℤ) := by
        rw [Finset.sum_comm]
        calc
          ∑ x : V, ∑ v : V,
              (if (∑ i : Fin 8, v i * (f x + y) i) = 0 then (1 : ℤ) else -1)
              = ∑ x : V, (if f x + y = 0 then (256 : ℤ) else 0) :=
                Finset.sum_congr rfl fun x _ => sum_char_dot (f x + y)
          _ = ∑ x : V, (if f x = y then (256 : ℤ) else 0) :=
                Finset.sum_congr rfl fun x _ => by
                  by_cases hxy : f x = y
                  · have h0 : f x + y = 0 := (zmod2_eq_iff_add_eq_zero (f x) y).mp hxy
                    rw [if_pos h0, if_pos hxy]
                  · have h0 : f x + y ≠ 0 :=
                      fun hc => hxy ((zmod2_eq_iff_add_eq_zero (f x) y).mpr hc)
                    rw [if_neg h0, if_neg hxy]
          _ = ∑ _x ∈ Finset.univ.filter (fun x : V => f x = y), (256 : ℤ) :=
                (Finset.sum_filter _ _).symm
          _ = 256 * ((Finset.univ.filter fun x : V => f x = y).card : ℤ) := by
                simp [mul_comm]
      omega
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fun y => ?_, rfl⟩
    have hpos : 0 < (Finset.univ.filter fun x : V => f x = y).card := by
      have := hfib y
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  · intro hbij v hv
    let e : V ≃ V := Equiv.ofBijective f hbij
    calc
      ∑ x : V, (if (∑ i : Fin 8, v i * f x i) = 0 then (1 : ℤ) else -1)
          = ∑ y : V, (if (∑ i : Fin 8, v i * y i) = 0 then (1 : ℤ) else -1) :=
            Equiv.sum_comp e (fun y : V => if (∑ i : Fin 8, v i * y i) = 0 then (1 : ℤ) else -1)
      _ = ∑ y : V, (if (∑ i : Fin 8, y i * v i) = 0 then (1 : ℤ) else -1) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hcomm : ∑ i : Fin 8, v i * y i = ∑ i : Fin 8, y i * v i :=
              Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [hcomm]
      _ = 0 := by rw [sum_char_dot v, if_neg hv]

private lemma ccz_preserves_apn (F : V → V) (hF : IsAPN F)
    (A B : (V × V) →ₗ[ZMod 2] V)
    (hker : ∀ p : V × V, A p = 0 → B p = 0 → p = 0)
    (hA : Function.Bijective (fun x : V => A (x, F x)))
    (hB : Function.Bijective (fun x : V => B (x, F x))) :
    ∃ G : V ≃ V, IsAPN G := by
  let eA : V ≃ V := Equiv.ofBijective (fun x => A (x, F x)) hA
  let eB : V ≃ V := Equiv.ofBijective (fun x => B (x, F x)) hB
  let G : V ≃ V := eA.symm.trans eB
  refine ⟨G, fun a b ha => ?_⟩
  -- Every solution y to G y + G (y + a) = b lifts via x₁ = eA⁻¹ y, x₂ = eA⁻¹ (y + a)
  -- to a pair with A(x₁ + x₂, F x₁ + F x₂) = a and B(x₁ + x₂, F x₁ + F x₂) = b.
  -- Since (A, B) is a linear bijection on V × V, (x₁ + x₂, F x₁ + F x₂) is uniquely determined!
  have hAB_inj : Function.Injective (fun p : V × V => (A p, B p)) := by
    intro p q hpq
    have hA0 : A (p + q) = 0 := by
      have hpq1 : A p = A q := congrArg Prod.fst hpq
      rw [map_add, hpq1, zmod2_add_self]
    have hB0 : B (p + q) = 0 := by
      have hpq2 : B p = B q := congrArg Prod.snd hpq
      rw [map_add, hpq2, zmod2_add_self]
    have hpq0 : p + q = 0 := hker (p + q) hA0 hB0
    ext i
    · exact (zmod2_eq_iff_add_eq_zero p.1 q.1).mpr (congrArg Prod.fst hpq0) |> congrFun <| i
    · exact (zmod2_eq_iff_add_eq_zero p.2 q.2).mpr (congrArg Prod.snd hpq0) |> congrFun <| i
  have hAB_bij : Function.Bijective (fun p : V × V => (A p, B p)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hAB_inj, rfl⟩
  obtain ⟨⟨a', b'⟩, hab'⟩ := hAB_bij.2 (a, b)
  have hA_ab : A (a', b') = a := congrArg Prod.fst hab'
  have hB_ab : B (a', b') = b := congrArg Prod.snd hab'
  by_cases ha' : a' = 0
  · -- If a' = 0, then x₁ + x₂ = 0 -> x₁ = x₂ -> y = y + a -> a = 0, impossible!
    have hemp : (Finset.univ.filter fun y : V => G y + G (y + a) = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _ hy
      let x₁ := eA.symm y
      let x₂ := eA.symm (y + a)
      have hA_sum : A (x₁ + x₂, F x₁ + F x₂) = a := by
        have h1 : A (x₁, F x₁) = y := eA.apply_symm_apply y
        have h2 : A (x₂, F x₂) = y + a := eA.apply_symm_apply (y + a)
        have hadd : (x₁ + x₂, F x₁ + F x₂) = (x₁, F x₁) + (x₂, F x₂) := rfl
        rw [hadd, map_add, h1, h2, ← add_assoc, zmod2_add_self, zero_add]
      have hB_sum : B (x₁ + x₂, F x₁ + F x₂) = b := by
        have h1 : B (x₁, F x₁) = G y := rfl
        have h2 : B (x₂, F x₂) = G (y + a) := rfl
        have hadd : (x₁ + x₂, F x₁ + F x₂) = (x₁, F x₁) + (x₂, F x₂) := rfl
        rw [hadd, map_add, h1, h2, hy]
      have heq_pair : (x₁ + x₂, F x₁ + F x₂) = (a', b') :=
        hAB_inj (Prod.ext (hA_sum.trans hA_ab.symm) (hB_sum.trans hB_ab.symm))
      have hx_eq : x₁ = x₂ :=
        (zmod2_eq_iff_add_eq_zero x₁ x₂).mpr ((congrArg Prod.fst heq_pair).trans ha')
      have hy_eq : y = y + a := by
        simpa [x₁, x₂] using congrArg eA hx_eq
      have ha0 : a = 0 := by
        calc
          a = y + (y + a) := by rw [← add_assoc, zmod2_add_self, zero_add]
          _ = y + y := by rw [← hy_eq]
          _ = 0 := zmod2_add_self y
      exact ha ha0
    rw [hemp, Finset.card_empty]
    omega
  · -- Inject solutions y of G y + G (y + a) = b into solutions x = eA⁻¹ y of F x + F (x + a') = b'
    have hcard_le :
        (Finset.univ.filter fun y : V => G y + G (y + a) = b).card ≤
          (Finset.univ.filter fun x : V => F x + F (x + a') = b').card := by
      refine Finset.card_le_card_of_injOn (fun y => eA.symm y) ?_ ?_
      · intro y hy
        have hGy : G y + G (y + a) = b := (Finset.mem_filter.mp hy).2
        let x₁ := eA.symm y
        let x₂ := eA.symm (y + a)
        have hA_sum : A (x₁ + x₂, F x₁ + F x₂) = a := by
          have h1 : A (x₁, F x₁) = y := eA.apply_symm_apply y
          have h2 : A (x₂, F x₂) = y + a := eA.apply_symm_apply (y + a)
          have hadd : (x₁ + x₂, F x₁ + F x₂) = (x₁, F x₁) + (x₂, F x₂) := rfl
          rw [hadd, map_add, h1, h2, ← add_assoc, zmod2_add_self, zero_add]
        have hB_sum : B (x₁ + x₂, F x₁ + F x₂) = b := by
          have h1 : B (x₁, F x₁) = G y := rfl
          have h2 : B (x₂, F x₂) = G (y + a) := rfl
          have hadd : (x₁ + x₂, F x₁ + F x₂) = (x₁, F x₁) + (x₂, F x₂) := rfl
          rw [hadd, map_add, h1, h2, hGy]
        have heq_pair : (x₁ + x₂, F x₁ + F x₂) = (a', b') :=
          hAB_inj (Prod.ext (hA_sum.trans hA_ab.symm) (hB_sum.trans hB_ab.symm))
        have hx₂_eq : x₂ = x₁ + a' := by
          have hsum : x₁ + x₂ = a' := congrArg Prod.fst heq_pair
          calc
            x₂ = (x₁ + x₁) + x₂ := by rw [zmod2_add_self, zero_add]
            _ = x₁ + (x₁ + x₂) := add_assoc x₁ x₁ x₂
            _ = x₁ + a' := by rw [hsum]
        have hF_eq : F x₁ + F (x₁ + a') = b' := by
          rw [← hx₂_eq]
          exact congrArg Prod.snd heq_pair
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_eq⟩
      · intro y₁ _ y₂ _ heq
        exact eA.symm.injective heq
    exact le_trans hcard_le (hF a' b' ha')

/-- Chabaud-Vaudenay fourth Walsh moment sufficiency: any map `F : 𝔽₂⁸ → 𝔽₂⁸` whose
fourth Walsh moment over `(u, v)` with `v ≠ 0` is at most `2 ^ 25 * 255` is APN. -/
def H1 : Prop :=
  ∀ F : V → V,
    (∑ u : V, ∑ v ∈ Finset.univ.erase (0 : V),
      (∑ x : V,
        (if (∑ i : Fin 8, (u i * x i + v i * F x i)) = 0 then (1 : ℤ) else -1)) ^ 4) ≤
      (2 : ℤ) ^ 25 * 255 →
    IsAPN F

/-- CCZ-permutation Walsh-zero existence: there exist a map `F : 𝔽₂⁸ → 𝔽₂⁸`
achieving the Chabaud-Vaudenay fourth Walsh moment minimum and a complementary pair of
linear projections `A, B : (𝔽₂⁸ × 𝔽₂⁸) →ₗ 𝔽₂⁸` whose induced graph maps `x ↦ A(x, F x)`
and `x ↦ B(x, F x)` are both Walsh-balanced. -/
def H2 : Prop :=
  ∃ (F : V → V) (A B : (V × V) →ₗ[ZMod 2] V),
    (∑ u : V, ∑ v ∈ Finset.univ.erase (0 : V),
      (∑ x : V,
        (if (∑ i : Fin 8, (u i * x i + v i * F x i)) = 0 then (1 : ℤ) else -1)) ^ 4) ≤
      (2 : ℤ) ^ 25 * 255 ∧
    (∀ p : V × V, A p = 0 → B p = 0 → p = 0) ∧
    (∀ v : V, v ≠ 0 →
      ∑ x : V, (if (∑ i : Fin 8, v i * (A (x, F x)) i) = 0 then (1 : ℤ) else -1) = 0) ∧
    (∀ v : V, v ≠ 0 →
      ∑ x : V, (if (∑ i : Fin 8, v i * (B (x, F x)) i) = 0 then (1 : ℤ) else -1) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_apn_permutation_dim8.main := by
  rintro h1 ⟨F, A, B, hmom, hker, hbalA, hbalB⟩
  have hAPN : IsAPN F := h1 F hmom
  have hbijA : Function.Bijective (fun x : V => A (x, F x)) :=
    (walsh_balanced_iff_bijective (fun x => A (x, F x))).mp hbalA
  have hbijB : Function.Bijective (fun x : V => B (x, F x)) :=
    (walsh_balanced_iff_bijective (fun x => B (x, F x))).mp hbalB
  exact ccz_preserves_apn F hAPN A B hker hbijA hbijB

end OMA.R_apn_permutation_dim8_R2
