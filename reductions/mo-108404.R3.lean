import OMAStatements.S_mo_108404

/-!
# Reduce mo-108404 by discharging one-dimensional modules and splitting commutativity and dimension type

Discharges one-dimensional simple `H`-modules unconditionally and splits higher-dimensional
irreducible representations (`2 ≤ dim V`) into commutative Hopf algebras (`H1`), non-commutative
Hopf algebras of prime-power dimension (`H2`), and non-commutative Hopf algebras of non-prime-power
dimension (`H3`).
-/

namespace OMA.R_mo_108404_R3

/-- Kaplansky's sixth conjecture for commutative semisimple Hopf algebras and `dim V ≥ 2`. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H],
    (∀ x y : H, x * y = y * x) →
    ∀ (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    IsSimpleModule H V → 2 ≤ Module.finrank k V → Module.finrank k V ∣ Module.finrank k H

/-- Kaplansky's sixth conjecture for non-commutative semisimple Hopf algebras of prime-power dimension. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H],
    (∃ x y : H, x * y ≠ y * x) → IsPrimePow (Module.finrank k H) →
    ∀ (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    IsSimpleModule H V → 2 ≤ Module.finrank k V → Module.finrank k V ∣ Module.finrank k H

/-- Kaplansky's sixth conjecture for non-commutative semisimple Hopf algebras of non-prime-power dimension. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (H : Type) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H],
    (∃ x y : H, x * y ≠ y * x) → ¬ IsPrimePow (Module.finrank k H) →
    ∀ (V : Type) [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V],
    IsSimpleModule H V → 2 ≤ Module.finrank k V → Module.finrank k V ∣ Module.finrank k H

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_108404.main := by
  intro h1 h2 h3 k _ _ _ H _ _ _ _ V _ _ _ _ hsimp
  by_cases hd0 : Module.finrank k V = 0
  · rw [hd0]
    have hnt : Nontrivial V := hsimp.nontrivial
    have hpos : 0 < Module.finrank k V := by
      have : Module.Finite k V := by
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        let f : H →ₗ[k] V :=
          { toFun := fun a => a • v
            map_add' := fun a b => add_smul a b v
            map_smul' := fun c a => by simp [smul_assoc] }
        have hsurj : Function.Surjective f := by
          let fH : H →ₗ[H] V :=
            { toFun := fun a => a • v
              map_add' := fun a b => add_smul a b v
              map_smul' := fun c a => by simp [mul_smul] }
          have hne : LinearMap.range fH ≠ ⊥ := by
            intro hbot
            have : v ∈ LinearMap.range fH := ⟨1, by simp [fH]⟩
            rw [hbot] at this
            exact hv this
          have htop : LinearMap.range fH = ⊤ := (hsimp.eq_bot_or_eq_top _).resolve_left hne
          intro w
          have hw : w ∈ LinearMap.range fH := htop ▸ Submodule.mem_top
          rcases hw with ⟨a, rfl⟩
          exact ⟨a, rfl⟩
        exact Module.Finite.of_surjective f hsurj
      exact Module.finrank_pos
    omega
  · by_cases hd1 : Module.finrank k V = 1
    · rw [hd1]
      exact one_dvd _
    · have hd2 : 2 ≤ Module.finrank k V := by omega
      by_cases hcomm : ∀ x y : H, x * y = y * x
      · exact h1 k H hcomm V hsimp hd2
      · push Not at hcomm
        by_cases hpp : IsPrimePow (Module.finrank k H)
        · exact h2 k H hcomm hpp V hsimp hd2
        · exact h3 k H hcomm hpp V hsimp hd2

end OMA.R_mo_108404_R3
