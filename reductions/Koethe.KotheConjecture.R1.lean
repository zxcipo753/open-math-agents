import FormalConjectures.Wikipedia.Koethe

/-!
# Noncommutative `Type 0` Quotient Descent (`FreeRing (Fin 2) / ker φ`) and Torsion Split for Köthe's Conjecture (`R1`)

Unconditionally descends `Koethe.KotheConjecture` from arbitrary rings `R : Type u` to countable
2-generated rings in `Type 0`:
Given any `z = x + y ∈ I + J` with `x ∈ I`, `y ∈ J`, the canonical ring homomorphism
`φ : FreeRing (Fin 2) →+* R` sending `0 ↦ x, 1 ↦ y` induces an explicit ring congruence `c` and
an injective ring homomorphism `ι : c.Quotient →+* R` from `S := c.Quotient : Type 0`. Pulling back
the left ideals `I, J` along `ι` preserves nilness and maps `x₀ + y₀ ↦ x + y`.

Splits `Type 0` rings `S` into positive additive torsion (`∃ m > 0, (m : S) = 0`, `H1`) and
additive torsion-free (`∀ m > 0, (m : S) ≠ 0`, `H2`).
-/

namespace OMA.R_Koethe_KotheConjecture_R1

open Koethe

/-- Köthe's conjecture for `Type 0` rings with positive additive torsion (`∃ m > 0, (m : S) = 0`). -/
def H1 : Prop :=
  ∀ (S : Type) [Ring S], (∃ m : ℕ, 0 < m ∧ (m : S) = 0) →
    ∀ (I J : Ideal S), IsNil I → IsNil J → IsNil (I + J)

/-- Köthe's conjecture for `Type 0` torsion-free rings (`∀ m > 0, (m : S) ≠ 0`). -/
def H2 : Prop :=
  ∀ (S : Type) [Ring S], (∀ m : ℕ, 0 < m → (m : S) ≠ 0) →
    ∀ (I J : Ideal S), IsNil I → IsNil J → IsNil (I + J)

theorem main : H1 → H2 → type_of% @Koethe.KotheConjecture := by
  intro h1 h2 R _ I J hI hJ z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  let φ : FreeRing (Fin 2) →+* R := FreeRing.lift (fun i : Fin 2 => if i = 0 then x else y)
  let c : RingCon (FreeRing (Fin 2)) :=
    { r := fun a b => φ a = φ b
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      add' := fun h1 h2 => by simp [map_add, h1, h2]
      mul' := fun h1 h2 => by simp [map_mul, h1, h2] }
  let S : Type := c.Quotient
  let ι : S →+* R :=
    { toFun := Quotient.lift φ (fun _ _ h => h)
      map_one' := map_one φ
      map_mul' := fun a b => Quotient.inductionOn₂ a b (fun _ _ => map_mul φ _ _)
      map_zero' := map_zero φ
      map_add' := fun a b => Quotient.inductionOn₂ a b (fun _ _ => map_add φ _ _) }
  have hι_inj : Function.Injective ι := fun a b =>
    Quotient.inductionOn₂ a b (fun _ _ h => Quotient.sound h)
  let I₀ : Ideal S :=
    { carrier := {a : S | ι a ∈ I}
      add_mem' := fun ha hb => by simpa [map_add] using I.add_mem ha hb
      zero_mem' := by simp [map_zero]
      smul_mem' := fun s _ ha => by
        change ι (s * _) ∈ I
        rw [map_mul]
        exact I.mul_mem_left (ι s) ha }
  let J₀ : Ideal S :=
    { carrier := {a : S | ι a ∈ J}
      add_mem' := fun ha hb => by simpa [map_add] using J.add_mem ha hb
      zero_mem' := by simp [map_zero]
      smul_mem' := fun s _ ha => by
        change ι (s * _) ∈ J
        rw [map_mul]
        exact J.mul_mem_left (ι s) ha }
  have hI₀ : IsNil I₀ := by
    intro a ha
    rcases hI (ι a) ha with ⟨n, hn⟩
    refine ⟨n, hι_inj ?_⟩
    rw [map_pow, hn, map_zero]
  have hJ₀ : IsNil J₀ := by
    intro a ha
    rcases hJ (ι a) ha with ⟨n, hn⟩
    refine ⟨n, hι_inj ?_⟩
    rw [map_pow, hn, map_zero]
  let x₀ : S := Quotient.mk c.toSetoid (FreeRing.of 0)
  let y₀ : S := Quotient.mk c.toSetoid (FreeRing.of 1)
  have hx₀ : ι x₀ = x := by
    change φ (FreeRing.of 0) = x
    simp [φ]
  have hy₀ : ι y₀ = y := by
    change φ (FreeRing.of 1) = y
    simp [φ]
  have hx₀mem : x₀ ∈ I₀ := by
    change ι x₀ ∈ I
    rwa [hx₀]
  have hy₀mem : y₀ ∈ J₀ := by
    change ι y₀ ∈ J
    rwa [hy₀]
  have hsum_mem : x₀ + y₀ ∈ I₀ + J₀ := Submodule.add_mem_sup hx₀mem hy₀mem
  have hnil : IsNil (I₀ + J₀) := by
    by_cases ht : ∃ m : ℕ, 0 < m ∧ (m : S) = 0
    · exact h1 S ht I₀ J₀ hI₀ hJ₀
    · exact h2 S (fun m hm h0 => ht ⟨m, hm, h0⟩) I₀ J₀ hI₀ hJ₀
  rcases hnil (x₀ + y₀) hsum_mem with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hmap : ι ((x₀ + y₀) ^ n) = 0 := by rw [hn, map_zero]
  rw [map_pow, map_add, hx₀, hy₀] at hmap
  exact hmap

end OMA.R_Koethe_KotheConjecture_R1
