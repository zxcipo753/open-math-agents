import FormalConjectures.GreensOpenProblems.«18»

/-!
# Universe Descent to `Type 0`, Vacuous `1 < α` Discharge, and Density Split (`R2`)

Unconditionally proves:
1. For `1 < α`, the density hypothesis `A.card ≥ α * |G|^2` is impossible whenever `1 ≤ |G|`
   (since `A.card ≤ |G|^2`), discharging `1 < α` with `c = 1` and `m₀ = 1`.
2. Universe descent: every finite group `G : Type u` is isomorphic via `Fintype.equivFin G` to an
   explicit finite group on `Carrier (Fintype.card G) : Type 0` preserving `A.card` and
   `numNaiveCorners A`.

Splits `0 < α ≤ 1` in `Type 0` into `0 < α ≤ 1 / 2` (`H1`) and `1 / 2 < α ≤ 1` (`H2`).
-/

namespace OMA.R_Green18_green_18_R2

open Green18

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

private lemma numNaiveCorners_eq_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃* H) (A : Finset (G × G)) :
    numNaiveCorners A = numNaiveCorners (A.image (fun p => (e p.1, e p.2))) := by
  unfold numNaiveCorners
  refine Finset.card_bij (fun t _ => (e t.1, e t.2.1, e t.2.2)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with ⟨hg, h1, h2, h3⟩
    refine ⟨fun h => hg (e.injective (by simpa using h)),
      Finset.mem_image.mpr ⟨(t.1, t.2.1), h1, rfl⟩,
      Finset.mem_image.mpr ⟨(t.2.2 * t.1, t.2.1), h2, by simp [map_mul]⟩,
      Finset.mem_image.mpr ⟨(t.1, t.2.2 * t.2.1), h3, by simp [map_mul]⟩⟩
  · intro a _ b _ hab
    exact Prod.ext (e.injective (congrArg Prod.fst hab))
      (Prod.ext (e.injective (congrArg (fun p => p.2.1) hab))
        (e.injective (congrArg (fun p => p.2.2) hab)))
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨hg, h1, h2, h3⟩
    refine ⟨(e.symm s.1, e.symm s.2.1, e.symm s.2.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : ∀ p : G × G, (e p.1, e p.2) ∈ A.image (fun q => (e q.1, e q.2)) → p ∈ A := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, hqEq⟩
      have hq1 : q.1 = p.1 := e.injective (congrArg Prod.fst hqEq)
      have hq2 : q.2 = p.2 := e.injective (congrArg Prod.snd hqEq)
      have : p = q := Prod.ext hq1.symm hq2.symm
      rwa [this]
    refine ⟨fun h => hg (by rw [← e.apply_symm_apply s.2.2, h, map_one]),
      hmem _ (by simpa using h1),
      hmem _ (by simpa [map_mul] using h2),
      hmem _ (by simpa [map_mul] using h3)⟩

/-- Low-density regime (`0 < α ≤ 1 / 2`) of Green's Open Problem 18 in `Type 0`. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 / 2 → ∃ c > 0, ∃ m₀ : ℕ,
    ∀ (H : Type) [Group H] [Fintype H] [DecidableEq H] (A : Finset (H × H)),
      Fintype.card H ≥ m₀ → (A.card : ℝ) ≥ α * (Fintype.card H : ℝ) ^ 2 →
      (numNaiveCorners A : ℝ) ≥ c * (Fintype.card H : ℝ) ^ 3

/-- High-density regime (`1 / 2 < α ≤ 1`) of Green's Open Problem 18 in `Type 0`. -/
def H2 : Prop :=
  ∀ α : ℝ, 1 / 2 < α → α ≤ 1 → ∃ c > 0, ∃ m₀ : ℕ,
    ∀ (H : Type) [Group H] [Fintype H] [DecidableEq H] (A : Finset (H × H)),
      Fintype.card H ≥ m₀ → (A.card : ℝ) ≥ α * (Fintype.card H : ℝ) ^ 2 →
      (numNaiveCorners A : ℝ) ≥ c * (Fintype.card H : ℝ) ^ 3

private lemma desc_corners.{u} {α c : ℝ} {m₀ : ℕ}
    (h : ∀ (H : Type) [Group H] [Fintype H] [DecidableEq H] (A : Finset (H × H)),
      Fintype.card H ≥ m₀ → (A.card : ℝ) ≥ α * (Fintype.card H : ℝ) ^ 2 →
      (numNaiveCorners A : ℝ) ≥ c * (Fintype.card H : ℝ) ^ 3)
    (G : Type u) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G))
    (hm : Fintype.card G ≥ m₀) (hdens : (A.card : ℝ) ≥ α * (Fintype.card G : ℝ) ^ 2) :
    (numNaiveCorners A : ℝ) ≥ c * (Fintype.card G : ℝ) ^ 3 := by
  let e0 : G ≃ Carrier (Fintype.card G) :=
    (Fintype.equivFin G).trans (carrierEquiv (Fintype.card G))
  let : Group (Carrier (Fintype.card G)) := e0.symm.group
  let e : G ≃* Carrier (Fintype.card G) := e0.symm.mulEquiv.symm
  let A' : Finset (Carrier (Fintype.card G) × Carrier (Fintype.card G)) :=
    A.image (fun p => (e p.1, e p.2))
  have hinj : Function.Injective (fun p : G × G => (e p.1, e p.2)) := fun a b hab =>
    Prod.ext (e.injective (congrArg Prod.fst hab)) (e.injective (congrArg Prod.snd hab))
  have hcardH : Fintype.card (Carrier (Fintype.card G)) = Fintype.card G :=
    (Fintype.card_congr (carrierEquiv (Fintype.card G))).symm.trans (Fintype.card_fin _)
  have hcardA' : A'.card = A.card := Finset.card_image_of_injective A hinj
  have hnum := numNaiveCorners_eq_of_mulEquiv e A
  have hres := h (Carrier (Fintype.card G)) A'
    (by rwa [hcardH]) (by rwa [hcardA', hcardH])
  rw [hcardH] at hres
  rw [hnum]
  exact hres

theorem main : H1 → H2 → type_of% @Green18.green_18 := by
  intro h1 h2 α hα
  by_cases hgt1 : 1 < α
  · refine ⟨1, by norm_num, 1, fun G _ _ _ A hm hdens => ?_⟩
    exfalso
    have hle : A.card ≤ Fintype.card G * Fintype.card G := by
      have := Finset.card_le_univ A
      simpa [Fintype.card_prod] using this
    have hleR : (A.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by
      have : (A.card : ℝ) ≤ (Fintype.card G : ℝ) * (Fintype.card G : ℝ) := by exact_mod_cast hle
      linarith [sq (Fintype.card G : ℝ)]
    have hpos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hm
      positivity
    nlinarith
  · have hle1 : α ≤ 1 := le_of_not_gt hgt1
    by_cases hhalf : α ≤ 1 / 2
    · rcases h1 α hα hhalf with ⟨c, hc, m₀, hm₀⟩
      exact ⟨c, hc, m₀, fun G _ _ _ A hm hdens => desc_corners hm₀ G A hm hdens⟩
    · rcases h2 α (lt_of_not_ge hhalf) hle1 with ⟨c, hc, m₀, hm₀⟩
      exact ⟨c, hc, m₀, fun G _ _ _ A hm hdens => desc_corners hm₀ G A hm hdens⟩

end OMA.R_Green18_green_18_R2
