import OMAStatements.S_mo_38356

/-!
# Reduce unboundedness of Mordell–Weil ranks over `ℚ` to a positive-rank base curve and inductive rank step-up via `ℤ`-linear independence

Proves unconditionally:
1. The base bound `B = 0` via the explicit elliptic curve `y² = x³ - x` over `ℚ` (`Δ = 64 ≠ 0`).
2. Any family of `r` `ℤ`-linearly independent rational points `P : Fin r → E.toAffine.Point` yields
   `(r : Cardinal) ≤ mordellWeilRank E h` (via `LinearIndependent.cardinal_le_rank`).
3. A single non-torsion rational point `P` (`∀ k : ℤ, k ≠ 0 → k • P ≠ 0`) generates a
   `ℤ`-linearly independent 1-tuple.

Reduces unbounded Mordell–Weil rank to existence of a rational elliptic curve with a non-torsion
point (`H1`) and an inductive rank-increasing step from `r` to `r + 1` `ℤ`-linearly independent
rational points (`H2`).
-/

namespace OMA.R_mo_38356_R2

open OMA.S_mo_38356

private def congruentOneCurve : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -1, 0⟩

private theorem congruentOneCurve_isElliptic : congruentOneCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  unfold congruentOneCurve WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  norm_num

private theorem rank_ge_of_linearIndependent {E : WeierstrassCurve ℚ} [h : E.IsElliptic]
    {r : ℕ} (P : Fin r → E.toAffine.Point) (hli : LinearIndependent ℤ P) :
    (r : Cardinal) ≤ mordellWeilRank E h := by
  unfold mordellWeilRank
  have hcard : Cardinal.mk (Fin r) ≤ Module.rank ℤ E.toAffine.Point :=
    hli.cardinal_le_rank
  simpa using hcard

private theorem linearIndependent_singleton_of_nonTorsion {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (P : E.toAffine.Point) (hnt : ∀ k : ℤ, k ≠ 0 → k • P ≠ 0) :
    LinearIndependent ℤ (fun _ : Fin 1 => P) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  simp only [Fin.sum_univ_one] at hg
  by_contra hne
  exact hnt (g 0) hne hg

/-- Existence of an elliptic curve over `ℚ` possessing a rational point of infinite order. -/
def H1 : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic) (P : E.toAffine.Point),
    letI : E.IsElliptic := h
    ∀ k : ℤ, k ≠ 0 → k • P ≠ 0

/-- Inductive rank step-up: for every `r ≥ 1`, if there is an elliptic curve over `ℚ` with `r`
`ℤ`-linearly independent rational points, then there is an elliptic curve over `ℚ` with `r + 1`
`ℤ`-linearly independent rational points. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic) (P : Fin r → E.toAffine.Point),
      letI : E.IsElliptic := h
      LinearIndependent ℤ P) →
    ∃ (E' : WeierstrassCurve ℚ) (h' : E'.IsElliptic) (P' : Fin (r + 1) → E'.toAffine.Point),
      letI : E'.IsElliptic := h'
      LinearIndependent ℤ P'

theorem main : H1 → H2 → type_of% @OMA.S_mo_38356.main := by
  intro h1 h2 B
  by_cases hB0 : B = 0
  · subst hB0
    exact ⟨congruentOneCurve, congruentOneCurve_isElliptic, bot_le⟩
  · have hstep : ∀ r : ℕ, 1 ≤ r →
        ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic) (P : Fin r → E.toAffine.Point),
          let _ : E.IsElliptic := h
          LinearIndependent ℤ P := by
      intro r hr
      induction r with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          rcases h1 with ⟨E, h, P, hnt⟩
          let _ : E.IsElliptic := h
          exact ⟨E, h, fun _ => P, linearIndependent_singleton_of_nonTorsion P hnt⟩
        · exact h2 k (by omega) (ih (by omega))
    rcases hstep B (by omega) with ⟨E, h, P, hli⟩
    let _ : E.IsElliptic := h
    exact ⟨E, h, rank_ge_of_linearIndependent P hli⟩

end OMA.R_mo_38356_R2
