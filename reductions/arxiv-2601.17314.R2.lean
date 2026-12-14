import OMAStatements.S_arxiv_2601_17314

/-!
Reduction R2 for `arxiv-2601.17314`.

Splits the equivariant inverse Z-polynomial log-concavity conjecture for matroids on `Fin n`
by ground-set cardinality parity:
* `H1`: matroids on even ground sets (`Even n`);
* `H2`: matroids on odd ground sets (`Odd n`).
-/

namespace OMA.R_arxiv_2601_17314_R2

open OMA.S_arxiv_2601_17314

/-- Equivariant inverse Z-polynomial honesty for matroids of even ground-set size `n`. -/
def H1 : Prop :=
  ∀ (W : Type) [Group W] [Fintype W] (n : ℕ), Even n → ∀ (M : Matroid (Fin n)),
    M.E = Set.univ → ∀ σ : W →* Equiv.Perm (Fin n),
    (∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) →
    ∃ D : W → IntervalData n,
      (∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) ∧
      let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
      ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
        IsHonestCharacter (fun w => C i w * C j w - C (i - k) w * C (j + k) w)

/-- Equivariant inverse Z-polynomial honesty for matroids of odd ground-set size `n`. -/
def H2 : Prop :=
  ∀ (W : Type) [Group W] [Fintype W] (n : ℕ), Odd n → ∀ (M : Matroid (Fin n)),
    M.E = Set.univ → ∀ σ : W →* Equiv.Perm (Fin n),
    (∀ (w : W) (I : Set (Fin n)), M.Indep I ↔ M.Indep (σ w '' I)) →
    ∃ D : W → IntervalData n,
      (∀ w : W, ValidIntervalData M (fixedFlats M (σ w)) (D w)) ∧
      let C := fun (i : ℕ) (w : W) => (inverseZValue M (fixedFlats M (σ w)) (D w)).coeff i
      ∀ (i j k : ℕ), 1 ≤ k → k ≤ i → i ≤ j → j < M.eRank.toNat →
        IsHonestCharacter (fun w => C i w * C j w - C (i - k) w * C (j + k) w)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2601_17314.main := by
  intro h1 h2 W _ _ n M hE σ hσ
  rcases Nat.even_or_odd n with hev | hodd
  · exact h1 W n hev M hE σ hσ
  · exact h2 W n hodd M hE σ hσ

end OMA.R_arxiv_2601_17314_R2
