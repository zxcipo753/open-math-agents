import OMAStatements.S_arxiv_2111_13134

/-!
Reduction R1 for `arxiv-2111.13134`.

Decouples the automaticity vs finite-odometer-factor equivalence for primitive Perron fixed words:
* `H1`: `isAutomatic k x → finiteOdometerFactor k x`;
* `H2`: `finiteOdometerFactor k x → isAutomatic k x`.
-/

namespace OMA.R_arxiv_2111_13134_R1

open SymbolicDynamics.FullShift OMA.S_arxiv_2111_13134

/-- Forward direction: `k`-automaticity implies a finite odometer factor. -/
def H1 : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m),
    isPrimitive φ → isFixedWord φ x → isAdmissible φ x → isPerronValue φ k →
    (orbitClosure x).Infinite → isAutomatic k x → finiteOdometerFactor k x

/-- Reverse direction: a finite odometer factor implies `k`-automaticity. -/
def H2 : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m),
    isPrimitive φ → isFixedWord φ x → isAdmissible φ x → isPerronValue φ k →
    (orbitClosure x).Infinite → finiteOdometerFactor k x → isAutomatic k x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2111_13134.main := by
  intro h1 h2 m k hk φ x hprim hfix hadm hper hinf
  exact ⟨h1 hk φ x hprim hfix hadm hper hinf, h2 hk φ x hprim hfix hadm hper hinf⟩

end OMA.R_arxiv_2111_13134_R1
