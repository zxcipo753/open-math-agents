import OMAStatements.S_arxiv_2509_24119

namespace OMA.R_arxiv_2509_24119_R1

open OMA.S_arxiv_2509_24119 CongruenceSubgroup NumberField

/-- At fixed weight and degree, the primes ramifying in coefficient
fields lie in a fixed finite set, independently of the level. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℤ, ∃ S : Finset ℕ,
    ∀ N : ℕ, 0 < N → ∀ f : CuspForm (Gamma0 N) k, IsNewform N k f →
      ∀ K : IntermediateField ℚ ℂ, [NumberField K] → K = rationalityField f →
        Module.finrank ℚ K = d → (discr K).natAbs.primeFactors ⊆ S

/-- Local discriminant exponents are bounded in a given degree.
The bound can depend on the place. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ p : ℕ, ∃ b : ℕ,
    ∀ K : IntermediateField ℚ ℂ, [NumberField K] → Module.finrank ℚ K = d →
      (discr K).natAbs.factorization p ≤ b

lemma product_bound (D : ℕ) (hD : D ≠ 0) (S : Finset ℕ) (b : ℕ → ℕ)
    (hs : D.primeFactors ⊆ S) (hb : ∀ p, D.factorization p ≤ b p) :
    D ≤ ∏ p ∈ S, (p + 1) ^ b p := by
  calc
    D = ∏ p ∈ D.primeFactors, p ^ D.factorization p :=
      Nat.prod_primeFactors_pow_factorization hD
    _ ≤ ∏ p ∈ D.primeFactors, (p + 1) ^ b p := by
      apply Finset.prod_le_prod'
      intro p _
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos p) (hb p))
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hs (fun _ _ => Nat.zero_le _)
      (fun p _ _ => Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_24119.main := by
  intro support localBound d hd k
  obtain ⟨S, hs⟩ := support d hd k
  choose b hb using localBound d hd
  let B := ∏ p ∈ S, (p + 1) ^ b p
  apply ((finite_of_discr_bdd ℂ B).image Subtype.val).subset
  rintro K ⟨degree, N, hN, f, hf, eq⟩
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  let : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨⟨K, inferInstance⟩, ?_, rfl⟩
  change |discr K| ≤ (B : ℤ)
  rw [← Int.natCast_natAbs]
  have nz : (discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
  exact_mod_cast product_bound _ nz S b (hs N hN f hf K eq degree) (fun p => hb p K degree)

end OMA.R_arxiv_2509_24119_R1
