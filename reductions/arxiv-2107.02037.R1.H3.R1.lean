import OMAReductions.R_arxiv_2107_02037_R1

namespace OMA.R_arxiv_2107_02037_R1_H3_R1
open OMA.S_arxiv_2107_02037 Polynomial
open scoped Classical

/- The inverse weight is the short Euler product raised to the moment order.
Split the conductor correction at exactly the same cutoff. Keeping the large
prime divisors in the complementary moment avoids a uniformity assumption. -/

/-- Mean of the short product, with the small conductor primes removed. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ), 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ R : K[X], R.Monic → N ≤ R.natDegree → 0 < phiStar R →
    let B := Nat.log (Fintype.card K) R.natDegree
    let S := ((Finset.range (B + 1)).biUnion (monicOfDegree K)).filter Irreducible
    let W := fun χ : DirichletChar R => ∏ P ∈ S,
      ‖1 - χ (AdjoinRoot.mk R P) / (Real.sqrt (absVal P) : ℂ)‖ ^ (2 * k)
    let avg := fun f : DirichletChar R → ℝ =>
      (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), f χ) / (phiStar R : ℝ)
    let t := Real.exp (∑ P ∈ S, -Real.log (1 - (absVal P)⁻¹) * (k : ℝ)^2)
    let a := avg (fun χ => (W χ)⁻¹)
    let x := aConst K k * (∏ P ∈ (primeDivisors R).filter (fun P => P ∈ S),
      (localSum k (absVal P)⁻¹)⁻¹) * t
    |a - x| ≤ δ * x

/-- Moment after cancelling the short factors in each character. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ), 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ R : K[X], R.Monic → N ≤ R.natDegree → 0 < phiStar R →
    let B := Nat.log (Fintype.card K) R.natDegree
    let S := ((Finset.range (B + 1)).biUnion (monicOfDegree K)).filter Irreducible
    let W := fun χ : DirichletChar R => ∏ P ∈ S,
      ‖1 - χ (AdjoinRoot.mk R P) / (Real.sqrt (absVal P) : ℂ)‖ ^ (2 * k)
    let avg := fun f : DirichletChar R → ℝ =>
      (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), f χ) / (phiStar R : ℝ)
    let t := Real.exp (∑ P ∈ S, -Real.log (1 - (absVal P)⁻¹) * (k : ℝ)^2)
    let b := avg (fun χ => ‖Lhalf χ‖ ^ (2 * k) * W χ)
    let y := fConst k * (∏ P ∈ (primeDivisors R).filter (fun P => P ∉ S),
      (localSum k (absVal P)⁻¹)⁻¹) * (R.natDegree : ℝ) ^ (k ^ 2) / t
    |b - y| ≤ δ * y

/-- Relative decorrelation, without specifying either individual mean. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ), 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ R : K[X], R.Monic → N ≤ R.natDegree → 0 < phiStar R →
    let B := Nat.log (Fintype.card K) R.natDegree
    let S := ((Finset.range (B + 1)).biUnion (monicOfDegree K)).filter Irreducible
    let W := fun χ : DirichletChar R => ∏ P ∈ S,
      ‖1 - χ (AdjoinRoot.mk R P) / (Real.sqrt (absVal P) : ℂ)‖ ^ (2 * k)
    let avg := fun f : DirichletChar R → ℝ =>
      (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), f χ) / (phiStar R : ℝ)
    let a := avg (fun χ => (W χ)⁻¹)
    let b := avg (fun χ => ‖Lhalf χ‖ ^ (2 * k) * W χ)
    |moment k R - a * b| ≤ δ * (a * b)

lemma combine {a b x y m d ε : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hε : 7 * d ≤ ε)
    (ha : |a - x| ≤ d * x) (hb : |b - y| ≤ d * y)
    (hc : |m - a * b| ≤ d * (a * b)) : |m - x * y| ≤ ε * (x * y) := by
  have hx := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans ha) hd
  have hy := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hb) hd
  have ha' : |a| ≤ 2 * x := by
    linarith [abs_sub_abs_le_abs_sub a x, abs_of_nonneg hx, mul_le_mul_of_nonneg_right hd' hx]
  have hb' : |b| ≤ 2 * y := by
    linarith [abs_sub_abs_le_abs_sub b y, abs_of_nonneg hy, mul_le_mul_of_nonneg_right hd' hy]
  have hab : a * b ≤ 2 * x * (2 * y) := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha' hb' (abs_nonneg _) (by positivity))
  calc
    _ = |(m - a*b) + (a-x)*b + x*(b-y)| := by congr 1; ring
    _ ≤ |m-a*b| + |(a-x)*b| + |x*(b-y)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ d * (2*x*(2*y)) + d*x*(2*y) + x*(d*y) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx]
      exact add_le_add (add_le_add (hc.trans (mul_le_mul_of_nonneg_left hab hd.le))
        (mul_le_mul ha hb' (abs_nonneg _) (by positivity))) (mul_le_mul_of_nonneg_left hb hx)
    _ = 7*d*(x*y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hε (by positivity)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2107_02037_R1.H3 := by
  intro h₁ h₂ h₃ K _ _ k hk ε hε
  let δ := min 1 (ε / 7)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hA⟩ := h₁ K k hk δ hd
  obtain ⟨B, hB⟩ := h₂ K k hk δ hd
  obtain ⟨C, hC⟩ := h₃ K k hk δ hd
  refine ⟨max A (max B C), fun R hr hn hp => ?_⟩
  obtain ⟨u, v, w⟩ := (show A ≤ R.natDegree ∧ B ≤ R.natDegree ∧ C ≤ R.natDegree by
    simpa only [max_le_iff] using hn)
  have est := combine hd (min_le_left _ _) (ε := ε)
    (by linarith [show δ ≤ ε / 7 from min_le_right _ _])
    (hA R hr u hp) (hB R hr v hp) (hC R hr w hp)
  let S := ((Finset.range (Nat.log (Fintype.card K) R.natDegree + 1)).biUnion
    (monicOfDegree K)).filter Irreducible
  let t := Real.exp (∑ P ∈ S, -Real.log (1 - (absVal P)⁻¹) * (k : ℝ)^2)
  let f := fun P : K[X] => (localSum k (absVal P)⁻¹)⁻¹
  have ht : t ≠ 0 := (Real.exp_pos _).ne'
  have eq : mainTerm k R =
      aConst K k * (∏ P ∈ (primeDivisors R).filter (fun P => P ∈ S), f P) * t *
      (fConst k * (∏ P ∈ (primeDivisors R).filter (fun P => P ∉ S), f P) *
        (R.natDegree : ℝ) ^ (k ^ 2) / t) := by
    change fConst k * aConst K k * (∏ P ∈ primeDivisors R, f P) * _ = _
    rw [← Finset.prod_filter_mul_prod_filter_not (primeDivisors R) (fun P => P ∈ S) f]
    field_simp
  rw [eq]
  exact est

end OMA.R_arxiv_2107_02037_R1_H3_R1
