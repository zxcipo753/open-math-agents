import OMAStatements.S_arxiv_1911_04777

/-!
# A common character sum for the quartic and quadratic fields

For p congruent to 15 modulo 16 the quadratic discriminant is -8p.
On odd arguments its character is the product of the character modulo
eight for 2 and the quadratic character modulo p. Sum over a half period.
The quartic congruence below is an open input involving only the quartic
field and integer arithmetic.
-/

namespace OMA.R_arxiv_1911_04777_R1

open OMA.S_arxiv_1911_04777 NumberField

/-- Quadratic half-period class number formula. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 15 →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 2 →
    ∀ b : F, b ^ 2 = -(2 * (p : F)) →
    (∑ j ∈ Finset.range (2 * p),
      (if j % 4 = 0 ∨ j % 4 = 3 then (1 : ℤ) else -1) *
        jacobiSym (2 * (j : ℤ) + 1) p) = 2 * (classNumber F : ℤ)

/-- A low-bit estimate for the quadratic class number. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 15 →
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 2 →
    ∀ b : F, b ^ 2 = -(2 * (p : F)) → 8 ∣ classNumber F

/-- Predict the quartic class number modulo eight from a signed sum.
Indexing the odd arguments by j gives the repeating signs +, -, -, +. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 15 →
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 4 →
    ∀ a : K, a ^ 4 = (p : K) →
    (4 * (classNumber K : ℤ) + ∑ j ∈ Finset.range (2 * p),
      (if j % 4 = 0 ∨ j % 4 = 3 then (1 : ℤ) else -1) *
        jacobiSym (2 * (j : ℤ) + 1) p) % 32 = ((p : ℤ) + 1) % 32

lemma decode (p x y : ℕ) (hy : 8 ∣ y)
    (hc : (4 * (x : ℤ) + 2 * y) % 32 = ((p : ℤ) + 1) % 32) :
    (p % 32 = 15 → (ExactlyDivides 4 x ↔ 16 ∣ y)) ∧
    (p % 32 = 31 → (ExactlyDivides 4 x ↔ ExactlyDivides 8 y)) := by
  unfold ExactlyDivides
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1911_04777.main := by
  intro formula genus quartic p hp K _ _ hK a ha F _ _ hF b hb
  by_cases h : p % 16 = 15
  · have hc := quartic p hp h K hK a ha
    rw [formula p hp h F hF b hb] at hc
    exact decode p _ _ (genus p hp h F hF b hb) hc
  · exact ⟨fun h15 => by omega, fun h31 => by omega⟩

end OMA.R_arxiv_1911_04777_R1
