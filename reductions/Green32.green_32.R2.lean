import FormalConjectures.GreensOpenProblems.«32»

/-!
# Translation Normalization (`0 ∈ A`) and Residue-Class Split (`p ≡ 1, 3 mod 4`) for Green 32 (`R2`)

Unconditionally proves:
1. For all `p ≥ 10001`, `100 < Real.sqrt p` and `Real.sqrt p < p`, and every `A ⊆ ℤ/pℤ` of size
   `⌊Real.sqrt p⌋₊` is nonempty.
2. Translation invariance of dilated gaps: shifting `A` by `-a₀` (`a₀ ∈ A`) produces a subset
   `A' ⊆ ℤ/pℤ` containing `0` with `A'.card = A.card` such that `HasGap (c • A') L → HasGap (c • A) L`.
3. Every prime `p ≥ 10001` satisfies `p % 4 = 1` or `p % 4 = 3`.

Splits the normalized `0 ∈ A` conjecture into `p % 4 = 1` (`H1`) and `p % 4 = 3` (`H2`).
-/

namespace OMA.R_Green32_green_32_R2

open Asymptotics Filter Green32
open scoped Pointwise

private lemma hasGap_of_shift {p L : ℕ} {A : Finset (ZMod p)} (a₀ : ZMod p) (c : (ZMod p)ˣ)
    (h : HasGap (c • (A.image (fun y => y - a₀))) L) : HasGap (c • A) L := by
  rcases h with ⟨x, hx⟩
  refine ⟨x + (c : ZMod p) * a₀, fun i hi hmem => ?_⟩
  rcases Finset.mem_smul_finset.mp hmem with ⟨a, ha, hca⟩
  apply hx i hi
  refine Finset.mem_smul_finset.mpr ⟨a - a₀, Finset.mem_image_of_mem _ ha, ?_⟩
  rw [Units.smul_def, smul_eq_mul] at hca ⊢
  calc
    (c : ZMod p) * (a - a₀) = (c : ZMod p) * a - (c : ZMod p) * a₀ := mul_sub _ _ _
    _ = x + (c : ZMod p) * a₀ + (i : ZMod p) - (c : ZMod p) * a₀ := by rw [hca]
    _ = x + (i : ZMod p) := by ring

private lemma bounds_of_ge_10001 {p : ℕ} (hp : 10001 ≤ p) :
    100 < Real.sqrt p ∧ Real.sqrt p < p := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have : (10000 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 10000 < p)
    linarith
  · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    calc
      Real.sqrt (p : ℝ) < Real.sqrt ((p : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      _ = (p : ℝ) := Real.sqrt_sq (by positivity)

/-- Normalized (`0 ∈ A`) Green 32 conjecture for primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ᶠ p in atTop, p.Prime → p % 4 = 1 →
    ∀ A : Finset (ZMod p), (0 : ZMod p) ∈ A → A.card = ⌊Real.sqrt p⌋₊ →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊100 * (p : ℝ) / Real.sqrt p⌋₊

/-- Normalized (`0 ∈ A`) Green 32 conjecture for primes `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ᶠ p in atTop, p.Prime → p % 4 = 3 →
    ∀ A : Finset (ZMod p), (0 : ZMod p) ∈ A → A.card = ⌊Real.sqrt p⌋₊ →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊100 * (p : ℝ) / Real.sqrt p⌋₊

theorem main : H1 → H2 → type_of% @Green32.green_32 := by
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 10001] with p hp1 hp2 hge hp
  have ⟨hgt100, hltp⟩ := bounds_of_ge_10001 hge
  refine ⟨hgt100, hltp, fun A hA => ?_⟩
  have h1le : 1 ≤ ⌊Real.sqrt p⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases hAne with ⟨a₀, ha₀⟩
  let A' : Finset (ZMod p) := A.image (fun y => y - a₀)
  have h0A' : (0 : ZMod p) ∈ A' := by
    refine Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩
  have hcardA' : A'.card = ⌊Real.sqrt p⌋₊ := by
    have hinj : Function.Injective (fun y : ZMod p => y - a₀) := sub_left_injective
    rw [Finset.card_image_of_injective A hinj, hA]
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h4 | h4
  · rcases hp1 hp h4 A' h0A' hcardA' with ⟨c, hc⟩
    exact ⟨c, hasGap_of_shift a₀ c hc⟩
  · rcases hp2 hp h4 A' h0A' hcardA' with ⟨c, hc⟩
    exact ⟨c, hasGap_of_shift a₀ c hc⟩

end OMA.R_Green32_green_32_R2
