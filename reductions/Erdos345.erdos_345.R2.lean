import FormalConjectures.ErdosProblems.«345»

/-!
# Completeness-Threshold Existence and Drop-Infinitude Split of Erdos Problem 345

Separates existence of least completeness thresholds for all positive `k`-th powers (`k ≥ 1`)
from the existence of infinitely many indices `k ≥ 1` where `sInf (thresholds (kthPowers (k + 1)))`
strictly drops below `sInf (thresholds (kthPowers k))`.
-/

namespace OMA.R_Erdos345_erdos_345_R2

open IsAddComplete Erdos345

/-- Every positive `k`-th power set (`k ≥ 1`) possesses a least completeness threshold. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ a : ℕ, IsLeast (thresholds (kthPowers k)) a

/-- Infinitely many `k ≥ 1` exhibit a strict drop in `sInf (thresholds (kthPowers ·))`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k > K,
    sInf (thresholds (kthPowers (k + 1))) < sInf (thresholds (kthPowers k))

theorem main : H1 → H2 → type_of% @Erdos345.erdos_345 := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro K
  rcases h2 K with ⟨k, hkK, hlt⟩
  have hk0 : 0 < k := by omega
  rcases h1 k hk0 with ⟨a, ha⟩
  rcases h1 (k + 1) (Nat.succ_pos k) with ⟨b, hb⟩
  have ha_eq : sInf (thresholds (kthPowers k)) = a := ha.csInf_eq
  have hb_eq : sInf (thresholds (kthPowers (k + 1))) = b := hb.csInf_eq
  rw [ha_eq, hb_eq] at hlt
  exact ⟨k, ⟨hk0, a, b, ha, hb, hlt⟩, hkK⟩

end OMA.R_Erdos345_erdos_345_R2
