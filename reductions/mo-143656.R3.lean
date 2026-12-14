import OMAStatements.S_mo_143656

/-!
# Reduce mo-143656 by discharging k ≤ 1 and splitting k ≥ 2 by parity

Unconditionally constructs proper 6-colorings for `k = 0` and `k = 1` (using distinct colors for
all `4` vertices when `k = 1`), and splits `k ≥ 2` into even `k` (`H1`) and odd `k` (`H2`).
-/

namespace OMA.R_mo_143656_R3

/-- 6-colorability of 3-layer 4-clique graphs for even `k ≥ 2`. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → Even k → ∀ (layer : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // layer i v = a} = 4) →
    Function.Injective (fun v i => layer i v) →
    ∃ color : Fin (4 * k) → Fin 6,
      ∀ i v w, v ≠ w → layer i v = layer i w → color v ≠ color w

/-- 6-colorability of 3-layer 4-clique graphs for odd `k ≥ 3`. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → Odd k → ∀ (layer : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // layer i v = a} = 4) →
    Function.Injective (fun v i => layer i v) →
    ∃ color : Fin (4 * k) → Fin 6,
      ∀ i v w, v ≠ w → layer i v = layer i w → color v ≠ color w

theorem main : H1 → H2 → type_of% @OMA.S_mo_143656.main := by
  intro h1 h2 k layer hcard hinj
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨fun v => Fin.elim0 v, fun _ v => Fin.elim0 v⟩
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨fun v => ⟨v.val, by omega⟩, fun _ v w hvw _ hcol => hvw ?_⟩
      exact Fin.ext (by simpa using congrArg Fin.val hcol)
    · have hk2 : 2 ≤ k := by omega
      rcases Nat.even_or_odd k with hev | hodd
      · exact h1 k hk2 hev layer hcard hinj
      · exact h2 k hk2 hodd layer hcard hinj

end OMA.R_mo_143656_R3
