import OMAStatements.S_mo_121539

/-!
# Reduce mo-121539 by splitting residual finiteness for Artin, Shephard, and generalized von Dyck groups

Decomposes the three-way residual finiteness conjecture into Artin groups (`H1`), Shephard
groups (`H2`), and generalized von Dyck groups (`H3`).
-/

namespace OMA.R_mo_121539_R2

open OMA.S_mo_121539

/-- Residual finiteness of all Artin groups. -/
def H1 : Prop := ArtinRF

/-- Residual finiteness of all Shephard groups. -/
def H2 : Prop := ShephardRF

/-- Residual finiteness of all generalized von Dyck groups. -/
def H3 : Prop := VonDyckRF

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_121539.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_121539_R2
