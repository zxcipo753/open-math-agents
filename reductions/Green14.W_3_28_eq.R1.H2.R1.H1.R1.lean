import OMAReductions.R_Green14_W_3_28_eq_R1_H2_R1

/-! Red endpoint pairs from minimal transversals of blue progressions. -/

namespace OMA.R_Green14_W_3_28_eq_R1_H2_R1_H1_R1

open Set OMA.R_Green14_W_3_28_eq_R1_H2_R1

/-- Thin a finite transversal until every surviving point has a private edge. -/
def H1 : Prop :=
  ∀ (E : Set (Set ℕ)) (S : Finset ℕ),
    (∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
    ∃ T : Finset ℕ, T ⊆ S ∧ (∀ e ∈ E, ∃ x ∈ T, x ∈ e) ∧
      ∀ x ∈ T, ∃ e ∈ E, x ∈ e ∧ ∀ y ∈ T, y ∈ e → y = x

/-- Search only irredundant transversals of the length-28 progressions.
Each must already contain a triple or a pair completing at the right endpoint. -/
def H2 : Prop :=
  let E : Set (Set ℕ) := {e | ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 27*d ≤ 826 ∧
    e = {x | ∃ i < 28, x = a + i*d}}
  ∀ T : Finset ℕ, (∀ e ∈ E, ∃ x ∈ T, x ∈ e) →
    (∀ x ∈ T, ∃ e ∈ E, x ∈ e ∧ ∀ y ∈ T, y ∈ e → y = x) →
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 2*d ≤ 827 ∧
      a ∈ T ∧ a+d ∈ T ∧ (a+2*d ∈ T ∨ a+2*d = 827)

theorem main : H1 → H2 → OMA.R_Green14_W_3_28_eq_R1_H2_R1.H1 := by
  intro thin obstruction c hr hb
  classical
  let E : Set (Set ℕ) := {e | ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 27*d ≤ 826 ∧
    e = {x | ∃ i < 28, x = a + i*d}}
  let S := (Finset.univ.filter (fun x : Icc (1 : ℕ) 826 => c x = 0)).image
    (fun x : Icc (1 : ℕ) 826 => (x : ℕ))
  have hits : ∀ e ∈ E, ∃ x ∈ S, x ∈ e := by
    rintro e ⟨a,d,ha,hd,hend,rfl⟩
    by_contra miss
    apply hb
    apply monoAP_of_terms (k := 28) (by decide) ha hd hend c 1
    intro i hi
    have hi' := Nat.mul_le_mul_right d (show i ≤ 27 by omega)
    let x : Icc (1 : ℕ) 826 := ⟨a+i*d, by constructor <;> omega⟩
    refine ⟨x, rfl, ?_⟩
    have h : c x ≠ 0 := by
      intro hx
      exact miss ⟨x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hx⟩, rfl⟩, i, hi, rfl⟩
    omega
  obtain ⟨T,sub,ht,hp⟩ := thin E S hits
  obtain ⟨a,d,ha,hd,hend,h₀,h₁,h₂⟩ := obstruction T ht hp
  have red (y : ℕ) (hy : y ∈ T) :
      ∃ x : Icc (1 : ℕ) 826, (x : ℕ) = y ∧ c x = 0 := by
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (sub hy)
    exact ⟨x,eq,(Finset.mem_filter.mp hx).2⟩
  have pair (i : ℕ) (hi : i < 2) : a+i*d ∈ T := by
    interval_cases i <;> simp [h₀,h₁]
  rcases h₂ with h₂ | h₂
  · obtain ⟨z,hz,_⟩ := red _ h₂
    have upper := z.property.2
    apply (hr (monoAP_of_terms (k := 3) (by decide) ha hd
      (show a+2*d ≤ 826 by omega) c 0 ?_)).elim
    intro i hi
    apply red
    by_cases h : i < 2
    · exact pair i h
    · rwa [show i = 2 by omega]
  · exact ⟨a,d,ha,hd,h₂,fun i hi => red _ (pair i hi)⟩

end OMA.R_Green14_W_3_28_eq_R1_H2_R1_H1_R1
