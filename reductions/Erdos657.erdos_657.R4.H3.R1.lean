import OMAReductions.R_Erdos657_erdos_657_R4
import Mathlib

/-!
# Extracting dense families of segments with dispersed directions

A repeated displacement contributes to additive energy. After removing all
segments with a popular displacement, maximize the number of remaining
segments penalized by the sizes of three projections. Deleting a single
fiber shows that every surviving initial point, terminal point and length
is used linearly often. For a fixed length even the two orientations of
any one direction together account for at most twice the displacement cap.
-/

namespace OMA.R_Erdos657_erdos_657_R4_H3_R1

open Finset
open scoped EuclideanGeometry Classical

private lemma no_progression {A : Finset ℝ²} (hf : (A : Set ℝ²).IsIsoscelesFree) :
    ThreeAPFree (A : Set ℝ²) := by
  intro a ha b hb c hc he
  have hd : a - b = b - c := sub_eq_sub_iff_add_eq_add.mpr he
  by_contra hab
  have hbc : b ≠ c := by
    intro h
    exact hab (sub_eq_zero.mp (hd.trans (sub_eq_zero.mpr h)))
  have hac : a ≠ c := by
    intro h
    rw [← h, ← two_smul ℝ, ← two_smul ℝ] at he
    exact hab (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) he)
  exact hf ha hb hc hab hbc hac (.inl (by rw [dist_eq_norm, dist_eq_norm, hd]))

/-- Removing one fiber reduces the number of projected values by at least one. -/
private lemma loss {α β : Type} [DecidableEq β] (f : α → β) {E : Finset α}
    {p : α} (hp : p ∈ E) :
    ((E.filter fun q => ¬ f q = f p).image f).card + 1 ≤ (E.image f).card := by
  rw [← card_erase_add_one (mem_image_of_mem f hp)]
  apply Nat.add_le_add_right
  apply card_le_card
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
  exact mem_erase.mpr ⟨(mem_filter.mp hq).2, mem_image_of_mem f (mem_filter.mp hq).1⟩

private lemma prune {α β γ δ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (f : α → β) (g : α → γ) (h : α → δ) (U : Finset α) (n k : ℕ)
    (budget : n ^ 2 + n * ((U.image f).card + (U.image g).card + (U.image h).card)
      ≤ k * U.card) :
    ∃ E ⊆ U, n ^ 2 ≤ k * E.card ∧ ∀ p ∈ E,
      n ≤ k * (E.filter fun q => f q = f p).card ∧
      n ≤ k * (E.filter fun q => g q = g p).card ∧
      n ≤ k * (E.filter fun q => h q = h p).card := by
  let cost (D : Finset α) := (D.image f).card + (D.image g).card + (D.image h).card
  let score (D : Finset α) := k * D.card - n * cost D
  have hu : U ∈ U.powerset := mem_powerset.mpr (Subset.refl U)
  obtain ⟨E, he, hmax⟩ := exists_max_image U.powerset score ⟨U, hu⟩
  have sub := mem_powerset.mp he
  have good : n ^ 2 + n * cost E ≤ k * E.card := by
    have best := hmax U hu
    change n ^ 2 + n * cost U ≤ k * U.card at budget
    dsimp only [score] at best
    by_cases hz : n = 0
    · simp [hz]
    have : 0 < n ^ 2 := by positivity
    omega
  refine ⟨E, sub, by omega, ?_⟩
  intro p hp
  have drop (P : α → Prop) [DecidablePred P]
      (hc : cost (E.filter fun q => ¬ P q) + 1 ≤ cost E) :
      n ≤ k * (E.filter P).card := by
    have best := hmax _ (mem_powerset.mpr ((filter_subset (fun q => ¬ P q) E).trans sub))
    dsimp only [score] at best
    have ha := congrArg (k * ·) (card_filter_add_card_filter_not (s := E) P)
    rw [mul_add] at ha
    have hb := Nat.mul_le_mul_left n hc
    rw [mul_add, mul_one] at hb
    omega
  have mono {τ : Type} [DecidableEq τ] (u : α → τ) (P : α → Prop) [DecidablePred P] :
      ((E.filter P).image u).card ≤ (E.image u).card :=
    card_le_card (image_subset_image (filter_subset _ _))
  refine ⟨drop (fun q => f q = f p) ?_, drop (fun q => g q = g p) ?_,
    drop (fun q => h q = h p) ?_⟩
  · dsimp only [cost]
    have := loss f hp
    have := mono g (fun q => ¬ f q = f p)
    have := mono h (fun q => ¬ f q = f p)
    omega
  · dsimp only [cost]
    have := loss g hp
    have := mono f (fun q => ¬ g q = g p)
    have := mono h (fun q => ¬ g q = g p)
    omega
  · dsimp only [cost]
    have := loss h hp
    have := mono f (fun q => ¬ h q = h p)
    have := mono g (fun q => ¬ h q = h p)
    omega

private lemma discard {A : Finset ℝ²} {L : ℕ} (hn : 4 ≤ A.card)
    (bound : 4 * L * (∑ p ∈ A.offDiag,
      (A.offDiag.filter fun q => q.1 - q.2 = p.1 - p.2).card) ≤ A.card ^ 3) :
    ∃ U ⊆ A.offDiag, A.card ^ 2 ≤ 2 * U.card ∧ ∀ p ∈ U,
      L * (A.offDiag.filter fun q => q.1 - q.2 = p.1 - p.2).card ≤ A.card := by
  let m (p : ℝ² × ℝ²) := (A.offDiag.filter fun q => q.1 - q.2 = p.1 - p.2).card
  let bad := A.offDiag.filter fun p => A.card < L * m p
  have hbad : 4 * bad.card ≤ A.card ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < A.card by omega)
    calc
      4 * bad.card * A.card = 4 * ∑ _p ∈ bad, A.card := by simp [mul_assoc]
      _ ≤ 4 * ∑ p ∈ bad, L * m p :=
        Nat.mul_le_mul_left _ (sum_le_sum fun _ hp => (mem_filter.mp hp).2.le)
      _ ≤ 4 * ∑ p ∈ A.offDiag, L * m p :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
      _ = 4 * L * ∑ p ∈ A.offDiag, m p := by rw [← mul_sum, mul_assoc]
      _ ≤ A.card ^ 3 := bound
      _ = A.card ^ 2 * A.card := by ring
  refine ⟨_, filter_subset (fun p => ¬ A.card < L * m p) A.offDiag, ?_,
    fun _ hp => le_of_not_gt (mem_filter.mp hp).2⟩
  have ht := card_filter_add_card_filter_not (s := A.offDiag) (fun p => A.card < L * m p)
  rw [offDiag_card, ← sq] at ht
  have hs : 4 * A.card ≤ A.card ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
  dsimp only [bad] at hbad
  omega

/-- Subcubic additive energy away from the diagonal for sets without
nonconstant three-term progressions. No distance assumption is made. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset ℝ², N ≤ A.card → ThreeAPFree (A : Set ℝ²) →
    t * (∑ p ∈ A.offDiag,
      (A.offDiag.filter fun q => q.1 - q.2 = p.1 - p.2).card) ≤ A.card ^ 3

/-- Geometric inverse problem with uniform lower bounds on all three
nonempty fibers and a prescribed upper bound on each displacement fiber.
The dispersion parameter can be chosen after the density is known. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ L C N : ℕ, 0 < L ∧ 0 < C ∧
    ∀ A : Finset ℝ², N ≤ A.card → (A : Set ℝ²).IsIsoscelesFree →
    distinctDistances A ≤ k * A.card →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ A.offDiag → A.card ^ 2 ≤ k * E.card →
    (∀ p ∈ E,
      A.card ≤ k * (E.filter fun q => q.1 = p.1).card ∧
      A.card ≤ k * (E.filter fun q => q.2 = p.2).card ∧
      A.card ≤ k * (E.filter fun q => dist q.1 q.2 = dist p.1 p.2).card ∧
      L * (E.filter fun q => q.1 - q.2 = p.1 - p.2).card ≤ A.card) →
    (∃ B : Finset ℝ², B ⊆ A ∧ A.card ≤ C * B.card ∧
      ∃ c : ℝ², ∃ r : ℝ, ∀ x ∈ B, dist x c = r) ∨
    (∃ B : Finset (ℝ^1), ∃ g : (ℝ^1) → ℝ², Isometry g ∧
      (∀ x ∈ B, g x ∈ A) ∧ A.card ≤ C * B.card)

theorem main : H1 → H2 → OMA.R_Erdos657_erdos_657_R4.H3 := by
  intro energy inverse s
  let k := 4 * (s + 2)
  obtain ⟨L, C, M, _, hc, geo⟩ := inverse k (by dsimp [k]; omega)
  obtain ⟨N, en⟩ := energy (4 * L)
  refine ⟨C, max 4 (max M N), hc, ?_⟩
  intro A hn hf hd
  obtain ⟨U, hu, hsize, hlight⟩ := discard (L := L) (A := A) (by omega)
    (en A (by omega) (no_progression hf))
  let len (p : ℝ² × ℝ²) := dist p.1 p.2
  have hfst : (U.image Prod.fst).card ≤ A.card := by
    apply card_le_card
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_offDiag.mp (hu hp)).1
  have hsnd : (U.image Prod.snd).card ≤ A.card := by
    apply card_le_card
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_offDiag.mp (hu hp)).2.1
  have hlen : (U.image len).card ≤ s * A.card :=
    (card_le_card (image_subset_image (f := len) hu)).trans hd
  have budget : A.card ^ 2 + A.card *
      ((U.image Prod.fst).card + (U.image Prod.snd).card + (U.image len).card) ≤ k * U.card := by
    calc
      _ ≤ A.card ^ 2 + A.card * (A.card + A.card + s * A.card) := by gcongr
      _ = (s + 3) * A.card ^ 2 := by ring
      _ ≤ (2 * (s + 2)) * (2 * U.card) := Nat.mul_le_mul (by omega) hsize
      _ = k * U.card := by dsimp [k]; ring
  obtain ⟨E, hE, he, fibers⟩ := prune Prod.fst Prod.snd len U A.card k budget
  refine geo A (by omega) hf (hd.trans (Nat.mul_le_mul_right _ (by dsimp [k]; omega)))
    E (hE.trans hu) he ?_
  intro p hp
  obtain ⟨h₁, h₂, h₃⟩ := fibers p hp
  exact ⟨h₁, h₂, h₃, (Nat.mul_le_mul_left L
    (card_le_card (filter_subset_filter _ (hE.trans hu)))).trans (hlight p (hE hp))⟩

end OMA.R_Erdos657_erdos_657_R4_H3_R1
