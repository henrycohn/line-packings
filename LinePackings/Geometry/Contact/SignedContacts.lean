module

public import LinePackings.Geometry.Contact.ContactStars
public import LinePackings.Census.FiveGraphs
import Mathlib.Tactic.FinCases

/-! # Signed contact graphs and their geometric realization -/

@[expose] public section

namespace LinePackings

noncomputable section

def SignedEntry (t c : ℝ) : Option Bool → Prop
  | none => |t| < c
  | some false => t = c
  | some true => t = -c

def RealizesSignedGraph {d N : ℕ} (X : Configuration d N) (c : ℝ)
    (S : Fin N → Fin N → Option Bool) : Prop :=
  ∀ i j, i ≠ j → SignedEntry (gram X i j) c (S i j)

theorem realizesSignedGraph_entry {d N : ℕ} {X : Configuration d N} {c : ℝ}
    {S : Fin N → Fin N → Option Bool} (hunit : ∀ i, ‖X i‖ = 1)
    (hreal : RealizesSignedGraph X c S) (i j : Fin N) :
    gram X i j = if i = j then 1 else
      match S i j with
      | none => gram X i j
      | some false => c
      | some true => -c := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true, gram, Matrix.gram_apply, real_inner_self_eq_norm_sq, hunit, one_pow]
  · rw [ite_eq_right hij]
    have h := hreal i j hij
    cases hs : S i j with
    | none => rfl
    | some b => cases b <;> simpa only [hs, SignedEntry] using h

def contactSign (c t : ℝ) : Option Bool :=
  if t = c then some false else if t = -c then some true else none

def contactMatrix {d N : ℕ} (X : Configuration d N) : Fin N → Fin N → Option Bool :=
  fun i j => if i = j then none else contactSign (coherence X) (gram X i j)

theorem signedEntry_contactSign {c t : ℝ} (hc : 0 ≤ c) (ht : |t| ≤ c) :
    SignedEntry t c (contactSign c t) := by
  unfold contactSign
  split
  · assumption
  · split
    · assumption
    · rename_i hp hn
      change |t| < c
      have hne : |t| ≠ c := by
        intro h
        rcases (abs_eq hc).mp h with h | h
        · exact hp h
        · exact hn h
      exact lt_of_le_of_ne ht hne

theorem contactSign_ne_none_iff {c t : ℝ} (hc : 0 ≤ c) :
    contactSign c t ≠ none ↔ |t| = c := by
  unfold contactSign
  by_cases hp : t = c
  · simp [hp, abs_of_nonneg hc]
  · by_cases hn : t = -c
    · simp only [ite_eq_right hp, ite_eq_left hn]
      simp [hn, abs_of_nonneg hc]
    · simp only [ite_eq_right hp, ite_eq_right hn, ne_eq, not_true_eq_false, false_iff]
      intro h
      rcases (abs_eq hc).mp h with h | h
      · exact hp h
      · exact hn h

theorem contactMatrix_realizes {d N : ℕ} (X : Configuration d N) :
    RealizesSignedGraph X (coherence X) (contactMatrix X) := by
  intro i j hij
  simp only [contactMatrix, ite_eq_right hij]
  exact signedEntry_contactSign (coherence_nonneg X) (abs_inner_le_coherence X hij)

theorem contactMatrix_diagonal {d N : ℕ} (X : Configuration d N) (i : Fin N) :
    contactMatrix X i i = none := by simp [contactMatrix]

theorem contactMatrix_symm {d N : ℕ} (X : Configuration d N) (i j : Fin N) :
    contactMatrix X i j = contactMatrix X j i := by
  by_cases hij : i = j
  · subst j; rfl
  · simp only [contactMatrix, ite_eq_right hij, ite_eq_right (Ne.symm hij), gram, Matrix.gram_apply]
    rw [real_inner_comm]

theorem contactMatrix_ne_none_iff {d N : ℕ} (X : Configuration d N) (i j : Fin N) :
    contactMatrix X i j ≠ none ↔ j ∈ contactNeighbors X i := by
  rw [mem_contactNeighbors]
  by_cases hij : i = j
  · subst j; simp [contactMatrix]
  · simp [contactMatrix, hij, Ne.symm hij, contactSign_ne_none_iff (coherence_nonneg X)]

theorem signedNeighbors_contactMatrix (X : Configuration 3 5) (i : Fin 5) :
    Census.signedNeighbors (contactMatrix X) i = contactNeighbors X i := by
  ext j
  simp [Census.signedNeighbors, contactMatrix_ne_none_iff]

theorem contactMatrix_degree {X : Configuration 3 5} (hstar : StrictContactStars X) :
    Census.DegreeAtLeastThree (contactMatrix X) := by
  intro i
  rw [signedNeighbors_contactMatrix]
  by_cases hne : (contactNeighbors X i).Nonempty
  · exact Or.inr (three_le_card_contactNeighbors i hne (hstar i hne))
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne))

theorem contactMatrix_noDominatedStar {X : Configuration 3 5}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) : Census.NoDominatedStar (contactMatrix X) := by
  intro i j hij
  have hj := (contactMatrix_ne_none_iff X i j).mp hij
  obtain ⟨k, hk, hkj, hlt⟩ := exists_contact_triangle_lt hunit hc hc1 hj (hstar i ⟨j, hj⟩)
  have hik := (contactMatrix_ne_none_iff X i k).mpr hk
  refine ⟨k, hkj, hik, ?_⟩
  by_cases hjk : contactMatrix X j k = none
  · exact Or.inl hjk
  · right
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hij
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hik
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hjk
    have hA := contactMatrix_realizes X i j (Ne.symm (mem_contactNeighbors.mp hj).1)
    have hB := contactMatrix_realizes X i k (Ne.symm (mem_contactNeighbors.mp hk).1)
    have hD := contactMatrix_realizes X j k (Ne.symm hkj)
    rw [ha] at hA
    rw [hb] at hB
    rw [hd] at hD
    simp only [Census.negativeTriangle, ha, hb, hd]
    change gram X i j * gram X i k * gram X j k < coherence X ^ 3 at hlt
    cases a <;> cases b <;> cases d <;> simp only [SignedEntry] at hA hB hD <;>
      simp only [hA, hB, hD] at hlt <;> first | rfl | nlinarith

def signValue (b : Bool) : ℝ := if b then -1 else 1

theorem signValue_unit (b : Bool) : signValue b = 1 ∨ signValue b = -1 := by
  cases b <;> simp [signValue]

theorem signedEntry_switch {t c : ℝ} (b : Option Bool) (a d : Bool)
    (h : SignedEntry t c (b.map (fun s => (s.xor a).xor d))) :
    SignedEntry (signValue a * signValue d * t) c b := by
  cases b with
  | none => cases a <;> cases d <;> simpa [SignedEntry, signValue] using h
  | some b => cases b <;> cases a <;> cases d <;>
      simp [SignedEntry, signValue] at h ⊢ <;> linarith

theorem realizesSignedGraph_signs_reindex {d N : ℕ} {X : Configuration d N} {c : ℝ}
    {S T : Fin N → Fin N → Option Bool} (hreal : RealizesSignedGraph X c S)
    (e : Equiv.Perm (Fin N)) (ε : Fin N → Bool)
    (hmatch : ∀ i j, S (e i) (e j) = (T i j).map (fun b => (b.xor (ε i)).xor (ε j))) :
    RealizesSignedGraph (fun i => signValue (ε i) • X (e i)) c T := by
  intro i j hij
  have hb := hreal (e i) (e j) (e.injective.ne hij)
  rw [hmatch] at hb
  have hs := signedEntry_switch (T i j) (ε i) (ε j) hb
  simpa only [gram, Matrix.gram_apply, real_inner_smul_left, real_inner_smul_right,
    mul_assoc, mul_left_comm] using hs

end
end LinePackings
