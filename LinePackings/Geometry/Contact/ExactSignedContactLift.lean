module

public import LinePackings.Geometry.Contact.SignedContacts
public import LinePackings.Geometry.Spherical.ProjectiveContacts
import LinePackings.Census.ContactEdges
import Mathlib.Tactic.Linarith

/-! # The literal contact matrix reconstructs both sheets of the entire contact graph

Positive coherence makes the sign of a contact unique. The exact adjacency
iff is on all signed labels, including diagonal and noncontact cases.
-/

public section

namespace LinePackings

theorem contactSign_eq_some_iff {c t : ℝ} (hc : 0 < c) (b : Bool) :
    contactSign c t = some b ↔ t = if b then -c else c := by
  cases b <;> by_cases hp : t = c <;> by_cases hn : t = -c <;>
    simp [contactSign,hp,hn] <;> linarith only [hc,hp,hn]

theorem contactMatrix_eq_some_iff {d N : ℕ} (X : Configuration d N)
    (hc : 0 < coherence X) (i j : Fin N) (b : Bool) :
    contactMatrix X i j = some b ↔ i ≠ j ∧ gram X i j = if b then -coherence X else coherence X := by
  by_cases hij : i = j
  · subst j
    simp [contactMatrix]
  · simp [contactMatrix,hij,contactSign_eq_some_iff hc]

theorem liftedContactGraph_adj_iff_contactMatrix {d N : ℕ} (X : Configuration d N)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (u v : LiftedVertex N) :
    (liftedContactGraph X).Adj u v ↔ contactMatrix X u.1 v.1 = some (u.2.xor v.2) := by
  constructor
  · intro huv
    have hne : u.1 ≠ v.1 :=
      (mem_contactNeighbors.mp (liftedContactGraph_adj_contactNeighbor hunit huv)).1.symm
    apply (contactMatrix_eq_some_iff X hc u.1 v.1 (u.2.xor v.2)).mpr
    refine ⟨hne,?_⟩
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    have h := huv.2
    cases a <;> cases b
    · exact h
    · change inner ℝ (X i) (-X j) = coherence X at h
      rw [inner_neg_right] at h
      exact neg_eq_iff_eq_neg.mp h
    · change inner ℝ (-X i) (X j) = coherence X at h
      rw [inner_neg_left] at h
      exact neg_eq_iff_eq_neg.mp h
    · change inner ℝ (-X i) (-X j) = coherence X at h
      rw [inner_neg_neg] at h
      exact h
  · intro h
    obtain ⟨hne,hgram⟩ := (contactMatrix_eq_some_iff X hc u.1 v.1 (u.2.xor v.2)).mp h
    have hadj := Census.lifted_adj_of_signed_inner hne (u.2.xor v.2) u.2 hgram
    have hb : u.2.xor (u.2.xor v.2) = v.2 := by cases u.2 <;> cases v.2 <;> rfl
    simpa only [hb,Prod.eta] using hadj

theorem contactMatrix_some_iff_positive_lift {d N : ℕ} (X : Configuration d N)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (i j : Fin N) (b : Bool) :
    contactMatrix X i j = some b ↔ (liftedContactGraph X).Adj (i,false) (j,b) := by
  simpa only [Bool.false_xor] using
    (liftedContactGraph_adj_iff_contactMatrix X hunit hc (i,false) (j,b)).symm

theorem existsUnique_contact_lift_sheet {d N : ℕ} (X : Configuration d N)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (i j : Fin N)
    (hij : (projectiveContactGraph X).Adj i j) (a : Bool) :
    ∃! b : Bool, (liftedContactGraph X).Adj (i,a) (j,b) := by
  have hne := (contactMatrix_ne_none_iff X i j).mpr hij
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hne
  have hb : a.xor (a.xor s) = s := by cases a <;> cases s <;> rfl
  refine ⟨a.xor s,?_,?_⟩
  · apply (liftedContactGraph_adj_iff_contactMatrix X hunit hc (i,a) (j,a.xor s)).mpr
    simpa only [hb] using hs
  · intro b h
    have heq : a.xor b = s := Option.some.inj
      (((liftedContactGraph_adj_iff_contactMatrix X hunit hc (i,a) (j,b)).mp h).symm.trans hs)
    cases a <;> cases b <;> cases s <;> simp_all

theorem contactMatrix_row_none_iff_isIsolated {d N : ℕ} (X : Configuration d N) (i : Fin N) :
    (∀ j, contactMatrix X i j = none) ↔ (projectiveContactGraph X).IsIsolated i := by
  constructor
  · intro h j hij
    exact ((contactMatrix_ne_none_iff X i j).mpr hij) (h j)
  · intro h j
    by_contra hj
    exact h j ((contactMatrix_ne_none_iff X i j).mp hj)

theorem projective_isIsolated_iff_lifted {d N : ℕ} (X : Configuration d N)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (i : Fin N) (a : Bool) :
    (projectiveContactGraph X).IsIsolated i ↔ (liftedContactGraph X).IsIsolated (i,a) := by
  constructor
  · intro h v hv
    have hp : (projectiveContactGraph X).Adj i v.1 :=
      lifted_contact_projective_adj (u := (i,a)) (v := v) hunit hv
    exact h v.1 hp
  · intro h j hij
    obtain ⟨b,hb,_⟩ := existsUnique_contact_lift_sheet X hunit hc i j hij a
    exact h (j,b) hb

end LinePackings
