module

public import LinePackings.Geometry.Contact.ContactArcParameters
import LinePackings.Geometry.Contact.ContactLocalTrace

/-! # Exact point fibers of the shared contact-edge parameters

All coincidences are the same oriented edge, its reversal, or a common
endpoint. The endpoint alternatives include all four choices of ends.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactArcParam_eq_liftedSpherePoint_iff (P : LinePacking 3 N)
    (e : ContactDart P) (t : unitInterval) (u : LiftedVertex N) :
    contactArcParam P e t = liftedSpherePoint P u ↔
      (t = 0 ∧ e.fst = u) ∨ (t = 1 ∧ e.snd = u) := by
  constructor
  · intro h
    have hu : liftedPoint P.val u ∈
        sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
      change (liftedSpherePoint P u).val ∈ _
      rw [← congrArg Subtype.val h]
      exact contactArcParam_mem P e t
    rcases (liftedPoint_mem_contact_arc_iff P.property.1
      P.property.coherence_lt_one e.adj u).mp hu with rfl | rfl
    · exact Or.inl ⟨contactArcParam_injective P e
        (h.trans (contactArcParam_zero P e).symm),rfl⟩
    · exact Or.inr ⟨contactArcParam_injective P e
        (h.trans (contactArcParam_one P e).symm),rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact contactArcParam_zero P e
    · exact contactArcParam_one P e

/-- The complete equality kernel on every dart and every closed-interval parameter. -/
theorem contactArcParam_eq_iff (P : LinePacking 3 N) (e f : ContactDart P)
    (s t : unitInterval) :
    contactArcParam P e s = contactArcParam P f t ↔
      (e = f ∧ s = t) ∨
      (e = f.symm ∧ s = unitInterval.symm t) ∨
      (s = 0 ∧ t = 0 ∧ e.fst = f.fst) ∨
      (s = 0 ∧ t = 1 ∧ e.fst = f.snd) ∨
      (s = 1 ∧ t = 0 ∧ e.snd = f.fst) ∨
      (s = 1 ∧ t = 1 ∧ e.snd = f.snd) := by
  constructor
  · intro h
    by_cases hedge : e.edge = f.edge
    · rcases (SimpleGraph.dart_edge_eq_iff e f).mp hedge with rfl | rfl
      · exact Or.inl ⟨rfl,contactArcParam_injective P e h⟩
      · exact Or.inr (Or.inl ⟨rfl,contactArcParam_injective P f.symm
          (h.trans (contactArcParam_symm P f t).symm)⟩)
    · have hf : (contactArcParam P e s).val ∈
          sphericalSegment (liftedPoint P.val f.fst) (liftedPoint P.val f.snd) := by
        rw [congrArg Subtype.val h]
        exact contactArcParam_mem P f t
      rcases contact_arcs_inter_subset_endpoints P e f (Ne.symm hedge)
        ⟨contactArcParam_mem P e s,hf⟩ with he | he
      · have hs : s = 0 := contactArcParam_injective P e
          ((Subtype.ext he).trans (contactArcParam_zero P e).symm)
        rcases (contactArcParam_eq_liftedSpherePoint_iff P f t e.fst).mp
          (h.symm.trans (Subtype.ext he)) with ⟨ht,hu⟩ | ⟨ht,hu⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hs,ht,hu.symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs,ht,hu.symm⟩)))
      · change (contactArcParam P e s).val = liftedPoint P.val e.snd at he
        have hs : s = 1 := contactArcParam_injective P e
          ((Subtype.ext he).trans (contactArcParam_one P e).symm)
        rcases (contactArcParam_eq_liftedSpherePoint_iff P f t e.snd).mp
          (h.symm.trans (Subtype.ext he)) with ⟨ht,hu⟩ | ⟨ht,hu⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs,ht,hu.symm⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs,ht,hu.symm⟩))))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hs,ht,hu⟩ |
      ⟨hs,ht,hu⟩ | ⟨hs,ht,hu⟩ | ⟨hs,ht,hu⟩)
    · rfl
    · exact contactArcParam_symm P f t
    · rw [hs,ht,contactArcParam_zero,contactArcParam_zero,hu]
    · rw [hs,ht,contactArcParam_zero,contactArcParam_one,hu]
    · rw [hs,ht,contactArcParam_one,contactArcParam_zero,hu]
    · rw [hs,ht,contactArcParam_one,contactArcParam_one,hu]

end LinePackings
