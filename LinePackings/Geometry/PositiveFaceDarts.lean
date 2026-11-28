module

public import LinePackings.Geometry.Contact.ContactFaceRotationCorners
public import LinePackings.Geometry.Contact.ContactFaceBoundaryGraph
import LinePackings.Geometry.Contact.ContactFaceBoundaryCycles

/-! # The positive darts of an actual face biject its entire boundary vertices

At a boundary vertex the ordered corner has one positive outgoing side
and one negative outgoing side. Complete outgoing lookup therefore gives
exactly one dart of the positive face fiber based at each actual vertex.
-/

public section

namespace LinePackings

theorem existsUnique_positive_face_dart_at_vertex {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (x : ContactFaceBase P) (u : LiftedVertex N) (hu : u ∈ contactFaceVertices P x) :
    ∃! e : ContactDart P, e.fst = u ∧ L e = contactFace P x := by
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation P hc hstar
  obtain ⟨a,b,_,_,_,_,_,_,_,hLa,_,_,_,hnegB,_,hall⟩ :=
    exists_contactFace_rotation_corner P hc hstar ρ hρ L hL x u hu
  refine ⟨a.val,⟨a.property,hLa⟩,?_⟩
  rintro e ⟨hefst,heL⟩
  let e' : OutgoingContactDart P u := ⟨e,hefst⟩
  have hArc : sphereContactArc P e ⊆ frontier (contactFace P x) := ((hL e _).mp heL).2.1
  rcases (hall e').2.mp hArc with hea | heb
  · exact congrArg Subtype.val hea
  · have hebval : e = b.val := congrArg Subtype.val heb
    have hbL : L b.val = contactFace P x := hebval ▸ heL
    have hpos := ((hL b.val _).mp hbL).2.2 x.val (contactFace_self_mem P x)
    rw [b.property] at hpos
    exact False.elim (lt_asymm hpos (hnegB x.val (contactFace_self_mem P x)))

theorem positive_face_darts_bijOn_fst {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (x : ContactFaceBase P) :
    Set.BijOn (fun e : ContactDart P => e.fst) {e | L e = contactFace P x} (contactFaceVertices P x) := by
  have hmem {e : ContactDart P} (he : L e = contactFace P x) : e.fst ∈ contactFaceVertices P x :=
    ((hL e _).mp he).2.1 (fst_mem_sphereContactArc P e)
  refine ⟨fun e he => hmem he,?_,?_⟩
  · intro e he f hf hfst
    obtain ⟨g,_,hg⟩ := existsUnique_positive_face_dart_at_vertex P hc hstar L hL x e.fst (hmem he)
    exact (hg e ⟨rfl,he⟩).trans (hg f ⟨hfst.symm,hf⟩).symm
  · intro u hu
    obtain ⟨e,he,_⟩ := existsUnique_positive_face_dart_at_vertex P hc hstar L hL x u hu
    exact ⟨e,he.2,he.1⟩

theorem positive_face_darts_ncard {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (x : ContactFaceBase P) :
    {e : ContactDart P | L e = contactFace P x}.ncard = (contactFaceVertices P x).ncard :=
  (positive_face_darts_bijOn_fst P hc hstar L hL x).ncard_eq

theorem positive_face_darts_card_bounds {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (x : ContactFaceBase P) :
    3 ≤ {e : ContactDart P | L e = contactFace P x}.ncard ∧
      {e : ContactDart P | L e = contactFace P x}.ncard ≤ N := by
  obtain ⟨u,p,_,hlo,hhi,hcard,_⟩ := exists_contactFace_boundary_cycle P hc hstar x
  rw [positive_face_darts_ncard P hc hstar L hL x,← hcard]
  exact ⟨hlo,hhi⟩

end LinePackings
