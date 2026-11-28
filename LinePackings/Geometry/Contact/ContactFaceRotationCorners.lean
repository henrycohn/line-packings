module

public import LinePackings.Geometry.Contact.LabeledContactFaceSectors

/-! # Ordered actual face corners and the geometric predecessor rule

The corner darts come from the SAME labeled uniform sector model. At the
head of an incoming positive dart, its reverse is the negative corner side.
The other side is therefore the preceding outgoing dart in the rotation.
-/

public section

namespace LinePackings

theorem exists_contactFace_rotation_corner {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (x : ContactFaceBase P) (u : LiftedVertex N)
    (hu : liftedSpherePoint P u ∈ frontier (contactFace P x)) :
    ∃ e f : OutgoingContactDart P u, e ≠ f ∧ ρ e.val = f.val ∧
      LinearIndependent ℝ ![outgoingContactTangent P u e,outgoingContactTangent P u f] ∧
      0 < Real.arccos (inner ℝ (outgoingContactTangent P u e) (outgoingContactTangent P u f)) ∧
      Real.arccos (inner ℝ (outgoingContactTangent P u e) (outgoingContactTangent P u f)) < Real.pi ∧
      sphereContactArc P e.val ⊆ frontier (contactFace P x) ∧
      sphereContactArc P f.val ⊆ frontier (contactFace P x) ∧
      L e.val = contactFace P x ∧ L f.val.symm = contactFace P x ∧
      (∀ z ∈ contactFace P x, 0 < tripleDet (liftedPoint P.val u) (liftedPoint P.val e.val.snd) z.val) ∧
      (∀ z ∈ closure (contactFace P x), 0 ≤ tripleDet (liftedPoint P.val u) (liftedPoint P.val e.val.snd) z.val) ∧
      (∀ z ∈ contactFace P x, tripleDet (liftedPoint P.val u) (liftedPoint P.val f.val.snd) z.val < 0) ∧
      (∀ z ∈ closure (contactFace P x), tripleDet (liftedPoint P.val u) (liftedPoint P.val f.val.snd) z.val ≤ 0) ∧
      ∀ g : OutgoingContactDart P u,
        (liftedSpherePoint P g.val.snd ∈ frontier (contactFace P x) ↔ g = e ∨ g = f) ∧
        (sphereContactArc P g.val ⊆ frontier (contactFace P x) ↔ g = e ∨ g = f) := by
  have husupp := mem_support_of_mem_contactFace_frontier P x u hu
  obtain ⟨n,_,v,_,_,hgeom,hpos,w,hw,hstep,ε,hε,hεL,_,hfaces⟩ :=
    exists_labeled_contact_face_sector_model P hc hstar ρ hρ L hL u husupp
  obtain ⟨i,hi,_⟩ := hfaces x hu
  have hdet : 0 < tripleDet (liftedPoint P.val u) (contactTangent P (w i).val)
      (contactTangent P (w (finRotate n i)).val) := by
    change 0 < tripleDet (liftedPoint P.val u) (outgoingContactTangent P u (w i)).val
      (outgoingContactTangent P u (w (finRotate n i))).val
    rw [hw,hw]
    exact hpos i
  obtain ⟨hef,hArcE,hArcF,hlookup,hposE,hweakE,hnegF,hweakF⟩ :=
    contactFace_corner_of_positive_germ P hc hstar x u (w i) (w (finRotate n i)) hε hεL hdet
      (by simpa only [hw] using (hi.2.2 ε hε le_rfl).1)
      (by simpa only [hw] using (hi.2.2 ε hε le_rfl).2.2)
  have hgeometry : LinearIndependent ℝ ![outgoingContactTangent P u (w i),outgoingContactTangent P u (w (finRotate n i))] ∧
      0 < Real.arccos (inner ℝ (outgoingContactTangent P u (w i)) (outgoingContactTangent P u (w (finRotate n i)))) ∧
      Real.arccos (inner ℝ (outgoingContactTangent P u (w i)) (outgoingContactTangent P u (w (finRotate n i)))) < Real.pi := by
    rw [hw,hw]
    exact (hgeom i).2.2
  exact ⟨w i,w (finRotate n i),hef,hstep i,hgeometry.1,hgeometry.2.1,hgeometry.2.2,
    hArcE,hArcF,hi.1,hi.2.1,hposE,hweakE,hnegF,hweakF,hlookup⟩

theorem contact_face_successor_properties {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (e : ContactDart P) :
    (ρ.symm e.symm).fst = e.snd ∧ L (ρ.symm e.symm) = L e ∧
      sphereContactArc P (ρ.symm e.symm) ⊆ frontier (L e) ∧
      ρ.symm e.symm ≠ e.symm ∧
      ∀ g : ContactDart P, g.fst = e.snd →
        (sphereContactArc P g ⊆ frontier (L e) ↔ g = e.symm ∨ g = ρ.symm e.symm) := by
  have hedata := (hL e (L e)).mp rfl
  obtain ⟨x,hx⟩ := hedata.1
  have hArc : sphereContactArc P e ⊆ frontier (contactFace P x) := by
    rw [hx]
    exact hedata.2.1
  have hu : liftedSpherePoint P e.snd ∈ frontier (contactFace P x) :=
    hArc (snd_mem_sphereContactArc P e)
  obtain ⟨a,b,hab,hρab,_,_,_,hArcA,_,hLa,_,_,_,_,_,hall⟩ :=
    exists_contactFace_rotation_corner P hc hstar ρ hρ L hL x e.snd hu
  let g : OutgoingContactDart P e.snd := ⟨e.symm,rfl⟩
  have hArcG : sphereContactArc P g.val ⊆ frontier (contactFace P x) := by
    simpa only [g,sphereContactArc_symm] using hArc
  have hbval : b.val = e.symm := by
    rcases (hall g).2.mp hArcG with hga | hgb
    · have haval : a.val = e.symm := (congrArg Subtype.val hga).symm
      have hbad := ((hL a.val (contactFace P x)).mp hLa).2.2 x.val (contactFace_self_mem P x)
      rw [haval] at hbad
      change 0 < tripleDet (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) x.val.val at hbad
      rw [tripleDet_swap_left] at hbad
      exact False.elim (lt_asymm (hedata.2.2 x.val (hx ▸ contactFace_self_mem P x)) (neg_pos.mp hbad))
    · exact (congrArg Subtype.val hgb).symm
  have hphi : ρ.symm e.symm = a.val := by
    apply ρ.injective
    rw [ρ.apply_symm_apply,hρab,hbval]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hphi]
    exact a.property
  · rw [hphi]
    exact hLa.trans hx
  · rw [hphi,← hx]
    exact hArcA
  · intro h
    exact hab (Subtype.ext ((hphi.symm.trans h).trans hbval.symm))
  · intro k hk
    let k' : OutgoingContactDart P e.snd := ⟨k,hk⟩
    have h : sphereContactArc P k ⊆ frontier (contactFace P x) ↔ k = a.val ∨ k = b.val := by
      simpa only [Subtype.ext_iff] using (hall k').2
    rw [hx,hbval,← hphi] at h
    exact h.trans or_comm

end LinePackings
