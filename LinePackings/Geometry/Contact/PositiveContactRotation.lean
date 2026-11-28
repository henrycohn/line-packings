module

public import LinePackings.Geometry.Contact.PositiveContactSuccessors
public import LinePackings.Geometry.Contact.ContactTangentAntipodes

/-! # A geometrically characterized rotation of all actual contact darts

Positive empty gaps define the successor uniquely. Antipodal reversal gives
its two-sided inverse. Every whole outgoing fiber is conjugate to one finite
rotation; unsupported vertices require no selected order or default value.
-/

public section

namespace LinePackings

theorem mem_contactTangent_sector_iff {N : ℕ} (P : LinePacking 3 N) (u : LiftedVertex N)
    (e f g : OutgoingContactDart P u) :
    contactTangent P g.val ∈ positivePairSector (contactTangent P e.val) (contactTangent P f.val) ↔
      outgoingContactTangent P u g ∈
        positivePairSector (outgoingContactTangent P u e) (outgoingContactTangent P u f) := by
  constructor
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨s,t,hs,ht,Subtype.ext h⟩
  · rintro ⟨s,t,hs,ht,h⟩
    exact ⟨s,t,hs,ht,congrArg Subtype.val h⟩

theorem existsUnique_positive_contact_dart_successor {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃! f : ContactDart P, f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f) := by
  let e' : OutgoingContactDart P e.fst := ⟨e,rfl⟩
  obtain ⟨f,hf,hunique⟩ := existsUnique_positive_contact_successor P hc hstar e.fst e'
  refine ⟨f.val,⟨f.property,hf.1,?_⟩,?_⟩
  · intro g hg hmem
    exact hf.2 ⟨g,hg⟩ ((mem_contactTangent_sector_iff P e.fst e' f ⟨g,hg⟩).mp hmem)
  · rintro g ⟨hg,hpos,hempty⟩
    have h : (⟨g,hg⟩ : OutgoingContactDart P e.fst) = f := by
      apply hunique
      refine ⟨hpos,?_⟩
      intro k hmem
      exact hempty k.val k.property
        ((mem_contactTangent_sector_iff P e.fst e' ⟨g,hg⟩ k).mpr hmem)
    exact congrArg Subtype.val h

theorem exists_positive_contact_rotation {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    ∃ ρ : Equiv.Perm (ContactDart P),
      (∀ e, (ρ e).fst = e.fst) ∧
      (∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
        0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
        ∀ g : ContactDart P, g.fst = e.fst →
          contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f)) ∧
      (∀ u : LiftedVertex N, u ∈ (liftedContactGraph P.val).support →
        ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Fin n ≃ OutgoingContactDart P u,
          ∀ i, ρ (w i).val = (w (finRotate n i)).val) ∧
      ∀ e, contactDartAntipode P (ρ e) = ρ.symm (contactDartAntipode P e) := by
  classical
  choose next hnext hunique using existsUnique_positive_contact_dart_successor P hc hstar
  have hchar (e f : ContactDart P) : next e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f) := by
    constructor
    · rintro rfl
      exact hnext e
    · intro hf
      exact (hunique e f hf).symm
  have hanti (e : ContactDart P) :
      next (contactDartAntipode P (next e)) = contactDartAntipode P e := by
    apply (hchar _ _).mpr
    refine ⟨?_,positive_contact_gap_antipode P (hnext e).1 (hnext e).2.1 (hnext e).2.2⟩
    change liftedAntipode e.fst = liftedAntipode (next e).fst
    rw [(hnext e).1]
  let ρ : Equiv.Perm (ContactDart P) :=
    { toFun := next
      invFun := fun e => contactDartAntipode P (next (contactDartAntipode P e))
      left_inv := fun e => by
        change contactDartAntipode P (next (contactDartAntipode P (next e))) = e
        rw [hanti,contactDartAntipode_involutive P e]
      right_inv := fun e => by
        change next (contactDartAntipode P (next (contactDartAntipode P e))) = e
        rw [hanti,contactDartAntipode_involutive P e] }
  refine ⟨ρ,fun e => (hnext e).1,hchar,?_,?_⟩
  · intro u hu
    obtain ⟨n,hn,w,hw⟩ := exists_positive_outgoing_contact_cycle P hc hstar u hu
    refine ⟨n,hn,w,?_⟩
    intro i
    apply (hchar _ _).mpr
    have h := (hw i (w (finRotate n i))).mp rfl
    refine ⟨(w (finRotate n i)).property.trans (w i).property.symm,?_,?_⟩
    · rw [(w i).property]
      exact h.1
    · intro g hg hmem
      let g' : OutgoingContactDart P u := ⟨g,hg.trans (w i).property⟩
      exact h.2 g' ((mem_contactTangent_sector_iff P u (w i) (w (finRotate n i)) g').mp hmem)
  · intro e
    apply ρ.injective
    change next (contactDartAntipode P (next e)) = ρ (ρ.symm (contactDartAntipode P e))
    rw [ρ.apply_symm_apply]
    exact hanti e

end LinePackings
