module

public import LinePackings.Geometry.Contact.PositiveContactSectors
public import LinePackings.Geometry.TangentSuccessorUniqueness

/-! # The positive successor on every full outgoing contact fiber

A complete enumeration is transferred from the actual tangent partition.
Its next dart is characterized by positive outward determinant and an empty
open sector among all outgoing contact tangents, including the closing pair.
-/

public section

namespace LinePackings

theorem exists_positive_outgoing_contact_cycle {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Fin n ≃ OutgoingContactDart P u,
      ∀ (i : Fin n) (f : OutgoingContactDart P u),
        f = w (finRotate n i) ↔
          0 < tripleDet (liftedPoint P.val u) (contactTangent P (w i).val) (contactTangent P f.val) ∧
          ∀ g : OutgoingContactDart P u, outgoingContactTangent P u g ∉
            positivePairSector (outgoingContactTangent P u (w i)) (outgoingContactTangent P u f) := by
  classical
  obtain ⟨n,hn,v,hinj,hrange,_,_,_,hcompl,hpos⟩ :=
    exists_positive_contactTangent_sector_partition P hc hstar u hu
  have hmem (i : Fin n) : ∃ e : OutgoingContactDart P u, outgoingContactTangent P u e = v i := by
    have hi : v i ∈ contactTangentDirections P u := hrange ▸ Set.mem_range_self i
    exact hi
  choose w hw using hmem
  have hwinj : Function.Injective w := by
    intro i j hij
    apply hinj
    rw [← hw i,← hw j,hij]
  have hwsurj : Function.Surjective w := by
    intro e
    have he : outgoingContactTangent P u e ∈ Set.range v := hrange.symm ▸ Set.mem_range_self e
    obtain ⟨i,hi⟩ := he
    exact ⟨i,outgoingContactTangent_injective P u ((hw i).trans hi)⟩
  let W : Fin n ≃ OutgoingContactDart P u := Equiv.ofBijective w ⟨hwinj,hwsurj⟩
  have hW (i : Fin n) : outgoingContactTangent P u (W i) = v i := hw i
  have hempty (i : Fin n) (e : OutgoingContactDart P u) :
      outgoingContactTangent P u e ∉ positivePairSector (v i) (v (finRotate n i)) := by
    intro he
    have hnot : outgoingContactTangent P u e ∈ (nonnegativeRayUnion (contactTangentDirections P u))ᶜ :=
      hcompl.symm ▸ Set.mem_iUnion.mpr ⟨i,he⟩
    exact hnot ⟨outgoingContactTangent P u e,⟨e,rfl⟩,1,zero_le_one,one_smul _ _⟩
  have hpositive (i : Fin n) :
      0 < tripleDet (liftedPoint P.val u) (contactTangent P (W i).val)
        (contactTangent P (W (finRotate n i)).val) := by
    change 0 < tripleDet (liftedPoint P.val u) (outgoingContactTangent P u (W i)).val
      (outgoingContactTangent P u (W (finRotate n i))).val
    rw [hW,hW]
    exact hpos i
  refine ⟨n,hn,W,?_⟩
  intro i f
  constructor
  · rintro rfl
    refine ⟨hpositive i,?_⟩
    intro g
    rw [hW,hW]
    exact hempty i g
  · rintro ⟨hfpos,hfempty⟩
    apply outgoingContactTangent_injective P u
    apply tangent_eq_of_positive_empty_gaps (liftedSpherePoint P u)
      (a := outgoingContactTangent P u (W i))
      (b := outgoingContactTangent P u (W (finRotate n i)))
      (c := outgoingContactTangent P u f)
      (norm_outgoingContactTangent P u (W (finRotate n i)))
      (norm_outgoingContactTangent P u f) (hpositive i) hfpos
    · exact hfempty (W (finRotate n i))
    · rw [hW,hW]
      exact hempty i f

theorem existsUnique_positive_contact_successor {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (u : LiftedVertex N) (e : OutgoingContactDart P u) :
    ∃! f : OutgoingContactDart P u,
      0 < tripleDet (liftedPoint P.val u) (contactTangent P e.val) (contactTangent P f.val) ∧
      ∀ g : OutgoingContactDart P u, outgoingContactTangent P u g ∉
        positivePairSector (outgoingContactTangent P u e) (outgoingContactTangent P u f) := by
  have hu : u ∈ (liftedContactGraph P.val).support := by
    apply (SimpleGraph.mem_support _).mpr
    exact ⟨e.val.snd,by simpa only [e.property] using e.val.adj⟩
  obtain ⟨n,_,w,hchar⟩ := exists_positive_outgoing_contact_cycle P hc hstar u hu
  obtain ⟨i,rfl⟩ := w.surjective e
  exact ⟨w (finRotate n i),(hchar i _).mp rfl,fun f hf => (hchar i f).mpr hf⟩

end LinePackings
