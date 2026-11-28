module

public import LinePackings.Geometry.Contact.ContactCornerSigns
public import LinePackings.Geometry.Contact.ContactFaceSideUniqueness
public import LinePackings.Geometry.Contact.ContactFaceBoundaryDarts

/-! # The actual ordered boundary corner from its positive local face germ

Both darts are supplied by the SAME positive sector. Small ray samples
give their whole boundary arcs; the complete two-dart theorem identifies
every other incident dart. An interior sample and the whole-face sign
dichotomy give the signs on the entire open face and its entire closure.
-/

public section

namespace LinePackings

theorem contactArc_subset_frontier_of_local_ray {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (u : LiftedVertex N) (g : OutgoingContactDart P u)
    (S : Set (sphereTangentPlane (liftedSpherePoint P u))) {ε : ℝ}
    (hε : 0 < ε) (hεL : ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val)
    (hg : outgoingContactTangent P u g ∈ S)
    (hfront : let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
        ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
      m '' Metric.ball 0 ε ∩ frontier (contactFace P x) =
        m '' (Metric.ball 0 ε ∩ nonnegativeRayUnion S)) :
    sphereContactArc P g.val ⊆ frontier (contactFace P x) := by
  let m : sphereTangentPlane (liftedSpherePoint P u) → UnitSphere (Space 3) := fun w =>
    ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have htε : t < ε := half_lt_self hε
  have hball : t • outgoingContactTangent P u g ∈
      Metric.ball (0 : sphereTangentPlane (liftedSpherePoint P u)) ε := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_outgoingContactTangent,
      Real.norm_eq_abs,abs_of_pos ht,mul_one]
    exact htε
  have hray : t • outgoingContactTangent P u g ∈ nonnegativeRayUnion S :=
    ⟨outgoingContactTangent P u g,hg,t,ht.le,rfl⟩
  have hsample := tangentNormalization_contactArc_nonendpoints P hc u g ht (htε.trans hεL)
  have hzfront : m (t • outgoingContactTangent P u g) ∈ frontier (contactFace P x) :=
    ((Set.ext_iff.mp hfront _).mpr ⟨_,⟨hball,hray⟩,rfl⟩).2
  apply sphereContactArc_subset_frontier_of_nonendpoint_mem_closure P hc hstar x g.val hsample.1
  · simpa only [g.property] using hsample.2.1
  · exact hsample.2.2
  · exact hzfront.1

theorem contactFace_corner_of_positive_germ {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (u : LiftedVertex N) (e f : OutgoingContactDart P u) {ε : ℝ}
    (hε : 0 < ε) (hεL : ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val)
    (hdet : 0 < tripleDet (liftedPoint P.val u) (contactTangent P e.val) (contactTangent P f.val))
    (hpatch : let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
        ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
      contactFace P x ∩ m '' Metric.ball 0 ε =
        m '' (Metric.ball 0 ε ∩ positivePairSector (outgoingContactTangent P u e)
          (outgoingContactTangent P u f)))
    (hfront : let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
        ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
      m '' Metric.ball 0 ε ∩ frontier (contactFace P x) =
        m '' (Metric.ball 0 ε ∩ nonnegativeRayUnion
          ({outgoingContactTangent P u e,outgoingContactTangent P u f} : Set _))) :
    e ≠ f ∧ sphereContactArc P e.val ⊆ frontier (contactFace P x) ∧
      sphereContactArc P f.val ⊆ frontier (contactFace P x) ∧
      (∀ g : OutgoingContactDart P u,
        (liftedSpherePoint P g.val.snd ∈ frontier (contactFace P x) ↔ g = e ∨ g = f) ∧
        (sphereContactArc P g.val ⊆ frontier (contactFace P x) ↔ g = e ∨ g = f)) ∧
      (∀ z ∈ contactFace P x, 0 < tripleDet (liftedPoint P.val u) (liftedPoint P.val e.val.snd) z.val) ∧
      (∀ z ∈ closure (contactFace P x), 0 ≤ tripleDet (liftedPoint P.val u) (liftedPoint P.val e.val.snd) z.val) ∧
      (∀ z ∈ contactFace P x, tripleDet (liftedPoint P.val u) (liftedPoint P.val f.val.snd) z.val < 0) ∧
      ∀ z ∈ closure (contactFace P x), tripleDet (liftedPoint P.val u) (liftedPoint P.val f.val.snd) z.val ≤ 0 := by
  have hef : e ≠ f := by
    intro h
    rw [h,tripleDet_self_right] at hdet
    exact lt_irrefl 0 hdet
  have hArcE := contactArc_subset_frontier_of_local_ray P hc hstar x u e
    {outgoingContactTangent P u e,outgoingContactTangent P u f} hε hεL (Or.inl rfl) hfront
  have hArcF := contactArc_subset_frontier_of_local_ray P hc hstar x u f
    {outgoingContactTangent P u e,outgoingContactTangent P u f} hε hεL (Or.inr rfl) hfront
  have hu : liftedSpherePoint P u ∈ frontier (contactFace P x) := by
    have h := hArcE (fst_mem_sphereContactArc P e.val)
    rwa [e.property] at h
  obtain ⟨a,b,_,_,_,_,_,_,hall⟩ := exists_two_contactFace_boundary_darts P hc hstar x u hu
  have he := (hall e).2.mp hArcE
  have hf := (hall f).2.mp hArcF
  have hpair : ({e,f} : Set (OutgoingContactDart P u)) = {a,b} := by
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact False.elim (hef rfl)
    · rfl
    · exact Set.pair_comm _ _
    · exact False.elim (hef rfl)
  have hlookup (g : OutgoingContactDart P u) :
      (liftedSpherePoint P g.val.snd ∈ frontier (contactFace P x) ↔ g = e ∨ g = f) ∧
      (sphereContactArc P g.val ⊆ frontier (contactFace P x) ↔ g = e ∨ g = f) :=
    ⟨(hall g).1.trans (Set.ext_iff.mp hpair g).symm,
      (hall g).2.trans (Set.ext_iff.mp hpair g).symm⟩
  obtain ⟨w,hwB,hwO⟩ := ball_inter_positivePairSector_nonempty
    (outgoingContactTangent P u e) (outgoingContactTangent P u f) hε
  let z := ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
  have hz : z ∈ contactFace P x := ((Set.ext_iff.mp hpatch z).mpr ⟨w,⟨hwB,hwO⟩,rfl⟩).1
  have hsample := contact_corner_sector_signs P u e f hdet hwO
  have hsignE : (∀ t ∈ contactFace P x, 0 < tripleDet (liftedPoint P.val u) (liftedPoint P.val e.val.snd) t.val) ∧
      ∀ t ∈ closure (contactFace P x), 0 ≤ tripleDet (liftedPoint P.val u) (liftedPoint P.val e.val.snd) t.val := by
    rcases contactFace_side_sign_dichotomy P hc hstar x e.val hArcE with h | h
    · simpa only [e.property] using h
    · have hbad := h.1 z hz
      rw [e.property] at hbad
      exact False.elim (lt_asymm hsample.1 hbad)
  have hsignF : (∀ t ∈ contactFace P x, tripleDet (liftedPoint P.val u) (liftedPoint P.val f.val.snd) t.val < 0) ∧
      ∀ t ∈ closure (contactFace P x), tripleDet (liftedPoint P.val u) (liftedPoint P.val f.val.snd) t.val ≤ 0 := by
    rcases contactFace_side_sign_dichotomy P hc hstar x f.val hArcF with h | h
    · have hbad := h.1 z hz
      rw [f.property] at hbad
      exact False.elim (lt_asymm hbad hsample.2)
    · simpa only [f.property] using h
  exact ⟨hef,hArcE,hArcF,hlookup,hsignE.1,hsignE.2,hsignF.1,hsignF.2⟩

end LinePackings
