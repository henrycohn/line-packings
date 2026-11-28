module

public import LinePackings.Geometry.Contact.ContactFaceEdgeSigns
public import LinePackings.Geometry.Contact.ContactFaceEdgeIncidence
public import LinePackings.Geometry.Convex.FacetBoundaryCompatibility

/-! # The two entire actual faces on the oriented sides of a contact edge

One original incidence pair supplies both face witnesses. Separate whole
reachable-block calibrations give opposite strict signs on the open faces
and weak signs on their complete closures. Exact nonendpoint incidence and
both entire boundary arcs are retained in the same result.
-/

public section

namespace LinePackings

theorem exists_oriented_contactFace_sides {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃ x y : ContactFaceBase P, contactFace P x ≠ contactFace P y ∧
      sphereContactArc P e ⊆ frontier (contactFace P x) ∧
      sphereContactArc P e ⊆ frontier (contactFace P y) ∧
      (∀ z ∈ contactFace P x, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∧
      (∀ z ∈ closure (contactFace P x), 0 ≤ tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∧
      (∀ z ∈ contactFace P y, tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val < 0) ∧
      (∀ z ∈ closure (contactFace P y), tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val ≤ 0) ∧
      ∀ z ∈ sphereContactArc P e, z.val ≠ liftedPoint P.val e.fst → z.val ≠ liftedPoint P.val e.snd →
        ∀ w : ContactFaceBase P,
          z ∈ closure (contactFace P w) ↔ contactFace P w = contactFace P x ∨ contactFace P w = contactFace P y := by
  let p := liftedPoint P.val e.fst
  let q := liftedPoint P.val e.snd
  obtain ⟨F,G,hF,hG,hFG,hseg,harc,hclass⟩ := exists_two_contactCoreFacet_arcs P hc hstar e
  obtain ⟨x,hFx,hFcl⟩ := exists_contactFace_contains_facet_interior P hc hstar hF
  obtain ⟨y,hGy,hGcl⟩ := exists_contactFace_contains_facet_interior P hc hstar hG
  have hFassign : F ∈ contactFaceFacets P x :=
    ⟨hF,(facetInterior_inter_contactFace_nonempty_iff P hc hstar hF x).mpr hFx⟩
  have hGassign : G ∈ contactFaceFacets P y :=
    ⟨hG,(facetInterior_inter_contactFace_nonempty_iff P hc hstar hG y).mpr hGy⟩
  have hArcF : sphereContactArc P e ⊆ {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} :=
    fun z hz => ((Set.ext_iff.mp harc z.val).mpr hz).1
  have hArcG : sphereContactArc P e ⊆ {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G} :=
    fun z hz => ((Set.ext_iff.mp harc z.val).mpr hz).2
  have hArcX := sphereContactArc_subset_frontier_of_subset_closure P x e (hArcF.trans hFcl)
  have hArcY := sphereContactArc_subset_frontier_of_subset_closure P y e (hArcG.trans hGcl)
  have hinc (z : UnitSphere (Space 3)) (hz : z ∈ sphereContactArc P e)
      (hzp : z.val ≠ p) (hzq : z.val ≠ q) (w : ContactFaceBase P) :
      z ∈ closure (contactFace P w) ↔ contactFace P w = contactFace P x ∨ contactFace P w = contactFace P y := by
    constructor
    · intro hzw
      rw [closure_contactFace_eq_union_facets P hc hstar w] at hzw
      obtain ⟨H,hzw⟩ := Set.mem_iUnion.mp hzw
      obtain ⟨hH,hzH⟩ := Set.mem_iUnion.mp hzw
      rcases (hclass z.val hz hzp hzq H hH.1).mp hzH with hHF | hHG
      · subst H
        exact Or.inl (contactFaces_eq_of_shared_facet P hc hstar w x hH hFassign)
      · subst H
        exact Or.inr (contactFaces_eq_of_shared_facet P hc hstar w y hH hGassign)
    · rintro (heq | heq)
      · rw [heq]
        exact (hArcX hz).1
      · rw [heq]
        exact (hArcY hz).1
  have hpq : p ≠ q := contact_endpoints_ne P e
  obtain ⟨r,hr⟩ := contactCoreFacet_third_generators_nonempty P hc hstar hF hpq
  obtain ⟨s,hs⟩ := contactCoreFacet_third_generators_nonempty P hc hstar hG hpq
  have hFG' : (⟨F,hF⟩ : contactCoreFacets P) ≠ ⟨G,hG⟩ := fun h => hFG (congrArg Subtype.val h)
  have hsignX := contactFace_edge_det_mul_sign P hc hstar x e hFassign hFG' hseg hr
  have hseg' : G ∩ F = segment ℝ p q := by rw [Set.inter_comm]; exact hseg
  have hsignY := contactFace_edge_det_mul_sign P hc hstar y e hGassign hFG'.symm hseg' hs
  have hpFG : p ∈ F ∩ G := hseg.symm ▸ left_mem_segment ℝ p q
  have hqFG : q ∈ F ∩ G := hseg.symm ▸ right_mem_segment ℝ p q
  have hprod := contactCoreFacets_edge_det_mul_neg P hc hstar hF hG hFG
    ⟨contactDart_fst_mem_core P e,hpFG⟩ ⟨contactDart_snd_mem_core P e,hqFG⟩ hpq hr hs
  rcases mul_neg_iff.mp hprod with ⟨hpos,hneg⟩ | ⟨hneg,hpos⟩
  · have hXpos : ∀ z ∈ contactFace P x, 0 < tripleDet p q z.val :=
      fun z hz => (mul_pos_iff_of_pos_left hpos).mp (hsignX.1 z hz)
    have hXweak : ∀ z ∈ closure (contactFace P x), 0 ≤ tripleDet p q z.val :=
      fun z hz => (mul_nonneg_iff_of_pos_left hpos).mp (hsignX.2 z hz)
    have hYneg : ∀ z ∈ contactFace P y, tripleDet p q z.val < 0 :=
      fun z hz => neg_of_mul_pos_right (hsignY.1 z hz) hneg.le
    have hYweak : ∀ z ∈ closure (contactFace P y), tripleDet p q z.val ≤ 0 :=
      fun z hz => nonpos_of_mul_nonneg_right (hsignY.2 z hz) hneg
    refine ⟨x,y,?_,hArcX,hArcY,hXpos,hXweak,hYneg,hYweak,hinc⟩
    intro heq
    exact lt_asymm (hXpos x.val (contactFace_self_mem P x))
      (hYneg x.val (heq ▸ contactFace_self_mem P x))
  · have hYpos : ∀ z ∈ contactFace P y, 0 < tripleDet p q z.val :=
      fun z hz => (mul_pos_iff_of_pos_left hpos).mp (hsignY.1 z hz)
    have hYweak : ∀ z ∈ closure (contactFace P y), 0 ≤ tripleDet p q z.val :=
      fun z hz => (mul_nonneg_iff_of_pos_left hpos).mp (hsignY.2 z hz)
    have hXneg : ∀ z ∈ contactFace P x, tripleDet p q z.val < 0 :=
      fun z hz => neg_of_mul_pos_right (hsignX.1 z hz) hneg.le
    have hXweak : ∀ z ∈ closure (contactFace P x), tripleDet p q z.val ≤ 0 :=
      fun z hz => nonpos_of_mul_nonneg_right (hsignX.2 z hz) hneg
    refine ⟨y,x,?_,hArcY,hArcX,hYpos,hYweak,hXneg,hXweak,?_⟩
    · intro heq
      exact lt_asymm (hYpos y.val (contactFace_self_mem P y))
        (hXneg y.val (heq ▸ contactFace_self_mem P y))
    · intro z hz hzp hzq w
      exact (hinc z hz hzp hzq w).trans or_comm

end LinePackings
