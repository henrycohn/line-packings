module

public import LinePackings.Geometry.Contact.ContactFaceSeedCones
public import LinePackings.Geometry.Convex.LinearFunctionalInterior
public import LinePackings.Geometry.Contact.ContactRidgeSeparation
public import LinePackings.Geometry.Contact.ContactFacetDeterminantSigns

/-! # Determinant calibration on an entire actual edge-adjacent face

The same original incident facets determine a separating plane for the
whole reachable block. A third original generator calibrates its sign;
the generator is not assumed to lie in the open face.
-/

public section

namespace LinePackings

theorem contactFace_edge_det_mul_sign {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (x : ContactFaceBase P) (e : ContactDart P)
    {F G : contactCoreFacets P} (hFx : F.val ∈ contactFaceFacets P x) (hFG : F ≠ G)
    (hseg : F.val ∩ G.val = segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd))
    {r : Space 3} (hr : r ∈ (contactCorePoints P ∩ F.val) \ {liftedPoint P.val e.fst,liftedPoint P.val e.snd}) :
    (∀ z ∈ contactFace P x,
      0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) r *
        tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∧
    ∀ z ∈ closure (contactFace P x),
      0 ≤ tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) r *
        tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val := by
  let p := liftedPoint P.val e.fst
  let q := liftedPoint P.val e.snd
  let R := {H : contactCoreFacets P | (facetComplementGraph P).Reachable F H}
  change F.val ∩ G.val = segment ℝ p q at hseg
  change r ∈ (contactCorePoints P ∩ F.val) \ {p,q} at hr
  have hpq : p ≠ q := contact_endpoints_ne P e
  have hpFG : p ∈ F.val ∩ G.val := hseg.symm ▸ left_mem_segment ℝ p q
  have hqFG : q ∈ F.val ∩ G.val := hseg.symm ▸ right_mem_segment ℝ p q
  have hnot : G ∉ R := not_facetComplement_reachable_of_contact_chord P hc hstar e F G hFG hseg
  have hconv : Convex ℝ (facetBlockCone P R) := (reachable_facetBlock_geometry P hc hstar F).1
  have hFsub : (PointedCone.hull ℝ F.val : Set (Space 3)) ⊆ facetBlockCone P R :=
    facet_cone_subset_facetBlockCone P (J := R) (F := F) SimpleGraph.Reachable.rfl
  obtain ⟨f,hf,hker,hweak,_⟩ := exists_facetBlock_separating_plane P hc hstar
    (J := R) (G := G) hconv hnot hpq
    (hFsub (PointedCone.subset_hull hpFG.1)) (hFsub (PointedCone.subset_hull hqFG.1)) hpFG.2 hqFG.2
  have hfp : f p = 0 := by
    have hp : p ∈ Submodule.span ℝ ({p,q} : Set (Space 3)) := Submodule.subset_span (Set.mem_insert p _)
    rw [← hker] at hp
    exact hp
  have hfq : f q = 0 := by
    have hq : q ∈ Submodule.span ℝ ({p,q} : Set (Space 3)) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton q))
    rw [← hker] at hq
    exact hq
  have hpcore : p ∈ contactCorePoints P := contactDart_fst_mem_core P e
  have hqcore : q ∈ contactCorePoints P := contactDart_snd_mem_core P e
  have hpr : p ≠ r := fun h => hr.2 (Or.inl h.symm)
  have hqr : q ≠ r := fun h => hr.2 (Or.inr h.symm)
  have hd := tripleDet_ne_zero_of_contactCoreFacet P hc hstar F.property
    ⟨hpcore,hpFG.1⟩ ⟨hqcore,hqFG.1⟩ hr.1 hpq hpr hqr
  have hfrne : f r ≠ 0 := by
    intro hzero
    have hrker : r ∈ LinearMap.ker f.toLinearMap := hzero
    rw [hker] at hrker
    exact hd (tripleDet_eq_zero_of_mem_span_pair hrker)
  have hfr : 0 < f r := lt_of_le_of_ne
    (hweak r (hFsub (PointedCone.subset_hull hr.1.2))) hfrne.symm
  obtain ⟨g,_,_,hface⟩ := contactCoreFacet_support P hc hstar F.property
  have hheight (z : Space 3) (hz : z ∈ F.val) : g z = 1 := by rw [hface] at hz; exact hz.2
  have hspan := span_unit_triple_of_common_height
    (norm_eq_one_of_mem_contactCorePoints P hpcore) (norm_eq_one_of_mem_contactCorePoints P hqcore)
    (norm_eq_one_of_mem_contactCorePoints P hr.1.1) hpq hpr hqr g
    (hheight p hpFG.1) (hheight q hqFG.1) (hheight r hr.1.2)
  have hscale (z : Space 3) : f r * (tripleDet p q r * tripleDet p q z) =
      (tripleDet p q r * tripleDet p q r) * f z := by
    have h := tripleDet_mul_eq_mul_of_span hspan f.toLinearMap hfp hfq z
    change f r * tripleDet p q z = tripleDet p q r * f z at h
    rw [mul_left_comm,mul_assoc,h]
  have hsections := contactFace_reachable_cone_sections P hc hstar x hFx
  change {z : UnitSphere (Space 3) | z.val ∈ facetBlockCone P R} = closure (contactFace P x) ∧
    {z : UnitSphere (Space 3) | z.val ∈ interior (facetBlockCone P R)} = contactFace P x at hsections
  constructor
  · intro z hz
    have hzint : z.val ∈ interior (facetBlockCone P R) := (Set.ext_iff.mp hsections.2 z).mpr hz
    change 0 < tripleDet p q r * tripleDet p q z.val
    apply (mul_pos_iff_of_pos_left hfr).mp
    rw [hscale]
    exact mul_pos (mul_self_pos.mpr hd) (linearFunctional_pos_on_interior f hf hweak hzint)
  · intro z hz
    have hzK : z.val ∈ facetBlockCone P R := (Set.ext_iff.mp hsections.1 z).mpr hz
    change 0 ≤ tripleDet p q r * tripleDet p q z.val
    apply (mul_nonneg_iff_of_pos_left hfr).mp
    rw [hscale]
    exact mul_nonneg (mul_self_nonneg _) (hweak z.val hzK)

end LinePackings
