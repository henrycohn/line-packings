module

public import LinePackings.Geometry.Convex.FacetLocalPatches
public import LinePackings.Geometry.NoncontactArcNeighborhoods
public import LinePackings.Geometry.Topology.OpenPartitionCapture
public import LinePackings.Geometry.Contact.LocalContactSectors
public import LinePackings.Geometry.Contact.ContactFacetFaceInclusion

/-! # One actual local contact sector contains both whole incident facets

The shared noncontact arc supplies a point off the trace in an arbitrarily
small endpoint neighborhood. The two actual connected interior patches are
captured by one local sector. Their full local closures then give the exact
eventual whole-cone containment required by the cone-gluing theorem.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem exists_facetPair_local_sector_at_vertex {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (q : UnitSphere (Space 3)) (hq : q.val ∈ contactCorePoints P)
    (hpF : liftedPoint P.val u ∈ F) (hqF : q.val ∈ F)
    (hpG : liftedPoint P.val u ∈ G) (hqG : q.val ∈ G)
    (hpq : liftedPoint P.val u ≠ q.val) (hnot : inner ℝ (liftedPoint P.val u) q.val ≠ coherence P.val) :
    ∃ e f : OutgoingContactDart P u, e ≠ f ∧
      -1 < inner ℝ (contactTangent P e.val) (contactTangent P f.val) ∧
      liftedSpherePoint P u ∉ interior
        ({z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ∪
          {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G}) ∧
      ∀ᶠ z : OpenHemisphere (liftedSpherePoint P u) in 𝓝 (contactVertexPole P u),
        z.val.val ∈ (PointedCone.hull ℝ F : Set (Space 3)) ∪ (PointedCone.hull ℝ G : Set (Space 3)) →
          (gnomonicProjection (liftedSpherePoint P u) z).val-liftedPoint P.val u ∈
            PointedCone.hull ℝ ({contactTangent P e.val,contactTangent P f.val} : Set (Space 3)) := by
  obtain ⟨n,_,v,_,hrange,hgeom,ε,hε,_,hmodel⟩ := exists_local_contact_sector_components P hc hstar u hu
  let η := ε/2
  have hη : 0 < η := half_pos hε
  have hηε : η ≤ ε := (half_lt_self hε).le
  obtain ⟨hW,hpW,hS,hdis,hcover,_,hgerm,_,_⟩ := hmodel η hη hηε
  let p := liftedSpherePoint P u
  let m : sphereTangentPlane p → UnitSphere (Space 3) := fun w => ((gnomonicDisplacementHomeomorph p).symm w).val
  let B := Metric.ball (0 : sphereTangentPlane p) η
  let W := m '' B
  let S (i : Fin n) := m '' (B ∩ positivePairSector (v i) (v (finRotate n i)))
  let QF := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}
  let QG := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G}
  let A := interior QF ∩ W
  let D := interior QG ∩ W
  change IsOpen W at hW
  change p ∈ W at hpW
  change (∀ i, IsOpen (S i) ∧ IsPathConnected (S i)) at hS
  change (Pairwise fun i j => Disjoint (S i) (S j)) at hdis
  change W ∩ (sphereContactTrace P)ᶜ = ⋃ i, S i at hcover
  change (∀ i, W ∩ closure (S i) = m '' (B ∩
    (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)) : Set (sphereTangentPlane p)))) at hgerm
  have hpimgF : p.val ∈ NormedSpace.normalize '' F :=
    ⟨p.val,hpF,NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm p)⟩
  have hpimgG : p.val ∈ NormedSpace.normalize '' G :=
    ⟨p.val,hpG,NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm p)⟩
  have hpatchF := contactCoreFacet_local_patch P hc hstar hF p hpimgF hη
  have hpatchG := contactCoreFacet_local_patch P hc hstar hG p hpimgG hη
  change A.Nonempty ∧ IsPathConnected A ∧ W ∩ closure A = W ∩ QF at hpatchF
  change D.Nonempty ∧ IsPathConnected D ∧ W ∩ closure D = W ∩ QG at hpatchG
  have hp : p.val ∈ contactCorePoints P := ⟨u,hu,rfl⟩
  obtain ⟨z,hzW,_,hzF,hzG,hzcomp,_,_⟩ := exists_shared_noncontact_arc_point_in_nhds P hc hstar hF hG
    p q hp hq hpF hqF hpG hqG hpq hnot (hW.mem_nhds hpW)
  have hzA : z ∈ closure A := ((hpatchF.2.2).symm ▸ (show z ∈ W ∩ QF from ⟨hzW,hzF⟩)).2
  have hzD : z ∈ closure D := ((hpatchG.2.2).symm ▸ (show z ∈ W ∩ QG from ⟨hzW,hzG⟩)).2
  have hAsub : A ⊆ W ∩ (sphereContactTrace P)ᶜ := by
    rintro y ⟨hyF,hyW⟩
    exact ⟨hyW,interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar hF hyF⟩
  have hDsub : D ⊆ W ∩ (sphereContactTrace P)ᶜ := by
    rintro y ⟨hyG,hyW⟩
    exact ⟨hyW,interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar hG hyG⟩
  obtain ⟨i,hAi,hDi⟩ := exists_common_open_partition_cell S (fun j => (hS j).1) hdis hcover
    hpatchF.2.1.isConnected.isPreconnected hpatchG.2.1.isConnected.isPreconnected hAsub hDsub
    ⟨hzW,hzcomp⟩ hzA hzD
  have hfull : W ∩ (QF ∪ QG) ⊆ m '' (B ∩
      (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)) : Set (sphereTangentPlane p))) := by
    rintro y ⟨hyW,hy⟩
    have hycl : y ∈ closure (S i) := by
      rcases hy with hyF | hyG
      · have hyA : y ∈ closure A := ((hpatchF.2.2).symm ▸ (show y ∈ W ∩ QF from ⟨hyW,hyF⟩)).2
        exact closure_mono hAi hyA
      · have hyD : y ∈ closure D := ((hpatchG.2.2).symm ▸ (show y ∈ W ∩ QG from ⟨hyW,hyG⟩)).2
        exact closure_mono hDi hyD
    exact (hgerm i) ▸ ⟨hyW,hycl⟩
  have hm : Topology.IsOpenEmbedding m := isOpenEmbedding_gnomonicTangentNormalization p
  have hm0 : m 0 = p := by
    change ((gnomonicDisplacementHomeomorph p).symm 0).val = p
    rw [gnomonicDisplacementHomeomorph_symm_zero]
  have hzeroB : (0 : sphereTangentPlane p) ∈ B := by
    simpa only [B,Metric.mem_ball,dist_self] using hη
  have hpnot : p ∉ interior (QF ∪ QG) := by
    intro hpint
    have hopen : IsOpen (B ∩ m ⁻¹' interior (QF ∪ QG)) :=
      Metric.isOpen_ball.inter (isOpen_interior.preimage hm.continuous)
    have hzero : (0 : sphereTangentPlane p) ∈ B ∩ m ⁻¹' interior (QF ∪ QG) :=
      ⟨hzeroB,by change m 0 ∈ interior (QF ∪ QG); rw [hm0]; exact hpint⟩
    have hsub : B ∩ m ⁻¹' interior (QF ∪ QG) ⊆
        (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)) : Set (sphereTangentPlane p)) := by
      rintro w ⟨hwB,hwint⟩
      obtain ⟨w',⟨_,hwcone⟩,hww⟩ := hfull ⟨⟨w,hwB,rfl⟩,interior_subset hwint⟩
      exact (hm.injective hww) ▸ hwcone
    have hzeroInt := interior_maximal hsub hopen hzero
    rw [interior_coneHull_pair (finrank_sphereTangentPlane p) (hgeom i).2.2.1] at hzeroInt
    exact zero_not_mem_positivePairSector (finrank_sphereTangentPlane p) (hgeom i).2.2.1 hzeroInt
  have hvi : v i ∈ contactTangentDirections P u := hrange ▸ Set.mem_range_self i
  have hvnext : v (finRotate n i) ∈ contactTangentDirections P u := hrange ▸ Set.mem_range_self _
  obtain ⟨e,he⟩ := hvi
  obtain ⟨f,hf⟩ := hvnext
  have hef : e ≠ f := by
    intro h
    exact (hgeom i).2.1 (he.symm.trans ((congrArg (outgoingContactTangent P u) h).trans hf))
  have hlo : -1 < inner ℝ (contactTangent P e.val) (contactTangent P f.val) := by
    have h := Real.arccos_lt_pi.mp (hgeom i).2.2.2.2
    rw [← he,← hf] at h
    exact h
  refine ⟨e,f,hef,hlo,hpnot,?_⟩
  have hnear : ∀ᶠ z : OpenHemisphere p in 𝓝 (contactVertexPole P u), z.val ∈ W :=
    (continuous_subtype_val.continuousAt (x := contactVertexPole P u)).eventually (hW.mem_nhds hpW)
  filter_upwards [hnear] with y hyW
  intro hycone
  have hyQ : y.val ∈ QF ∪ QG := by
    rcases hycone with hyF | hyG
    · have h : y.val ∈ {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ F} := hyF
      have hsection : {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ F} = QF :=
        contactCoreFacet_cone_unit_section P hF
      exact Or.inl (hsection ▸ h)
    · have h : y.val ∈ {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ G} := hyG
      have hsection : {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ G} = QG :=
        contactCoreFacet_cone_unit_section P hG
      exact Or.inr (hsection ▸ h)
  obtain ⟨w,⟨_,hwcone⟩,hwy⟩ := hfull ⟨hyW,hyQ⟩
  have hhemi : (gnomonicDisplacementHomeomorph p).symm w = y := Subtype.ext hwy
  have hwchart : w = gnomonicDisplacementHomeomorph p y := by
    have h := congrArg (gnomonicDisplacementHomeomorph p) hhemi
    rwa [(gnomonicDisplacementHomeomorph p).apply_symm_apply] at h
  have himage : (sphereTangentPlane p).subtype ''
      (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)) : Set (sphereTangentPlane p)) =
      (PointedCone.hull ℝ ({(v i).val,(v (finRotate n i)).val} : Set (Space 3)) : Set (Space 3)) :=
    image_coneHull_pair (sphereTangentPlane p).subtype _ _
  have hwraw : w.val ∈ (PointedCone.hull ℝ ({(v i).val,(v (finRotate n i)).val} : Set (Space 3)) : Set (Space 3)) :=
    himage ▸ ⟨w,hwcone,rfl⟩
  have hve : (v i).val = contactTangent P e.val := (congrArg Subtype.val he).symm
  have hvf : (v (finRotate n i)).val = contactTangent P f.val := (congrArg Subtype.val hf).symm
  rw [hve,hvf,hwchart] at hwraw
  exact hwraw

end LinePackings
