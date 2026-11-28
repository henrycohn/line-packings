module

public import LinePackings.Geometry.Convex.FacetBlockTopology
public import LinePackings.Geometry.Convex.ConeSectionLocalPatches
public import LinePackings.Geometry.Convex.FacetPairLocalSectors

/-! # Actual local sectors for a convex block and one original facet

The old literal block supplies convexity and interior trace avoidance as
induction inputs. Its regular local patches are produced structurally. An
original member supplies the shared noncontact arc, so the same actual
local sector captures both complete germs and excludes the endpoint.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem exists_facetBlock_local_sector_at_vertex {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support)
    {J : Set (contactCoreFacets P)} (hconv : Convex ℝ (facetBlockCone P J))
    (htrace : interior (facetBlockSphere P J) ⊆ (sphereContactTrace P)ᶜ)
    {F G : contactCoreFacets P} (hF : F ∈ J)
    (q : UnitSphere (Space 3)) (hq : q.val ∈ contactCorePoints P)
    (hpF : liftedPoint P.val u ∈ F.val) (hqF : q.val ∈ F.val)
    (hpG : liftedPoint P.val u ∈ G.val) (hqG : q.val ∈ G.val)
    (hpq : liftedPoint P.val u ≠ q.val) (hnot : inner ℝ (liftedPoint P.val u) q.val ≠ coherence P.val) :
    ∃ e f : OutgoingContactDart P u, e ≠ f ∧
      -1 < inner ℝ (contactTangent P e.val) (contactTangent P f.val) ∧
      liftedSpherePoint P u ∉ interior
        (facetBlockSphere P J ∪ {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ∧
      ∀ᶠ z : OpenHemisphere (liftedSpherePoint P u) in 𝓝 (contactVertexPole P u),
        z.val.val ∈ facetBlockCone P J ∪ (PointedCone.hull ℝ G.val : Set (Space 3)) →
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
  let QF := facetBlockSphere P J
  let QG := {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}
  let A := interior QF ∩ W
  let D := interior QG ∩ W
  change IsOpen W at hW
  change p ∈ W at hpW
  change (∀ i, IsOpen (S i) ∧ IsPathConnected (S i)) at hS
  change (Pairwise fun i j => Disjoint (S i) (S j)) at hdis
  change W ∩ (sphereContactTrace P)ᶜ = ⋃ i, S i at hcover
  change (∀ i, W ∩ closure (S i) = m '' (B ∩
    (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)) : Set (sphereTangentPlane p)))) at hgerm
  have hpimgF : p ∈ QF := normalize_facet_subset_facetBlockSphere P hF
    ⟨p.val,hpF,NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm p)⟩
  have hpimgG : p.val ∈ NormedSpace.normalize '' G.val :=
    ⟨p.val,hpG,NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm p)⟩
  let C := PointedCone.hull ℝ (facetBlockCone P J)
  have hCset : (C : Set (Space 3)) = facetBlockCone P J := coneHull_facetBlockCone P ⟨F,hF⟩ hconv
  have hCsection : {z : UnitSphere (Space 3) | z.val ∈ C} = QF := by
    change (Subtype.val : UnitSphere (Space 3) → Space 3) ⁻¹' (C : Set (Space 3)) = QF
    rw [hCset]
    exact facetBlockCone_unit_section P J
  have hregC : closure (interior {z : UnitSphere (Space 3) | z.val ∈ C}) =
      {z : UnitSphere (Space 3) | z.val ∈ C} := by
    rw [hCsection]
    exact closure_interior_facetBlockSphere P hc hstar J
  have hpC : p.val ∈ C := (Set.ext_iff.mp hCsection p).mpr hpimgF
  have hpatchF := cone_section_local_patch C hregC p hpC hη
  dsimp only at hpatchF
  rw [hCsection] at hpatchF
  have hpatchG := contactCoreFacet_local_patch P hc hstar G.property p hpimgG hη
  change A.Nonempty ∧ IsPathConnected A ∧ W ∩ closure A = W ∩ QF at hpatchF
  change D.Nonempty ∧ IsPathConnected D ∧ W ∩ closure D = W ∩ QG at hpatchG
  have hp : p.val ∈ contactCorePoints P := ⟨u,hu,rfl⟩
  obtain ⟨z,hzW,_,hzF0,hzG,hzcomp,_,_⟩ := exists_shared_noncontact_arc_point_in_nhds P hc hstar F.property G.property
    p q hp hq hpF hqF hpG hqG hpq hnot (hW.mem_nhds hpW)
  have hzF : z ∈ QF := normalize_facet_subset_facetBlockSphere P hF hzF0
  have hzA : z ∈ closure A := ((hpatchF.2.2).symm ▸ (show z ∈ W ∩ QF from ⟨hzW,hzF⟩)).2
  have hzD : z ∈ closure D := ((hpatchG.2.2).symm ▸ (show z ∈ W ∩ QG from ⟨hzW,hzG⟩)).2
  have hAsub : A ⊆ W ∩ (sphereContactTrace P)ᶜ := by
    rintro y ⟨hyF,hyW⟩
    exact ⟨hyW,htrace hyF⟩
  have hDsub : D ⊆ W ∩ (sphereContactTrace P)ᶜ := by
    rintro y ⟨hyG,hyW⟩
    exact ⟨hyW,interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar G.property hyG⟩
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
    · have hsection : {z : UnitSphere (Space 3) | z.val ∈ facetBlockCone P J} = QF :=
        facetBlockCone_unit_section P J
      exact Or.inl ((Set.ext_iff.mp hsection y.val).mp hyF)
    · have hsection : {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ G.val} = QG :=
        contactCoreFacet_cone_unit_section P G.property
      exact Or.inr ((Set.ext_iff.mp hsection y.val).mp hyG)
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
