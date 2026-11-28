module

public import LinePackings.Geometry.Contact.ContactTangentSectors
public import LinePackings.Geometry.Contact.ContactLocalRays
public import LinePackings.Geometry.Topology.OpenPartitionComponents
public import LinePackings.Geometry.Contact.ContactFaces
public import Mathlib.Analysis.Normed.Module.Connected

/-! # All actual local contact-complement sectors and their components

One complete tangent family and one positive radius work for every smaller
chart ball. The whole contact complement in that neighborhood is the disjoint
union of the nonempty open path-connected sectors. Their component identities
and closures restricted to the open chart neighborhood are exact.
-/

public section

namespace LinePackings

private theorem contactFace_inter_partition {N : ℕ} {ι : Type*} (P : LinePacking 3 N)
    (W : Set (UnitSphere (Space 3))) (S : ι → Set (UnitSphere (Space 3)))
    (hconn : ∀ i, IsPreconnected (S i))
    (hcover : W ∩ (sphereContactTrace P)ᶜ = ⋃ i, S i) (x : ContactFaceBase P) :
    contactFace P x ∩ W = ⋃ i ∈ {i | (S i ∩ contactFace P x).Nonempty}, S i := by
  have hsub (i : ι) : S i ⊆ W ∩ (sphereContactTrace P)ᶜ := by
    intro z hz
    rw [hcover]
    exact Set.mem_iUnion.mpr ⟨i,hz⟩
  ext z
  constructor
  · rintro ⟨hzC,hzW⟩
    have hzunion : z ∈ ⋃ i, S i := hcover ▸ ⟨hzW,contactFace_subset_complement P x hzC⟩
    obtain ⟨i,hzi⟩ := Set.mem_iUnion.mp hzunion
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⟨z,hzi,hzC⟩,hzi⟩⟩
  · intro hz
    obtain ⟨i,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hmeet,hzi⟩ := Set.mem_iUnion.mp hz
    obtain ⟨y,hyS,hyC⟩ := hmeet
    have hSi : S i ⊆ contactFace P x := by
      calc
        S i ⊆ connectedComponentIn (sphereContactTrace P)ᶜ y :=
          (hconn i).subset_connectedComponentIn hyS ((hsub i).trans Set.inter_subset_right)
        _ = contactFace P x := (connectedComponentIn_eq hyC).symm
    exact ⟨hSi hzi,(hsub i hzi).1⟩

theorem exists_local_contact_sector_components {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → sphereTangentPlane (liftedSpherePoint P u),
      Function.Injective v ∧ Set.range v = contactTangentDirections P u ∧
      (∀ i, ‖v i‖ = 1 ∧ v i ≠ v (finRotate n i) ∧
        LinearIndependent ℝ ![v i,v (finRotate n i)] ∧
        0 < Real.arccos (inner ℝ (v i) (v (finRotate n i))) ∧
        Real.arccos (inner ℝ (v i) (v (finRotate n i))) < Real.pi) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val ∧
        ∀ η : ℝ, 0 < η → η ≤ ε →
          let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
            ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
          let B := Metric.ball (0 : sphereTangentPlane (liftedSpherePoint P u)) η
          let W := m '' B
          let S := fun i => m '' (B ∩ positivePairSector (v i) (v (finRotate n i)))
          IsOpen W ∧ liftedSpherePoint P u ∈ W ∧
          (∀ i, IsOpen (S i) ∧ IsPathConnected (S i)) ∧
          (Pairwise fun i j => Disjoint (S i) (S j)) ∧
          W ∩ (sphereContactTrace P)ᶜ = (⋃ i, S i) ∧
          (∀ i, ∀ z ∈ S i, connectedComponentIn (W ∩ (sphereContactTrace P)ᶜ) z = S i) ∧
          (∀ i, W ∩ closure (S i) = m '' (B ∩
            (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
              Set (sphereTangentPlane (liftedSpherePoint P u))))) ∧
          (∀ i, liftedSpherePoint P u ∈ frontier (S i)) ∧
          ∀ x : ContactFaceBase P,
            contactFace P x ∩ W = ⋃ i ∈ {i | (S i ∩ contactFace P x).Nonempty}, S i := by
  obtain ⟨n,hn,v,hinj,hrange,hgeom,_,hdis,hcompl⟩ := exists_contactTangent_sector_partition P hc hstar u hu
  obtain ⟨ε,hε,hεL,htrace⟩ := exists_contact_vertex_ray_neighborhood P hc u
  refine ⟨n,hn,v,hinj,hrange,hgeom,ε,hε,hεL,?_⟩
  intro η hη hηε
  dsimp only
  let p := liftedSpherePoint P u
  let m : sphereTangentPlane p → UnitSphere (Space 3) := fun w => ((gnomonicDisplacementHomeomorph p).symm w).val
  let B := Metric.ball (0 : sphereTangentPlane p) η
  let W := m '' B
  let S (i : Fin n) := m '' (B ∩ positivePairSector (v i) (v (finRotate n i)))
  have hm : Topology.IsOpenEmbedding m := isOpenEmbedding_gnomonicTangentNormalization p
  have hdim : Module.finrank ℝ (sphereTangentPlane p) = 2 := finrank_sphereTangentPlane p
  have hW : IsOpen W := hm.isOpenMap _ Metric.isOpen_ball
  have hzeroB : (0 : sphereTangentPlane p) ∈ B := by
    simpa only [B,Metric.mem_ball,dist_self] using hη
  have hm0 : m 0 = p := by
    change ((gnomonicDisplacementHomeomorph p).symm 0).val = p
    rw [gnomonicDisplacementHomeomorph_symm_zero]
  have hpW : p ∈ W := ⟨0,hzeroB,hm0⟩
  have hSopen (i : Fin n) : IsOpen (S i) := hm.isOpenMap _
    (Metric.isOpen_ball.inter (isOpen_positivePairSector hdim (hgeom i).2.2.1))
  have hSpath (i : Fin n) : IsPathConnected (S i) := by
    have hconv : Convex ℝ (B ∩ positivePairSector (v i) (v (finRotate n i))) :=
      (convex_ball (0 : sphereTangentPlane p) η).inter (convex_positivePairSector _ _)
    exact (hconv.isPathConnected (ball_inter_positivePairSector_nonempty _ _ hη)).image' hm.continuous.continuousOn
  have hSdis : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    exact (Set.disjoint_image_iff hm.injective).mpr
      ((hdis hij).mono Set.inter_subset_right Set.inter_subset_right)
  have hcover : W ∩ (sphereContactTrace P)ᶜ = ⋃ i, S i := by
    ext z
    constructor
    · rintro ⟨⟨w,hwB,rfl⟩,hwtrace⟩
      have hwnorm : ‖w‖ < η := by simpa only [B,Metric.mem_ball,dist_zero_right] using hwB
      have hwRay : w ∈ (nonnegativeRayUnion (contactTangentDirections P u))ᶜ :=
        fun h => hwtrace ((htrace η hη hηε w hwnorm).mpr h)
      rw [hcompl] at hwRay
      obtain ⟨i,hwi⟩ := Set.mem_iUnion.mp hwRay
      exact Set.mem_iUnion.mpr ⟨i,w,⟨hwB,hwi⟩,rfl⟩
    · intro hz
      obtain ⟨i,hzi⟩ := Set.mem_iUnion.mp hz
      obtain ⟨w,⟨hwB,hwi⟩,rfl⟩ := hzi
      have hwnorm : ‖w‖ < η := by simpa only [B,Metric.mem_ball,dist_zero_right] using hwB
      have hwRay : w ∈ (nonnegativeRayUnion (contactTangentDirections P u))ᶜ :=
        hcompl.symm ▸ Set.mem_iUnion.mpr ⟨i,hwi⟩
      exact ⟨⟨w,hwB,rfl⟩,fun hztrace => hwRay ((htrace η hη hηε w hwnorm).mp hztrace)⟩
  have hgerm (i : Fin n) : W ∩ closure (S i) = m '' (B ∩
      (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)) : Set (sphereTangentPlane p))) := by
    have hpre : m ⁻¹' closure (S i) = closure (B ∩ positivePairSector (v i) (v (finRotate n i))) := by
      have h := hm.isOpenMap.preimage_closure_eq_closure_preimage hm.continuous (S i)
      change m ⁻¹' closure (S i) = closure (m ⁻¹' (m '' (B ∩ positivePairSector (v i) (v (finRotate n i))))) at h
      rwa [Set.preimage_image_eq _ hm.injective] at h
    have hlocal := ball_inter_closure_positivePairSector hdim (hgeom i).2.2.1 η
    change B ∩ closure (B ∩ positivePairSector (v i) (v (finRotate n i))) = B ∩
      (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)) : Set (sphereTangentPlane p)) at hlocal
    ext z
    constructor
    · rintro ⟨⟨w,hwB,rfl⟩,hwcl⟩
      have hwpre : w ∈ m ⁻¹' closure (S i) := hwcl
      have hwsource := hpre ▸ hwpre
      exact ⟨w,hlocal ▸ ⟨hwB,hwsource⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      have hwb := hw.1
      have hwlocal := hlocal.symm ▸ hw
      have hwpre : w ∈ m ⁻¹' closure (S i) := hpre.symm ▸ hwlocal.2
      exact ⟨⟨w,hwb,rfl⟩,hwpre⟩
  have hpfront (i : Fin n) : p ∈ frontier (S i) := by
    have hpcl : p ∈ W ∩ closure (S i) := by
      rw [hgerm]
      exact ⟨0,⟨hzeroB,(PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p))).zero_mem⟩,hm0⟩
    refine ⟨hpcl.2,?_⟩
    intro hpint
    have hpcomp : p ∈ W ∩ (sphereContactTrace P)ᶜ :=
      hcover.symm ▸ Set.mem_iUnion.mpr ⟨i,interior_subset hpint⟩
    exact hpcomp.2 ((liftedSpherePoint_mem_trace_iff P u).mpr hu)
  refine ⟨hW,hpW,(fun i => ⟨hSopen i,hSpath i⟩),hSdis,hcover,?_,hgerm,hpfront,?_⟩
  · intro i z hz
    have h := connectedComponentIn_iUnion_of_isOpen_pairwise_disjoint S hSopen hSdis
      (fun j => (hSpath j).isConnected.isPreconnected) i hz
    rwa [← hcover] at h
  · exact contactFace_inter_partition P W S (fun i => (hSpath i).isConnected.isPreconnected) hcover

end LinePackings
