module

public import LinePackings.Geometry.Contact.LocalContactSectors
public import LinePackings.Geometry.Contact.ContactFaceLocalPatches
public import LinePackings.Geometry.Topology.OpenPartitionUnions
public import LinePackings.Geometry.PairSectorBoundary

/-! # Each actual incident face occupies one uniform vertex sector

One complete outgoing tangent family and radius work simultaneously for
all faces. Each incident face has a unique sector index that works at every
smaller positive radius, with exact whole closure and two-ray frontier germs.
-/

public section

namespace LinePackings

theorem exists_contact_vertex_face_sector_model {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → sphereTangentPlane (liftedSpherePoint P u),
      Function.Injective v ∧ Set.range v = contactTangentDirections P u ∧
      (∀ i, ‖v i‖ = 1 ∧ v i ≠ v (finRotate n i) ∧
        LinearIndependent ℝ ![v i,v (finRotate n i)] ∧
        0 < Real.arccos (inner ℝ (v i) (v (finRotate n i))) ∧
        Real.arccos (inner ℝ (v i) (v (finRotate n i))) < Real.pi) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val ∧
        (∀ η : ℝ, 0 < η → η ≤ ε →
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
            contactFace P x ∩ W = ⋃ i ∈ {i | (S i ∩ contactFace P x).Nonempty}, S i) ∧
        ∀ x : ContactFaceBase P, liftedSpherePoint P u ∈ frontier (contactFace P x) →
          ∃! i : Fin n, ∀ η : ℝ, 0 < η → η ≤ ε →
            let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
              ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
            let B := Metric.ball (0 : sphereTangentPlane (liftedSpherePoint P u)) η
            let W := m '' B
            let H := (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
              Set (sphereTangentPlane (liftedSpherePoint P u)))
            contactFace P x ∩ W = m '' (B ∩ positivePairSector (v i) (v (finRotate n i))) ∧
              W ∩ closure (contactFace P x) = m '' (B ∩ H) ∧
              W ∩ frontier (contactFace P x) = m '' (B ∩
                nonnegativeRayUnion ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u)))) := by
  obtain ⟨n,hn,v,hinj,hrange,hgeom,ε,hε,hεL,hmodel⟩ :=
    exists_local_contact_sector_components P hc hstar u hu
  refine ⟨n,hn,v,hinj,hrange,hgeom,ε,hε,hεL,hmodel,?_⟩
  let p := liftedSpherePoint P u
  let m : sphereTangentPlane p → UnitSphere (Space 3) := fun w => ((gnomonicDisplacementHomeomorph p).symm w).val
  let B (η : ℝ) := Metric.ball (0 : sphereTangentPlane p) η
  let W (η : ℝ) := m '' B η
  let S (η : ℝ) (i : Fin n) := m '' (B η ∩ positivePairSector (v i) (v (finRotate n i)))
  have hm : Topology.IsOpenEmbedding m := isOpenEmbedding_gnomonicTangentNormalization p
  obtain ⟨_,_,hSε,hdisε,_,_,_,_,hlabelsε⟩ := hmodel ε hε le_rfl
  change (∀ i, IsOpen (S ε i) ∧ IsPathConnected (S ε i)) at hSε
  change (Pairwise fun i j => Disjoint (S ε i) (S ε j)) at hdisε
  intro x hx
  let C := contactFace P x
  have hpcl : p ∈ closure C := hx.1
  have hpatchε := contactFace_local_patch P hc hstar x p hpcl hε
  change (C ∩ W ε).Nonempty ∧ IsPathConnected (C ∩ W ε) ∧
    W ε ∩ closure (C ∩ W ε) = W ε ∩ closure C at hpatchε
  have hlabels := hlabelsε x
  change C ∩ W ε = ⋃ i ∈ {i | (S ε i ∩ C).Nonempty}, S ε i at hlabels
  obtain ⟨i,hi,hunique⟩ := existsUnique_open_partition_cell_of_union (S ε)
    (fun j => (hSε j).1) hdisε hlabels hpatchε.1 hpatchε.2.1.isConnected.isPreconnected
  have heq (η : ℝ) (hηε : η ≤ ε) : C ∩ W η = S η i := by
    ext z
    constructor
    · rintro ⟨hzC,w,hwB,rfl⟩
      have hwBε : w ∈ B ε := Metric.ball_subset_ball hηε hwB
      have hzS : m w ∈ S ε i := (Set.ext_iff.mp hi (m w)).mp ⟨hzC,w,hwBε,rfl⟩
      obtain ⟨w',⟨_,hwO⟩,hww⟩ := hzS
      exact ⟨w,⟨hwB,(hm.injective hww) ▸ hwO⟩,rfl⟩
    · rintro ⟨w,⟨hwB,hwO⟩,rfl⟩
      have hzS : m w ∈ S ε i := ⟨w,⟨Metric.ball_subset_ball hηε hwB,hwO⟩,rfl⟩
      exact ⟨((Set.ext_iff.mp hi (m w)).mpr hzS).1,w,hwB,rfl⟩
  refine ⟨i,?_,?_⟩
  · intro η hη hηε
    dsimp only
    let H := (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)) : Set (sphereTangentPlane p))
    let O := positivePairSector (v i) (v (finRotate n i))
    let R := nonnegativeRayUnion ({v i,v (finRotate n i)} : Set (sphereTangentPlane p))
    change (C ∩ W η = S η i) ∧ (W η ∩ closure C = m '' (B η ∩ H)) ∧
      W η ∩ frontier C = m '' (B η ∩ R)
    obtain ⟨_,_,_,_,_,_,hgerm,_,_⟩ := hmodel η hη hηε
    have hpatch := contactFace_local_patch P hc hstar x p hpcl hη
    change (C ∩ W η).Nonempty ∧ IsPathConnected (C ∩ W η) ∧
      W η ∩ closure (C ∩ W η) = W η ∩ closure C at hpatch
    have hcl : W η ∩ closure C = m '' (B η ∩ H) := by
      calc
        W η ∩ closure C = W η ∩ closure (C ∩ W η) := hpatch.2.2.symm
        _ = W η ∩ closure (S η i) := by rw [heq η hηε]
        _ = m '' (B η ∩ H) := hgerm i
    have hdiff : H \ O = R := coneHull_pair_sdiff_positivePairSector (hgeom i).2.2.1
    refine ⟨heq η hηε,hcl,?_⟩
    ext z
    constructor
    · rintro ⟨hzW,hzfr⟩
      obtain ⟨w,⟨hwB,hwH⟩,rfl⟩ := (Set.ext_iff.mp hcl z).mp ⟨hzW,hzfr.1⟩
      have hwR : w ∈ R := by
        apply (Set.ext_iff.mp hdiff w).mp
        refine ⟨hwH,?_⟩
        intro hwO
        have hzS : m w ∈ S η i := ⟨w,⟨hwB,hwO⟩,rfl⟩
        have hzC : m w ∈ C := ((Set.ext_iff.mp (heq η hηε) (m w)).mpr hzS).1
        apply hzfr.2
        rw [(isOpen_contactFace P x).interior_eq]
        exact hzC
      exact ⟨w,⟨hwB,hwR⟩,rfl⟩
    · rintro ⟨w,⟨hwB,hwR⟩,rfl⟩
      have hwHO : w ∈ H \ O := (Set.ext_iff.mp hdiff w).mpr hwR
      have hzcl : m w ∈ W η ∩ closure C :=
        (Set.ext_iff.mp hcl (m w)).mpr ⟨w,⟨hwB,hwHO.1⟩,rfl⟩
      refine ⟨hzcl.1,hzcl.2,?_⟩
      intro hzint
      have hzC : m w ∈ C := interior_subset hzint
      have hzS : m w ∈ S η i := (Set.ext_iff.mp (heq η hηε) (m w)).mp ⟨hzC,hzcl.1⟩
      obtain ⟨w',⟨_,hwO⟩,hww⟩ := hzS
      exact hwHO.2 ((hm.injective hww) ▸ hwO)
  · intro j hj
    have hjeq := (hj ε hε le_rfl).1
    exact hunique j hjeq

end LinePackings
