module

public import LinePackings.Geometry.Contact.ContactFaceExposure
public import LinePackings.Geometry.Contact.ContactFaceSideMap
import Mathlib.Tactic.NormNum

/-! # Incident actual faces inside arbitrary open trace-boundary regions

Only the actual face needs to be connected. The region may have several
components, as happens for the outside of a remaining disk.
-/

public section

namespace LinePackings

theorem contactFace_subset_open_trace_region {N : ℕ} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S)
    (htrace : frontier S ⊆ sphereContactTrace P) (x : ContactFaceBase P) (hx : x.val ∈ S) :
    contactFace P x ⊆ S ∧ closure (contactFace P x) ⊆ closure S := by
  have hAvoid : contactFace P x ⊆ (frontier S)ᶜ := by
    intro z hz hzF
    exact contactFace_subset_complement P x hz (htrace hzF)
  have hCover : contactFace P x ⊆ S ∪ (closure S)ᶜ := by
    simpa only [compl_frontier_eq_union_interior,ho.interior_eq,interior_compl] using hAvoid
  have hDisjoint : Disjoint S (closure S)ᶜ := Set.disjoint_left.mpr
    (fun _ hs hout => hout (subset_closure hs))
  have hSub := (isConnected_contactFace P x).isPreconnected.subset_left_of_subset_union
    ho isClosed_closure.isOpen_compl hDisjoint hCover ⟨x.val,contactFace_self_mem P x,hx⟩
  exact ⟨hSub,closure_mono hSub⟩

theorem exists_inside_contactFace_closure_of_open {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S)
    (htrace : frontier S ⊆ sphereContactTrace P) {z : UnitSphere (Space 3)} (hz : z ∈ closure S) :
    ∃ x : ContactFaceBase P, x.val ∈ S ∧ contactFace P x ⊆ S ∧
      closure (contactFace P x) ⊆ closure S ∧ z ∈ closure (contactFace P x) := by
  let I : Set (Set (UnitSphere (Space 3))) := {C | C ∈ Set.range (contactFace P) ∧ C ⊆ S}
  let K : Set (UnitSphere (Space 3)) := ⋃ C ∈ I, closure C
  have hI : I.Finite := (finite_range_contactFace P hc hstar).subset (fun _ h => h.1)
  have hKclosed : IsClosed K := hI.isClosed_biUnion (fun _ _ => isClosed_closure)
  have hBase : S ∩ (sphereContactTrace P)ᶜ ⊆ K := by
    rintro w ⟨hwS,hwTrace⟩
    let x : ContactFaceBase P := ⟨w,hwTrace⟩
    have hSub := (contactFace_subset_open_trace_region P S ho htrace x hwS).1
    exact Set.mem_iUnion.mpr ⟨contactFace P x,Set.mem_iUnion.mpr
      ⟨⟨⟨x,rfl⟩,hSub⟩,subset_closure (contactFace_self_mem P x)⟩⟩
  have hSK : S ⊆ K := ((dense_contactComplement P).open_subset_closure_inter ho).trans
    (closure_minimal hBase hKclosed)
  have hclSK : closure S ⊆ K := closure_minimal hSK hKclosed
  obtain ⟨C,hzC⟩ := Set.mem_iUnion.mp (hclSK hz)
  obtain ⟨hCI,hzC⟩ := Set.mem_iUnion.mp hzC
  obtain ⟨x,rfl⟩ := hCI.1
  exact ⟨x,hCI.2 (contactFace_self_mem P x),hCI.2,closure_mono hCI.2,hzC⟩

theorem exists_inside_contactFace_at_boundary_edge_of_open {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S)
    (htrace : frontier S ⊆ sphereContactTrace P) (e : ContactDart P)
    (he : sphereContactArc P e ⊆ frontier S) :
    ∃ x : ContactFaceBase P, x.val ∈ S ∧ contactFace P x ⊆ S ∧
      closure (contactFace P x) ⊆ closure S ∧ sphereContactArc P e ⊆ frontier (contactFace P x) := by
  let t : unitInterval := ⟨1/2,by norm_num⟩
  have ht0 : t ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  have ht1 : t ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  let z := contactArcParam P e t
  have hzp : z.val ≠ liftedPoint P.val e.fst := by
    intro h
    have hz : contactArcParam P e t = liftedSpherePoint P e.fst := Subtype.ext h
    exact ht0 (contactArcParam_injective P e (hz.trans (contactArcParam_zero P e).symm))
  have hzq : z.val ≠ liftedPoint P.val e.snd := by
    intro h
    have hz : contactArcParam P e t = liftedSpherePoint P e.snd := Subtype.ext h
    exact ht1 (contactArcParam_injective P e (hz.trans (contactArcParam_one P e).symm))
  obtain ⟨x,hx,hSub,hCl,hzx⟩ := exists_inside_contactFace_closure_of_open P hc hstar S ho htrace
    (frontier_subset_closure (he (contactArcParam_mem P e t)))
  exact ⟨x,hx,hSub,hCl,sphereContactArc_subset_frontier_of_nonendpoint_mem_closure
    P hc hstar x e (contactArcParam_mem P e t) hzp hzq hzx⟩

theorem contact_edge_not_on_three_disjoint_open_frontiers {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S T U : Set (UnitSphere (Space 3))) (hS : IsOpen S) (hT : IsOpen T) (hU : IsOpen U)
    (hTraceS : frontier S ⊆ sphereContactTrace P) (hTraceT : frontier T ⊆ sphereContactTrace P)
    (hTraceU : frontier U ⊆ sphereContactTrace P)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (e : ContactDart P) (heS : sphereContactArc P e ⊆ frontier S)
    (heT : sphereContactArc P e ⊆ frontier T) (heU : sphereContactArc P e ⊆ frontier U) : False := by
  obtain ⟨x,_hx,hx,_hClX,hArcX⟩ := exists_inside_contactFace_at_boundary_edge_of_open P hc hstar S hS hTraceS e heS
  obtain ⟨y,_hy,hy,_hClY,hArcY⟩ := exists_inside_contactFace_at_boundary_edge_of_open P hc hstar T hT hTraceT e heT
  obtain ⟨z,_hz,hz,_hClZ,hArcZ⟩ := exists_inside_contactFace_at_boundary_edge_of_open P hc hstar U hU hTraceU e heU
  have hxy : contactFace P x ≠ contactFace P y := by
    intro h
    exact Set.disjoint_left.mp hST (hx (contactFace_self_mem P x)) (hy (h ▸ contactFace_self_mem P x))
  have hxz : contactFace P x ≠ contactFace P z := by
    intro h
    exact Set.disjoint_left.mp hSU (hx (contactFace_self_mem P x)) (hz (h ▸ contactFace_self_mem P x))
  have hyz : contactFace P y ≠ contactFace P z := by
    intro h
    exact Set.disjoint_left.mp hTU (hy (contactFace_self_mem P y)) (hz (h ▸ contactFace_self_mem P y))
  obtain ⟨L,_hL,_hWeak,_hNeg,_hNegWeak,_hNe,_hRange,hSides,_hAnti⟩ := exists_contactFace_side_map P hc hstar
  have hX := (hSides e (contactFace P x) ⟨x,rfl⟩).mp hArcX
  have hY := (hSides e (contactFace P y) ⟨y,rfl⟩).mp hArcY
  have hZ := (hSides e (contactFace P z) ⟨z,rfl⟩).mp hArcZ
  rcases hX with hX | hX
  · rcases hY with hY | hY
    · exact hxy (hX.trans hY.symm)
    · rcases hZ with hZ | hZ
      · exact hxz (hX.trans hZ.symm)
      · exact hyz (hY.trans hZ.symm)
  · rcases hY with hY | hY
    · rcases hZ with hZ | hZ
      · exact hyz (hY.trans hZ.symm)
      · exact hxz (hX.trans hZ.symm)
    · exact hxy (hX.trans hY.symm)

end LinePackings
