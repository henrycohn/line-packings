module

public import LinePackings.Geometry.Topology.OpenBoundaryComponents
public import LinePackings.Geometry.Contact.ContactFaceBoundaryArcs
public import LinePackings.Geometry.Contact.ContactFaceFacetPartition
public import LinePackings.Geometry.Contact.ContactFaceDensity
public import LinePackings.Geometry.Contact.ContactArcParameters
import Mathlib.Tactic.NormNum

/-! # An actual inside face at every original contact boundary edge

The finite family of whole actual face closures covers the closure of the
region from inside, by density of the contact complement. A nonendpoint
edge point then determines the entire actual incident face boundary side.
No inside-face witness or local orientation certificate is supplied.
-/

public section

namespace LinePackings

theorem contactFace_subset_open_boundary_region {N : ℕ} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (htrace : frontier S ⊆ sphereContactTrace P) (x : ContactFaceBase P) (hx : x.val ∈ S) :
    contactFace P x ⊆ S ∧ closure (contactFace P x) ⊆ closure S := by
  have havoid : contactFace P x ⊆ (frontier S)ᶜ := by
    intro z hz hzF
    exact contactFace_subset_complement P x hz (htrace hzF)
  have hsub := preconnected_subset_open_region S ho hS (isConnected_contactFace P x).isPreconnected
    (contactFace_self_mem P x) hx havoid
  exact ⟨hsub,closure_mono hsub⟩

theorem exists_inside_contactFace_closure {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (htrace : frontier S ⊆ sphereContactTrace P) {z : UnitSphere (Space 3)} (hz : z ∈ closure S) :
    ∃ x : ContactFaceBase P, x.val ∈ S ∧ contactFace P x ⊆ S ∧
      closure (contactFace P x) ⊆ closure S ∧ z ∈ closure (contactFace P x) := by
  let I : Set (Set (UnitSphere (Space 3))) := {C | C ∈ Set.range (contactFace P) ∧ C ⊆ S}
  let K : Set (UnitSphere (Space 3)) := ⋃ C ∈ I, closure C
  have hI : I.Finite := (finite_range_contactFace P hc hstar).subset (fun _ h => h.1)
  have hKclosed : IsClosed K := hI.isClosed_biUnion (fun _ _ => isClosed_closure)
  have hbase : S ∩ (sphereContactTrace P)ᶜ ⊆ K := by
    rintro w ⟨hwS,hwtrace⟩
    let x : ContactFaceBase P := ⟨w,hwtrace⟩
    have hsub := (contactFace_subset_open_boundary_region P S ho hS htrace x hwS).1
    exact Set.mem_iUnion.mpr ⟨contactFace P x,Set.mem_iUnion.mpr
      ⟨⟨⟨x,rfl⟩,hsub⟩,subset_closure (contactFace_self_mem P x)⟩⟩
  have hSK : S ⊆ K := ((dense_contactComplement P).open_subset_closure_inter ho).trans
    (closure_minimal hbase hKclosed)
  have hclSK : closure S ⊆ K := closure_minimal hSK hKclosed
  obtain ⟨C,hzC⟩ := Set.mem_iUnion.mp (hclSK hz)
  obtain ⟨hCI,hzC⟩ := Set.mem_iUnion.mp hzC
  obtain ⟨x,rfl⟩ := hCI.1
  exact ⟨x,hCI.2 (contactFace_self_mem P x),hCI.2,closure_mono hCI.2,hzC⟩

theorem exists_inside_contactFace_at_arc_point {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (htrace : frontier S ⊆ sphereContactTrace P) (e : ContactDart P)
    {z : UnitSphere (Space 3)} (hzarc : z ∈ sphereContactArc P e)
    (hzp : z.val ≠ liftedPoint P.val e.fst) (hzq : z.val ≠ liftedPoint P.val e.snd)
    (hz : z ∈ frontier S) :
    ∃ x : ContactFaceBase P, x.val ∈ S ∧ contactFace P x ⊆ S ∧
      closure (contactFace P x) ⊆ closure S ∧ sphereContactArc P e ⊆ frontier (contactFace P x) := by
  obtain ⟨x,hx,hsub,hcl,hzx⟩ := exists_inside_contactFace_closure P hc hstar S ho hS htrace hz.1
  exact ⟨x,hx,hsub,hcl,sphereContactArc_subset_frontier_of_nonendpoint_mem_closure
    P hc hstar x e hzarc hzp hzq hzx⟩

theorem exists_inside_contactFace_at_boundary_edge {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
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
  exact exists_inside_contactFace_at_arc_point P hc hstar S ho hS htrace e
    (contactArcParam_mem P e t) hzp hzq (he (contactArcParam_mem P e t))

end LinePackings
