module

public import LinePackings.Geometry.Contact.ContactOpenRegionExposure
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Exterior regions and consumption of a shared old boundary edge

The original chart's regular-open identity transfers to the sphere. An
exposed face and a remaining region cannot both retain an outer edge.
-/

public section

namespace LinePackings

private theorem image_interior_of_openEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsOpenEmbedding f) (s : Set X) :
    f '' interior s = interior (f '' s) := by
  apply Set.Subset.antisymm (hf.isOpenMap.image_interior_subset s)
  intro y hy
  obtain ⟨x,_hx,rfl⟩ := interior_subset hy
  have hx : x ∈ interior (f ⁻¹' (f '' s)) :=
    preimage_interior_subset_interior_preimage hf.continuous hy
  rw [Set.preimage_image_eq _ hf.injective] at hx
  exact ⟨x,hx,rfl⟩

theorem interior_closure_chart_region {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ OnePoint ℂ) (U : Set ℂ) (hCompact : IsCompact (closure U))
    (hRegular : interior (closure U) = U) (S : Set X)
    (hSdef : S = T ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' U)) : interior (closure S) = S := by
  have hClosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closure U) :=
    (hCompact.image OnePoint.continuous_coe).isClosed
  have hClosure : closure (((↑) : ℂ → OnePoint ℂ) '' U) = ((↑) '' closure U) := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.image_mono subset_closure) hClosed
    · exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hInterior := image_interior_of_openEmbedding
    (OnePoint.isOpenEmbedding_coe (X := ℂ)) (closure U)
  rw [hSdef,← T.preimage_closure,hClosure,← T.preimage_interior,← hInterior,hRegular]

theorem frontier_compl_closure_eq_of_regular {X : Type*} [TopologicalSpace X]
    (S : Set X) (hRegular : interior (closure S) = S) : frontier (closure S)ᶜ = frontier S := by
  have ho : IsOpen S := hRegular ▸ isOpen_interior
  calc
    frontier (closure S)ᶜ = frontier (closure S) := frontier_compl _
    _ = closure S \ S := by rw [frontier,closure_closure,hRegular]
    _ = frontier S := ho.frontier_eq.symm

theorem contact_edge_consumed_at_shared_parent_boundary {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (R G : Set (UnitSphere (Space 3))) (hRegular : interior (closure R) = R)
    (hGopen : IsOpen G) (hTraceR : frontier R ⊆ sphereContactTrace P)
    (hTraceG : frontier G ⊆ sphereContactTrace P)
    (x : ContactFaceBase P) (hFace : contactFace P x ⊆ R) (hG : G ⊆ R)
    (hDisjoint : Disjoint (contactFace P x) G) (e : ContactDart P)
    (heR : sphereContactArc P e ⊆ frontier R)
    (heFace : sphereContactArc P e ⊆ frontier (contactFace P x)) :
    ¬ sphereContactArc P e ⊆ frontier G := by
  intro heG
  have hFaceOutside : Disjoint (contactFace P x) (closure R)ᶜ := Set.disjoint_left.mpr
    (fun _ hx hout => hout (subset_closure (hFace hx)))
  have hGOutside : Disjoint G (closure R)ᶜ := Set.disjoint_left.mpr
    (fun _ hg hout => hout (subset_closure (hG hg)))
  have hFront := frontier_compl_closure_eq_of_regular R hRegular
  have hTraceOutside : frontier (closure R)ᶜ ⊆ sphereContactTrace P := hFront ▸ hTraceR
  have heOutside : sphereContactArc P e ⊆ frontier (closure R)ᶜ := hFront.symm ▸ heR
  exact contact_edge_not_on_three_disjoint_open_frontiers P hc hstar
    (contactFace P x) G (closure R)ᶜ (isOpen_contactFace P x) hGopen isClosed_closure.isOpen_compl
    (frontier_contactFace_subset_trace P x) hTraceG hTraceOutside hDisjoint hFaceOutside hGOutside
    e heFace heG heOutside

end LinePackings
