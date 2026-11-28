module

public import LinePackings.Geometry.Contact.ContactFaceConeGeometry
public import LinePackings.Geometry.Convex.ConeSectionLocalPatches

/-! # Connected patches and exact local closures of original contact faces

The whole actual cone section supplies all generic patch inputs. Every
positive chart radius is allowed at every unit pole in the face closure.
-/

public section

namespace LinePackings

theorem contactFace_local_patch {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (p : UnitSphere (Space 3)) (hp : p ∈ closure (contactFace P x)) {η : ℝ} (hη : 0 < η) :
    let m := fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val
    let W := m '' Metric.ball (0 : sphereTangentPlane p) η
    (contactFace P x ∩ W).Nonempty ∧ IsPathConnected (contactFace P x ∩ W) ∧
      W ∩ closure (contactFace P x ∩ W) = W ∩ closure (contactFace P x) := by
  obtain ⟨C,hsection,hint,_⟩ := exists_contactFace_cone_geometry P hc hstar x
  have hreg : closure (interior {z : UnitSphere (Space 3) | z.val ∈ C}) =
      {z : UnitSphere (Space 3) | z.val ∈ C} := by rw [hint,hsection]
  have hpC : p.val ∈ C := (Set.ext_iff.mp hsection p).mpr hp
  have h := cone_section_local_patch C hreg p hpC hη
  dsimp only at h
  rw [hint,hsection] at h
  exact h

theorem mem_support_of_mem_contactFace_frontier {N : ℕ} (P : LinePacking 3 N)
    (x : ContactFaceBase P) (u : LiftedVertex N)
    (hu : liftedSpherePoint P u ∈ frontier (contactFace P x)) :
    u ∈ (liftedContactGraph P.val).support :=
  (liftedSpherePoint_mem_trace_iff P u).mp (frontier_contactFace_subset_trace P x hu)

end LinePackings
