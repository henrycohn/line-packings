module

public import LinePackings.Geometry.CompleteCycleFromEdge
public import LinePackings.Geometry.Contact.ContactFaceCyclePayload
public import LinePackings.Geometry.Contact.ContactCyclicArcMaps
import LinePackings.Geometry.ClosedSequenceCycles

/-! # The complete actual face circle starting with a prescribed boundary dart

The same real boundary walk retains its own getVert family, all original
projective labels, every edge, and every closed contact parameter. Its first
dart is the supplied dart, and its entire curve is the actual face frontier.
-/

public section

namespace LinePackings

theorem exists_contactFace_marked_cycle_from_edge {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (e : ContactDart P) (he : sphereContactArc P e ⊆ frontier (contactFace P x)) :
    ∃ u : contactFaceVertices P x, u.val = e.fst ∧
    ∃ p : (contactFaceBoundaryGraph P x).Walk u u, p.IsCycle ∧ p.snd.val = e.snd ∧
      3 ≤ p.length ∧ p.length ≤ N ∧ p.length = (contactFaceVertices P x).ncard ∧
    ∃ hL : 0 < p.length,
    ∃ v : Fin p.length → LiftedVertex N,
      (∀ i, v i = (p.getVert i.val).val) ∧ Function.Injective v ∧
      Set.range v = contactFaceVertices P x ∧ Function.Injective (fun i => (v i).1) ∧
      (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
      (∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
        (liftedContactGraph P.val).Adj a b ↔ ∃ i,
          (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a)) ∧
    ∃ d : Fin p.length → ContactDart P,
      (∀ i, (d i).fst = v i ∧ (d i).snd = v (finRotate p.length i)) ∧
      (∀ i, (d i).snd = (d (finRotate p.length i)).fst) ∧ d ⟨0,hL⟩ = e ∧
    ∃ F : AddCircle (p.length : ℝ) → UnitSphere (Space 3),
      Topology.IsClosedEmbedding F ∧
      (∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t) ∧
      Set.range F = frontier (contactFace P x) ∧
      ∀ i, F (cyclicIntervalPoint i 0) = liftedSpherePoint P (v i) := by
  let : Finite (contactFaceVertices P x) := (contactFaceVertices_finite P x).to_subtype
  let u : contactFaceVertices P x := ⟨e.fst,he (fst_mem_sphereContactArc P e)⟩
  let w : contactFaceVertices P x := ⟨e.snd,he (snd_mem_sphereContactArc P e)⟩
  have huw : (contactFaceBoundaryGraph P x).Adj u w := e.adj
  obtain ⟨p,hp,hsecond,hverts,hedges⟩ := exists_complete_cycle_from_edge (contactFaceBoundaryGraph P x)
    (contactFaceBoundaryGraph_connected P hc hstar x)
    (contactFaceBoundaryGraph_neighborSet_ncard P hc hstar x) u w huw
  obtain ⟨hthree,hbound,hcard,v,hv,hinj,hrange,hproj,hstep,hfront,hlookup⟩ :=
    contactFace_cycle_payload P hc hstar x p hp hverts hedges
  have hL : 0 < p.length := by omega
  let d (i : Fin p.length) : ContactDart P := ⟨(v i,v (finRotate p.length i)),hstep i⟩
  have hv0 : v ⟨0,hL⟩ = e.fst := by
    simpa only [SimpleGraph.Walk.getVert_zero] using hv ⟨0,hL⟩
  have hrot : (finRotate p.length (⟨0,hL⟩ : Fin p.length)).val = 1 := by
    rw [finRotate_val_eq_mod]
    change (0+1)%p.length = 1
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1 < p.length)]
  have hv1 : v (finRotate p.length ⟨0,hL⟩) = e.snd := by
    rw [hv,hrot]
    exact congrArg Subtype.val hsecond
  have hd0 : d ⟨0,hL⟩ = e := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext hv0 hv1
  obtain ⟨F,hF,hmark,hFrange⟩ := exists_contactCyclicArc_embedding P hthree d (fun _ => rfl) hinj
  have hfront' : frontier (contactFace P x) = ⋃ i, sphereContactArc P (d i) := hfront
  refine ⟨u,rfl,p,hp,congrArg Subtype.val hsecond,hthree,hbound,hcard,hL,
    v,hv,hinj,hrange,hproj,hstep,hlookup,d,(fun _ => ⟨rfl,rfl⟩),(fun _ => rfl),hd0,
    F,hF,hmark,hFrange.trans hfront'.symm,?_⟩
  intro i
  exact (hmark i 0).trans (contactArcParam_zero P (d i))

end LinePackings
