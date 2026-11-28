module

public import LinePackings.Geometry.Contact.ContactFaceDepartureArcs
public import LinePackings.Geometry.Contact.ContactFaceAntipodalGeometry

/-! # The initial antipodal disk has an actual proper face-return arc

A face cannot fill a region whose boundary contains an antipodal pair,
by the already proved disjointness of whole antipodal face closures.
The original half-turn supplies that pair. Thus the exposed actual face
constructs a proper graph arc without any departure or properness input.
-/

public section

namespace LinePackings

theorem contactFace_ne_region_of_antipodal_frontier {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3))) (x : ContactFaceBase P) (z : UnitSphere (Space 3))
    (hz : z ∈ frontier S) (haz : unitSphereAntipode z ∈ frontier S) : contactFace P x ≠ S := by
  intro hface
  have hzC : z ∈ closure (contactFace P x) := by rw [hface]; exact hz.1
  have hazC : unitSphereAntipode z ∈ closure (contactFace P x) := by rw [hface]; exact haz.1
  have hazOther : unitSphereAntipode z ∈ closure (contactFace P (contactFaceBaseAntipode P x)) :=
    antipode_image_closure_contactFace P x ▸ Set.mem_image_of_mem unitSphereAntipode hzC
  exact Set.disjoint_left.mp (disjoint_closure_contactFace_antipode P hc hstar x) hazC hazOther

theorem exists_initial_contactFace_return_arc {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 0 < n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (hfS : frontier S = Set.range Φ) (i0 : Fin n)

    (b : AddCircle (n : ℝ)) (hhalf : ∀ t, Φ (t+b) = unitSphereAntipode (Φ t)) :
    ∃ x : ContactFaceBase P, x.val ∈ S ∧ contactFace P x ⊆ S ∧
      closure (contactFace P x) ⊆ closure S ∧ sphereContactArc P (d i0) ⊆ frontier (contactFace P x) ∧
    ∃ u : contactFaceVertices P x, u.val = (d i0).fst ∧
    ∃ p : (contactFaceBoundaryGraph P x).Walk u u, p.IsCycle ∧ p.snd.val = (d i0).snd ∧
      3 ≤ p.length ∧ p.length ≤ N ∧ p.length = (contactFaceVertices P x).ncard ∧
    ∃ hL : 0 < p.length,
    ∃ v : Fin p.length → LiftedVertex N,
      (∀ i, v i = (p.getVert i.val).val) ∧ Function.Injective v ∧
      Set.range v = contactFaceVertices P x ∧ Function.Injective (fun i => (v i).1) ∧
      (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
      (∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
        (liftedContactGraph P.val).Adj a b ↔ ∃ i,
          (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a)) ∧
    ∃ f : Fin p.length → ContactDart P,
      (∀ i, (f i).fst = v i ∧ (f i).snd = v (finRotate p.length i)) ∧
      (∀ i, (f i).snd = (f (finRotate p.length i)).fst) ∧ f ⟨0,hL⟩ = (d i0) ∧
    ∃ F : AddCircle (p.length : ℝ) → UnitSphere (Space 3),
      Topology.IsClosedEmbedding F ∧
      (∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t) ∧
      Set.range F = frontier (contactFace P x) ∧
      (∀ i, F (cyclicIntervalPoint i 0) = liftedSpherePoint P (v i)) ∧
      ∃ r : Fin p.length, ∃ m : ℕ, ∃ hm : 0 < m, ∃ hmL : m < p.length,
        0 < r.val ∧ r.val+m ≤ p.length ∧
        (∀ k, k < r.val → sphereContactArc P (f (((finRotate p.length)^k) ⟨0,hL⟩)) ⊆ Set.range Φ) ∧
        (∀ k, 0 < k → k < m →
          F (cyclicIntervalPoint (((finRotate p.length)^k) r) 0) ∉ Set.range Φ ∧
          F (cyclicIntervalPoint (((finRotate p.length)^k) r) 0) ∈ S) ∧
        (∀ k, k < m → ¬ sphereContactArc P (f (((finRotate p.length)^k) r)) ⊆ Set.range Φ) ∧
      ∃ j k : Fin n, j ≠ k ∧
      ∃ a : unitInterval → UnitSphere (Space 3), Topology.IsClosedEmbedding a ∧
        (∀ t, a t = cyclicPrefixArc F m r t) ∧
        a 0 = Φ (cyclicIntervalPoint j 0) ∧ a 1 = Φ (cyclicIntervalPoint k 0) ∧
        Set.range a ⊆ frontier (contactFace P x) ∧ Set.range a ⊆ closure S ∧
        (∀ i : Fin m, ∀ t, a (arcIntervalPoint hm i t) = contactArcParam P
          (f (finCycle r ⟨i.val,i.isLt.trans hmL⟩)) t) ∧
        ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ ∧ a t ∈ S := by
  obtain ⟨x,hx,hsub,hcl,he,u,hu,p,hp,hsecond,hthree,hbound,hcard,hL,v,hv,hinj,hrange,hproj,hstep,hlookup,
    f,hends,hfhead,hfirst,F,hF,hFmark,hFrange,hFvertex,hbranch⟩ :=
    exists_contactFace_peeling_arc P hc hstar hn d hhead Φ hmark S ho hS hfS i0
  have hz : Φ 0 ∈ frontier S := by rw [hfS]; exact Set.mem_range_self 0
  have haz : unitSphereAntipode (Φ 0) ∈ frontier S := by
    rw [hfS]
    refine ⟨b,?_⟩
    simpa only [zero_add] using hhalf 0
  have hnot := contactFace_ne_region_of_antipodal_frontier P hc hstar S x (Φ 0) hz haz
  rcases hbranch with hfill | harc
  · exact False.elim (hnot hfill)
  · exact ⟨x,hx,hsub,hcl,he,u,hu,p,hp,hsecond,hthree,hbound,hcard,hL,v,hv,hinj,hrange,hproj,hstep,hlookup,
      f,hends,hfhead,hfirst,F,hF,hFmark,hFrange,hFvertex,harc⟩

end LinePackings
