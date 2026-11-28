module

public import LinePackings.Geometry.Contact.ContactFaceExposure
public import LinePackings.Geometry.Contact.ContactFaceMarkedCycles
public import LinePackings.Geometry.Contact.ContactFirstReturnArcs

/-! # Actual first-departure and first-return arcs of the exposed face

The prescribed boundary edge determines an actual inside face and its whole
original marked walk. Either that face fills the region, or finite first
return and actual edge intersections construct an embedded proper graph arc.
No inside face, return index or proper-arc certificate is an input.
-/

public section

namespace LinePackings

theorem contactFace_departure_or_fills {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 0 < n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (hfS : frontier S = Set.range Φ) (i0 : Fin n)
    (x : ContactFaceBase P) (hx : x.val ∈ S)
    (he : sphereContactArc P (d i0) ⊆ frontier (contactFace P x)) :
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
      (contactFace P x = S ∨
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
        ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ ∧ a t ∈ S) := by
  have htrace : frontier S ⊆ sphereContactTrace P := by
    rw [hfS]
    exact range_contact_marked_curve_subset_trace P hn d Φ hmark
  obtain ⟨hfaceS,hclFaceS⟩ := contactFace_subset_open_boundary_region P S ho hS htrace x hx
  obtain ⟨u,hu,p,hp,hsecond,hthree,hbound,hcard,hL,v,hv,hinj,hrange,hproj,hstep,hlookup,
    f,hends,hfhead,hfirst,F,hF,hFmark,hFrange,hFvertex⟩ :=
    exists_contactFace_marked_cycle_from_edge P hc hstar x (d i0) he
  refine ⟨u,hu,p,hp,hsecond,hthree,hbound,hcard,hL,v,hv,hinj,hrange,hproj,hstep,hlookup,
    f,hends,hfhead,hfirst,F,hF,hFmark,hFrange,hFvertex,?_⟩
  by_cases hfront : frontier (contactFace P x) ⊆ Set.range Φ
  · exact Or.inl (open_subregion_eq_of_frontier_subset S (contactFace P x) ho hS
      (isOpen_contactFace P x) ⟨x.val,contactFace_self_mem P x⟩ hfaceS
      (by rw [hfS]; exact hfront))
  · apply Or.inr
    let H (i : Fin p.length) : Prop := F (cyclicIntervalPoint i 0) ∈ Set.range Φ
    let E (i : Fin p.length) : Prop := sphereContactArc P (f i) ⊆ Set.range Φ
    have hE0 : E ⟨0,hL⟩ := by
      change sphereContactArc P (f ⟨0,hL⟩) ⊆ Set.range Φ
      rw [hfirst]
      exact (sphereContactArc_subset_marked_curve_iff P hn d Φ hmark (d i0)).mpr ⟨i0,Or.inl rfl⟩
    have hEH (i : Fin p.length) (hi : E i) : H i ∧ H (finRotate p.length i) := by
      constructor
      · change F (cyclicIntervalPoint i 0) ∈ Set.range Φ
        rw [hFmark]
        exact hi (contactArcParam_mem P (f i) 0)
      · change F (cyclicIntervalPoint (finRotate p.length i) 0) ∈ Set.range Φ
        rw [← cyclicIntervalPoint_seam,hFmark]
        exact hi (contactArcParam_mem P (f i) 1)
    have hex : ∃ i, ¬ E i := by
      by_contra hnone
      have hall (i : Fin p.length) : E i := by
        by_contra hi
        exact hnone ⟨i,hi⟩
      apply hfront
      rw [← hFrange,range_contact_marked_curve P hL f F hFmark]
      intro z hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      exact hall i hi
    obtain ⟨r,m,hrpos,hm,hmL,hnonwrap,hHr,hEr,hHend,hnohit,hbefore,hedges⟩ :=
      exists_first_nonboundary_arc_indices hL H E hE0 hEH hex
    have hFcl : Set.range F ⊆ closure S := by
      rw [hFrange]
      exact frontier_subset_closure.trans hclFaceS
    obtain ⟨j,k,hjk,ha,ha0,ha1,hsub,hcl,hpiece,hproper⟩ :=
      contact_first_return_arc_properties P hn hm hmL d hhead Φ hmark f F hF hFmark
        S hfS hFcl r hHr hHend hnohit hedges
    have hvertices (k : ℕ) (hk0 : 0 < k) (hkm : k < m) :
        F (cyclicIntervalPoint (((finRotate p.length)^k) r) 0) ∉ Set.range Φ ∧
        F (cyclicIntervalPoint (((finRotate p.length)^k) r) 0) ∈ S := by
      have hoff := hnohit k hk0 hkm
      have hcl := hFcl (Set.mem_range_self (cyclicIntervalPoint (((finRotate p.length)^k) r) 0))
      rw [closure_eq_self_union_frontier,hfS] at hcl
      exact ⟨hoff,hcl.resolve_right hoff⟩
    have hsubFront : Set.range (cyclicPrefixArc F m r) ⊆ frontier (contactFace P x) := by
      rw [← hFrange]
      exact hsub
    exact ⟨r,m,hm,hmL,hrpos,hnonwrap,hbefore,hvertices,hedges,j,k,hjk,
      cyclicPrefixArc F m r,ha,(fun _ => rfl),ha0,ha1,hsubFront,hcl,hpiece,hproper⟩

theorem exists_contactFace_peeling_arc {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 0 < n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (S : Set (UnitSphere (Space 3))) (ho : IsOpen S) (hS : IsPreconnected S)
    (hfS : frontier S = Set.range Φ) (i0 : Fin n)
 :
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
      (contactFace P x = S ∨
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
        ∀ t, t ≠ 0 → t ≠ 1 → a t ∉ Set.range Φ ∧ a t ∈ S) := by
  have htrace : frontier S ⊆ sphereContactTrace P := by
    rw [hfS]
    exact range_contact_marked_curve_subset_trace P hn d Φ hmark
  have hedge : sphereContactArc P (d i0) ⊆ frontier S := by
    rw [hfS]
    exact (sphereContactArc_subset_marked_curve_iff P hn d Φ hmark (d i0)).mpr ⟨i0,Or.inl rfl⟩
  obtain ⟨x,hx,hsub,hcl,he⟩ := exists_inside_contactFace_at_boundary_edge P hc hstar S ho hS htrace (d i0) hedge
  exact ⟨x,hx,hsub,hcl,he,contactFace_departure_or_fills P hc hstar hn d hhead Φ hmark S ho hS hfS i0 x hx he⟩

end LinePackings
