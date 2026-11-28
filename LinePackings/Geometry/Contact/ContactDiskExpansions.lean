module

public import LinePackings.Geometry.Peeling.OrderedGapPeeling
public import LinePackings.Geometry.Contact.ContactFaceOrderedVisits
public import LinePackings.Geometry.Contact.ContactFaceExposure
public import LinePackings.Geometry.Contact.ContactFaceMarkedCycles

/-! # An actual face expansion of every marked waiting disk

The inside face, its complete original marked cycle and every old visit
are constructed once. The full ordered actual gap family is retained in
that same scope, including the empty family when the disk is one face.
An antipodal symmetry is needed only for the initial cut disk, not here.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_contact_disk_expansion {N n : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val) (hn : 3 ≤ n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (T : UnitSphere (Space 3) ≃ₜ OnePoint ℂ) (hTΦ : ∀ y, T (Φ y) = (c y : OnePoint ℂ))
    (U : Set ℂ) (hUoff : U ⊆ (Set.range c)ᶜ) (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U)
    (S : Set (UnitSphere (Space 3))) (hSdef : S = T ⁻¹' ((↑) '' U))
    (hoS : IsOpen S) (hS : IsConnected S) (hfS : frontier S = Set.range Φ)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (C : Set ℂ) (hC : IsClosed C)
    (ψ : ℂ →ᵃⁱ[ℝ] Space 3) (J : contactFacetPatch P F₀ ≃ₜ C)
    (g0 : Space 3 →L[ℝ] ℝ) (w0 : Space 3) (hheight : 1 < g0 w0)
    (hbound : ∀ z ∈ contactCoreHull P, g0 z ≤ 1)
    (hJ : ∀ z : contactFacetPatch P F₀,
      ψ (J z).val = w0+((g0 w0-1)/(g0 w0-g0 z.val)) • (z.val-w0))
    (hTpatch : ∀ z : contactFacetPatch P F₀,
      (T.symm ((J z).val : OnePoint ℂ)).val = NormedSpace.normalize z.val)
 :
    ∃ x : ContactFaceBase P,
    (x.val ∈ S ∧
    contactFace P x ⊆ S ∧
    closure (contactFace P x) ⊆ closure S ∧
    sphereContactArc P (d (⟨0,by omega⟩ : Fin n)) ⊆ frontier (contactFace P x)) ∧
    ∃ u : contactFaceVertices P x,
    u.val = (d (⟨0,by omega⟩ : Fin n)).fst ∧
    ∃ p : (contactFaceBoundaryGraph P x).Walk u u,
    (p.IsCycle ∧
    p.snd.val = (d (⟨0,by omega⟩ : Fin n)).snd ∧
    3 ≤ p.length ∧
    p.length ≤ N ∧
    p.length = (contactFaceVertices P x).ncard) ∧
    ∃ hL : 0 < p.length,
    ∃ v : Fin p.length → LiftedVertex N,
    ((∀ i, v i = (p.getVert i.val).val) ∧
    Function.Injective v ∧
    Set.range v = contactFaceVertices P x ∧
    Function.Injective (fun i => (v i).1) ∧
    (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
    (∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
            (liftedContactGraph P.val).Adj a b ↔ ∃ i,
              (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a))) ∧
    ∃ f : Fin p.length → ContactDart P,
    ((∀ i, (f i).fst = v i ∧ (f i).snd = v (finRotate p.length i)) ∧
    (∀ i, (f i).snd = (f (finRotate p.length i)).fst) ∧
    f ⟨0,hL⟩ = (d (⟨0,by omega⟩ : Fin n))) ∧
    ∃ Fface : AddCircle (p.length : ℝ) → UnitSphere (Space 3),
    (Topology.IsClosedEmbedding Fface ∧
    (∀ i t, Fface (cyclicIntervalPoint i t) = contactArcParam P (f i) t) ∧
    Set.range Fface = frontier (contactFace P x) ∧
    (∀ i, Fface (cyclicIntervalPoint i 0) = liftedSpherePoint P (v i))) ∧
    (∃ hFaceLength : 3 ≤ p.length, ∃ q, ∃ hq : 2 ≤ q, (q ≤ p.length ∧ q ≤ n) ∧
    ∃ s : Fin q → Fin p.length, ∃ v : Fin q → Fin n,
      (StrictMono s ∧ StrictMono v ∧
        s ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ s ⟨1,by omega⟩ = ⟨1,by omega⟩ ∧
        v ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ v ⟨1,by omega⟩ = ⟨1,by omega⟩) ∧
      (∀ i, Fface (cyclicIntervalPoint (s i) 0) = Φ (cyclicIntervalPoint (v i) 0)) ∧
      (∀ r : Fin p.length, Fface (cyclicIntervalPoint r 0) ∈ Set.range Φ ↔ ∃ i, s i = r) ∧
      (∀ j : Fin n, Φ (cyclicIntervalPoint j 0) ∈ Set.range Fface ↔ ∃ i, v i = j) ∧
      StrictMono (Fin.snoc (fun i => (s i).val) p.length) ∧
      StrictMono (Fin.snoc (fun i => (v i).val) n) ∧
      (∀ i : Fin (q+1),
        Fface ((((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (p.length : ℝ)) =
        Φ ((((Fin.snoc (fun j : Fin q => (v j).val) n : Fin (q+1) → ℕ) i : ℕ) : ℝ) : AddCircle (n : ℝ))) ∧
    let positions := List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) p.length : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (v j).val) n : Fin (q+1) → ℕ) i.succ))
    ∃ k : ℕ,
    ∃ ends : Fin k → ((ℕ × ℕ) × (ℕ × ℕ)),
    ∃ m : Fin k → ℕ, ∃ hm : ∀ i, 3 ≤ m i,
    ∃ dg : ∀ i, Fin (m i) → ContactDart P,
    ∃ Φg : ∀ i, AddCircle (m i : ℝ) → UnitSphere (Space 3),
    ∃ cg : ∀ i, AddCircle (m i : ℝ) → ℂ,
    ∃ Ug : Fin k → Set ℂ,
    ∃ G : Fin k → Set (UnitSphere (Space 3)),
    ∃ Bg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (Ug i),
    ∃ Hg : ∀ i, Metric.closedBall (0 : ℂ) 1 ≃ₜ closure (G i),
    ∃ r : Fin k → Fin p.length, ∃ l : Fin k → ℕ,
    ∃ a : Fin k → unitInterval → UnitSphere (Space 3),
      (∀ i,
        (∀ j, (dg i j).snd = (dg i (finRotate (m i) j)).fst) ∧
        Function.Injective (fun j => (dg i j).fst) ∧
        Topology.IsClosedEmbedding (Φg i) ∧
        (∀ j t, Φg i (cyclicIntervalPoint j t) = contactArcParam P (dg i j) t) ∧
        Topology.IsClosedEmbedding (cg i) ∧
        (∀ j, Set.range (fun t : unitInterval => cg i (cyclicIntervalPoint j t)) =
          segment ℝ (cg i (cyclicIntervalPoint j 0)) (cg i (cyclicIntervalPoint (finRotate (m i) j) 0))) ∧
        (∀ y, T (Φg i y) = (cg i y : OnePoint ℂ)) ∧
        IsOpen (Ug i) ∧ IsConnected (Ug i) ∧ IsCompact (closure (Ug i)) ∧
        frontier (Ug i) = Set.range (cg i) ∧ interior (closure (Ug i)) = Ug i ∧
        (∀ y, y ∉ Set.range (cg i) →
          (Bornology.IsBounded (connectedComponentIn (Set.range (cg i))ᶜ y) ↔ y ∈ Ug i)) ∧
        Ug i ⊆ (Set.range (cg i))ᶜ ∧ Bornology.IsBounded (Ug i) ∧
        (∀ y ∈ Ug i, connectedComponentIn (Set.range (cg i))ᶜ y = Ug i) ∧
        G i = T ⁻¹' ((↑) '' Ug i) ∧ IsOpen (G i) ∧ IsConnected (G i) ∧ frontier (G i) = Set.range (Φg i) ∧
        Bg i '' {z | ‖z.val‖ < 1} = {z : closure (Ug i) | z.val ∈ Ug i} ∧
        Bg i '' {z | ‖z.val‖ = 1} = {z : closure (Ug i) | z.val ∈ Set.range (cg i)} ∧
        (∀ y, (Bg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = cg i y) ∧
        (∀ z, (Hg i z).val = T.symm ((Bg i z).val : OnePoint ℂ)) ∧
        Hg i '' {z | ‖z.val‖ < 1} = {z : closure (G i) | z.val ∈ G i} ∧
        Hg i '' {z | ‖z.val‖ = 1} = {z : closure (G i) | z.val ∈ Set.range (Φg i)} ∧
        (∀ y, (Hg i (standardDiskBoundaryPoint (m i : ℝ)
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hm i; omega : 0 < m i))) y)).val = Φg i y) ∧
        T.symm ∞ ∉ closure (G i)) ∧
      (∀ i,
        0 < l i ∧ l i < p.length ∧ (r i).val = (ends i).1.1 ∧ l i = (ends i).2.1-(ends i).1.1 ∧
        Topology.IsClosedEmbedding (a i) ∧
        (∀ t, a i t = cyclicPrefixArc Fface (l i) (r i) t) ∧
        Set.range (a i) ⊆ frontier (contactFace P x) ∧
        closure (G i) ∩ closure (contactFace P x) = Set.range (a i) ∧
        Disjoint (G i) (closure (contactFace P x)) ∧ Disjoint (closure (G i)) (contactFace P x) ∧
        List.ofFn (fun j => (dg i j).fst) = Census.gapBoundaryWord
          (List.ofFn (fun j => (d j).fst)) (List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,by omega⟩).fst])
          (ends i).1 (ends i).2) ∧
      List.ofFn ends = Census.gapBoundaryEntries
        (List.ofFn (fun j => (d j).fst)) (List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,by omega⟩).fst]) positions ∧
      List.ofFn (fun i => List.ofFn (fun j => (dg i j).fst)) = Census.gapBoundaryWords
        (List.ofFn (fun j => (d j).fst)) (List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,by omega⟩).fst]) positions ∧
      (∀ η : LiftedVertex N → ℕ,
        List.ofFn (fun i => List.ofFn (fun j => η (dg i j).fst)) = Census.gapDisks
          ((List.ofFn (fun j => (d j).fst)).map η)
          ((List.ofFn (fun j => (f j).fst) ++ [(d ⟨0,by omega⟩).fst]).map η) positions) ∧
      (∀ i, G i ⊆ S ∧ closure (G i) ⊆ closure S) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
      (∀ z, (∃ i, z ∈ G i) ↔ z ∈ S \ closure (contactFace P x)) ∧
      (∀ i, ∀ z ∈ G i, connectedComponentIn (S \ closure (contactFace P x)) z = G i) ∧
      ∀ z, z ∈ closure S ↔ z ∈ closure (contactFace P x) ∨ ∃ i, z ∈ closure (G i)
    ) := by
  have hnp : 0 < n := by omega
  have htrace : frontier S ⊆ sphereContactTrace P := by
    rw [hfS]
    exact range_contact_marked_curve_subset_trace P hnp d Φ hmark
  have he0 : sphereContactArc P (d ⟨0,hnp⟩) ⊆ frontier S := by
    rw [hfS,range_contact_marked_curve P hnp d Φ hmark]
    exact Set.subset_iUnion (fun i => sphereContactArc P (d i)) ⟨0,hnp⟩
  obtain ⟨x,hx,hsub,hcl,he⟩ := exists_inside_contactFace_at_boundary_edge P hc0 hstar
    S hoS hS.isPreconnected htrace (d ⟨0,hnp⟩) he0
  obtain ⟨u,hu,p,hp,hsecond,hthree,hpBound,hcard,hL,v,hv,hinj,hrange,hproj,hstep,hlookup,
    f,hends,hheadF,hfirst,Fface,hF,hFmark,hFrange,hVertex⟩ :=
    exists_contactFace_marked_cycle_from_edge P hc0 hstar x (d ⟨0,hnp⟩) he
  obtain ⟨q,hq,hqbounds,sOld,vOld,hvisits,hmatch,hcoverS,hcoverV,hsc,hvc,hdiagram⟩ :=
    exists_contact_face_ordered_boundary_visits P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
      U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
      x hx he hthree f Fface hF hFmark hFrange hfirst
  have hs1 : (sOld ⟨1,by omega⟩).val = 1 := congrArg Fin.val hvisits.2.2.2.1
  have hv1 : (vOld ⟨1,by omega⟩).val = 1 := congrArg Fin.val hvisits.2.2.2.2.2
  have hfamily := exists_ordered_contact_face_gap_disks P hc0 hstar hn d hhead Φ hmark c hc hseg T hTΦ
    U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J g0 w0 hheight hbound hJ hTpatch
    x hx hthree f Fface hF hFmark hFrange hfirst hq sOld vOld hs1 hv1
    (fun r hr => (hcoverS r).mp hr) hsc hvc hdiagram
  exact ⟨x,⟨hx,hsub,hcl,he⟩,u,hu,p,⟨hp,hsecond,hthree,hpBound,hcard⟩,hL,v,
    ⟨hv,hinj,hrange,hproj,hstep,hlookup⟩,f,⟨hends,hheadF,hfirst⟩,Fface,⟨hF,hFmark,hFrange,hVertex⟩,
    ⟨hthree,q,hq,hqbounds,sOld,vOld,hvisits,hmatch,hcoverS,hcoverV,hsc,hvc,hdiagram,hfamily⟩⟩

end LinePackings
