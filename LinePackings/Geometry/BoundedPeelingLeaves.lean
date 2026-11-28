module

public import LinePackings.Geometry.Peeling.BoundedContactPeelingDirections
public import LinePackings.Census.SignedGraphMatches
public import LinePackings.Census.PackedDiskBridge.RowsGeometry
import LinePackings.Census.CornerCounts

/-! # Actual bounded terminal state and complete oriented face words -/

public section

namespace LinePackings

open scoped OnePoint

/-- A reachable terminal state with the complete signed contact matrix and the
ordered face words of the packing that produced it. -/
structure BoundedPeelingLeaf {N : ℕ} (P : LinePacking 3 N) (cycle cap : ℕ) where
  state : Census.RawState
  trace : Census.PackedDiskBridge.PeelingTrace N cycle cap state
  terminal : Census.terminal state = true
  permutation : Equiv.Perm (Fin N)
  switches : Fin N → Bool
  indexed : LinePacking 3 N
  representative_eq : ∀ i,
    indexed.val i = signValue (switches (permutation.symm i)) • P.val (permutation.symm i)
  congruent : Congruent P.val indexed.val
  stars : StrictContactStars indexed.val
  edges : state.edges.Perm (Census.actualContactEdges indexed.val)
  edge_sign : ∀ i j : Fin N, Census.edgeSign state i j = contactMatrix indexed.val i j
  active_iff : ∀ i : Fin N, (contactNeighbors indexed.val i).Nonempty ↔ i.val < state.nextVertex-cycle
  next_vertex_eq : state.nextVertex = cycle + (projectiveContactGraph indexed.val).support.ncard
  next_vertex_le : state.nextVertex ≤ cycle + N
  degree_corners : ∀ i : Fin N, Census.degree state i.val = (contactNeighbors indexed.val i).card ∧
    Census.corners cycle state i.val = (contactNeighbors indexed.val i).card
  lifted_point_eq : ∀ v : LiftedVertex N,
    liftedPoint indexed.val (permutation v.1,v.2.xor (switches v.1)) = liftedPoint P.val v
  lifted_adj_iff : ∀ u v : LiftedVertex N, (liftedContactGraph indexed.val).Adj
      (permutation u.1,u.2.xor (switches u.1)) (permutation v.1,v.2.xor (switches v.1)) ↔
    (liftedContactGraph P.val).Adj u v
  face_representatives : ∃ faces : List (ContactFaceBase P),
    (∀ x : ContactFaceBase P, ∃ y ∈ faces,
      contactFace P y = contactFace P x ∨ contactFace P y = contactFace P (contactFaceBaseAntipode P x)) ∧
    List.Forall₂ (fun word x => word.length = (contactFaceVertices P x).ncard ∧
      ∀ i : Fin N, i.val ∈ word.map (Census.quotient cycle) ↔
        ∃ v ∈ contactFaceVertices P x, permutation v.1 = i) state.faces faces
  ordered_face : ∀ word ∈ state.faces,
    ∃ x : ContactFaceBase P, ∃ n : ℕ, ∃ f : Fin n → ContactDart P,
      3 ≤ n ∧ n ≤ N ∧ word.length = (contactFaceVertices P x).ncard ∧
      (∀ i, (f i).snd = (f (finRotate n i)).fst) ∧
      Function.Injective (fun i => (f i).fst.1) ∧
      Set.range (fun i => (f i).fst) = contactFaceVertices P x ∧
      (∀ i, sphereContactArc P (f i) ⊆ frontier (contactFace P x)) ∧
      word.map (fun j => (Census.quotient cycle j,Census.sheet cycle j)) =
        List.ofFn (fun i => Census.encodeLiftedVertex
          (permutation (f i).fst.1,(f i).fst.2.xor (switches (f i).fst.1)))

theorem BoundedPeelingLeaf.reachable {N cap cycle : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P cycle cap) :
    Relation.ReflTransGen (FiniteSearch.Step Census.terminal (Census.children ⟨N,5,cap⟩ cycle))
      (Census.initial cycle) leaf.state := leaf.trace.reachable

theorem exists_bounded_peeling_leaf_with_supplied_charts {N cap cycle : ℕ} (P : LinePacking 3 N)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (hcap : 3 ≤ cap) (hfacesize : ∀ x : ContactFaceBase P, (contactFaceVertices P x).ncard ≤ cap)
    (hn : 3 ≤ (2*cycle : ℕ))
    (d : Fin (2*cycle : ℕ) → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate (2*cycle : ℕ) i)).fst)
    (Φ : AddCircle ((2*cycle : ℕ) : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (c : AddCircle ((2*cycle : ℕ) : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate (2*cycle : ℕ) i) 0)))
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
    (B₀ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hBopen : B₀ '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U})
    (hBsphere : B₀ '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c})
    (hBclock : ∀ y, (B₀ (standardDiskBoundaryPoint ((2*cycle : ℕ) : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < (2*cycle : ℕ)))) y)).val = c y)
    (H₀ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S)
    (hHvalue : ∀ z, (H₀ z).val = T.symm ((B₀ z).val : OnePoint ℂ))
    (hHopen : H₀ '' {z | ‖z.val‖ < 1} = {z : closure S | z.val ∈ S})
    (hHsphere : H₀ '' {z | ‖z.val‖ = 1} = {z : closure S | z.val ∈ Set.range Φ})
    (hHclock : ∀ y, (H₀ (standardDiskBoundaryPoint ((2*cycle : ℕ) : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < (2*cycle : ℕ)))) y)).val = Φ y)
    (hpole : T.symm ∞ ∉ closure S)
    (hhalf : ∀ y, Φ (y+((cycle : ℝ) : AddCircle ((2*cycle : ℕ) : ℝ))) = unitSphereAntipode (Φ y))
    (hMinimum : ∀ v : LiftedVertex N, ∀ p : (liftedContactGraph P.val).Walk v (liftedAntipode v),
      cycle ≤ p.length) : Nonempty (BoundedPeelingLeaf P cycle cap) := by
  obtain ⟨M,_hM,A,root,dn,hdn,dd,dPhi,dc,dU,dS,dB,rest1⟩ :=
    exists_bounded_contact_peeling_terminal_directions_with_supplied_charts P hc0 hstar hcap hfacesize hn d hhead
      Φ hmark c hc hseg T hTΦ U hUoff hUbounded hUcomponent S hSdef hoS hS hfS F₀ C hC ψ J
      g0 w0 hheight hbound hJ hTpatch B₀ hBopen hBsphere hBclock H₀ hHvalue hHopen hHsphere
      hHclock hpole hhalf hMinimum
  obtain ⟨dH,_hInit,hDisk,hSub,waiting,done,paths,hStart,_hState,_hOccurs,_hFaces,hSteps,rest2⟩ := rest1
  obtain ⟨_hProj,_hPathProperties,_hOldPrefix,_hBoundarySeen,_hOldClass,ν,ε,name,_hν,_hName,_hSeed,hAll,rest3⟩ := rest2
  obtain ⟨hSheet,_hInterior,hPrefix,_hNew,_hAssigned,_hBoundaryNames,hFresh0,hFreshBound,_hNextFresh,hWaitingAssigned,_hQuotientNodup,_hNameStep,rest4⟩ := rest3
  obtain ⟨signed,_hSigned,_hSignedAnti,_hRepresent,_hInjUsed,hInjClosed,Y,hYdesc,hCongruent,hYPacking,hYCoherence,hYPoint,rest5⟩ := rest4
  obtain ⟨hYAdj,states,hInitial,hFields,hStateProps,_hStateSteps,_hRawOld,_hReuse,hAlias,_hProjectiveMem,_hDuplicateFalse,hLoopFalse,rest6⟩ := rest5
  obtain ⟨_hMinimumY,hStarY,_hCount,hCorners,hSealed,hSearchStep,hTerminal,_hReach,_hAccept,hFaceComplete,_hNoAnti,hLift,rest7⟩ := rest6
  obtain ⟨_hNeighbors,hEdges,hDegree,hSupport,hOrder,hTail⟩ := rest7
  let last := Fin.last M
  have hy0 : 0 < coherence Y := hYCoherence.symm ▸ hc0
  have hEdgeSign := Census.edgeSign_eq_contactMatrix hYPacking.1 hy0 (hStateProps last).2.2.2.1 hLift
  have hNext := (hFields last).2.1
  let words (t : Fin M) := (paths t).map name
  have hFacesTake : (states last).faces = (List.ofFn words).take M := (hFields last).2.2.1
  have hFacesFinal : (states last).faces = List.ofFn words :=
    hFacesTake.trans (List.take_of_length_le (by rw [List.length_ofFn]))
  have hFaceReps : ∃ faces : List (ContactFaceBase P),
      (∀ x : ContactFaceBase P, ∃ y ∈ faces,
        contactFace P y = contactFace P x ∨ contactFace P y = contactFace P (contactFaceBaseAntipode P x)) ∧
      List.Forall₂ (fun word x => word.length = (contactFaceVertices P x).ncard ∧
        ∀ i : Fin N, i.val ∈ word.map (Census.quotient cycle) ↔
          ∃ v ∈ contactFaceVertices P x, ν v.1 = i) (states last).faces faces := by
    let R (word : List ℕ) (x : ContactFaceBase P) := word.length = (contactFaceVertices P x).ncard ∧
      ∀ i : Fin N, i.val ∈ word.map (Census.quotient cycle) ↔
        ∃ v ∈ contactFaceVertices P x, ν v.1 = i
    obtain ⟨_,_,_,_,_,⟨ρ,_,_,_,_,⟨L,_,hDirectionSteps⟩,_⟩,_⟩ := hTail
    have hMeta (t : Fin M) : ∃ x, done t.succ = done t.castSucc++[x] ∧ R (words t) x := by
      obtain ⟨_,_,_,x,hDone,n,_,_,f,_,hinj,hrange,hPath,_⟩ := hDirectionSteps t
      refine ⟨x,hDone,?_,?_⟩
      · change ((paths t).map name).length = (contactFaceVertices P x).ncard
        rw [List.length_map,hPath,List.length_ofFn,← hrange,Set.ncard_range_of_injective hinj]
        exact Nat.card_fin _ |>.symm
      · intro i
        change i.val ∈ ((paths t).map name).map (Census.quotient cycle) ↔
          ∃ v ∈ contactFaceVertices P x, ν v.1 = i
        rw [List.map_map,List.mem_map]
        have hmem (v : LiftedVertex N) : v ∈ paths t ↔ v ∈ contactFaceVertices P x := by
          rw [hPath,List.mem_ofFn,← hrange]
          rfl
        constructor
        · rintro ⟨v,hv,hi⟩
          exact ⟨v,(hmem v).mp hv,Fin.ext ((hAll v).1.symm.trans hi)⟩
        · rintro ⟨v,hv,hi⟩
          exact ⟨v,(hmem v).mpr hv,(hAll v).1.trans (congrArg Fin.val hi)⟩
    have h := Census.forall₂_take_of_face_steps R words done hStart.2.1 hMeta last
    exact ⟨done last,hFaceComplete,hFacesTake.symm ▸ h⟩
  have prefixBounds (t : Fin (M+1)) : Census.PackedDiskBridge.PrefixBounds N cycle (states t) := by
    obtain ⟨queueKeys,origin,trace,_,_,_,during⟩ := hTail
    let raw := (Census.initial cycle).diskEdges ++ (states t).faces.flatMap Census.boundaryEdges
    have disk : (states t).diskEdges = raw.eraseDups := by
      dsimp only [raw]
      rw [(hFields t).2.2.1]
      exact (hFields t).2.2.2.1
    have edges : (states t).edges = (raw.map (Census.edgeCode cycle)).eraseDups := by
      dsimp only [raw]
      rw [(hFields t).2.2.1]
      exact (hFields t).2.2.2.2
    have stored (a b : ℕ) (h : (a,b) ∈ ((states t).faces ++ (states t).regions).flatMap
        Census.directedBoundaryEdges) : Census.orderedPair a b ∈ raw := by
      rw [List.flatMap_append,List.mem_append] at h
      have done (x y : ℕ) (he : (x,y) ∈ (states t).faces.flatMap Census.directedBoundaryEdges) :
          Census.orderedPair x y ∈ raw := List.mem_append_right _
        (Census.orderedPair_mem_flatMap_boundaryEdges_of_mem_flatMap_directedBoundaryEdges _ x y he)
      rcases h with hf | hq
      · exact done _ _ hf
      · rcases origin t a b hq with hi | hf
        · exact List.mem_append_left _
            (Census.orderedPair_mem_boundaryEdges_of_mem_directedBoundaryEdges _ a b hi)
        · exact Census.orderedPair_comm b a ▸ done _ _ hf
    have arcs (i : Fin A) (j : Fin (dn i)) : sphereContactArc P (dd i j) ⊆ closure S := by
      rcases hDisk i with ⟨_,_,_,mark,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,front,_⟩
      apply Set.Subset.trans _ (frontier_subset_closure.trans (hSub i).2)
      rw [front]
      exact (sphereContactArc_subset_marked_curve_iff P (by have := hdn i; omega)
        (dd i) (dPhi i) mark (dd i j)).mpr ⟨j,Or.inl rfl⟩
    have meaning (a b : ℕ) (h : (a,b) ∈ ((states t).faces ++ (states t).regions).flatMap
        Census.directedBoundaryEdges) :
        ∃ e : ContactDart P, name e.fst = a ∧ name e.snd = b ∧ sphereContactArc P e ⊆ closure S := by
      rw [List.flatMap_append,List.mem_append] at h
      rcases h with hf | hq
      · obtain ⟨word,hw,he⟩ := List.mem_flatMap.mp hf
        rw [(hFields t).2.2.1] at hw
        obtain ⟨r,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hw)
        obtain ⟨current,_,_,_,n,_,f,hh,hpath,_,ha,_⟩ := during r
        rw [hpath,List.map_ofFn] at he
        obtain ⟨j,h₁,h₂⟩ := (mem_named_directed_dart_edges_iff P f hh name a b).mp he
        exact ⟨f j,h₁,h₂,(ha j).trans (hSub current).2⟩
      · rw [(hFields t).1,List.flatMap_map] at hq
        obtain ⟨i,_,he⟩ := List.mem_flatMap.mp hq
        obtain ⟨j,h₁,h₂⟩ := (mem_named_directed_dart_edges_iff P (dd i) (hDisk i).1 name a b).mp he
        exact ⟨dd i j,h₁,h₂,arcs i j⟩
    have inc := Census.PackedDiskBridge.incidence_of_named_darts hn P S name Y (states t) raw
      edges (hStateProps t).2.2.1 (queueKeys t) (trace t) stored meaning hAlias
    let seed := List.ofFn (fun i : Fin cycle => (d ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))⟩).fst.1)
    let past := (((List.ofFn paths).take t.val).flatten).map Prod.fst
    have freshLower : 2*cycle ≤ (states t).nextVertex := by
      have hseed : seed.eraseDups.length ≤ (seed++past).eraseDups.length :=
        (eraseDups_nodup seed).length_le_of_subset (fun x hx =>
          List.mem_eraseDups.mpr (List.mem_append_left past (List.mem_eraseDups.mp hx)))
      have hz : cycle + seed.eraseDups.length = 2*cycle := by
        simpa only [Fin.val_zero,List.take_zero,List.flatten_nil,List.map_nil,List.append_nil] using hFresh0
      rw [(hFields t).2.1]
      change 2*cycle ≤ cycle+(seed++past).eraseDups.length
      omega
    have assigned := Census.PackedDiskBridge.assigned_endpoints cycle (states t) freshLower disk edges (by
      intro word hw a ha
      have q := List.mem_flatten.mpr ⟨word,hw,ha⟩
      rw [(hFields t).2.2.1] at q
      have mapping : List.ofFn (fun r : Fin M => (paths r).map name) =
          (List.ofFn paths).map (List.map name) := (List.map_ofFn ..).symm
      change a ∈ ((List.ofFn (fun r : Fin M => (paths r).map name)).take t.val).flatten at q
      rw [mapping,← List.map_take,← List.map_flatten] at q
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp q
      have old := (hPrefix _ _ (flat_traversal_time_split paths t) v.1).mp
        (List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
      rw [(hAll v).1,(hFields t).2.1]
      change (ν v.1).val < cycle+(seed++past).eraseDups.length-cycle
      simpa only [Nat.add_sub_cancel_left] using old)
    constructor
    · exact freshLower
    · rw [(hFields t).2.1]
      exact hFreshBound t
    · intro word hw
      rw [(hFields t).1] at hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      refine ⟨by simpa only [List.length_ofFn] using hdn i,List.nodup_ofFn.mpr ?_,?_⟩
      · intro a b he
        exact (hDisk i).2.1 (hInjClosed (arcs i a (fst_mem_sphereContactArc P _))
          (arcs i b (fst_mem_sphereContactArc P _)) he)
      · intro a ha
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
        rw [(hFields t).2.1]
        exact hWaitingAssigned t i hi j
    · intro a b hab
      have both : (a,b) ∈ ((states t).faces ++ (states t).regions).flatMap Census.directedBoundaryEdges := by
        rw [List.flatMap_append,List.mem_append]
        exact Or.inr hab
      obtain ⟨e,rfl,rfl,_⟩ := meaning a b both
      exact Nat.ne_of_beq_eq_false (hLoopFalse e)
    · exact assigned.1
    · exact assigned.2
    · intro edge he
      obtain ⟨word,hw,he⟩ := List.mem_flatMap.mp he
      rw [Census.boundaryEdges_eq_map_directedBoundaryEdges] at he
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp he
      rw [disk,List.mem_eraseDups]
      exact stored a b (by
        rw [List.flatMap_append,List.mem_append]
        exact Or.inr (List.mem_flatMap.mpr ⟨word,hw,hab⟩))
    · exact Census.PackedDiskBridge.degree_le_five_of_realizes _ (hStateProps t).2.2.1
        (hStateProps t).2.2.2.2 hYPacking.1 hYPacking.coherence_lt_one
    · exact hCorners t
    · exact inc
    · intro v hv closed
      apply (hSealed t v ?_ (Census.PackedDiskBridge.off_frontier_of_corners_eq_degree (inc v) closed)).1
      rwa [← (hFields t).2.1]
  let trace : Census.PackedDiskBridge.PeelingTrace N cycle cap (states last) :=
    ⟨M,states,hInitial,rfl,hSearchStep,prefixBounds⟩
  refine ⟨⟨states last,trace,hTerminal,ν,ε,⟨Y,hYPacking⟩,hYdesc,hCongruent,hStarY,hEdges,
    hEdgeSign,fun i => (hSupport i).trans (by rw [hNext]),hNext.trans hOrder,
    by rw [hNext,Nat.add_comm cycle N]; exact hFreshBound last,hDegree,hYPoint,hYAdj,hFaceReps,?_⟩⟩
  intro word hword
  rw [hFacesFinal] at hword
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hword
  dsimp only [words]
  obtain ⟨_,_,_,_,x,_,u,_,p,hP,_,v,hV,f,hF,hWord,_⟩ := hSteps t
  have hprojective : Function.Injective (fun i => (f i).fst.1) := by
    intro i j hij
    apply hV.2.2.2.1
    simpa only [(hF.1 i).1,(hF.1 j).1] using hij
  have hrange : Set.range (fun i => (f i).fst) = contactFaceVertices P x := by
    exact (congrArg Set.range (funext (fun i => (hF.1 i).1))).trans hV.2.2.1
  have hdecoding : ((paths t).map name).map (fun j => (Census.quotient cycle j,Census.sheet cycle j)) =
      (paths t).map (fun v => Census.encodeLiftedVertex (ν v.1,v.2.xor (ε v.1))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro w hw
    have hTrace : w ∈ (List.ofFn paths).flatten :=
      List.mem_flatten.mpr ⟨paths t,List.mem_ofFn.mpr ⟨t,rfl⟩,hw⟩
    exact Prod.ext (hAll w).1 (hSheet w hTrace)
  refine ⟨x,p.length,f,hP.2.2.1,hP.2.2.2.1,?_,hF.2.1,hprojective,hrange,?_,?_⟩
  · rw [List.length_map,hWord,List.length_ofFn,hP.2.2.2.2]
  · intro i
    apply (sphereContactArc_subset_frontier_iff_endpoints P hc0 hstar x (f i)).mpr
    have hmem (j) : (f j).fst ∈ contactFaceVertices P x := hrange ▸ Set.mem_range_self j
    exact ⟨hmem i,(hF.2.1 i).symm ▸ hmem (finRotate p.length i)⟩
  · rw [hdecoding,hWord,List.map_ofFn]
    rfl

end LinePackings
