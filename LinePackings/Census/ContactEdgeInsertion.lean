module

public import LinePackings.Census.PrefixEdgeMembership
public import LinePackings.Census.ContactDegrees
public import LinePackings.Census.MinimumContactPaths
public import LinePackings.Census.RawContactEndpoints

/-! # Actual contact edges pass every edge-insertion guard along a simple face

The inputs describe realized edges, a simple projective face, and the
already proved old-boundary/projective-pair interpretation. Degree slack
and the opposite-sheet test are proved from actual neighbors and the
original minimum antipodal-walk length.
-/

public section

namespace LinePackings.Census

theorem addEdge_edgePrefix {N n : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (cycle : ℕ) (hcycle : 2 ≤ cycle)
    (hMinimum : ∀ v : LiftedVertex N,
      ∀ p : (liftedContactGraph X).Walk v (liftedAntipode v), cycle ≤ p.length)
    (base : RawState) (boundary : List (ℕ × ℕ)) (word : Fin n → ℕ × ℕ)
    (hBase : RealizesContactEdges X base.edges)
    (hWord : RealizesContactEdges X ((List.ofFn word).map (edgeCode cycle)))
    (hOrdered : ∀ e ∈ base.edges, e.first ≤ e.second)
    (hClosure : ∀ p ∈ base.diskEdges, edgeCode cycle p ∈ base.edges)
    (hKey : Function.Injective (fun i => orderedPair (edgeCode cycle (word i)).first
      (edgeCode cycle (word i)).second))
    (hReuse : ∀ i, word i ∈ base.diskEdges → word i ∈ boundary)
    (hProjective : ∀ i,
      orderedPair (edgeCode cycle (word i)).first (edgeCode cycle (word i)).second ∈
        base.edges.map (fun e => orderedPair e.first e.second) → word i ∈ base.diskEdges)
    (i : Fin n) (a b : ℕ) (hEdge : word i = orderedPair a b) :
    addEdge ⟨N,5,8⟩ cycle boundary (edgePrefix cycle base (List.ofFn word) i.val) a b =
      some (edgePrefix cycle base (List.ofFn word) (i.val+1)) := by
  classical
  let current := edgePrefix cycle base (List.ofFn word) i.val
  have hi : i.val < (List.ofFn word).length := by rw [List.length_ofFn]; exact i.isLt
  have hWordIndex : (List.ofFn word)[i.val] = word i := by rw [List.getElem_ofFn]
  have hReal : RealizesContactEdges X current.edges :=
    edgePrefix_realizes cycle base (List.ofFn word) hBase hWord i.val
  have hPairs : (current.edges.map (fun e => orderedPair e.first e.second)).Nodup :=
    edgePrefix_nodup_endpointPairs cycle base (List.ofFn word) hc0 hBase hWord hOrdered i.val
  have hEdgeReal : RealizesContactEdges X [edgeCode cycle (orderedPair a b)] := by
    intro e he
    have heq := List.mem_singleton.mp he
    apply hWord e
    exact List.mem_map.mpr ⟨word i,List.mem_ofFn.mpr ⟨i,rfl⟩,(congrArg (edgeCode cycle) hEdge).trans heq.symm⟩
  obtain ⟨u,v,hu,hv,hContact⟩ := exists_positive_contact_of_edgeCode a b hEdgeReal
  have hLoop : ¬ quotient cycle a = quotient cycle b := by
    intro h
    have hne := liftedContactGraph_adj_fst_ne hunit hContact
    exact hne (Fin.ext (hu.trans (h.trans hv.symm)))
  by_cases hOld : orderedPair a b ∈ current.diskEdges
  · have hBaseOld : word i ∈ base.diskEdges :=
      (edgePrefix_disk_membership cycle base word hKey i).mp (hEdge.symm ▸ hOld)
    have hBoundary : orderedPair a b ∈ boundary := hEdge ▸ hReuse i hBaseOld
    have hCode : edgeCode cycle (orderedPair a b) ∈ current.edges :=
      edgePrefix_contains_code cycle base (List.ofFn word) hClosure i.val _ hOld
    have hSame := edgePrefix_succ_of_old cycle base (List.ofFn word) i.val hi
      (by simpa only [hWordIndex,hEdge] using hOld) (by simpa only [hWordIndex,hEdge] using hCode)
    change addEdge ⟨N,5,8⟩ cycle boundary current a b = _
    rw [addEdge,ite_eq_left (List.contains_iff_mem.mpr hOld),ite_eq_left (List.contains_iff_mem.mpr hBoundary)]
    exact congrArg some hSame.symm
  · have hMissing : orderedPair (quotient cycle a) (quotient cycle b) ∉
        current.edges.map (fun e => orderedPair e.first e.second) := by
      intro h
      have hWordPair : orderedPair (edgeCode cycle (word i)).first (edgeCode cycle (word i)).second ∈
          current.edges.map (fun e => orderedPair e.first e.second) := by
        simpa only [hEdge,edgeCode_endpoints] using h
      have hBasePair := (edgePrefix_projective_membership cycle base word hKey i).mp hWordPair
      exact hOld (hEdge ▸ (edgePrefix_disk_membership cycle base word hKey i).mpr (hProjective i hBasePair))
    have hDuplicate : current.edges.any (fun e => orderedPair e.first e.second ==
        orderedPair (quotient cycle a) (quotient cycle b)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨e,he,hEq⟩ := List.any_eq_true.mp h
      exact hMissing (List.mem_map.mpr ⟨e,he,beq_iff_eq.mp hEq⟩)
    have hNeighbor : v ∈ contactNeighbors X u := liftedContactGraph_adj_contactNeighbor (X := X) (u := (u,false))
      (v := (v,(sheet cycle a).xor (sheet cycle b))) hunit hContact
    have hNeighbor' : u ∈ contactNeighbors X v := liftedContactGraph_adj_contactNeighbor (X := X)
      (u := (v,(sheet cycle a).xor (sheet cycle b))) (v := (u,false)) hunit hContact.symm
    have hMissingUV : orderedPair u.val v.val ∉ current.edges.map (fun e => orderedPair e.first e.second) := by
      simpa only [hu,hv] using hMissing
    have hMissingVU : orderedPair v.val u.val ∉ current.edges.map (fun e => orderedPair e.first e.second) := by
      rw [orderedPair_comm]
      exact hMissingUV
    have hDegreeU := degree_lt_five_of_missing_contact current hunit hc1 hReal hPairs u v hNeighbor hMissingUV
    have hDegreeV := degree_lt_five_of_missing_contact current hunit hc1 hReal hPairs v u hNeighbor' hMissingVU
    have hDegreeA : ¬ 5 ≤ degree current (quotient cycle a) := by rw [← hu]; omega
    have hDegreeB : ¬ 5 ≤ degree current (quotient cycle b) := by rw [← hv]; omega
    have hPath : pathWithin current.edges (cycle-2) (quotient cycle a,false)
        (quotient cycle b,!((sheet cycle a).xor (sheet cycle b))) = false := by
      have h := pathWithin_opposite_contact_false_of_minimum hunit hc0 hReal cycle hMinimum
        (u,false) (v,(sheet cycle a).xor (sheet cycle b)) hContact
        (by omega : cycle-2+1 < cycle)
      simpa only [Bool.false_xor,hu,hv] using h
    have hCodeNew : edgeCode cycle (orderedPair a b) ∉ current.edges := by
      intro h
      exact hMissing (List.mem_map.mpr ⟨_,h,edgeCode_endpoints _ _ _⟩)
    have hNext := edgePrefix_succ_of_new cycle base (List.ofFn word) i.val hi
      (by simpa only [hWordIndex,hEdge] using hOld) (by simpa only [hWordIndex,hEdge] using hCodeNew)
    change addEdge ⟨N,5,8⟩ cycle boundary current a b = _
    rw [addEdge,ite_eq_right (by simpa only [List.contains_iff_mem] using hOld)]
    simp only [hLoop,beq_iff_eq,decide_false,hDuplicate,hDegreeA,hDegreeB,hPath,
      Bool.or_false,ite_false]
    rw [hNext]
    rw [hWordIndex,hEdge,edgeCode_orderedPair]

end LinePackings.Census
