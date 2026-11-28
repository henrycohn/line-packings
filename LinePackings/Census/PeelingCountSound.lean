module

public import LinePackings.Census.PeelingCountRefinement

/-! # Soundness of counts from bounded raw roots -/

public section

namespace LinePackings.Census.PeelingCount

private theorem size_insertDiskEdge (rows : PackedRows.Rows) (a b : ℕ) :
    (insertDiskEdge rows a b).size = rows.size := by
  simp only [insertDiskEdge, size_addToRow]

private theorem size_loadDiskEdges (rows : PackedRows.Rows) (edges : List (ℕ × ℕ)) :
    (edges.foldl (fun rows e => insertDiskEdge rows e.1 e.2) rows).size = rows.size := by
  induction edges generalizing rows with
  | nil => rfl
  | cons e edges ih => rw [List.foldl_cons, ih, size_insertDiskEdge]

private theorem bit_loadDiskEdges (rows : PackedRows.Rows) (edges : List (ℕ × ℕ))
    (h : ∀ e ∈ edges, e.1 ≤ e.2) {x y : ℕ} (hx : x < rows.size) :
    (row (edges.foldl (fun rows e => insertDiskEdge rows e.1 e.2) rows) x).testBit y =
      ((row rows x).testBit y || edges.contains (orderedPair x y)) := by
  induction edges generalizing rows with
  | nil => simp
  | cons e edges ih =>
    have he := h e (List.mem_cons_self ..)
    have hpair : orderedPair e.1 e.2 = e := by
      simp only [orderedPair, Nat.min_eq_left he, Nat.max_eq_right he, Prod.mk.eta]
    have htest : decide (orderedPair x y = e) = (orderedPair x y == e) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq])
    rw [List.foldl_cons, ih _ (fun f hf => h f (List.mem_cons_of_mem _ hf))
      (by simpa only [size_insertDiskEdge]), insertDiskEdge_testBit hx, hpair, htest]
    simp only [List.contains_cons, Bool.or_assoc]

private theorem row_zeros (size : ℕ) {v : ℕ} (_hv : v < size) :
    row (PackedRows.Rows.zeros size) v = 0 :=
  PackedRows.Rows.get_zeros size v

private theorem row_recordContact (fast : State) (a b v : ℕ) (negative : Bool)
    (hv : v < fast.degrees.size) :
    row (recordContact fast a b negative).degrees v =
      row fast.degrees v + (if v = a ∨ v = b then 1 else 0) := by
  by_cases hab : a = b
  · subst b
    simp only [recordContact, beq_self_eq_true, ite_true, row_increment _ hv, or_self]
  · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr hab
    simp only [recordContact, hne, Bool.false_eq_true, ite_false]
    rw [row_increment _ (by simpa only [size_increment] using hv), row_increment _ hv]
    by_cases hv₁ : v = a <;> by_cases hv₂ : v = b <;> simp_all

private theorem signedEdge_eq_ordered (e : SignedEdge) (he : e.first ≤ e.second) :
    signedEdge e.first e.second e.negative = e := by
  cases e
  simp only [signedEdge, Nat.min_eq_left he, Nat.max_eq_right he]

private theorem Refines.record_contact {bounds : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : Refines bounds cycle fast raw) (e : SignedEdge)
    (ho : e.first ≤ e.second) (he : e.second < bounds.order) :
    Refines bounds cycle (recordContact fast e.first e.second e.negative)
      { raw with edges := raw.edges ++ [e] } := by
  have h₁ : e.first < bounds.order := Nat.lt_of_le_of_lt ho he
  have hnorm := signedEdge_eq_ordered e ho
  have hsize : (recordContact fast e.first e.second e.negative).degrees.size = bounds.order := by
    unfold recordContact
    simp only [size_increment]
    split <;> simp only [size_increment, h.degreesSize]
  have hedge : EdgeRefines bounds cycle (recordContact fast e.first e.second e.negative)
      { raw with edges := raw.edges ++ [e] } := by
    refine ⟨h.diskSize, hsize, h.occupies, ?_, ?_, ?_, by simp only [recordContact, h.contactEdges, hnorm]⟩
    · intro v hv
      rw [row_recordContact _ _ _ _ _ (h.degreesSize ▸ hv), h.degree hv]
      rw [← hnorm, degree_appendEdge, hnorm]
    · simpa only [recordContact, hnorm] using h.graph.insert_signed h₁ he e.negative
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.edgeBounds x hx
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨h₁, he⟩
  exact ⟨hedge, h.regions, h.fresh, h.regionsBounded, h.freshBounded,
    h.cornersSize, h.weightsSize, h.corners, h.weight, h.processedFaces⟩

private theorem Refines.load_edges {bounds : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : Refines bounds cycle fast raw) (edges : List SignedEdge)
    (he : ∀ e ∈ edges, e.first ≤ e.second ∧ e.second < bounds.order) :
    Refines bounds cycle (edges.foldl (fun s e => recordContact s e.first e.second e.negative) fast)
      { raw with edges := raw.edges ++ edges } := by
  induction edges generalizing fast raw with
  | nil => simpa only [List.foldl_nil, List.append_nil] using h
  | cons e edges ih =>
    have hₑ := he e (List.mem_cons_self ..)
    have ht := h.record_contact e hₑ.1 hₑ.2
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
      ih ht (fun x hx => he x (List.mem_cons_of_mem _ hx))

private theorem Refines.load_faces {bounds : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : Refines bounds cycle fast raw) (faces : List (List ℕ))
    (hf : ∀ face ∈ faces, ∀ a ∈ face, a < bounds.order + cycle) :
    Refines bounds cycle (faces.foldl (recordCorners (config bounds cycle)) fast)
      { raw with faces := raw.faces ++ faces } := by
  induction faces generalizing fast raw with
  | nil => simpa only [List.foldl_nil, List.append_nil] using h
  | cons face faces ih =>
    have ht := h.record_corners (hf face (List.mem_cons_self ..))
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
      ih ht (fun word hw => hf word (List.mem_cons_of_mem _ hw))

theorem refines_load {bounds : Bounds} {cycle : ℕ} {raw : RawState}
    (h : validRoot bounds cycle raw = true) :
    Refines bounds cycle (load (config bounds cycle) raw) raw := by
  simp only [validRoot, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨_, _, _, _, hfresh, hregions, hfaces, hdisk, hedges⟩ := h
  let start : State :=
    { regions := raw.regions
      nextVertex := raw.nextVertex
      diskEdges := raw.diskEdges.foldl (fun rows e => insertDiskEdge rows e.1 e.2)
        (PackedRows.Rows.zeros (bounds.order + cycle))
      graph := LiftedNeighborhoods.empty (2 * bounds.order)
      degrees := PackedRows.Rows.zeros bounds.order
      corners := PackedRows.Rows.zeros bounds.order
      weights := PackedRows.Rows.zeros bounds.order
      processedFaces := []
      contactEdges := [] }
  have hstart : Refines bounds cycle start { raw with faces := [], edges := [] } := by
    refine ⟨⟨?_, rfl, ?_, ?_, LiftedNeighborhoods.models_empty_signed _,
      by simp, rfl⟩, rfl, rfl, ?_, hfresh, rfl, rfl, ?_, ?_, rfl⟩
    · exact (size_loadDiskEdges _ _).trans rfl
    · intro a b ha _
      change (row (raw.diskEdges.foldl (fun rows e => insertDiskEdge rows e.1 e.2)
        (PackedRows.Rows.zeros (bounds.order + cycle))) a).testBit b = _
      rw [bit_loadDiskEdges _ _ (fun e he => (hdisk e he).1) ((PackedRows.Rows.size_zeros _).symm ▸ ha),
        row_zeros _ ha, Nat.zero_testBit, Bool.false_or]
    · intro v hv
      exact row_zeros _ hv
    · intro word hw a ha
      exact (hregions word hw a ha).trans_le hfresh
    · intro v hv
      exact row_zeros _ hv
    · intro v hv
      exact row_zeros _ hv
  have hcontacts := hstart.load_edges raw.edges (fun e he =>
    ⟨(hedges e he).1, by have hb := (hedges e he).2; omega⟩)
  have hcorners := hcontacts.load_faces raw.faces
    (fun word hw a ha => (hfaces word hw a ha).trans_le hfresh)
  simpa only [load, config, List.nil_append] using hcorners

/-- A checked streaming total is the literal path count. All child occurrences
are retained and a malformed expansion cannot certify a count. -/
theorem countTree_eq_of_countFrom {bounds : Bounds} {cycle depth total : ℕ} {root : RawState}
    (h : countFrom bounds cycle depth root = some total) :
    FiniteSearch.countTree terminal (children bounds cycle) (fun s => !failsCornerWeight cycle s)
      depth root = some total := by
  unfold countFrom prepare at h
  by_cases hv : validRoot bounds cycle root = true
  · have hc : cycle ≤ bounds.order := by
      simp only [validRoot, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] at hv
      exact hv.2.1
    simp only [hv, ite_true] at h
    change count (config bounds cycle) depth (load (config bounds cycle) root) 0 = some total at h
    rw [count_eq_of_refines hc (refines_load hv)] at h
    simpa only [Nat.zero_add, Option.map_id'] using h
  · simp only [hv, Bool.false_eq_true, ite_false] at h
    contradiction

theorem finite_cover_of_countFrom {bounds : Bounds} {cycle depth total : ℕ} {root : RawState}
    (h : countFrom bounds cycle depth root = some total) :
    ∃ states : Finset RawState, states.card ≤ total ∧
      ∀ next, FiniteSearch.EligibleFrom terminal (children bounds cycle)
        (fun s => !failsCornerWeight cycle s) root next → next ∈ states :=
  FiniteSearch.finite_cover_of_countTree (countTree_eq_of_countFrom h)

end LinePackings.Census.PeelingCount
