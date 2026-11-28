module

public import LinePackings.Census.PeelingCount
public import LinePackings.Census.LiftedPathMasks
import LinePackings.Census.OrderedPairs

/-! # Refinement of the streaming counter's edge insertion -/

public section

namespace LinePackings.Census.PeelingCount

open LiftedNeighborhoods (Has liftIndex closedAdj indexLift_liftIndex liftIndex_lt
  mem_liftNeighbors_iff testBit_singleton)

theorem name_config {bounds : Bounds} {cycle a : ℕ} (ha : a < bounds.order + cycle) :
    (config bounds cycle).name a = (quotient cycle a, sheet cycle a) := by
  simp [Config.name, config, Array.getD_eq_getD_getElem?, ha]

theorem quotient_lt_order {bounds : Bounds} {cycle a : ℕ} (hc : cycle ≤ bounds.order)
    (ha : a < bounds.order + cycle) : quotient cycle a < bounds.order := by
  unfold quotient
  split <;> omega

theorem row_setIfInBounds {rows : PackedRows.Rows} {i v : ℕ} (a : ℕ) (hv : v < rows.size) :
    row (rows.setIfInBounds i a) v = if v = i then a else row rows v :=
  PackedRows.Rows.get_setIfInBounds a hv

@[simp] theorem size_addToRow (rows : PackedRows.Rows) (i mask : ℕ) :
    (addToRow rows i mask).size = rows.size :=
  rfl

@[simp] theorem size_increment (rows : PackedRows.Rows) (i n : ℕ) :
    (increment rows i n).size = rows.size :=
  rfl

theorem row_increment {rows : PackedRows.Rows} {i v : ℕ} (a : ℕ) (hv : v < rows.size) :
    row (increment rows i a) v = row rows v + (if v = i then a else 0) := by
  change (rows.addAt i a).get v = rows.get v + _
  rw [PackedRows.Rows.get_addAt _ _ _ hv]
  by_cases h : v=i <;> simp [h]

theorem testBit_addToRow {rows : PackedRows.Rows} {i v b mask : ℕ} (hv : v < rows.size) :
    (row (addToRow rows i mask) v).testBit b =
      ((row rows v).testBit b || (decide (v = i) && mask.testBit b)) := by
  change ((rows.orAt i mask).get v).testBit b = _
  rw [PackedRows.Rows.get_orAt _ _ _ hv]
  simp only [row]
  by_cases h : v = i
  · subst v
    simp only [ite_true, Nat.testBit_or, decide_true, Bool.true_and]
  · simp only [h, ite_false, decide_false, Bool.false_and, Bool.or_false]

theorem insertDiskEdge_testBit {rows : PackedRows.Rows} {a b x y : ℕ} (hx : x < rows.size) :
    (row (insertDiskEdge rows a b) x).testBit y =
      ((row rows x).testBit y || decide (orderedPair x y = orderedPair a b)) := by
  change (row (addToRow (addToRow rows a _) b _) x).testBit y = _
  rw [testBit_addToRow (by simpa only [size_addToRow] using hx), testBit_addToRow hx]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, testBit_singleton,
    orderedPair_eq_iff]
  grind

private theorem closedAdj_liftIndex_iff {edges : List SignedEdge} {a b : ℕ}
    (hab : a ≠ b) (sign : Bool) :
    closedAdj edges (liftIndex (a,false)) (liftIndex (b,sign)) ↔
      ∃ e ∈ edges, orderedPair e.first e.second = orderedPair a b ∧ sign = e.negative := by
  simp only [closedAdj, LiftedNeighborhoods.liftIndex_eq_iff, Prod.mk.injEq, hab, false_and,
    false_or, indexLift_liftIndex, mem_liftNeighbors_iff, Bool.false_xor, orderedPair_eq_iff]
  exact exists_congr (fun e => and_congr_right (fun _ => by grind))

theorem duplicate_eq_any {graph : LiftedNeighborhoods} {edges : List SignedEdge}
    {order a b : ℕ} (h : LiftedNeighborhoods.Models graph (2 * order) (closedAdj edges))
    (ha : a < order) (hb : b < order) (hab : a ≠ b) :
    ((graph.one.row (2 * a)).testBit (2 * b) ||
      (graph.one.row (2 * a)).testBit (2 * b + 1)) =
    edges.any (fun e => orderedPair e.first e.second == orderedPair a b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  change (Has graph.one (liftIndex (a,false)) (liftIndex (b,false)) ∨
    Has graph.one (liftIndex (a,false)) (liftIndex (b,true))) ↔ _
  have ha' : liftIndex (a,false) < 2 * order := liftIndex_lt.mpr ha
  rw [h.one ha' (liftIndex_lt.mpr hb), h.one ha' (liftIndex_lt.mpr hb),
    closedAdj_liftIndex_iff hab false, closedAdj_liftIndex_iff hab true]
  constructor
  · rintro (⟨e, he, hEnds, _⟩ | ⟨e, he, hEnds, _⟩) <;> exact ⟨e, he, hEnds⟩
  · rintro ⟨e, he, hEnds⟩
    cases hs : e.negative
    · exact Or.inl ⟨e, he, hEnds, hs.symm⟩
    · exact Or.inr ⟨e, he, hEnds, hs.symm⟩

/-- The disk-edge and degree caches agree with the literal edge lists.
The lifted masks describe the bounded walks through all discovered contacts. -/
structure EdgeRefines (bounds : Bounds) (cycle : ℕ) (fast : State) (raw : RawState) : Prop where
  diskSize : fast.diskEdges.size = bounds.order + cycle
  degreesSize : fast.degrees.size = bounds.order
  occupies {a b : ℕ} : a < bounds.order + cycle → b < bounds.order + cycle →
    (row fast.diskEdges a).testBit b = raw.diskEdges.contains (orderedPair a b)
  degree {a : ℕ} : a < bounds.order → row fast.degrees a = Census.degree raw a
  graph : LiftedNeighborhoods.Models fast.graph (2 * bounds.order) (closedAdj raw.edges)
  edgeBounds : ∀ e ∈ raw.edges, e.first < bounds.order ∧ e.second < bounds.order
  contactEdges : fast.contactEdges = raw.edges

theorem degree_appendEdge (raw : RawState) (a b v : ℕ) (negative : Bool) :
    Census.degree { raw with edges := raw.edges ++ [signedEdge a b negative] } v =
      Census.degree raw v + (if v = a ∨ v = b then 1 else 0) := by
  have h : ((min a b == v) || (max a b == v)) = decide (v = a ∨ v = b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp [Census.degree, List.countP_append, signedEdge, h]

theorem EdgeRefines.insert_contact {bounds : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : EdgeRefines bounds cycle fast raw) {a b u v : ℕ}
    (hu : u < bounds.order) (hv : v < bounds.order) (huv : u ≠ v) (negative : Bool) :
    EdgeRefines bounds cycle (insertContact fast a b u v negative)
      { raw with diskEdges := raw.diskEdges ++ [orderedPair a b]
                 edges := raw.edges ++ [signedEdge u v negative] } := by
  have hne : (u == v) = false := beq_eq_false_iff_ne.mpr huv
  refine ⟨by simpa only [insertContact, recordContact, insertDiskEdge, size_addToRow] using h.diskSize,
    by simpa only [insertContact, recordContact, hne, Bool.false_eq_true, ite_false, size_increment]
      using h.degreesSize, ?_, ?_, h.graph.insert_signed hu hv negative, ?_,
    congrArg (· ++ [signedEdge u v negative]) h.contactEdges⟩
  · intro x y hx hy
    simp only [insertContact, recordContact]
    rw [insertDiskEdge_testBit (h.diskSize ▸ hx), h.occupies hx hy]
    simp only [List.contains_append]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_singleton, decide_eq_true_eq]
  · intro x hx
    simp only [insertContact, recordContact, hne, Bool.false_eq_true, ite_false]
    have hs : x < fast.degrees.size := h.degreesSize ▸ hx
    rw [row_increment _ (by simpa only [size_increment] using hs), row_increment _ hs, h.degree hx]
    change _ = Census.degree { raw with edges := raw.edges ++ [signedEdge u v negative] } x
    rw [degree_appendEdge]
    by_cases h₁ : x = u <;> by_cases h₂ : x = v <;> simp_all
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h.edgeBounds e he
    · simp only [signedEdge]
      omega

/-- The fast edge operation makes the same decision for boundary reuse,
occupied interior edges, self-edges, duplicate contacts of either sign,
degree limits and short opposite paths. New contacts preserve the caches. -/
theorem EdgeRefines.add_edge {bounds : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : EdgeRefines bounds cycle fast raw) (hc : cycle ≤ bounds.order)
    {a b : ℕ} (ha : a < bounds.order + cycle) (hb : b < bounds.order + cycle)
    (boundary : List (ℕ × ℕ)) :
    Option.Rel (EdgeRefines bounds cycle) (addEdge (config bounds cycle) boundary fast a b)
      (Census.addEdge bounds cycle boundary raw a b) := by
  unfold addEdge Census.addEdge
  simp only [h.occupies ha hb, name_config ha, name_config hb]
  by_cases hdisk : raw.diskEdges.contains (orderedPair a b) = true
  · simp only [hdisk, ite_true]
    split
    · exact .some h
    · exact .none
  · simp only [hdisk, Bool.false_eq_true, ite_false]
    let u := quotient cycle a
    let v := quotient cycle b
    let sign := (sheet cycle a).xor (sheet cycle b)
    have hu := quotient_lt_order hc ha
    have hv := quotient_lt_order hc hb
    by_cases huv : u = v
    · have he : (quotient cycle a == quotient cycle b) = true := beq_iff_eq.mpr huv
      simp only [he, Bool.true_or, ite_true]
      exact .none
    · change Option.Rel (EdgeRefines bounds cycle)
        (if u == v || (fast.graph.one.row (2 * u)).testBit (2 * v) ||
            (fast.graph.one.row (2 * u)).testBit (2 * v + 1) ||
            bounds.degree ≤ row fast.degrees u || bounds.degree ≤ row fast.degrees v ||
            fast.graph.within (cycle - 2) (2 * u) (liftIndex (v, !sign))
          then none else some (insertContact fast a b u v sign))
        (if u == v || raw.edges.any (fun e => orderedPair e.first e.second == orderedPair u v) ||
            bounds.degree ≤ Census.degree raw u || bounds.degree ≤ Census.degree raw v ||
            pathWithin raw.edges (cycle - 2) (u, false) (v, !sign)
          then none else some _)
      have he : (u == v) = false := beq_eq_false_iff_ne.mpr huv
      have hp := h.graph.within_eq_pathWithin h.edgeBounds (cycle - 2)
        (u := (u, false)) (v := (v, !sign)) hu hv
      change fast.graph.within (cycle - 2) (2 * u) (liftIndex (v, !sign)) = _ at hp
      rw [h.degree hu, h.degree hv, hp]
      simp only [he, Bool.false_or]
      rw [duplicate_eq_any h.graph (a := u) (b := v) hu hv huv]
      split
      · exact .none
      · exact .some (h.insert_contact hu hv huv sign)

end LinePackings.Census.PeelingCount
