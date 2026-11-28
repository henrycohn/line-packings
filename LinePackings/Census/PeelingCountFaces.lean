module

public import LinePackings.Census.PeelingCountEdges
import Mathlib.Data.List.Nodup

/-! # Refinement of the streaming counter's face closure -/

public section

namespace LinePackings.Census.PeelingCount

open LiftedNeighborhoods (singleton testBit_singleton)

/-- The fast state records exactly the data needed for another expansion
and for the terminal weight test. -/
structure Refines (bounds : Bounds) (cycle : ℕ) (fast : State) (raw : RawState) : Prop
    extends EdgeRefines bounds cycle fast raw where
  regions : fast.regions = raw.regions
  fresh : fast.nextVertex = raw.nextVertex
  regionsBounded : ∀ word ∈ raw.regions, ∀ a ∈ word, a < bounds.order + cycle
  freshBounded : raw.nextVertex ≤ bounds.order + cycle
  cornersSize : fast.corners.size = bounds.order
  weightsSize : fast.weights.size = bounds.order
  corners {v : ℕ} : v < bounds.order → row fast.corners v = Census.corners cycle raw v
  weight {v : ℕ} : v < bounds.order → row fast.weights v = cornerWeight cycle raw v
  processedFaces : fast.processedFaces = raw.faces

theorem map_name_config {bounds : Bounds} {cycle : ℕ} {word : List ℕ}
    (h : ∀ a ∈ word, a < bounds.order + cycle) :
    word.map (fun a => ((config bounds cycle).name a).1) = word.map (quotient cycle) := by
  apply List.map_congr_left
  intro a ha
  rw [name_config (h a ha)]

theorem size_foldl_increment (vertices : List ℕ) (rows : PackedRows.Rows) (amount : ℕ) :
    (vertices.foldl (fun rows v => increment rows v amount) rows).size = rows.size := by
  induction vertices generalizing rows with
  | nil => rfl
  | cons v vs ih => rw [List.foldl_cons, ih, size_increment]

theorem row_foldl_increment (vertices : List ℕ) (rows : PackedRows.Rows) (amount : ℕ) {v : ℕ}
    (hv : v < rows.size) :
    row (vertices.foldl (fun rows u => increment rows u amount) rows) v =
      row rows v + vertices.count v * amount := by
  induction vertices generalizing rows with
  | nil => simp
  | cons u vs ih =>
    rw [List.foldl_cons, ih _ (by simpa only [size_increment]), row_increment _ hv]
    by_cases h : v = u
    · subst u
      simp only [List.count_cons_self, Nat.add_mul, Nat.one_mul, ite_true]
      omega
    · simp only [List.count_cons_of_ne (Ne.symm h), h, ite_false, Nat.add_zero]

private theorem nodup_eraseDups_nat (vertices : List ℕ) : vertices.eraseDups.Nodup := by
  have aux (work acc : List ℕ) (hacc : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) work acc).Nodup := by
    induction work generalizing acc with
    | nil => simpa only [List.eraseDupsBy.loop, List.nodup_reverse] using hacc
    | cons v vs ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih _ hacc
      · rename_i h
        apply ih
        refine List.nodup_cons.mpr ⟨?_, hacc⟩
        intro hm
        have ht : (acc.any fun x => v == x) = true := List.any_eq_true.mpr ⟨v, hm, by simp⟩
        simp only [h, Bool.false_eq_true] at ht
  exact aux vertices [] List.nodup_nil

private theorem count_eraseDups_nat (vs : List ℕ) (v : ℕ) :
    vs.eraseDups.count v = if v ∈ vs then 1 else 0 := by
  by_cases h : v ∈ vs
  · rw [ite_eq_left h]
    exact List.count_eq_one_of_mem (nodup_eraseDups_nat vs) (List.mem_eraseDups.mpr h)
  · rw [ite_eq_right h]
    exact List.count_eq_zero_of_not_mem (mt List.mem_eraseDups.mp h)

private theorem testBit_fold_vertices (vertices : List ℕ) (mask v : ℕ) :
    (vertices.foldl (fun mask u => mask ||| singleton u) mask).testBit v =
      (mask.testBit v || vertices.contains v) := by
  induction vertices generalizing mask with
  | nil => simp
  | cons u vs ih =>
    have h : decide (u = v) = (v == u) := by
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => beq_iff_eq.mpr (of_decide_eq_true h).symm,
        fun h => decide_eq_true (beq_iff_eq.mp h).symm⟩
    simp only [List.foldl_cons, ih, Nat.testBit_or, testBit_singleton, List.contains_cons,
      Bool.or_assoc, h]

theorem testBit_frontier (bounds : Bounds) (cycle : ℕ) (regions : List (List ℕ))
    (hregions : ∀ word ∈ regions, ∀ a ∈ word, a < bounds.order + cycle) (v : ℕ) :
    (frontierMask (config bounds cycle) regions).testBit v =
      (regions.flatMap (fun word => word.map (quotient cycle))).contains v := by
  have aux (regions : List (List ℕ))
      (hregions : ∀ word ∈ regions, ∀ a ∈ word, a < bounds.order + cycle) (mask : ℕ) :
      (regions.foldl (fun mask region =>
        region.foldl (fun mask a => mask ||| singleton ((config bounds cycle).name a).1) mask)
        mask).testBit v =
        (mask.testBit v || (regions.flatMap (fun word => word.map (quotient cycle))).contains v) := by
    induction regions generalizing mask with
    | nil => simp
    | cons word regions ih =>
      rw [List.foldl_cons, ih (fun ws hw => hregions _ (List.mem_cons_of_mem _ hw))]
      rw [← List.foldl_map (l := word) (f := fun a => ((config bounds cycle).name a).1)
          (g := fun mask u => mask ||| singleton u),
        testBit_fold_vertices, map_name_config (hregions word (List.mem_cons_self ..))]
      simp only [List.flatMap_cons, List.contains_append, Bool.or_assoc]
  simpa only [frontierMask, Nat.zero_testBit, Bool.false_or] using aux regions hregions 0

theorem mem_gapDisks {boundary path : List ℕ} {positions : List (ℕ × ℕ)}
    {word : List ℕ} (hw : word ∈ gapDisks boundary path positions) {a : ℕ} (ha : a ∈ word) :
    a ∈ boundary ∨ a ∈ path := by
  unfold gapDisks at hw
  obtain ⟨⟨left, right⟩, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw).1
  rcases List.mem_append.mp ha with hb | hp
  · have h := List.mem_of_mem_drop (List.mem_of_mem_take hb)
    exact Or.inl ((List.mem_append.mp h).elim id List.mem_of_mem_take)
  · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hp)))

private theorem Refines.record_face {bounds : Bounds} {cycle fresh : ℕ} {fast : State}
    {raw : RawState} (h : Refines bounds cycle fast raw) (regions : List (List ℕ))
    (hr : ∀ word ∈ regions, ∀ a ∈ word, a < bounds.order + cycle)
    (hf : fresh ≤ bounds.order + cycle)
    {path : List ℕ} (hp : ∀ a ∈ path, a < bounds.order + cycle) :
    Refines bounds cycle
      (recordCorners (config bounds cycle) { fast with regions := regions, nextVertex := fresh } path)
      { raw with regions := regions, nextVertex := fresh, faces := raw.faces ++ [path] } := by
  refine ⟨⟨h.diskSize, h.degreesSize, h.occupies, h.degree, h.graph, h.edgeBounds, h.contactEdges⟩, rfl, rfl, hr, hf,
    (size_foldl_increment ..).trans h.cornersSize, (size_foldl_increment ..).trans h.weightsSize,
    ?_, ?_, congrArg (· ++ [path]) h.processedFaces⟩
  · intro v hv
    simp only [recordCorners, map_name_config hp]
    rw [row_foldl_increment _ _ _ (h.cornersSize ▸ hv), h.corners hv]
    simp only [Census.corners, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.count_append, Nat.mul_one]
  · intro v hv
    simp only [recordCorners, map_name_config hp]
    rw [row_foldl_increment _ _ _ (h.weightsSize ▸ hv), h.weight hv, count_eraseDups_nat]
    cases hc : (path.map (quotient cycle)).contains v with
    | true =>
      have hm := List.contains_iff_mem.mp hc
      simp only [cornerWeight, hm, ite_true, Nat.one_mul, List.filter_append, List.filter_cons,
        hc, List.filter_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    | false =>
      have hm : v ∉ path.map (quotient cycle) := by
        intro hm
        have hh := List.contains_iff_mem.mpr hm
        simp only [hc, Bool.false_eq_true] at hh
      simp only [cornerWeight, hm, ite_false, Nat.zero_mul, List.filter_append, List.filter_cons,
        hc, Bool.false_eq_true, List.filter_nil, List.append_nil, Nat.add_zero]

theorem Refines.record_corners {bounds : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : Refines bounds cycle fast raw) {path : List ℕ}
    (hp : ∀ a ∈ path, a < bounds.order + cycle) :
    Refines bounds cycle (recordCorners (config bounds cycle) fast path)
      { raw with faces := raw.faces ++ [path] } := by
  have hstate := h.record_face raw.regions h.regionsBounded h.freshBounded hp
  have hf : { fast with regions := raw.regions, nextVertex := raw.nextVertex } = fast := by
    rw [← h.regions, ← h.fresh]
  rwa [hf] at hstate

/-- The cached closure checks the same corner counts and sealed vertex tests
as the literal closure, and produces the same ordered list of pending disks. -/
theorem Refines.finish_face {bounds : Bounds} {cycle fresh first : ℕ} {fast : State}
    {raw : RawState} (h : Refines bounds cycle fast raw)
    {boundary path : List ℕ} {remaining : List (List ℕ)} (positions : List (ℕ × ℕ))
    (hc : cycle ≤ bounds.order) (hf : fresh ≤ bounds.order + cycle)
    (hfirst : first < bounds.order + cycle)
    (hb : ∀ a ∈ boundary, a < bounds.order + cycle)
    (hp : ∀ a ∈ path, a < bounds.order + cycle)
    (hr : ∀ word ∈ remaining, ∀ a ∈ word, a < bounds.order + cycle) :
    Option.Rel (Refines bounds cycle)
      (finishFace (config bounds cycle) fast boundary remaining first path positions fresh)
      (Census.finishFace bounds cycle raw boundary remaining first path positions fresh) := by
  let regions := gapDisks boundary (path ++ [first])
    (positions ++ [(path.length, boundary.length)]) ++ remaining
  let next := recordCorners (config bounds cycle)
    { fast with regions := regions, nextVertex := fresh } path
  let rawNext := { raw with regions := regions, nextVertex := fresh, faces := raw.faces ++ [path] }
  have hregions : ∀ word ∈ regions, ∀ a ∈ word, a < bounds.order + cycle := by
    intro word hw a ha
    rcases List.mem_append.mp hw with hg | hrem
    · rcases mem_gapDisks hg ha with hB | hP
      · exact hb _ hB
      · rcases List.mem_append.mp hP with hP | hP
        · exact hp _ hP
        · simpa only [List.mem_singleton.mp hP] using hfirst
    · exact hr _ hrem _ ha
  have ht : Refines bounds cycle next rawNext := h.record_face regions hregions hf hp
  have hpath : (path.all (fun a => row next.corners ((config bounds cycle).name a).1 ≤ bounds.degree)) =
      ((path.map (quotient cycle)).all fun v => Census.corners cycle rawNext v ≤ bounds.degree) := by
    rw [List.all_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact forall_congr' (fun a => imp_congr_right (fun ha => by
      simp only [Function.comp_apply, name_config (hp a ha), ht.corners (quotient_lt_order hc (hp a ha))]))
  have hsealed :
      ((List.range (fresh - cycle)).all fun v =>
        (frontierMask (config bounds cycle) regions).testBit v ||
          (3 ≤ row next.degrees v && row next.corners v == row next.degrees v)) =
      ((List.range (fresh - cycle)).all fun v =>
        ((regions.flatMap (fun word => word.map (quotient cycle))).contains v) ||
          (3 ≤ Census.degree rawNext v && Census.corners cycle rawNext v == Census.degree rawNext v)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    exact forall_congr' (fun v => imp_congr_right (fun hv => by
      have hlt : v < bounds.order := by omega
      rw [testBit_frontier _ _ _ hregions, ht.degree hlt, ht.corners hlt]))
  change Option.Rel (Refines bounds cycle)
    (if path.all (fun a => row next.corners ((config bounds cycle).name a).1 ≤ bounds.degree) &&
        (List.range (fresh - cycle)).all (fun v =>
          (frontierMask (config bounds cycle) regions).testBit v ||
            (3 ≤ row next.degrees v && row next.corners v == row next.degrees v))
      then some next else none)
    (if (path.map (quotient cycle)).all (fun v => Census.corners cycle rawNext v ≤ bounds.degree) &&
        (List.range (fresh - cycle)).all (fun v =>
          (regions.flatMap (fun word => word.map (quotient cycle))).contains v ||
            (3 ≤ Census.degree rawNext v && Census.corners cycle rawNext v == Census.degree rawNext v))
      then some rawNext else none)
  rw [hpath, hsealed]
  split
  · exact .some ht
  · exact .none

end LinePackings.Census.PeelingCount
