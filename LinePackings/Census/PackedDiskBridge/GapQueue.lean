module

public import LinePackings.Census.PackedDiskBridge.Regions

/-! # The waiting disks during a packed face traversal

Appending a fresh path vertex changes no completed gap. A visit to the old
boundary creates exactly one gap, unless it simply follows an existing edge.
The closing visit uses the first vertex at the end of the cyclic boundary.
The packed search accumulates the new regions in reverse order until closure.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

/-- The packed regions completed between successive old visits, latest first. -/
def gapQueue (boundary path : List ℕ) (positions : List (ℕ × ℕ)) : List ℕ :=
  (gapDisks boundary path positions).reverse.map region

theorem gapQueue_singleton (boundary path : List ℕ) (visit : ℕ × ℕ) :
    gapQueue boundary path [visit] = [] := rfl

private theorem gapWord_append {boundary path more : List ℕ} {l r : ℕ × ℕ}
    (hl : l.1 < path.length) (hr : r.1 ≤ path.length) :
    gapBoundaryWord boundary (path ++ more) l r = gapBoundaryWord boundary path l r := by
  unfold gapBoundaryWord
  rw [List.drop_append_of_le_length (by omega : l.1+1 ≤ path.length),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- Previously recorded visits only refer to the existing prefix of the path. -/
theorem gapDisks_append_path (boundary path more : List ℕ) (positions : List (ℕ × ℕ))
    (h : ∀ p ∈ positions, p.1 < path.length) :
    gapDisks boundary (path ++ more) positions = gapDisks boundary path positions := by
  change gapBoundaryWords .. = gapBoundaryWords ..
  unfold gapBoundaryWords
  apply congrArg (List.filter _)
  apply List.map_congr_left
  rintro ⟨l,r⟩ hlr
  obtain ⟨hl,hr⟩ := List.of_mem_zip hlr
  exact gapWord_append (h l hl) (Nat.le_of_lt (h r (List.mem_of_mem_drop hr)))

theorem gapQueue_append_path (boundary path more : List ℕ) (positions : List (ℕ × ℕ))
    (h : ∀ p ∈ positions, p.1 < path.length) :
    gapQueue boundary (path ++ more) positions = gapQueue boundary path positions := by
  simp only [gapQueue, gapDisks_append_path boundary path more positions h]

private theorem consecutive_pairs_snoc {α : Type*} (xs : List α) (last next : α) :
    (xs ++ [last,next]).zip ((xs ++ [last,next]).drop 1) =
      (xs ++ [last]).zip ((xs ++ [last]).drop 1) ++ [(last,next)] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => exact congrArg ((a,b) :: ·) ih

private theorem gapDisks_append_position (boundary path : List ℕ)
    {positions : List (ℕ × ℕ)} {last : ℕ × ℕ} (hh : positions.getLast? = some last) (next : ℕ × ℕ) :
    gapDisks boundary path (positions ++ [next]) = gapDisks boundary path positions ++
      (if 2 < (gapBoundaryWord boundary path last next).length then
        [gapBoundaryWord boundary path last next] else []) := by
  obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp hh
  change gapBoundaryWords .. = gapBoundaryWords .. ++ _
  unfold gapBoundaryWords
  rw [List.append_assoc]
  change (((xs ++ [last,next]).zip ((xs ++ [last,next]).drop 1)).map _).filter _ = _
  rw [consecutive_pairs_snoc, List.map_append, List.filter_append]
  by_cases h : 2 < (gapBoundaryWord boundary path last next).length <;>
    simp [h]

/-- Both an old vertex in the disk and the closing vertex extend the list of
completed regions by the same literal gap. -/
theorem gapDisks_visit (boundary path : List ℕ) {positions : List (ℕ × ℕ)}
    {last : ℕ × ℕ} (hlast : positions.getLast? = some last)
    (hvis : ∀ p ∈ positions, p.1 < path.length) (j v : ℕ) :
    gapDisks boundary (path ++ [v]) (positions ++ [(path.length,j)]) =
      gapDisks boundary path positions ++
        (if 2 < (gapBoundaryWord boundary (path ++ [v]) last (path.length,j)).length then
          [gapBoundaryWord boundary (path ++ [v]) last (path.length,j)] else []) := by
  rw [gapDisks_append_position boundary (path ++ [v]) hlast, gapDisks_append_path _ _ _ _ hvis]

/-- The labels following the most recent boundary visit are precisely the
fresh segment used in the next gap. Its right endpoint is excluded. -/
theorem fresh_before_visit (path : List ℕ) {i : ℕ} (hi : i < path.length) (v : ℕ) :
    (((path ++ [v]).drop (i+1)).take (path.length-i-1)) = path.drop (i+1) := by
  rw [List.drop_append_of_le_length (by omega : i+1 ≤ path.length)]
  have he : path.length - i - 1 = (path.drop (i+1)).length := by rw [List.length_drop]; omega
  rw [he, List.take_append_length]

private theorem consGap_region (w : List ℕ) (previous : List ℕ) :
    consGap (if 3 ≤ w.length then region w else 0) previous =
      (if 2 < w.length then [region w] else []) ++ previous := by
  by_cases h : 2 < w.length
  · have hne : region w ≠ 0 := by unfold region; omega
    have hb : Nat.beq (region w) 0 = false :=
      Bool.eq_false_iff.mpr (fun eqn => hne (Nat.eq_of_beq_eq_true eqn))
    rw [ite_eq_left (show 3 ≤ w.length by omega), ite_eq_left h]
    simp only [consGap, hb, List.singleton_append]
  · rw [ite_eq_right (show ¬3 ≤ w.length by omega), ite_eq_right h]
    rfl

/-- The exact update of the packed waiting-region stack at an old boundary
visit. The cyclic lookup includes the final visit at `j = boundary.length`. -/
theorem consGap_eq_gapQueue (boundary path : List ℕ) {positions : List (ℕ × ℕ)}
    {last : ℕ × ℕ} (hlast : positions.getLast? = some last)
    (hvis : ∀ p ∈ positions, p.1 < path.length) (j v : ℕ)
    (hn : 0 < boundary.length) (hlo : last.2 ≤ j) (hj : j ≤ boundary.length)
    (hB : ∀ b ∈ boundary, b < 32) (hv : (boundary ++ boundary.take 1)[j]? = some v) :
    let fresh := (path.drop (last.1+1)).reverse
    consGap (gap (packWord boundary) (markers boundary) last.2 j v
      (packWord fresh) (markers fresh) fresh.length) (gapQueue boundary path positions) =
      gapQueue boundary (path ++ [v]) (positions ++ [(path.length,j)]) := by
  have hi := hvis last (List.mem_of_getLast? hlast)
  have hg := gap_eq_gapBoundaryWord boundary (path ++ [v]) last (path.length,j) hn hlo hj hB
  simp only [List.getD_eq_getElem?_getD, hv, Option.getD_some, fresh_before_visit path hi v] at hg
  dsimp only
  rw [hg, consGap_region]
  simp only [gapQueue, gapDisks_visit boundary path hlast hvis j v, List.reverse_append, List.map_append]
  split <;> rfl

/-- An old visit reached directly along the next boundary edge has no
internal path labels and creates no region. -/
theorem gapQueue_consecutive (boundary path : List ℕ) {positions : List (ℕ × ℕ)}
    {last : ℕ × ℕ} (hlast : positions.getLast? = some last)
    (hvis : ∀ p ∈ positions, p.1 < path.length) {j v : ℕ}
    (hp : last.1+1 = path.length) (hj : j = last.2+1) :
    gapQueue boundary (path ++ [v]) (positions ++ [(path.length,j)]) =
      gapQueue boundary path positions := by
  have hshort : (gapBoundaryWord boundary (path ++ [v]) last (path.length,j)).length ≤ 2 := by
    rw [gapBoundaryWord_length]
    omega
  simp only [gapQueue, gapDisks_visit boundary path hlast hvis j v, ite_eq_right (Nat.not_lt_of_le hshort),
    List.append_nil]

private theorem revApp_eq (xs ys : List ℕ) : revApp xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    change revApp xs (x :: ys) = _
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Closing the face restarts the search on its new disks in visit order,
followed by the regions already waiting before this face was begun. -/
theorem revApp_gapQueue (boundary path : List ℕ) (positions : List (ℕ × ℕ))
    (remaining : List (List ℕ)) :
    revApp (gapQueue boundary path positions) (remaining.map region) =
      (gapDisks boundary path positions ++ remaining).map region := by
  simp only [revApp_eq, gapQueue, ← List.map_reverse, List.reverse_reverse, List.map_append]

/-- The last cut wraps to the first vertex. The resulting packed list is
the complete next-region list in the raw `finishFace` call. -/
theorem revApp_close_gapQueue (boundary path : List ℕ) (remaining : List (List ℕ))
    {positions : List (ℕ × ℕ)} {last : ℕ × ℕ} {first : ℕ}
    (hlast : positions.getLast? = some last) (hvis : ∀ p ∈ positions, p.1 < path.length)
    (hlo : last.2 ≤ boundary.length) (hB : ∀ b ∈ boundary, b < 32)
    (hfirst : boundary.head? = some first) :
    let fresh := (path.drop (last.1+1)).reverse
    revApp (consGap (gap (packWord boundary) (markers boundary) last.2 boundary.length first
      (packWord fresh) (markers fresh) fresh.length) (gapQueue boundary path positions))
      (remaining.map region) =
      (gapDisks boundary (path ++ [first]) (positions ++ [(path.length,boundary.length)]) ++
        remaining).map region := by
  have hn : 0 < boundary.length := by cases boundary <;> simp_all
  have hv : (boundary ++ boundary.take 1)[boundary.length]? = some first := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    cases boundary <;> exact hfirst
  exact (congrArg (fun queue => revApp queue (remaining.map region))
    (consGap_eq_gapQueue boundary path hlast hvis boundary.length first hn hlo (Nat.le_refl _) hB hv)).trans
      (revApp_gapQueue ..)

end LinePackings.Census.PackedDiskBridge
