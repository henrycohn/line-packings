module

public import LinePackings.Census.EdgePrefixes
import Mathlib.Data.List.OfFn

/-! # Exact execution of the unchanged face-completion routine

Identify its full output record, then discharge both literal Boolean
tests from the corner bound and saturated sealed vertices. The closing
visit is split off the source's ordered list because finishFace adds it.
-/

public section

namespace LinePackings.Census

theorem finishFace_eq_some (bounds : Bounds) (cycle : ℕ) (state target : RawState)
    (boundary : List ℕ) (remaining : List (List ℕ)) (first : ℕ)
    (path : List ℕ) (positions : List (ℕ × ℕ)) (fresh : ℕ)
    (hRegions : gapDisks boundary (path++[first]) (positions++[(path.length,boundary.length)])++remaining = target.regions)
    (hFresh : fresh = target.nextVertex) (hFaces : state.faces++[path] = target.faces)
    (hDisk : state.diskEdges = target.diskEdges) (hEdges : state.edges = target.edges)
    (hCorners : ∀ v ∈ path.map (quotient cycle), corners cycle target v ≤ bounds.degree)
    (hSealed : ∀ v ∈ List.range (fresh-cycle),
      v ∉ target.regions.flatMap (fun word => word.map (quotient cycle)) →
      3 ≤ degree target v ∧ corners cycle target v = degree target v) :
    finishFace bounds cycle state boundary remaining first path positions fresh = some target := by
  let next : RawState := { state with
    regions := gapDisks boundary (path++[first]) (positions++[(path.length,boundary.length)])++remaining
    nextVertex := fresh
    faces := state.faces++[path] }
  have hNext : next = target := RawState.ext hRegions hFresh hFaces hDisk hEdges
  have hCornerTest : (path.map (quotient cycle)).all (fun v => corners cycle target v ≤ bounds.degree) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    exact decide_eq_true (hCorners v hv)
  have hSealedTest : (List.range (fresh-cycle)).all (fun v =>
      (target.regions.flatMap (fun word => word.map (quotient cycle))).contains v ||
        (3 ≤ degree target v && corners cycle target v == degree target v)) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    by_cases hFront : v ∈ target.regions.flatMap (fun word => word.map (quotient cycle))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr hFront))
    · obtain ⟨hThree,hEqual⟩ := hSealed v hv hFront
      exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true hThree,beq_iff_eq.mpr hEqual⟩))
  unfold finishFace
  change (if (path.map (quotient cycle)).all (fun v => corners cycle next v ≤ bounds.degree) &&
    (List.range (fresh-cycle)).all (fun v =>
      (next.regions.flatMap (fun word => word.map (quotient cycle))).contains v ||
        (3 ≤ degree next v && corners cycle next v == degree next v))
      then some next else none) = some target
  rw [hNext,hCornerTest,hSealedTest]
  rfl

theorem closing_visit_split {q : ℕ} (hq : 0 < q) (s v : Fin q → ℕ) (faceLength boundaryLength : ℕ) :
    let positions := List.ofFn (fun i : Fin q =>
      ((Fin.snoc s faceLength : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc v boundaryLength : Fin (q+1) → ℕ) i.succ))
    positions.take (q-1)++[(faceLength,boundaryLength)] = positions := by
  let positions := List.ofFn (fun i : Fin q =>
    ((Fin.snoc s faceLength : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc v boundaryLength : Fin (q+1) → ℕ) i.succ))
  have hLen : positions.length = q := List.length_ofFn
  have hLast : positions[q-1]'(by omega) = (faceLength,boundaryLength) := by
    rw [List.getElem_ofFn]
    have hIndex : (⟨q-1,by omega⟩ : Fin q).succ = Fin.last q := Fin.ext (by dsimp; omega)
    rw [hIndex,Fin.snoc_last,Fin.snoc_last]
  have h := List.take_succ_eq_append_getElem (l := positions) (i := q-1) (by omega)
  rw [hLast,show q-1+1 = q by omega,← hLen,List.take_length] at h
  simpa only [hLen] using h.symm

end LinePackings.Census
