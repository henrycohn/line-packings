module

public import LinePackings.Census.Peeling
import LinePackings.Census.PathBranches
import LinePackings.Census.ChildrenTraces

/-! # Direct verification of a marked face history

A proposed face chooses at most one extension at each of its vertices.
Verification executes the literal edge and face operations along that
branch. The membership proof identifies the corresponding child in the
full search, without evaluating the other children.
-/

@[expose] public section

namespace LinePackings.Census

/-- Check the remaining vertices of one face, using the same order and
fresh-name rules as `extendPath`. -/
def replayPath (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ)) :
    List ℕ → ℕ → RawState → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → List ℕ → Option RawState
  | [], _, state, path, positions, last, _, fresh, _ =>
    if 3 ≤ path.length then
      (addEdge bounds cycle pairs state last first).bind (fun next =>
        finishFace bounds cycle next boundary remaining first path positions fresh)
    else none
  | _ :: _, 0, _, _, _, _, _, _, _ => none
  | v :: rest, fuel + 1, state, path, positions, last, lastOld, fresh, seen =>
    let indices := (List.range boundary.length).drop (lastOld + 1)
    match indices.find? (fun i => boundary[i]? == some v) with
    | some i =>
      if seen.contains (quotient cycle v) then none else
        (addEdge bounds cycle pairs state last v).bind (fun next =>
          replayPath bounds cycle boundary remaining first pairs rest fuel next
            (path ++ [v]) (positions ++ [(path.length, i)]) v i fresh
            (seen ++ [quotient cycle v]))
    | none =>
      if v = fresh ∧ fresh < bounds.order + cycle then
        (addEdge bounds cycle pairs state last fresh).bind (fun next =>
          replayPath bounds cycle boundary remaining first pairs rest fuel next
            (path ++ [fresh]) positions fresh lastOld (fresh + 1)
            (seen ++ [quotient cycle fresh]))
      else none

/-- Check a single face beginning at the prescribed boundary edge. -/
def replayFace (bounds : Bounds) (cycle : ℕ) (state : RawState) (face : List ℕ) :
    Option RawState :=
  match state.regions, face with
  | (first :: second :: tail) :: remaining, a :: b :: rest =>
    if first = a ∧ second = b ∧ 3 ≤ bounds.face then
      let boundary := first :: second :: tail
      replayPath bounds cycle boundary remaining first (boundaryEdges boundary) rest
        (bounds.face - 2) state [first, second] [(1, 1)] second 1 state.nextVertex
        [quotient cycle first, quotient cycle second]
    else none
  | _, _ => none

def replayFaces (bounds : Bounds) (cycle : ℕ) :
    RawState → List (List ℕ) → Option RawState
  | state, [] => some state
  | state, face :: faces =>
    (replayFace bounds cycle state face).bind (fun next => replayFaces bounds cycle next faces)

theorem addEdge_faces {bounds : Bounds} {cycle a b : ℕ}
    {pairs : List (ℕ × ℕ)} {state next : RawState}
    (h : addEdge bounds cycle pairs state a b = some next) : next.faces = state.faces := by
  unfold addEdge at h
  dsimp only at h
  split at h
  · split at h
    · exact congrArg RawState.faces (Option.some.inj h).symm
    · contradiction
  · split at h
    · contradiction
    · have hf := congrArg RawState.faces (Option.some.inj h)
      exact hf.symm

private theorem finishFace_faces {bounds : Bounds} {cycle first fresh : ℕ}
    {boundary path : List ℕ} {remaining : List (List ℕ)}
    {positions : List (ℕ × ℕ)} {state next : RawState}
    (h : finishFace bounds cycle state boundary remaining first path positions fresh = some next) :
    next.faces = state.faces ++ [path] := by
  unfold finishFace at h
  dsimp only at h
  split at h
  · exact congrArg RawState.faces (Option.some.inj h).symm
  · contradiction

private theorem replayPath_sound (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ))
    {requested : List ℕ} {fuel : ℕ} {state next : RawState}
    {path : List ℕ} {positions : List (ℕ × ℕ)} {last lastOld fresh : ℕ} {seen : List ℕ}
    (h : replayPath bounds cycle boundary remaining first pairs requested fuel state path
      positions last lastOld fresh seen = some next) :
    next ∈ extendPath bounds cycle boundary remaining first pairs fuel state path positions
      last lastOld fresh seen ∧ next.faces = state.faces ++ [path ++ requested] := by
  induction requested generalizing fuel state path positions last lastOld fresh seen with
  | nil =>
    rw [replayPath] at h
    split at h
    next hlength =>
      obtain ⟨mid, hedge, hfinish⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨mem_extendPath_closed bounds cycle boundary remaining first pairs fuel state mid
        next path positions last lastOld fresh seen hlength hedge hfinish, by
          rw [finishFace_faces hfinish, addEdge_faces hedge, List.append_nil]⟩
    next => contradiction
  | cons v rest ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [replayPath] at h
      generalize hidx :
        ((List.range boundary.length).drop (lastOld + 1)).find? (fun i => boundary[i]? == some v) =
          index at h
      cases index with
      | some index =>
        have hin := List.mem_of_find?_eq_some hidx
        have htest := List.find?_some (p := fun i => boundary[i]? == some v) hidx
        have hget : boundary[index]? = some v := beq_iff_eq.mp htest
        cases hseen : seen.contains (quotient cycle v) with
        | true => simp only [hseen, ite_true, reduceCtorEq] at h
        | false =>
          simp only [hseen, Bool.false_eq_true, ite_false] at h
          obtain ⟨mid, hedge, hrest⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hmem, hfaces⟩ := ih hrest
          exact ⟨mem_extendPath_old_branch bounds cycle boundary remaining first pairs fuel
            state mid next path positions last lastOld fresh index v seen hin hget hseen hedge hmem,
            by simpa only [addEdge_faces hedge, List.append_assoc, List.singleton_append] using hfaces⟩
      | none =>
        change (if v = fresh ∧ fresh < bounds.order + cycle then
          (addEdge bounds cycle pairs state last fresh).bind (fun mid =>
            replayPath bounds cycle boundary remaining first pairs rest fuel mid
              (path ++ [fresh]) positions fresh lastOld (fresh + 1) (seen ++ [quotient cycle fresh]))
          else none) = some next at h
        split at h
        next hlegal =>
          obtain ⟨hv, hfresh⟩ := hlegal
          subst v
          obtain ⟨mid, hedge, hrest⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hmem, hfaces⟩ := ih hrest
          exact ⟨mem_extendPath_fresh_branch bounds cycle boundary remaining first pairs fuel
            state mid next path positions last lastOld fresh seen hfresh hedge hmem,
            by simpa only [addEdge_faces hedge, List.append_assoc, List.singleton_append] using hfaces⟩
        next => contradiction

theorem replayFace_sound {bounds : Bounds} {cycle : ℕ} {state next : RawState} {face : List ℕ}
    (h : replayFace bounds cycle state face = some next) :
    FiniteSearch.Step terminal (children bounds cycle) state next ∧
      next.faces = state.faces ++ [face] := by
  cases hregions : state.regions with
  | nil => simp [replayFace, hregions] at h
  | cons boundary remaining =>
    rcases boundary with _ | ⟨first, _ | ⟨second, tail⟩⟩
    · simp [replayFace, hregions] at h
    · simp [replayFace, hregions] at h
    rcases face with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [replayFace, hregions] at h
    · simp [replayFace, hregions] at h
    simp only [replayFace, hregions] at h
    split at h
    next hlegal =>
      obtain ⟨hfirst, hsecond, hsize⟩ := hlegal
      subst a
      subst b
      obtain ⟨hmem, hfaces⟩ := replayPath_sound bounds cycle (first :: second :: tail)
        remaining first (boundaryEdges (first :: second :: tail)) h
      refine ⟨⟨by simp only [terminal, hregions, List.isEmpty_cons], _, ?_, hmem⟩, hfaces⟩
      exact children_eq_some_of_head bounds cycle state first second tail remaining hregions hsize
    next => contradiction

/-- An accepted history reaches a state with exactly the supplied additional face words. -/
theorem replayFaces_sound {bounds : Bounds} {cycle : ℕ} {root next : RawState}
    {faces : List (List ℕ)} (h : replayFaces bounds cycle root faces = some next) :
    Relation.ReflTransGen (FiniteSearch.Step terminal (children bounds cycle)) root next ∧
      next.faces = root.faces ++ faces := by
  induction faces generalizing root with
  | nil =>
    have h' : root = next := Option.some.inj h
    subst next
    exact ⟨Relation.ReflTransGen.refl, (List.append_nil _).symm⟩
  | cons face faces ih =>
    obtain ⟨mid, hface, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hstep, hmid⟩ := replayFace_sound hface
    obtain ⟨hpath, hnext⟩ := ih hrest
    exact ⟨(Relation.ReflTransGen.single hstep).trans hpath, by
      rw [hnext, hmid, List.append_assoc, List.singleton_append]⟩

end LinePackings.Census
