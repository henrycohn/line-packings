module

public import LinePackings.Census.Peeling

/-! # Recovering the path of a face from a raw search step

The raw search returns completed faces. The packed search takes one step
per boundary visit or new interior vertex. This decomposition recovers
the literal calls to edge insertion and face closure from membership in
the unweighted successor list.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge

structure Disk where
  boundary : List ℕ
  remaining : List (List ℕ)
  first : ℕ
  pairs : List (ℕ × ℕ)

structure Path where
  state : RawState
  word : List ℕ
  positions : List (ℕ × ℕ)
  last : ℕ
  lastOld : ℕ
  fresh : ℕ
  seen : List ℕ

def Path.visitOld (p : Path) (K index v : ℕ) (s : RawState) : Path :=
  ⟨s, p.word ++ [v], p.positions ++ [(p.word.length,index)], v, index, p.fresh,
    p.seen ++ [quotient K v]⟩

def Path.visitFresh (p : Path) (K : ℕ) (s : RawState) : Path :=
  ⟨s, p.word ++ [p.fresh], p.positions, p.fresh, p.lastOld, p.fresh+1,
    p.seen ++ [quotient K p.fresh]⟩

def Path.outputs (b : Bounds) (K : ℕ) (D : Disk) (fuel : ℕ) (p : Path) : List RawState :=
  extendPath b K D.boundary D.remaining D.first D.pairs fuel p.state p.word p.positions
    p.last p.lastOld p.fresh p.seen

/-- A derivation records each actual accepted edge and its position. The
fuel is the number of further vertices allowed before closure. -/
inductive FacePath (b : Bounds) (K : ℕ) (D : Disk) (t : RawState) : ℕ → Path → Prop where
  | close {fuel p s} (hlen : 3 ≤ p.word.length)
      (edge : addEdge b K D.pairs p.state p.last D.first = some s)
      (face : finishFace b K s D.boundary D.remaining D.first p.word p.positions p.fresh = some t) :
      FacePath b K D t fuel p
  | old {fuel p s v i}
      (index : i ∈ (List.range D.boundary.length).drop (p.lastOld+1))
      (label : D.boundary[i]? = some v)
      (unseen : p.seen.contains (quotient K v) = false)
      (edge : addEdge b K D.pairs p.state p.last v = some s)
      (rest : FacePath b K D t fuel (p.visitOld K i v s)) : FacePath b K D t (fuel+1) p
  | fresh {fuel p s} (available : p.fresh < b.order+K)
      (edge : addEdge b K D.pairs p.state p.last p.fresh = some s)
      (rest : FacePath b K D t fuel (p.visitFresh K s)) : FacePath b K D t (fuel+1) p

private theorem facePath_close {b : Bounds} {K d : ℕ} {D : Disk} {p : Path} {t : RawState}
    (h : t ∈ (if 3 ≤ p.word.length then
      ((addEdge b K D.pairs p.state p.last D.first).bind (fun s =>
        finishFace b K s D.boundary D.remaining D.first p.word p.positions p.fresh)).toList
      else [])) : FacePath b K D t d p := by
  split at h
  next hn =>
    obtain ⟨s, he, hf⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp h)
    exact .close hn he hf
  next => contradiction

theorem facePath_of_mem {b : Bounds} {K fuel : ℕ} {D : Disk} {p : Path} {t : RawState}
    (h : t ∈ p.outputs b K D fuel) : FacePath b K D t fuel p := by
  induction fuel generalizing p with
  | zero =>
    change t ∈ extendPath b K D.boundary D.remaining D.first D.pairs 0 .. at h
    rw [extendPath] at h
    exact facePath_close h
  | succ d ih =>
    simp only [Path.outputs, extendPath, List.mem_append] at h
    rcases h with (h | h) | h
    · exact facePath_close h
    · obtain ⟨i, hi, hv⟩ := List.mem_flatMap.mp h
      cases hl : D.boundary[i]? with
      | none => simp only [hl, List.not_mem_nil] at hv
      | some v =>
        simp only [hl] at hv
        split at hv
        next => contradiction
        next hu =>
          obtain ⟨s, hs, hh⟩ := List.mem_flatMap.mp hv
          exact .old hi hl (Bool.eq_false_iff.mpr hu) (Option.mem_toList.mp hs)
            (ih (p := p.visitOld K i v s) hh)
    · split at h
      next hf =>
        obtain ⟨s, hs, hh⟩ := List.mem_flatMap.mp h
        exact .fresh hf (Option.mem_toList.mp hs) (ih (p := p.visitFresh K s) hh)
      next => contradiction

def startPath (K : ℕ) (s : RawState) (a b : ℕ) : Path :=
  ⟨s, [a,b], [(1,1)], b, 1, s.nextVertex, [quotient K a, quotient K b]⟩

theorem facePath_of_step {bounds : Bounds} {K : ℕ} {s t : RawState}
    (h : FiniteSearch.Step terminal (children bounds K) s t) :
    ∃ a b rest pending, s.regions = (a :: b :: rest) :: pending ∧ 3 ≤ bounds.face ∧
      FacePath bounds K ⟨a :: b :: rest, pending, a, boundaryEdges (a :: b :: rest)⟩ t
        (bounds.face-2) (startPath K s a b) := by
  obtain ⟨hn, kids, hk, ht⟩ := h
  cases hr : s.regions with
  | nil => simp [terminal, hr] at hn
  | cons boundary pending =>
    rcases boundary with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp only [children, hr, reduceCtorEq] at hk
    · simp only [children, hr, reduceCtorEq] at hk
    · simp only [children, hr] at hk
      split at hk
      next => contradiction
      next hcap =>
        obtain rfl := Option.some.inj hk
        exact ⟨a,b,rest,pending,rfl,Nat.le_of_not_lt hcap,facePath_of_mem ht⟩

end LinePackings.Census.PackedDiskBridge
