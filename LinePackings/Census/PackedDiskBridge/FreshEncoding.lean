module

public import LinePackings.Census.PackedDiskBridge.FreshBranch
public import LinePackings.Census.PackedDiskBridge.Insertions
public import LinePackings.Census.PackedDiskBridge.Regions

/-! # Raw face-path data after introducing a new disk vertex

The forward path appends the new name. The list of new vertices since the
last boundary visit is packed in reverse order, so the same name is added
at its low end. Since a fresh vertex is interior, it has only one disk
label. Its two antipodal representatives still have a single projective
label in the signed graph.
-/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge

open PackedDisk

def pathMask (encode : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => encode x ||| pathMask encode xs

theorem pathMask_append (encode : ℕ → ℕ) (vs ws : List ℕ) :
    pathMask encode (vs++ws) = pathMask encode vs ||| pathMask encode ws := by
  induction vs with
  | nil => simp only [List.nil_append, pathMask, Nat.zero_or]
  | cons v vs ih => simp only [List.cons_append, pathMask, ih, Nat.or_assoc]

theorem pathMask_testBit (encode : ℕ → ℕ) (vs : List ℕ) (i : ℕ) :
    (pathMask encode vs).testBit i = true ↔ ∃ v ∈ vs, (encode v).testBit i = true := by
  induction vs with
  | nil => simp [pathMask]
  | cons v vs ih =>
    simp only [pathMask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

/-- All disk labels projecting to `w` in the cut along a cycle of length `K`. -/
def liftMask (K w : ℕ) : ℕ := hot (w+K) ||| (if w < K then hot w else 0)

theorem hot_and_low (w K : ℕ) :
    hot w &&& ((1 <<< K)-1) = if w < K then hot w else 0 := by
  simp only [hot, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  split
  next hw => exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hw)
  next hw => exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (Nat.le_of_not_gt hw))

private theorem packWord_snoc {path : List ℕ} (hp : ∀ v ∈ path, v < 32) (v : ℕ) :
    packWord path ||| (v <<< (5*path.length)) = packWord (path ++ [v]) := by
  simpa only [label_fields, packWord, Nat.mul_zero, Nat.add_zero] using
    fields_or_append 5 id path [v] hp

/-- The two path orders and both seen masks used in the packed recursion.
`fresh` lists fresh vertices since the last old boundary visit in their
order of introduction. -/
structure PathEncoding (K : ℕ) (q : PS) (path fresh : List ℕ) : Prop where
  pathWord : q.path = packWord path
  pathLength : q.plen = path.length
  freshWord : q.fr = packWord fresh.reverse
  freshMarkers : q.frH = markers fresh.reverse
  freshLength : q.frn = fresh.length
  seen : q.seen = pathMask (fun v => hot (quotient K v)) path
  seenNames : q.seenN = pathMask (fun v => liftMask K (quotient K v)) path

theorem PathEncoding.freshChild {p : Par} {q : PS} {path fresh : List ℕ}
    (h : PathEncoding p.K q path fresh) (hpath : ∀ v ∈ path, v < 32)
    (hn : 2*p.K ≤ q.nx) (hname : q.nx < 32) :
    PathEncoding p.K (freshChild p q) (path ++ [q.nx]) (fresh ++ [q.nx]) := by
  have hw : quotient p.K q.nx = q.nx-p.K := by
    rw [quotient, ite_eq_right (by omega)]
  have lift : liftMask p.K (q.nx-p.K) = hot q.nx := by
    rw [liftMask, ite_eq_right (by omega), Nat.sub_add_cancel (by omega), Nat.or_zero]
  have markerSmall : hot q.nx < 2^32 := by
    simp only [hot, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hname
  constructor
  · change q.path ||| (q.nx <<< (5*q.plen)) = _
    rw [h.pathWord,h.pathLength,packWord_snoc hpath]
  · change q.plen+1 = _
    rw [h.pathLength,List.length_append,List.length_singleton]
  · change q.nx ||| (q.fr <<< 5) = _
    rw [h.freshWord, List.reverse_append]
    change q.nx ||| (packWord fresh.reverse <<< 5) = q.nx + 2^5 * packWord fresh.reverse
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hname, Nat.shiftLeft_eq]
    omega
  · change (1 <<< q.nx) ||| (q.frH <<< 32) = _
    rw [h.freshMarkers, List.reverse_append]
    change hot q.nx ||| (markers fresh.reverse <<< 32) = hot q.nx + 2^32 * markers fresh.reverse
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt markerSmall, Nat.shiftLeft_eq]
    omega
  · change q.frn+1 = _
    rw [h.freshLength,List.length_append,List.length_singleton]
  · change q.seen ||| hot (q.nx-p.K) = _
    rw [h.seen,pathMask_append]
    simp only [pathMask, Nat.or_zero, hw]
  · change q.seenN ||| hot q.nx = _
    rw [h.seenNames,pathMask_append]
    simp only [pathMask, Nat.or_zero, hw, lift]

/-- Visiting an old boundary vertex completes the run of fresh vertices.
The same formula applies to boundary-edge reuse and to a new chord. -/
theorem PathEncoding.tailKid {N K : ℕ} {q : PS} {path fresh : List ℕ}
    (h : PathEncoding K q path fresh) (hpath : ∀ v ∈ path, v < 32)
    (P M V : ℕ) (kr : List ℕ) (v j sheet : ℕ) :
    PathEncoding K (PackedDisk.tailKid (mkPar N K) P M V q.B q.H q.L q.rest q.path q.plen kr
      q.nx q.seen q.seenN q.faces v j (quotient K v) sheet) (path ++ [v]) [] := by
  constructor
  · change q.path ||| (v <<< (5*q.plen)) = _
    rw [h.pathWord,h.pathLength,packWord_snoc hpath]
  · change q.plen+1 = _
    rw [h.pathLength,List.length_append,List.length_singleton]
  · rfl
  · rfl
  · rfl
  · change q.seen ||| hot (quotient K v) = _
    rw [h.seen,pathMask_append]
    simp only [pathMask,Nat.or_zero]
  · change q.seenN ||| (hot (quotient K v + K) ||| (hot (quotient K v) &&& ((1 <<< K)-1))) = _
    rw [h.seenNames,pathMask_append,hot_and_low]
    simp only [pathMask,Nat.or_zero,liftMask]

/-- The fresh child inserts an edge with the sign of the old endpoint. -/
theorem freshChild_words (p : Par) (q : PS) (es : List SignedEdge) (f : Fin 12 → ℕ) (s : Bool)
    (hP : q.P = edgeMask false es) (hM : q.M = edgeMask true es) (hV : q.V = vertexWord es f)
    (hs : q.sa = s.toNat) (hu : q.u < q.nx-p.K) (hw : q.nx-p.K < 12)
    (hnew : ∀ e ∈ es, orderedPair e.first e.second ≠ orderedPair q.u (q.nx-p.K)) :
    let next := es ++ [signedEdge q.u (q.nx-p.K) s]
    (freshChild p q).P = edgeMask false next ∧
    (freshChild p q).M = edgeMask true next ∧ (freshChild p q).V = vertexWord next f := by
  let u : Fin 12 := ⟨q.u, by omega⟩
  let w : Fin 12 := ⟨q.nx-p.K,hw⟩
  have hne : u ≠ w := fun e => Nat.ne_of_lt hu (congrArg (Fin.val (n := 12)) e)
  obtain ⟨hp,hm⟩ := insert_signed_words es (by omega : q.u < 16) (by omega : q.nx-p.K < 16)
    (Nat.ne_of_lt hu) hnew s false
  have hv := vertexWord_insert es f u w hne s
  change q.P + (1-q.sa)*edgeIncrement q.u (q.nx-p.K) = _ ∧
    q.M + q.sa*edgeIncrement q.u (q.nx-p.K) = _ ∧
    q.V + ((1 <<< (16*q.u)) + (1 <<< (16*(q.nx-p.K)))) = _
  rw [hP,hM,hV,hs]
  exact ⟨by simpa only [Bool.toNat_false, Nat.xor_zero, Bool.xor_false] using hp,
    by simpa only [Bool.toNat_false, Nat.xor_zero, Bool.xor_false] using hm, hv⟩

end LinePackings.Census.PackedDiskBridge
