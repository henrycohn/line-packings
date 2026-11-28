module

public import LinePackings.Census.PackedDiskBridge.Structure
public import LinePackings.Census.PackedDiskBridge.RowsEligibility
public import LinePackings.Census.PackedDiskBridge.RowsInitial
import Mathlib.Tactic.FinCases

/-! # Restarting the packed search at the actual next raw disk

The raw face closure fixes the new name, chronological face list and
pending regions. The common packed closure updates the corner and weight
fields, checks their geometric inequalities, and starts at this same disk.
-/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk (mkPar)

theorem encodeState_initial {N K : ℕ} (hK : 3 ≤ K) (hmax : K ≤ 12) :
    encodeState N K (initial K) = PackedDisk.root (mkPar N K) := by
  rw [root_eq_initialPathState N hK hmax]
  have check (k : Fin 13) (hk : 3 ≤ k.val) :
      encodeState k.val k.val (initial k.val) = initialPathState k.val := by
    fin_cases k <;> first | rfl | exact False.elim ((by decide : ¬3 ≤ 0) hk) |
      exact False.elim ((by decide : ¬3 ≤ 1) hk)
  exact check ⟨K,by omega⟩ hK

theorem finishFace_result {b : Bounds} {K fresh first : ℕ} {s t : RawState}
    {boundary word : List ℕ} {remaining : List (List ℕ)} {positions : List (ℕ × ℕ)}
    (h : finishFace b K s boundary remaining first word positions fresh = some t) :
    t = { s with
      regions := gapDisks boundary (word ++ [first]) (positions ++ [(word.length, boundary.length)]) ++ remaining
      nextVertex := fresh
      faces := s.faces ++ [word] } := by
  unfold finishFace at h
  dsimp only at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

theorem packedDegree_five (N K : ℕ) (hN : 8 ≤ N) : (mkPar N K).D = 5 := by
  have h : Nat.beq N 5 = false := beq_eq_false_iff_ne.mpr (by omega : N ≠ 5)
  simp only [mkPar, h]

/-- This closure applies both after reusing the closing edge and after
inserting it. The pending gaps determine the two versions of the queue. -/
theorem finish_eq_cons {N K cap baseFresh fuel anchor : ℕ} {D : Disk} {p : Path} {q : PackedDisk.PS}
    {s t : RawState} (hN : 8 ≤ N) (hmax : N ≤ 12) (hcut : 2*K ≤ baseFresh)
    (sh : PathShape N K cap baseFresh D p fuel anchor)
    (r : RepresentsPath K D p anchor q) (h3 : 3 ≤ p.word.length) (hfaces : s.faces = p.state.faces)
    (hfinish : finishFace ⟨N,5,cap⟩ K s D.boundary D.remaining D.first p.word p.positions p.fresh = some t)
    (bounds : PrefixBounds N K t)
    (hfit : PackedDisk.FitsFace 5 (t.nextVertex-K) (mkPar N K).wt (seenMask K p.word)
      (vertexWord t.edges (faceData K t)))
    (queue : List ℕ) (hqueue : PackedDisk.revApp queue q.rest = t.regions.map region) (tail : List PackedDisk.PS) :
    PackedDisk.finish (mkPar N K) (edgeMask false s.edges) (edgeMask true s.edges)
      (vertexWord s.edges (faceData K s)) q.plen q.path q.seen queue q.rest q.nx q.faces tail =
      encodeState N K t :: tail := by
  have he := finishFace_result hfinish
  have hedge : s.edges = t.edges := by rw [he]
  have hfresh : q.nx = t.nextVertex := r.fresh.trans (by rw [he])
  have hb (x : ℕ) (hx : x ∈ p.word) : quotient K x < 12 := by
    have hv := quotient_lt_fresh (Nat.le_trans hcut sh.fresh_ge) (sh.assigned x hx)
    have := sh.fresh_le
    omega
  have hweight (j : ℕ) (hj : j < 12) := vertexWord_faceData_fields K t ⟨j,hj⟩
    (fun i => Nat.lt_of_le_of_lt (bounds.degree_le i) (by decide))
    (fun i => Nat.lt_of_le_of_lt (bounds.corners_le i) (by decide))
  have hw (j : ℕ) (hj : j < 12) :
      PackedDisk.vertexWeight (vertexWord t.edges (faceData K t)) j ≤
        5 * PackedDisk.vertexCorners (vertexWord t.edges (faceData K t)) j := by
    rw [(hweight j hj).2.2, (hweight j hj).2.1]
    exact cornerWeight_le_five_mul_corners K t j
  have updated := update_faceData (k := K) s p.word h3 hb (sh.seen_eq ▸ sh.distinct)
  have eqv : vertexWord s.edges (faceData K {s with faces := s.faces ++ [p.word]}) =
      vertexWord t.edges (faceData K t) := by rw [he]; rfl
  have hface : (p.word.length + 32 * packWord p.word) :: q.faces = t.faces.reverse.map packFace := by
    rw [r.faces, he, List.reverse_append, List.map_append, hfaces]
    rfl
  unfold PackedDisk.finish
  rw [r.pathLength, r.pathWord, r.seen]
  change PackedDisk.finish2 _ _ _ _ _ queue _ _ _ tail (PackedDisk.spread (seenMask K p.word))
    (vertexWord s.edges (faceData K s) + PackedDisk.spread (seenMask K p.word) *
      (16+256*(2*(p.word.length-2)-(2*(p.word.length-2)-5)))) = _
  rw [updated.trans eqv, hedge, hfresh]
  apply Eq.trans ((PackedDisk.finish2_accepts_iff _ _ _ _ _ queue q.rest _ q.faces tail
    (seenMask K p.word) _ (seenMask_lt hb) (by rw [packedDegree_five N K hN]) hw).mpr
    (by simpa only [packedDegree_five N K hN, show (mkPar N K).K = K from rfl] using hfit))
  change PackedDisk.start _ _ _ _ (PackedDisk.revApp queue q.rest) _ ((p.word.length + 32 * packWord p.word) :: q.faces) :: tail = _
  rw [hqueue, hface]
  rfl

end LinePackings.Census.PackedDiskBridge
