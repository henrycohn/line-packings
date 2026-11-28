module

public import LinePackings.Certificates.Geometry.RotationFaceOrbitsStarts
public import LinePackings.Certificates.Geometry.PackedSectorsKernel
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Rotate

/-! # One vertex cycle certifies all starting darts of a packed star

Follow the successor once around each nonempty vertex. The resulting
list must permute its complete dart list and close at the initial dart.
Starting at another dart rotates the same list. The signed dart and
face-orbit theorems supply the contact and corner tests on every rotation.
-/

@[expose] public section
namespace LinePackings.Certificates
open Census LinePackings.Certificates.Map
open SectorCycles

private theorem nxtK_add (t a k l : ℕ) :
    nxtK t (k+l) a = nxtK t l (nxtK t k a) := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg (nxt t) ih

theorem nxtK_mod_of_period {t a n k : ℕ} (h : nxtK t n a = a) (hk : k < 2*n) :
    nxtK t (k%n) a = nxtK t k a := by
  by_cases hn : k<n
  · rw [Nat.mod_eq_of_lt hn]
  · have hkn : n ≤ k := Nat.le_of_not_gt hn
    rw [Nat.mod_eq_sub_mod hkn,Nat.mod_eq_of_lt (by omega : k-n<n)]
    calc
      _ = nxtK t (k-n) (nxtK t n a) := by rw [h]
      _ = _ := (nxtK_add ..).symm.trans (congrArg (fun m => nxtK t m a) (by omega : n+(k-n)=k))

private theorem visits_rotate {t first n : ℕ} (h : nxtK t n first = first) (k : Fin n) :
    (visits t first n).rotate k.val = visits t (nxtK t k.val first) n := by
  apply List.ext_getElem
  · simp only [visits,List.length_rotate,List.length_ofFn]
  · intro i hl hr
    rw [List.getElem_rotate]
    simp only [visits,List.getElem_ofFn,List.length_ofFn]
    rw [← nxtK_add,Nat.add_comm k.val i]
    exact nxtK_mod_of_period h (by have hk := k.isLt; simp only [visits,List.length_ofFn] at hr; omega)

private theorem all_starts {t a : ℕ} {ds : List ℕ} (h : vertexCycle t ds = true) (ha : a ∈ ds) :
    3 ≤ ds.length ∧ ds.length ≤ 5 ∧ (visits t a ds.length).Perm ds ∧ nxtK t ds.length a = a := by
  cases ds with
  | nil => exact (List.not_mem_nil ha).elim
  | cons first rest =>
    simp only [vertexCycle,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨hlo,hhi⟩,close⟩,perm⟩ := h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp (perm.mem_iff.mpr ha)
    simp only [List.length_cons]
    refine ⟨hlo,hhi,?_,?_⟩
    · rw [← visits_rotate close k]
      exact (List.rotate_perm _ _).trans perm
    · rw [← nxtK_add,Nat.add_comm k.val,nxtK_add,close]

private theorem same_tail_iff {N t : ℕ} {e : CatalogueRotation N} (ht : PackedDartsAgree N t e)
    (hN : 0 < N) (v : ℕ) (hv : v < N) (u : Fin (2*N)) :
    e.LiftedContact (packedLabel hN (2*v)) u ↔ Dart t (24*v+u.val) := by
  let i : Fin N := ⟨v,hv⟩
  let w := decodeRotationVertex u
  have small : 2*v < 2*N := by omega
  have hc : decodeRotationVertex (packedLabel hN (2*v)) = (i,false) := by
    apply Prod.ext
    · apply Fin.ext
      change (2*v % (2*N))/2 = v
      rw [Nat.mod_eq_of_lt small]
      omega
    · change decide ((2*v % (2*N))%2=1) = false
      rw [Nat.mod_eq_of_lt small]
      exact decide_eq_false (by omega)
  have code : 2*w.1.val+w.2.toNat = u.val := by
    change 2*(u.val/2) + (decide (u.val%2=1)).toNat = u.val
    by_cases hb : u.val%2=1 <;> simp only [hb,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega
  unfold CatalogueRotation.LiftedContact
  rw [hc]
  change e.pattern i w.1 = some (false.xor w.2) ↔ _
  rw [Bool.false_xor,← ht.dart_iff, Nat.add_assoc,code]

/-- The cycle starting at any occupied dart visits exactly the signed darts
of that vertex and returns there at its degree. -/
theorem sectorCycle_at_dart {t a : ℕ} (hc : sectorCyclesCheck t = true) (ha : Dart t a) :
    let ds := dartsAtList t (a/24)
    3 ≤ ds.length ∧ ds.length ≤ 5 ∧
      (List.ofFn (fun i : Fin ds.length => nxtK t i.val a)).Perm ds ∧ nxtK t ds.length a = a := by
  apply all_starts (List.all_eq_true.mp hc (a/24)
    (List.mem_range.mpr (by have := (dart_iff.mp ha).1; omega)))
  exact ((dartsAtList_correct t (a/24)).2 a).mpr ⟨ha,rfl⟩

theorem packedSector_get {N t a m : ℕ} (hN : 0 < N)
    (i : Fin (packedSector hN t a m).neighbors.length) :
    (packedSector hN t a m).neighbors.get i = packedLabel hN (nxtK t i.val a % 24) := by
  change (packedSector hN t a m).neighbors[i.val] = _
  simp only [packedSector,List.getElem_map,List.getElem_range]

/-- Reconstruct the original sector check for every starting dart. Signed
adjacency comes from the dart table and each adjacent pair of neighbors
comes from the face containing the positive lift of that dart. -/
theorem packedSectorsCheck_of_cycles {N t : ℕ} {e : CatalogueRotation N}
    (hN : 0 < N) (hwidth : N ≤ 12) (ht : PackedDartsAgree N t e)
    (ho : FaceOrbits t e.dartFaces) (hc : sectorCyclesCheck t = true) :
    packedSectorsCheck hN t e = true := by
  apply List.all_eq_true.mpr
  intro a _
  by_cases had : dartB t a = true
  · simp only [had,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq]
    let v := a/24
    let ds := dartsAtList t v
    let n := ds.length
    let row := packedSector hN t a 1
    let label (d : ℕ) := packedLabel hN (d%24)
    have proper := dartsAtList_correct t v
    have hv : v < N := (ht.ends _ had).1.trans_le (ht.order ▸ ht.fits)
    obtain ⟨hlo,hhi,perm,close⟩ := sectorCycle_at_dart hc had
    have mem (i : Fin n) : nxtK t i.val a ∈ ds := perm.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have belongs (i : Fin n) := (proper.2 _).mp (mem i)
    have fits (d : ℕ) (hd : d ∈ ds) : d%24 < 2*N := by
      have h := ((ht.ends d ((proper.2 _).mp hd).1).2).trans_le (ht.order ▸ ht.fits)
      change d%24/2 < N at h
      omega
    have hlen : row.neighbors.length = n := packedSector_length hN t a 1
    have hlist : row.neighbors = (visits t a n).map label := by
      apply List.ext_getElem
      · rw [hlen,List.length_map,visits,List.length_ofFn]
      · intro j hj _
        change row.neighbors.get ⟨j,hj⟩ = _
        rw [packedSector_get]
        simp only [visits,List.getElem_map,List.getElem_ofFn,label]
    have rowPerm : row.neighbors.Perm (ds.map label) := hlist ▸ perm.map label
    have lowEq {x : ℕ} (hx : x ∈ ds) : (label x).val = x%24 := Nat.mod_eq_of_lt (fits _ hx)
    refine ⟨List.all_eq_true.mpr (fun j hj => decide_eq_true
      ((ht.ends _ (belongs ⟨j,List.mem_range.mp hj⟩).1).2.trans_le (ht.order ▸ ht.fits))),?_⟩
    change row.Valid e
    refine ⟨hlen ▸ hlo,hlen ▸ hhi,show 0 < (1 : ℕ) by decide,?_,?_,?_,?_⟩
    · change 1 < row.neighbors.length
      rw [hlen]
      exact lt_of_lt_of_le (by decide) hlo
    · apply rowPerm.nodup_iff.mpr (List.Nodup.map_on ?_ proper.1)
      intro d hd d' hd' eqn
      have equal := congrArg Fin.val eqn
      rw [lowEq hd,lowEq hd'] at equal
      have h := ((proper.2 _).mp hd).2
      have h' := ((proper.2 _).mp hd').2
      omega
    · intro u
      change u ∈ row.neighbors ↔ e.LiftedContact (packedLabel hN (2*v)) u
      rw [rowPerm.mem_iff,same_tail_iff ht hN v hv]
      have hu : u.val < 24 := u.isLt.trans_le (by omega)
      constructor
      · rintro hm
        obtain ⟨d,hd,hdu⟩ := List.mem_map.mp hm
        have e1 := (lowEq hd).symm.trans (congrArg Fin.val hdu)
        obtain ⟨hdart,htail⟩ := (proper.2 _).mp hd
        exact (show 24*v+u.val = d by omega) ▸ hdart
      · intro hdart
        have dmem : 24*v+u.val ∈ ds := (proper.2 _).mpr ⟨hdart,by omega⟩
        exact List.mem_map.mpr ⟨_,dmem,Fin.ext ((lowEq dmem).trans (by omega))⟩
    · apply List.all_eq_true.mpr
      intro j _
      let i : Fin n := Fin.cast hlen j
      let d := nxtK t i.val a
      obtain ⟨word,hw,first,second⟩ := packed_corner_face hN hwidth ho (belongs i).1
      obtain ⟨k,hcenter,hfirst⟩ := (mem_directedBoundaryEdges_iff ..).mp first
      have hnext : nxt t d = nxtK t (finRotate row.neighbors.length j).val a := by
        change nxtK t (j.val+1) a = _
        rw [finRotate_val_eq_mod,congrArg (fun m => (j.val+1)%m) hlen]
        have hp : j.val < n := j.isLt.trans_eq hlen
        have near : j.val+1 < 2*n := by omega
        exact (nxtK_mod_of_period (n := n) close near).symm
      apply List.any_eq_true.mpr
      refine ⟨word,hw,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩⟩
      · apply List.contains_iff_mem.mpr
        change packedLabel hN (2*v) ∈ word
        rw [← (belongs i).2,← hcenter]
        exact List.get_mem ..
      · apply List.contains_iff_mem.mpr
        rw [show row.neighbors.get j = _ from packedSector_get hN j]
        change packedLabel hN (d%24) ∈ word
        rw [← hfirst]
        exact List.get_mem ..
      · apply List.contains_iff_mem.mpr
        rw [show row.neighbors.get (finRotate _ j) = _ from packedSector_get hN (finRotate _ j)]
        change packedLabel hN (nxtK t (finRotate row.neighbors.length j).val a % 24) ∈ word
        rw [← hnext]
        exact second
  · simp only [Bool.eq_false_iff.mpr had,Bool.not_false,Bool.true_or]

end LinePackings.Certificates
