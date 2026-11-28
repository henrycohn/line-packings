module

public import LinePackings.Certificates.Geometry.RotationLabels
public import LinePackings.Census.PackedDiskBridge.Encoding
public import LinePackings.Census.CyclicCorners
import Mathlib.Data.List.GetD

/-! # Cyclic face corners in the packed leaf

The leaf test pads a face with its last vertex on the left and its first
vertex on the right. Reading three adjacent fields at a given position
thus returns the predecessor, the vertex itself and the successor, also at
the wraparound.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk
open PackedDiskBridge

private theorem packWord_lt (f : List ℕ) (hv : ∀ v ∈ f, v < 32) :
    packWord f < 2^(5*f.length) := by
  induction f with
  | nil => decide
  | cons a f ih =>
    have h := ih (fun v h => hv v (List.mem_cons_of_mem a h))
    have ha := hv a List.mem_cons_self
    rw [List.length_cons, Nat.mul_succ, Nat.pow_add, packWord]
    omega

private theorem packWord_append (f g : List ℕ) :
    packWord (f ++ g) = packWord f + 2^(5*f.length)*packWord g := by
  induction f with
  | nil => simp [packWord]
  | cons a f ih =>
    rw [List.cons_append, packWord, packWord, ih, List.length_cons, Nat.mul_succ, Nat.pow_add]
    simp only [Nat.mul_add, show (2:ℕ)^5 = 32 by decide]
    ac_rfl

private def padded (f : List ℕ) : List ℕ :=
  f.getD (f.length-1) 0 :: (f ++ [f.getD 0 0])

private theorem or_high {lo : ℕ} (k hi : ℕ) (h : lo < 2^k) :
    lo ||| (hi <<< k) = lo + 2^k*hi := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm hi, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

private theorem ext_packFace (f : List ℕ) (hpos : 0 < f.length) (hlen : f.length < 32)
    (hv : ∀ v ∈ f, v < 32) : ext (packFace f) = packWord (padded f) := by
  let first := f.getD 0 0
  let last := f.getD (f.length-1) 0
  have hlast : last < 32 := hv _ (by
    dsimp only [last]
    rw [List.getD_eq_getElem _ _ (show f.length-1 < f.length by omega)]
    exact List.getElem_mem ..)
  have head_digit : ((packFace f >>> 5) &&& 31) = first := by
    simpa only [Nat.zero_add, Nat.mul_one] using packFace_digit f hlen hv 0
  have last_digit : ((packFace f >>> (5*f.length)) &&& 31) = last := by
    simpa only [Nat.sub_add_cancel hpos] using packFace_digit f hlen hv (f.length-1)
  change (((packFace f >>> (5*(packFace f &&& 31))) &&& 31) ||| ((packFace f >>> 5) <<< 5)) |||
    ((((packFace f >>> 5) &&& 31)) <<< (5*((packFace f &&& 31)+1))) = _
  rw [packFace_length _ hlen, last_digit, head_digit, packFace_shift _ hlen,
    or_high (lo := last) 5 (packWord f) hlast]
  have room : last + 2^5 * packWord f < 2^(5*(f.length+1)) := by
    have h := packWord_lt f hv
    rw [Nat.mul_succ, Nat.pow_add]
    omega
  rw [or_high _ _ room]
  change (last+2^5*packWord f) + 2^(5*(f.length+1))*first = last + 32*packWord (f++[first])
  rw [packWord_append, Nat.mul_succ, Nat.pow_add]
  simp only [packWord, Nat.mul_zero, Nat.add_zero, Nat.mul_add, show (2:ℕ)^5 = 32 by decide]
  ac_rfl

private theorem padded_fits (f : List ℕ) (hpos : 0 < f.length) (hv : ∀ v ∈ f, v < 32) :
    ∀ v ∈ padded f, v < 32 := by
  intro v h
  simp only [padded, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  apply hv v
  rcases h with rfl | h | rfl
  · rw [List.getD_eq_getElem _ _ (show f.length-1 < f.length by omega)]
    exact List.getElem_mem ..
  · exact h
  · rw [List.getD_eq_getElem _ _ hpos]
    exact List.getElem_mem ..

private theorem rotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [coe_finRotate]
  by_cases h : i = Fin.last k
  · subst i; simp
  · have hi := Fin.val_lt_last h
    simp only [h, ite_false, show i.val+1 < k+1 by omega, ite_true]

private theorem rotate_symm_val {n : ℕ} (i : Fin n) :
    ((finRotate n).symm i).val = if i.val=0 then n-1 else i.val-1 := by
  have h := rotate_val ((finRotate n).symm i)
  have := ((finRotate n).symm i).isLt
  rw [Equiv.apply_symm_apply] at h
  split at h <;> split <;> omega

/-- All three label lookups used by a packed corner, in boundary order. -/
theorem ltAt_packFace_corner (LT : ℕ) (f : List ℕ) (hlen : f.length < 32)
    (hv : ∀ v ∈ f, v < 32) (i : Fin f.length) :
    ltAt LT (ext (packFace f)) i.val = labelAt LT (f.get ((finRotate f.length).symm i)) ∧
    ltAt LT (ext (packFace f)) (i.val+1) = labelAt LT (f.get i) ∧
    ltAt LT (ext (packFace f)) (i.val+2) = labelAt LT (f.get (finRotate f.length i)) := by
  have readAt (j : ℕ) : ltAt LT (ext (packFace f)) j = labelAt LT ((padded f).getD j 0) := by
    change labelAt LT ((ext (packFace f) >>> (5*j)) &&& 31) = _
    rw [ext_packFace f i.pos hlen hv, packWord_digit _ (padded_fits f i.pos hv) j]
  rw [readAt, readAt, readAt]
  refine ⟨congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩
  · rw [← List.getD_eq_get f 0, rotate_symm_val]
    cases h : i.val with
    | zero => simp [padded]
    | succ k =>
      have hk : k < f.length := by omega
      simp only [padded, List.getD_cons_succ, List.getD_append _ _ _ _ hk, Nat.succ_ne_zero,
        ite_false, Nat.add_sub_cancel_right]
  · exact (List.getD_append _ _ _ _ i.isLt).trans (List.getD_eq_get _ _ i)
  · rw [← List.getD_eq_get f 0, rotate_val]
    change (f ++ [f.getD 0 0]).getD (i.val+1) 0 = _
    split
    next h => exact List.getD_append _ _ _ _ h
    next h =>
      have he : i.val+1 = f.length := by omega
      rw [he, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

/-- All corners visited by the packed leaf come from positions in the raw faces. -/
theorem mem_allSeq_packFaces {fcs : List (List ℕ)} (hlen : ∀ f ∈ fcs, f.length < 32)
    (c : ℕ × ℕ) :
    c ∈ allSeq (fcs.reverse.map packFace) ↔
      ∃ f ∈ fcs, ∃ i : Fin f.length, c = (packFace f, i.val) := by
  rw [mem_allSeq]
  constructor
  · rintro ⟨hm,hi⟩
    obtain ⟨f,hf,he⟩ := List.mem_map.mp hm
    have hf' : f ∈ fcs := List.mem_reverse.mp hf
    rw [← he, show Nat.land (packFace f) 31 = f.length from packFace_length _ (hlen _ hf')] at hi
    exact ⟨f,hf',⟨c.2,hi⟩,Prod.ext he.symm rfl⟩
  · rintro ⟨f,hf,i,rfl⟩
    refine ⟨List.mem_map.mpr ⟨f,List.mem_reverse.mpr hf,rfl⟩, ?_⟩
    change i.val < (packFace f &&& 31)
    rw [packFace_length f (hlen f hf)]
    exact i.isLt

/-- The two fields tested for a corner of the packed row are precisely the
rotation fields for the corresponding cyclic triple of the unencoded face. -/
theorem packFace_corner_codes (o LT : ℕ) (f : List ℕ) (hlen : f.length < 32)
    (hv : ∀ v ∈ f, v < 32) (i : Fin f.length) :
    let a := labelAt LT (f.get ((finRotate f.length).symm i))
    let b := labelAt LT (f.get i)
    let c := labelAt LT (f.get (finRotate f.length i))
    cornerE o LT (packFace f, i.val) = cE o a b c ∧
    cornerB o LT (packFace f, i.val) = cB o a b c := by
  obtain ⟨ha,hb,hc⟩ := ltAt_packFace_corner LT f hlen hv i
  simp only [cornerE,cornerB,ha,hb,hc, and_self]

end LinePackings.Census.PackedDisk
