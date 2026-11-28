module

public import LinePackings.Census.PackedDiskBridge.FreshEncoding
public import LinePackings.Census.PackedDiskBridge.RowsFinish
public import LinePackings.Census.CornerWeightBudget

/-! # Updating corner counts and weights when the face closes -/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

/-- Vertex data excluding the degree, which is read directly from the edge list. -/
def faceData (k : Nat) (s : RawState) (v : Fin 12) :=
  corners k s v + 16 * cornerWeight k s v

/-- Projective vertices on a disk face. -/
abbrev seenMask (k : Nat) (face : List Nat) := pathMask (fun v => hot (quotient k v)) face

theorem seenMask_testBit (k : Nat) (face : List Nat) (j : Nat) :
    (seenMask k face).testBit j = (face.map (quotient k)).contains j := by
  apply Bool.eq_iff_iff.mpr
  simp only [seenMask, pathMask_testBit, hot, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    decide_eq_true_eq, List.contains_iff_mem, List.mem_map]

theorem seenMask_lt {k : Nat} {face : List Nat} (hb : ∀ j ∈ face, quotient k j < 12) :
    seenMask k face < 4096 := by
  apply Nat.lt_pow_two_of_testBit (n := 12)
  intro i hi
  rw [seenMask_testBit]
  apply Bool.eq_false_iff.mpr
  rintro h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  exact (Nat.not_lt.mpr hi) (hb j hj)

private theorem weight_formula {n : Nat} (h : 3 ≤ n) :
    2*(n-2) - (2*(n-2)-5) = faceCornerWeight n := by
  unfold faceCornerWeight
  split <;> first | omega | split <;> omega

/-- The numerical update in `finish` exactly records the newly closed face.
Vertex degrees are unchanged. -/
theorem update_faceData {k : Nat} (s : RawState) (face : List Nat)
    (hf : 3 ≤ face.length) (hb : ∀ j ∈ face, quotient k j < 12)
    (hn : (face.map (quotient k)).Nodup) :
    vertexWord s.edges (faceData k s) + spread (seenMask k face) *
      (16+256*(2*(face.length-2) - (2*(face.length-2)-5))) =
      vertexWord s.edges (faceData k {s with faces := s.faces ++ [face]}) := by
  rw [weight_formula hf, spread_eq_pack (seenMask_lt hb), Nat.mul_comm _ (16+256*_),
    Lanes.mul_pack, vertexWord, Lanes.pack_add, vertexWord]
  apply congrArg (Lanes.pack 12)
  funext i
  rw [seenMask_testBit]
  simp only [faceData, corners, cornerWeight, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.count_append, List.filter_append, List.map_append, List.sum_append,
    List.filter_cons, List.filter_nil, List.Nodup.count hn]
  by_cases hi : i.val ∈ face.map (quotient k)
  · simp only [hi, List.contains_iff_mem.mpr hi, ite_true, Bool.toNat_true, Nat.mul_one,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · have he := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hi)
    simp only [hi, he, ite_false, Bool.false_eq_true, Bool.toNat_false, Nat.mul_zero,
      List.map_nil, List.sum_nil, Nat.add_zero]

/-- Decode the degree, corner count and weight of a raw face prefix. -/
theorem vertexWord_faceData_fields (k : Nat) (s : RawState) (i : Fin 12)
    (hd : ∀ j : Fin 12, degree s j < 16) (hc : ∀ j : Fin 12, corners k s j < 16) :
    let word := vertexWord s.edges (faceData k s)
    vertexDegree word i = degree s i ∧ vertexCorners word i = corners k s i ∧
      vertexWeight word i = cornerWeight k s i := by
  have hw (j : Fin 12) : cornerWeight k s j < 256 := by
    have := cornerWeight_le_five_mul_corners k s j
    have := hc j
    omega
  have eqw : vertexWord s.edges (faceData k s) = Lanes.pack 12
      (fun j => degree s j + 16*corners k s j + 256*cornerWeight k s j) := by
    unfold vertexWord
    apply congrArg (Lanes.pack 12)
    funext j
    unfold degree faceData
    omega
  dsimp only
  rw [eqw]
  exact vertexCounts_pack _ _ _ hd hc hw i

end LinePackings.Census.PackedDiskBridge
