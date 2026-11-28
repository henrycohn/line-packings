module

public import LinePackings.Census.PackedRotations
import LinePackings.Census.OrderedPairs

/-! # The signed pattern decoded from a packed rotation -/

public section

namespace LinePackings.Census

private theorem packed_pattern_comm {N : ℕ} (w : ℕ) (i j : Fin N) :
    PackedGram.pattern w i j = PackedGram.pattern w j i := by
  simp only [PackedGram.pattern, min_comm i.val j.val, max_comm i.val j.val, eq_comm (a := i)]

private theorem edgeList_mem {N : ℕ} {w : ℕ} {e : SignedEdge} :
    e ∈ RotationCode.edgeList N w ↔ ∃ i j : Fin N, i < j ∧
      ∃ b : Bool, PackedGram.pattern w i j = some b ∧ e = ⟨i.val,j.val,b⟩ := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hj
    split at hi
    next hij =>
      obtain ⟨s,hs,hout⟩ := Option.map_eq_some_iff.mp hi
      exact ⟨i,j,hij,s,hs,hout.symm⟩
    next => contradiction
  · rintro ⟨i,j,hij,b,hb,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_finRange _, List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩⟩
    simp only [hij,ite_true,hb,Option.map_some]

/-- The edge list and the signed integer table describe exactly the same matrix. -/
theorem RotationCode.entry_pattern {N : ℕ} (r : RotationCode) (i j : Fin N) :
    (r.entry N).pattern i j = PackedGram.pattern r.edges i j := by
  change ((RotationCode.edgeList N r.edges).find? _).map _ = _
  cases hf : (RotationCode.edgeList N r.edges).find?
      (fun e => orderedPair e.first e.second == orderedPair i.val j.val) with
  | some e =>
    obtain ⟨a,b,_,s,hs,rfl⟩ := edgeList_mem.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    have hab := (orderedPair_eq_iff_of_injective Fin.val Fin.val_injective a b i j).mp
      (beq_iff_eq.mp hp)
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hs.symm
    · exact hs.symm.trans (packed_pattern_comm _ _ _)
  | none =>
    cases h : PackedGram.pattern r.edges i j with
    | none => rfl
    | some b =>
      have hne : i ≠ j := by
        rintro rfl
        simp [PackedGram.pattern] at h
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hm := edgeList_mem.mpr ⟨i,j,hij,b,h,rfl⟩
        exact False.elim ((List.find?_eq_none.mp hf _ hm) (beq_iff_eq.mpr rfl))
      · have hm := edgeList_mem.mpr ⟨j,i,hji,b,(packed_pattern_comm _ _ _).trans h,rfl⟩
        exact False.elim ((List.find?_eq_none.mp hf _ hm) (beq_iff_eq.mpr (orderedPair_comm _ _)))

end LinePackings.Census
