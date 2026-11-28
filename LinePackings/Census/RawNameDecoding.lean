module

public import LinePackings.Census.Peeling
public import LinePackings.Census.DirectedBoundaryEdges
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Perm.Basic
import LinePackings.Census.NameEncoding
import LinePackings.Geometry.Topology.CyclicIntervalTranslations
import Lean.Elab.Tactic.Omega

/-! # Joint quotient and sheet decoding retains every raw name

The two original executable fields distinguish the low boundary copy,
high boundary copy and fresh interior names on the entire natural carrier.
-/

public section

namespace LinePackings.Census

theorem quotient_sheet_injective (cycle : ℕ) :
    Function.Injective (fun a : ℕ => (quotient cycle a,sheet cycle a)) := by
  intro a b h
  have hq := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  have hMid : (cycle ≤ a ∧ a < 2*cycle) ↔ (cycle ≤ b ∧ b < 2*cycle) := by
    constructor
    · intro ha
      have hA : sheet cycle a = true := decide_eq_true ha
      exact of_decide_eq_true (hs.symm.trans hA)
    · intro hb
      have hB : sheet cycle b = true := decide_eq_true hb
      exact of_decide_eq_true (hs.trans hB)
  by_cases ha : a < cycle
  · by_cases hb : b < cycle
    · simpa only [quotient,ite_eq_left ha,ite_eq_left hb] using hq
    · have hNot : ¬ (cycle ≤ b ∧ b < 2*cycle) := fun h => by
        have := hMid.mpr h
        omega
      simp only [quotient,ite_eq_left ha,ite_eq_right hb] at hq
      omega
  · by_cases hb : b < cycle
    · have hNot : ¬ (cycle ≤ a ∧ a < 2*cycle) := fun h => by
        have := hMid.mp h
        omega
      simp only [quotient,ite_eq_right ha,ite_eq_left hb] at hq
      omega
    · simp only [quotient,ite_eq_right ha,ite_eq_right hb] at hq
      omega

theorem quotient_sheet_boundary_halves (cycle slot : ℕ) (hslot : slot < cycle) :
    (quotient cycle slot,sheet cycle slot) = (slot,false) ∧
      (quotient cycle (cycle+slot),sheet cycle (cycle+slot)) = (slot,true) := by
  have hLow := quotient_sheet_name_code cycle slot false
  have hHigh := quotient_sheet_name_code cycle slot true
  dsimp only at hLow hHigh
  simp only [hslot,ite_true,Bool.false_eq_true,ite_false] at hLow
  simp only [hslot,ite_true] at hHigh
  exact ⟨Prod.ext hLow.1 hLow.2,Prod.ext hHigh.1 hHigh.2⟩

theorem quotient_sheet_halfturn (cycle : ℕ) (i : Fin (2*cycle)) :
    (quotient cycle (((finRotate (2*cycle))^cycle) i).val,
      sheet cycle (((finRotate (2*cycle))^cycle) i).val) =
      (quotient cycle i.val,!(sheet cycle i.val)) := by
  have hc : 0 < cycle := by have := i.isLt; omega
  by_cases hi : i.val < cycle
  · have hIndex : (((finRotate (2*cycle))^cycle) i).val = cycle+i.val := by
      rw [finRotate_pow_val,Nat.mod_eq_of_lt (by omega : i.val+cycle < 2*cycle)]
      omega
    obtain ⟨hLow,hHigh⟩ := quotient_sheet_boundary_halves cycle i.val hi
    rw [hIndex,hHigh,(Prod.mk.inj hLow).1,(Prod.mk.inj hLow).2]
    rfl
  · let k := i.val-cycle
    have hk : k < cycle := by dsimp only [k]; have := i.isLt; omega
    have hOld : cycle+k = i.val := by dsimp only [k]; omega
    have hIndex : (((finRotate (2*cycle))^cycle) i).val = k := by
      rw [finRotate_pow_val,show i.val+cycle = k+2*cycle by dsimp only [k]; omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : k < 2*cycle)]
    obtain ⟨hLow,hHigh⟩ := quotient_sheet_boundary_halves cycle k hk
    rw [hOld] at hHigh
    rw [hIndex,hLow,(Prod.mk.inj hHigh).1,(Prod.mk.inj hHigh).2]
    rfl

theorem decoded_initial_edges_antipode (cycle : ℕ) (a b : ℕ × Bool)
    (h : (a,b) ∈ directedBoundaryEdges
      ((List.range (2*cycle)).map (fun j => (quotient cycle j,sheet cycle j)))) :
    ((a.1,!a.2),(b.1,!b.2)) ∈ directedBoundaryEdges
      ((List.range (2*cycle)).map (fun j => (quotient cycle j,sheet cycle j))) := by
  let v := fun i : Fin (2*cycle) => (quotient cycle i.val,sheet cycle i.val)
  have hWord : (List.range (2*cycle)).map (fun j => (quotient cycle j,sheet cycle j)) = List.ofFn v := by
    rw [← ofFn_finVal,List.map_ofFn]
    rfl
  rw [hWord,directedBoundaryEdges_ofFn,List.mem_ofFn] at h ⊢
  obtain ⟨i,hi⟩ := h
  let j := ((finRotate (2*cycle))^cycle) i
  have hLeft : v j = ((v i).1,!(v i).2) := quotient_sheet_halfturn cycle i
  have hRight : v (finRotate (2*cycle) j) = ((v (finRotate (2*cycle) i)).1,!(v (finRotate (2*cycle) i)).2) :=
    (congrArg v (finRotate_pow_commute i cycle).symm).trans (quotient_sheet_halfturn cycle (finRotate (2*cycle) i))
  obtain ⟨hia,hib⟩ := Prod.mk.inj hi
  refine ⟨j,?_⟩
  exact Prod.ext (hLeft.trans (congrArg (fun p : ℕ × Bool => (p.1,!p.2)) hia))
    (hRight.trans (congrArg (fun p : ℕ × Bool => (p.1,!p.2)) hib))

theorem decoded_initial_edges_antireverse_disjoint (cycle : ℕ) (hn : 3 ≤ 2*cycle) :
    let word := (List.range (2*cycle)).map (fun j => (quotient cycle j,sheet cycle j))
    List.Disjoint (directedBoundaryEdges word)
      ((directedBoundaryEdges word).map (fun p => ((p.2.1,!p.2.2),(p.1.1,!p.1.2)))) := by
  let v := fun i : Fin (2*cycle) => (quotient cycle i.val,sheet cycle i.val)
  have hWord : (List.range (2*cycle)).map (fun j => (quotient cycle j,sheet cycle j)) = List.ofFn v := by
    rw [← ofFn_finVal,List.map_ofFn]
    rfl
  have hInj : Function.Injective v := fun i j h => Fin.ext (quotient_sheet_injective cycle h)
  apply List.disjoint_left.mpr
  intro e he hMap
  obtain ⟨p,hp,hEq⟩ := List.mem_map.mp hMap
  subst e
  have hAnti := decoded_initial_edges_antipode cycle p.1 p.2 hp
  have hNoReverse := not_mem_reverse_directedBoundaryEdges_ofFn hn v hInj
    (p.2.1,!p.2.2) (p.1.1,!p.1.2)
  exact hNoReverse (by simpa only [hWord] using he) (by simpa only [hWord] using hAnti)

end LinePackings.Census
