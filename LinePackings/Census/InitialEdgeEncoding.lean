module

public import LinePackings.Census.BoundaryEdgeWords
public import LinePackings.Census.EdgeEncoding
public import LinePackings.Geometry.FirstAppearanceAppend
import Mathlib.Data.List.FinRange
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The two original boundary copies initialize exactly one signed cycle -/

public section

namespace LinePackings.Census

theorem quotient_boundary (cycle vertex : ℕ) (hv : vertex < 2*cycle) :
    quotient cycle vertex = vertex%cycle := by
  by_cases h : vertex < cycle
  · rw [quotient,ite_eq_left h,Nat.mod_eq_of_lt h]
  · have hle : cycle ≤ vertex := Nat.le_of_not_gt h
    rw [quotient,ite_eq_right h,Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (by omega)]

theorem sheet_boundary (cycle vertex : ℕ) (hv : vertex < 2*cycle) :
    sheet cycle vertex = decide (cycle ≤ vertex) := by
  simp only [sheet,hv,and_true]

private theorem boundary_sheet_change (cycle i : ℕ) (hi : i < 2*cycle) :
    (decide (cycle ≤ i)).xor (decide (cycle ≤ (i+1)%(2*cycle))) = decide ((i+1)%cycle = 0) := by
  have hc : 0 < cycle := by omega
  by_cases hFirst : i < cycle
  · by_cases hNext : i+1 < cycle
    · have hMod : (i+1)%(2*cycle) = i+1 := Nat.mod_eq_of_lt (by omega)
      have hModSmall : (i+1)%cycle = i+1 := Nat.mod_eq_of_lt hNext
      have h0 : ¬ cycle ≤ i := by omega
      have h1 : ¬ cycle ≤ i+1 := by omega
      have hne : i+1 ≠ 0 := by omega
      simp only [hMod,hModSmall,h0,h1,hne,decide_false,Bool.false_xor]
    · have hNextEq : i+1 = cycle := by omega
      have h0 : ¬ cycle ≤ i := by omega
      have hMod : cycle%(2*cycle) = cycle := Nat.mod_eq_of_lt (by omega)
      simp only [hNextEq,hMod,Nat.mod_self,h0,decide_false,Nat.le_refl,decide_true,Bool.false_xor]
  · by_cases hNext : i+1 < 2*cycle
    · have hMod : (i+1)%(2*cycle) = i+1 := Nat.mod_eq_of_lt hNext
      have h0 : cycle ≤ i := by omega
      have h1 : cycle ≤ i+1 := by omega
      have hModSmall : (i+1)%cycle = i+1-cycle := by
        rw [Nat.mod_eq_sub_mod h1,Nat.mod_eq_of_lt (by omega)]
      have hne : i+1-cycle ≠ 0 := by omega
      simp only [hMod,hModSmall,h0,h1,hne,decide_true,decide_false,Bool.true_xor,Bool.not_true]
    · have hNextEq : i+1 = 2*cycle := by omega
      have h0 : cycle ≤ i := by omega
      have hModSmall : (2*cycle)%cycle = 0 := Nat.mul_mod_left 2 cycle
      have hNot0 : ¬ cycle ≤ 0 := by omega
      simp only [hNextEq,Nat.mod_self,hModSmall,h0,hNot0,decide_true,decide_false,
        Bool.true_xor,Bool.not_false]

theorem edgeCode_boundary_index (cycle i : ℕ) (hi : i < 2*cycle) :
    edgeCode cycle (orderedPair i ((i+1)%(2*cycle))) =
      signedEdge (i%cycle) ((i+1)%cycle) (decide ((i+1)%cycle = 0)) := by
  have hc : 0 < 2*cycle := by omega
  rw [edgeCode_orderedPair,quotient_boundary cycle i hi,
    quotient_boundary cycle _ (Nat.mod_lt _ hc),
    sheet_boundary cycle i hi,sheet_boundary cycle _ (Nat.mod_lt _ hc),boundary_sheet_change cycle i hi]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left cycle 2)]

private theorem successor_mod_of_lt (n i : ℕ) (hi : i < n) :
    (i+1)%n = if i+1 < n then i+1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt ‹i+1 < n›
  · have h : i+1 = n := by omega
    rw [h,Nat.mod_self]

theorem cyclic_orderedPair_injective (n : ℕ) (hn : 3 ≤ n) (i j : ℕ)
    (hi : i < n) (hj : j < n)
    (h : orderedPair i ((i+1)%n) = orderedPair j ((j+1)%n)) : i = j := by
  rcases (orderedPair_eq_iff _ _ _ _).mp h with ⟨hij,_⟩ | ⟨hij,hji⟩
  · exact hij
  · rw [successor_mod_of_lt n j hj] at hij
    rw [successor_mod_of_lt n i hi] at hji
    by_cases hiNext : i+1 < n <;> by_cases hjNext : j+1 < n <;>
      simp only [hiNext,hjNext,ite_true,ite_false] at hij hji <;> omega

theorem boundaryEdges_range_nodup (n : ℕ) (hn : 3 ≤ n) :
    (boundaryEdges (List.range n)).Nodup := by
  rw [boundaryEdges_range]
  apply List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  exact cyclic_orderedPair_injective n hn i j (List.mem_range.mp hi) (List.mem_range.mp hj) h

theorem initial_diskEdges_nodup (cycle : ℕ) (hn : 3 ≤ 2*cycle) :
    (initial cycle).diskEdges.Nodup :=
  boundaryEdges_range_nodup (2*cycle) hn

theorem initial_edges_nodup (cycle : ℕ) : (initial cycle).edges.Nodup := by
  change ((List.range cycle).map (fun i =>
    signedEdge i ((i+1)%cycle) (decide ((i+1)%cycle = 0)))).Nodup
  by_cases hn : 3 ≤ cycle
  · apply List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    have hPair := congrArg (fun e : SignedEdge => orderedPair e.first e.second) h
    rw [signedEdge_endpoints,signedEdge_endpoints] at hPair
    exact cyclic_orderedPair_injective cycle hn i j (List.mem_range.mp hi) (List.mem_range.mp hj) hPair
  · have hlt : cycle < 3 := by omega
    interval_cases cycle <;> norm_num [List.range_succ,signedEdge]

theorem edgeCode_initial_boundary (cycle : ℕ) :
    (initial cycle).diskEdges.map (edgeCode cycle) = (initial cycle).edges++(initial cycle).edges := by
  let e (i : ℕ) := signedEdge i ((i+1)%cycle) (decide ((i+1)%cycle = 0))
  let both (i : ℕ) := signedEdge (i%cycle) ((i+1)%cycle) (decide ((i+1)%cycle = 0))
  change (boundaryEdges (List.range (2*cycle))).map (edgeCode cycle) =
    (List.range cycle).map e++(List.range cycle).map e
  rw [boundaryEdges_range,List.map_map]
  calc
    (List.range (2*cycle)).map ((edgeCode cycle) ∘ (fun i => orderedPair i ((i+1)%(2*cycle)))) =
        (List.range (2*cycle)).map both := by
      apply List.map_congr_left
      intro i hi
      exact edgeCode_boundary_index cycle i (List.mem_range.mp hi)
    _ = (List.range cycle).map e++(List.range cycle).map e := by
      rw [Nat.two_mul,List.range_add,List.map_append,List.map_map]
      apply congrArg₂ List.append
      · apply List.map_congr_left
        intro i hi
        dsimp only [both,e]
        rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
      · apply List.map_congr_left
        intro i hi
        dsimp only [both,e,Function.comp_def]
        rw [Nat.add_mod_left,Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.add_assoc,Nat.add_mod_left]

theorem eraseDups_edgeCode_initial_boundary (cycle : ℕ) :
    ((initial cycle).diskEdges.map (edgeCode cycle)).eraseDups = (initial cycle).edges := by
  rw [edgeCode_initial_boundary,eraseDups_append_self,
    eraseDups_eq_self_of_nodup _ (initial_edges_nodup cycle)]

end LinePackings.Census
