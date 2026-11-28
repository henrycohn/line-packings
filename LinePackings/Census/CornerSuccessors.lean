module

public import LinePackings.Census.GluedDirectedEdges
import Mathlib.Data.List.Nodup

/-! # Unique predecessor values at each directed corner key

The key records a corner's central vertex and successor. The value records
its predecessor.
-/

public section

namespace LinePackings.Census

theorem flatMap_cyclicCorners_keys {α : Type*} (words : List (List α)) :
    (words.flatMap cyclicCorners).map (fun p => (p.1,p.2.2)) = words.flatMap directedBoundaryEdges := by
  rw [List.map_flatMap]
  rfl

theorem cyclicCorners_predecessor_unique {α : Type*} (words : List (List α))
    (h : (words.flatMap directedBoundaryEdges).Nodup) (u v a b : α)
    (ha : (u,a,v) ∈ words.flatMap cyclicCorners) (hb : (u,b,v) ∈ words.flatMap cyclicCorners) : a = b := by
  have hKeys : ((words.flatMap cyclicCorners).map (fun p => (p.1,p.2.2))).Nodup :=
    (flatMap_cyclicCorners_keys words).symm ▸ h
  have hEq : (u,a,v) = (u,b,v) := List.inj_on_of_nodup_map hKeys ha hb rfl
  exact congrArg (fun p : α × α × α => p.2.1) hEq

theorem existsUnique_cyclicCorners_predecessor {α : Type*} (words : List (List α))
    (h : (words.flatMap directedBoundaryEdges).Nodup) (u v : α)
    (hEdge : (u,v) ∈ words.flatMap directedBoundaryEdges) :
    ∃! a : α, (u,a,v) ∈ words.flatMap cyclicCorners := by
  have hKeys : (u,v) ∈ (words.flatMap cyclicCorners).map (fun p => (p.1,p.2.2)) :=
    (flatMap_cyclicCorners_keys words).symm ▸ hEdge
  obtain ⟨⟨p0,p1,p2⟩,hp,hEq⟩ := List.mem_map.mp hKeys
  have h0 : p0 = u := congrArg Prod.fst hEq
  have h2 : p2 = v := congrArg Prod.snd hEq
  have hCorner : (u,p1,v) ∈ words.flatMap cyclicCorners := by simpa only [h0,h2] using hp
  exact ⟨p1,hCorner,fun a ha => cyclicCorners_predecessor_unique words h u v a p1 ha hCorner⟩

end LinePackings.Census
