module

public import LinePackings.Census.CyclicCorners
public import LinePackings.Census.BoundaryEdgeWords
import LinePackings.Geometry.Topology.CyclicOrderTools
import Mathlib.Data.List.FinRange
import Lean.Elab.Tactic.Omega

/-! # The literal directed edges in a cyclic boundary word

These retain the order forgotten by `boundaryEdges`. Each directed edge
pairs a corner's central vertex with its successor.
-/

public section

namespace LinePackings.Census

@[expose] def directedBoundaryEdges {α : Type*} (word : List α) : List (α × α) :=
  (cyclicCorners word).map (fun p => (p.1,p.2.2))

theorem directedBoundaryEdges_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) :
    directedBoundaryEdges (List.ofFn v) = List.ofFn (fun i => (v i,v (finRotate n i))) := by
  rw [directedBoundaryEdges,cyclicCorners_ofFn,List.map_ofFn]
  rfl

theorem mem_directedBoundaryEdges_iff {α : Type*} (word : List α) (a b : α) :
    (a,b) ∈ directedBoundaryEdges word ↔
      ∃ i : Fin word.length, word.get i = a ∧ word.get (finRotate word.length i) = b := by
  simp only [directedBoundaryEdges,cyclicCorners,List.map_ofFn,List.mem_ofFn,Function.comp_def,Prod.mk.injEq]

theorem mem_directedBoundaryEdges_iff_getElem {α : Type*} (word : List α) (a b : α) :
    (a,b) ∈ directedBoundaryEdges word ↔
      ∃ i : ℕ, ∃ hi : i < word.length, word[i] = a ∧
        word[(i+1)%word.length]'(Nat.mod_lt _ (by omega)) = b := by
  rw [mem_directedBoundaryEdges_iff]
  constructor
  · rintro ⟨i,ha,hb⟩
    refine ⟨i.val,i.isLt,ha,?_⟩
    have hRot : (finRotate word.length i).val = (i.val+1)%word.length := by
      let : NeZero word.length := i.neZero
      rw [finRotate_apply]
      simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    change word[(i.val+1)%word.length] = b
    simpa only [List.get_eq_getElem,hRot] using hb
  · rintro ⟨i,hi,ha,hb⟩
    let j : Fin word.length := ⟨i,hi⟩
    refine ⟨j,ha,?_⟩
    have hRot : (finRotate word.length j).val = (i+1)%word.length := by
      let : NeZero word.length := j.neZero
      rw [finRotate_apply]
      simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod,j]
    simpa only [List.get_eq_getElem,hRot] using hb

theorem boundaryEdges_eq_map_directedBoundaryEdges (word : List ℕ) :
    boundaryEdges word = (directedBoundaryEdges word).map (fun p => orderedPair p.1 p.2) := by
  rw [← List.ofFn_getElem (xs := word),boundaryEdges_ofFn,directedBoundaryEdges_ofFn,List.map_ofFn]
  rfl

theorem getElem_append_take_one_eq_mod {α : Type*} (word : List α) (hn : 0 < word.length)
    (i : ℕ) (hi : i ≤ word.length) :
    (word++word.take 1)[i]'(by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ word.length)]; omega) =
      word[i%word.length]'(Nat.mod_lt _ hn) := by
  by_cases hlt : i < word.length
  · simp only [List.getElem_append_left hlt,Nat.mod_eq_of_lt hlt]
  · have heq : i = word.length := by omega
    subst i
    simp only [List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_take,Nat.mod_self]

theorem closed_pair_mem_directedBoundaryEdges {α : Type*} (word : List α) (hn : 0 < word.length)
    (i : ℕ) (hi : i < word.length) :
    ((word++word.take 1)[i]'(by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ word.length)]; omega),
      (word++word.take 1)[i+1]'(by
        rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ word.length)]; omega)) ∈
      directedBoundaryEdges word := by
  apply (mem_directedBoundaryEdges_iff_getElem word _ _).mpr
  refine ⟨i,hi,?_,?_⟩
  · simpa only [Nat.mod_eq_of_lt hi] using (getElem_append_take_one_eq_mod word hn i hi.le).symm
  · exact (getElem_append_take_one_eq_mod word hn (i+1) (by omega)).symm

theorem directedBoundaryEdges_ofFn_nodup {α : Type*} {n : ℕ} (v : Fin n → α)
    (hinj : Function.Injective v) : (directedBoundaryEdges (List.ofFn v)).Nodup := by
  rw [directedBoundaryEdges_ofFn]
  apply List.nodup_ofFn.mpr
  intro i j h
  exact hinj (congrArg Prod.fst h)

theorem not_mem_reverse_directedBoundaryEdges_ofFn {α : Type*} {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → α) (hinj : Function.Injective v) (a b : α)
    (h : (a,b) ∈ directedBoundaryEdges (List.ofFn v)) :
    (b,a) ∉ directedBoundaryEdges (List.ofFn v) := by
  intro hReverse
  rw [directedBoundaryEdges_ofFn,List.mem_ofFn] at h hReverse
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := hReverse
  obtain ⟨hia,hib⟩ := Prod.mk.inj hi
  obtain ⟨hjb,hja⟩ := Prod.mk.inj hj
  have hNext : finRotate n i = j := hinj (hib.trans hjb.symm)
  have hBack : finRotate n j = i := hinj (hja.trans hia.symm)
  exact finRotate_twice_ne_self_of_three_le hn i (by rw [hNext,hBack])

theorem orderedPair_mem_boundaryEdges_of_mem_directedBoundaryEdges (word : List ℕ)
    (a b : ℕ) (h : (a,b) ∈ directedBoundaryEdges word) : orderedPair a b ∈ boundaryEdges word := by
  rw [boundaryEdges_eq_map_directedBoundaryEdges]
  exact List.mem_map.mpr ⟨(a,b),h,rfl⟩

theorem orderedPair_mem_flatMap_boundaryEdges_of_mem_flatMap_directedBoundaryEdges
    (words : List (List ℕ)) (a b : ℕ) (h : (a,b) ∈ words.flatMap directedBoundaryEdges) :
    orderedPair a b ∈ words.flatMap boundaryEdges := by
  obtain ⟨word,hw,hEdge⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨word,hw,orderedPair_mem_boundaryEdges_of_mem_directedBoundaryEdges word a b hEdge⟩

theorem directedBoundaryEdges_map {α β : Type*} (word : List α) (f : α → β) :
    directedBoundaryEdges (word.map f) = (directedBoundaryEdges word).map (fun p => (f p.1,f p.2)) := by
  simp only [directedBoundaryEdges,cyclicCorners_map,List.map_map,Function.comp_def]

theorem flatMap_directedBoundaryEdges_map {α β : Type*} (words : List (List α)) (f : α → β) :
    (words.map (fun word => word.map f)).flatMap directedBoundaryEdges =
      (words.flatMap directedBoundaryEdges).map (fun p => (f p.1,f p.2)) := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    rw [List.map_cons,List.flatMap_cons,directedBoundaryEdges_map,ih,List.flatMap_cons,List.map_append]

private theorem reverse_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) :
    (List.ofFn v).reverse = List.ofFn (fun i => v (Fin.rev i)) := by
  apply List.ext_getElem
  · simp only [List.length_reverse,List.length_ofFn]
  · intro i hi _hi'
    rw [List.getElem_reverse hi,List.getElem_ofFn,List.getElem_ofFn]
    apply congrArg v
    apply Fin.ext
    dsimp only [Fin.rev,Fin.val_mk]
    rw [List.length_ofFn]
    omega

theorem directedBoundaryEdges_reverse_perm {α : Type*} (word : List α) :
    (directedBoundaryEdges word.reverse).Perm ((directedBoundaryEdges word).map Prod.swap) := by
  rw [← List.ofFn_getElem (xs := word),reverse_ofFn,directedBoundaryEdges_ofFn,directedBoundaryEdges_ofFn,List.map_ofFn]
  let v := fun i : Fin word.length => word[i.val]
  let κ : Equiv.Perm (Fin word.length) := (finRotate word.length).trans Fin.revPerm
  let g := fun i : Fin word.length => (v (finRotate word.length i),v i)
  have hκ (i : Fin word.length) : finRotate word.length (κ i) = Fin.rev i := finRotate_rev_finRotate i
  have hEq : List.ofFn (g ∘ κ) =
      List.ofFn (fun i : Fin word.length => (v (Fin.rev i),v (Fin.rev (finRotate word.length i)))) := by
    apply congrArg List.ofFn
    funext i
    change (v (finRotate word.length (κ i)),v (κ i)) = (v (Fin.rev i),v (Fin.rev (finRotate word.length i)))
    rw [hκ]
    rfl
  exact hEq ▸ κ.ofFn_comp_perm g

end LinePackings.Census
