module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-! # Prefixes of the actual face-by-face vertex traversal

The global flat traversal is split at a face and at any vertex prefix.
Appending an actual processed face adds precisely that face's vertices
to the exposed prefix; no supplied naming or valid-state predicate occurs.
-/

public section

namespace LinePackings

theorem flat_traversal_prefix_succ {α : Type*} {M : ℕ} (paths : Fin M → List α) (i : Fin M) :
    ((List.ofFn paths).take (i.val+1)).flatten =
      ((List.ofFn paths).take i.val).flatten++paths i := by
  have h := List.take_succ_eq_append_getElem (l := List.ofFn paths) (by rw [List.length_ofFn]; exact i.isLt)
  rw [h,List.flatten_append,List.getElem_ofFn,List.flatten_singleton]

theorem flat_traversal_split {α : Type*} {M : ℕ} (paths : Fin M → List α) (i : Fin M) (r : ℕ) :
    (List.ofFn paths).flatten = ((List.ofFn paths).take i.val).flatten++
      (paths i).take r++(paths i).drop r++((List.ofFn paths).drop (i.val+1)).flatten := by
  have hFaces : List.ofFn paths =
      (List.ofFn paths).take i.val++paths i::(List.ofFn paths).drop (i.val+1) := by
    conv => lhs; rw [← List.take_append_drop i.val (List.ofFn paths)]
    rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  calc
    (List.ofFn paths).flatten =
        ((List.ofFn paths).take i.val++paths i::(List.ofFn paths).drop (i.val+1)).flatten :=
      congrArg List.flatten hFaces
    _ = ((List.ofFn paths).take i.val).flatten++paths i++((List.ofFn paths).drop (i.val+1)).flatten := by
      rw [List.flatten_append,List.flatten_cons,List.append_assoc]
    _ = ((List.ofFn paths).take i.val).flatten++
        ((paths i).take r++(paths i).drop r)++((List.ofFn paths).drop (i.val+1)).flatten :=
      congrArg (fun xs => ((List.ofFn paths).take i.val).flatten++xs++
        ((List.ofFn paths).drop (i.val+1)).flatten) (List.take_append_drop r (paths i)).symm
    _ = _ := by simp only [List.append_assoc]

theorem processed_vertices_eq_traversal_prefix {α β : Type*} {M : ℕ}
    (paths : Fin M → List β) (done : Fin (M+1) → List α) (verts : α → Set β)
    (hInitial : done 0 = [])
    (hStep : ∀ i : Fin M, ∃ x, done i.succ = done i.castSucc++[x] ∧
      ∀ w, w ∈ paths i ↔ w ∈ verts x) :
    ∀ t : Fin (M+1), ∀ w,
      w ∈ ((List.ofFn paths).take t.val).flatten ↔ ∃ x ∈ done t, w ∈ verts x := by
  apply Fin.induction
  · intro w
    simp only [Fin.val_zero,List.take_zero,List.flatten_nil,hInitial,List.not_mem_nil,
      false_and,exists_false]
  · intro i ih w
    obtain ⟨x,hDone,hVerts⟩ := hStep i
    change ∀ w, w ∈ ((List.ofFn paths).take i.val).flatten ↔ ∃ x ∈ done i.castSucc, w ∈ verts x at ih
    rw [show i.succ.val = i.val+1 from rfl,flat_traversal_prefix_succ,List.mem_append,ih w,hDone]
    constructor
    · rintro (⟨y,hy,hw⟩ | hw)
      · exact ⟨y,List.mem_append_left _ hy,hw⟩
      · exact ⟨x,List.mem_append_right _ (List.mem_singleton_self _),(hVerts w).mp hw⟩
    · rintro ⟨y,hy,hw⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact Or.inl ⟨y,hy,hw⟩
      · have hyx : y = x := List.mem_singleton.mp hy
        subst y
        exact Or.inr ((hVerts w).mpr hw)

theorem flat_traversal_time_split {α : Type*} {M : ℕ} (paths : Fin M → List α) (t : Fin (M+1)) :
    (List.ofFn paths).flatten = ((List.ofFn paths).take t.val).flatten++
      ((List.ofFn paths).drop t.val).flatten := by
  simpa only [List.flatten_append] using
    (congrArg List.flatten (List.take_append_drop t.val (List.ofFn paths))).symm

theorem projected_entry_not_mem_prefix {α β : Type*} [DecidableEq β]
    (f : α → β) (xs : List α) (hxs : (xs.map f).Nodup) (r : ℕ) (hr : r < xs.length) :
    f xs[r] ∉ (xs.take r).map f := by
  have hIndex : (xs.map f).idxOf (f xs[r]) = r := by
    have h := hxs.idxOf_getElem r (by rw [List.length_map]; exact hr)
    simpa only [List.getElem_map] using h
  intro hmem
  rw [List.map_take] at hmem
  have hlt := (List.IsPrefix.mem_iff_idxOf_lt_length ((xs.map f).take_prefix r) (f xs[r])).mp hmem
  rw [hIndex,List.length_take,List.length_map] at hlt
  omega

end LinePackings
