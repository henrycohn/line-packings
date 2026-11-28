module

public import LinePackings.Census.EightCatalogue
import Mathlib.Data.List.Perm.Subperm

/-! # Recovering equality of the two complete lists of face cycles

At the least vertex a simple cycle has a unique starting position. A
catalogue of distinct normalized cycles is exhausted as soon as all its
words occur and the two lists have the same total number of corners.
-/

public section
namespace LinePackings.Census

theorem rotated_startAtLeast (f : List ℕ) : f.IsRotated (startAtLeast f) := by
  unfold startAtLeast
  split
  · exact List.IsRotated.refl _
  · exact ⟨_,rfl⟩

private theorem first_startAtLeast (f : List ℕ) : (startAtLeast f).head? = f.min? := by
  cases hm : f.min? with
  | none =>
    obtain rfl := List.min?_eq_none_iff.mp hm
    rfl
  | some x =>
    have hx := (List.min?_eq_some_iff.mp hm).1
    simp only [startAtLeast,hm,List.head?_rotate (List.idxOf_lt_length_of_mem hx),
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx),List.getElem_idxOf]

private theorem same_first_of_rotated {l r : List ℕ} (hn : l.Nodup) (h : l.IsRotated r)
    (hh : l.head? = r.head?) : l = r := by
  obtain ⟨k,rfl⟩ := h
  by_cases hempty : l = []
  · simp [hempty]
  have hl := List.length_pos_iff.mpr hempty
  have hk := Nat.mod_lt k hl
  rw [← List.rotate_mod] at hh ⊢
  rw [List.head?_rotate hk,List.head?_eq_getElem?,List.getElem?_eq_getElem hl,
    List.getElem?_eq_getElem hk,Option.some.injEq,hn.getElem_inj_iff] at hh
  rw [← hh,List.rotate_zero]

theorem startAtLeast_eq_of_isRotated {f g : List ℕ} (hf : f.Nodup) (h : f.IsRotated g) :
    startAtLeast f = startAtLeast g := by
  apply same_first_of_rotated ((rotated_startAtLeast f).nodup_iff.mp hf)
    ((rotated_startAtLeast f).symm.trans (h.trans (rotated_startAtLeast g)))
  rw [first_startAtLeast,first_startAtLeast]
  cases hm : f.min? with
  | none =>
    have he := List.min?_eq_none_iff.mp hm
    have hz : g.length = 0 := h.perm.length_eq.symm.trans (by rw [he]; rfl)
    rw [List.eq_nil_of_length_eq_zero hz]
    rfl
  | some x =>
    obtain ⟨hx,hle⟩ := List.min?_eq_some_iff.mp hm
    exact (List.min?_eq_some_iff.mpr ⟨h.mem_iff.mp hx, fun j hj => hle j (h.mem_iff.mpr hj)⟩).symm

theorem normalized_faces_perm {fs gs : List (List ℕ)}
    (hsource : ∀ f ∈ fs, f.Nodup ∧ f ≠ [])
    (hdist : (gs.map startAtLeast).Nodup)
    (hcover : ∀ g ∈ gs, ∃ f ∈ fs, f.IsRotated g)
    (hcount : (fs.map List.length).sum = (gs.map List.length).sum) :
    (fs.map startAtLeast).Perm (gs.map startAtLeast) := by
  have subset : gs.map startAtLeast ⊆ fs.map startAtLeast := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨f,hf,hfg⟩ := hcover g hg
    exact List.mem_map.mpr ⟨f,hf,startAtLeast_eq_of_isRotated (hsource _ hf).1 hfg⟩
  obtain ⟨z,hz,hsub⟩ := List.subperm_iff.mp (hdist.subperm subset)
  obtain ⟨rest,he⟩ := hsub.exists_perm_append
  have perm := hz.symm.trans he
  have len (f : List ℕ) : (startAtLeast f).length = f.length := (rotated_startAtLeast f).perm.length_eq.symm
  have mass := (perm.map List.length).sum_eq
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,len] at mass
  change (fs.map List.length).sum = (gs.map List.length).sum + (rest.map List.length).sum at mass
  have hzero : (rest.map List.length).sum = 0 := by omega
  cases rest with
  | nil => simpa only [List.append_nil] using perm
  | cons f rest =>
    obtain ⟨g,hg,heq⟩ := List.mem_map.mp (perm.mem_iff.mpr
      (List.mem_append_right _ (List.mem_cons_self (a := f) (l := rest))))
    have hp := List.length_pos_iff.mpr (hsource _ hg).2
    rw [← len g,heq] at hp
    simp only [List.map_cons,List.sum_cons] at hzero
    omega

end LinePackings.Census
