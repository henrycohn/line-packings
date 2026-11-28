module

public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The literal cyclic corners of a finite word

Each entry records its center, predecessor and successor. Empty words
have no corners; no default vertex or malformed-word convention is used.
-/

public section

namespace LinePackings.Census

private theorem finRotate_cast {m n : ℕ} (h : m = n) (i : Fin m) :
    Fin.cast h (finRotate m i) = finRotate n (Fin.cast h i) := by
  subst n
  rfl

private theorem finRotate_symm_cast {m n : ℕ} (h : m = n) (i : Fin m) :
    Fin.cast h ((finRotate m).symm i) = (finRotate n).symm (Fin.cast h i) := by
  subst n
  rfl

@[expose] def cyclicCorners {α : Type*} (word : List α) : List (α × α × α) :=
  List.ofFn (fun i : Fin word.length =>
    (word.get i,word.get ((finRotate word.length).symm i),word.get (finRotate word.length i)))

theorem cyclicCorners_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) :
    cyclicCorners (List.ofFn v) =
      List.ofFn (fun i => (v i,v ((finRotate n).symm i),v (finRotate n i))) := by
  unfold cyclicCorners
  rw [List.ofFn_congr (List.length_ofFn (f := v))]
  apply congrArg List.ofFn
  funext i
  simp only [List.get_ofFn,finRotate_cast,finRotate_symm_cast]
  have hCast : ∀ i : Fin n, Fin.cast (List.length_ofFn (f := v))
      (Fin.cast (List.length_ofFn (f := v)).symm i) = i := fun i => Fin.ext rfl
  rw [hCast]

theorem cyclicCorners_map {α β : Type*} (word : List α) (f : α → β) :
    cyclicCorners (word.map f) = (cyclicCorners word).map (fun p => (f p.1,f p.2.1,f p.2.2)) := by
  rw [← List.ofFn_getElem (xs := word),List.map_ofFn,cyclicCorners_ofFn,cyclicCorners_ofFn,List.map_ofFn]
  rfl

theorem mem_cyclicCorners_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) (u a b : α) :
    (u,a,b) ∈ cyclicCorners (List.ofFn v) ↔
      ∃ i, v i = u ∧ v ((finRotate n).symm i) = a ∧ v (finRotate n i) = b := by
  rw [cyclicCorners_ofFn,List.mem_ofFn]
  simp only [Prod.mk.injEq]

theorem mem_cyclicCorners_map_iff {α β : Type*} (word : List α) (f : α → β)
    (hf : Function.Injective f) (u a b : α) :
    (f u,f a,f b) ∈ cyclicCorners (word.map f) ↔ (u,a,b) ∈ cyclicCorners word := by
  rw [cyclicCorners_map,List.mem_map]
  constructor
  · rintro ⟨p,hp,heq⟩
    have h1 := hf (congrArg Prod.fst heq)
    have h2 := hf (congrArg (fun p : β × β × β => p.2.1) heq)
    have h3 := hf (congrArg (fun p : β × β × β => p.2.2) heq)
    have hpEq : p = (u,a,b) := Prod.ext h1 (Prod.ext h2 h3)
    exact hpEq ▸ hp
  · intro h
    exact ⟨(u,a,b),h,rfl⟩

theorem mem_cyclicCorners_flatMap_map_iff {α β : Type*} (words : List (List α)) (f : α → β)
    (hf : Function.Injective f) (u a b : α) :
    (f u,f a,f b) ∈ (words.map (fun word => word.map f)).flatMap cyclicCorners ↔
      (u,a,b) ∈ words.flatMap cyclicCorners := by
  induction words with
  | nil => simp only [List.map_nil,List.flatMap_nil,List.not_mem_nil]
  | cons word words ih =>
    simp only [List.map_cons,List.flatMap_cons,List.mem_append,mem_cyclicCorners_map_iff word f hf,ih]

end LinePackings.Census
