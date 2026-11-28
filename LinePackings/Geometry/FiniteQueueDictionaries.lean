module

public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

/-! # One fixed dictionary for a finite family of actual queues

The dictionary contains exactly the actual objects appearing in the queues.
Its injection makes identifiers stable when queues retain the same objects.
Only indices with proved membership are selected; there is no default slot.
-/

public section

namespace LinePackings

theorem exists_finite_queue_dictionary {α : Type*} {m : ℕ} (queues : Fin m → List α) :
    ∃ D : ℕ, ∃ store : Fin D → α, Function.Injective store ∧
      (∀ a, a ∈ Set.range store ↔ ∃ i, a ∈ queues i) ∧
      ∃ indices : Fin m → List (Fin D), ∀ i, (indices i).map store = queues i := by
  classical
  let all := (List.ofFn queues).flatten
  let entries := all.dedup
  let store : Fin entries.length → α := entries.get
  have hstore : Function.Injective store := List.nodup_iff_injective_get.mp (List.nodup_dedup all)
  have hentries (a : α) : a ∈ entries ↔ ∃ i, a ∈ queues i := by
    rw [List.mem_dedup,List.mem_flatten]
    constructor
    · rintro ⟨xs,hxs,ha⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hxs
      exact ⟨i,ha⟩
    · rintro ⟨i,hi⟩
      exact ⟨queues i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩
  have hlookup (i : Fin m) (a : {x // x ∈ queues i}) :
      ∃ j : Fin entries.length, store j = a.val :=
    List.mem_iff_get.mp ((hentries a.val).mpr ⟨i,a.property⟩)
  let indices (i : Fin m) := (queues i).attach.map (fun a => Classical.choose (hlookup i a))
  refine ⟨entries.length,store,hstore,?_,indices,?_⟩
  · intro a
    constructor
    · rintro ⟨j,rfl⟩
      exact (hentries _).mp (List.get_mem entries j)
    · intro ha
      exact List.mem_iff_get.mp ((hentries a).mpr ha)
  · intro i
    change ((queues i).attach.map (fun a => Classical.choose (hlookup i a))).map store = queues i
    rw [List.map_map]
    exact (List.map_congr_left (fun a _ => Classical.choose_spec (hlookup i a))).trans
      (List.attach_map_subtype_val _)

end LinePackings
