module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Closure

/-! # Identifying actual region germs from two connected local pieces

The two global open regions and the exact local geometric complement are
kept explicit. Each connected piece lies in a single region; closure at the
center forces both regions to occur. No orientation label is prescribed.
-/

public section

namespace LinePackings

theorem local_sides_eq_of_two_preconnected_pieces {X : Type*} [TopologicalSpace X]
    {U V B W S T : Set X} (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V)
    (hcover : U ∪ V = Bᶜ) (hW : IsOpen W) {z : X} (hzW : z ∈ W)
    (hzU : z ∈ closure U) (hzV : z ∈ closure V)
    (hS : IsPreconnected S) (hT : IsPreconnected T) (hlocal : W \ B = S ∪ T) :
    (U ∩ W = S ∧ V ∩ W = T) ∨ (U ∩ W = T ∧ V ∩ W = S) := by
  have hsubS : S ⊆ W \ B := fun _ hx => hlocal.symm ▸ Or.inl hx
  have hsubT : T ⊆ W \ B := fun _ hx => hlocal.symm ▸ Or.inr hx
  have hSuv : S ⊆ U ∪ V := by intro x hx; rw [hcover]; exact (hsubS hx).2
  have hTuv : T ⊆ U ∪ V := by intro x hx; rw [hcover]; exact (hsubT hx).2
  have hsplit {P Q : Set X} (hP : P ⊆ U) (hQ : Q ⊆ V)
      (hPQ : W \ B = P ∪ Q) : U ∩ W = P ∧ V ∩ W = Q := by
    have hpW : P ⊆ W := fun _ h => (show _ ∈ W \ B from hPQ.symm ▸ Or.inl h).1
    have hqW : Q ⊆ W := fun _ h => (show _ ∈ W \ B from hPQ.symm ▸ Or.inr h).1
    have hnotU {x : X} (hx : x ∈ U) : x ∉ B := by
      have h : x ∈ Bᶜ := hcover ▸ Or.inl hx
      exact h
    have hnotV {x : X} (hx : x ∈ V) : x ∉ B := by
      have h : x ∈ Bᶜ := hcover ▸ Or.inr hx
      exact h
    constructor
    · apply Set.Subset.antisymm
      · rintro x ⟨hx,hxW⟩
        have hm : x ∈ P ∪ Q := hPQ ▸ ⟨hxW,hnotU hx⟩
        exact hm.resolve_right (fun h => Set.disjoint_left.mp hdis hx (hQ h))
      · exact fun _ h => ⟨hP h,hpW h⟩
    · apply Set.Subset.antisymm
      · rintro x ⟨hx,hxW⟩
        have hm : x ∈ P ∪ Q := hPQ ▸ ⟨hxW,hnotV hx⟩
        exact hm.resolve_left (fun h => Set.disjoint_left.mp hdis (hP h) hx)
      · exact fun _ h => ⟨hQ h,hqW h⟩
  rcases hS.subset_or_subset hU hV hdis hSuv with hSU | hSV <;>
    rcases hT.subset_or_subset hU hV hdis hTuv with hTU | hTV
  · obtain ⟨v,hvW,hvV⟩ := mem_closure_iff.mp hzV W hW hzW
    have hvB : v ∉ B := by have h : v ∈ Bᶜ := hcover ▸ Or.inr hvV; exact h
    have hm : v ∈ S ∪ T := hlocal ▸ ⟨hvW,hvB⟩
    exact False.elim (Set.disjoint_left.mp hdis (hm.elim (fun h => hSU h) (fun h => hTU h)) hvV)
  · exact Or.inl (hsplit hSU hTV hlocal)
  · exact Or.inr (hsplit hTU hSV (hlocal.trans (Set.union_comm S T)))
  · obtain ⟨u,huW,huU⟩ := mem_closure_iff.mp hzU W hW hzW
    have huB : u ∉ B := by have h : u ∈ Bᶜ := hcover ▸ Or.inl huU; exact h
    have hm : u ∈ S ∪ T := hlocal ▸ ⟨huW,huB⟩
    exact False.elim (Set.disjoint_left.mp hdis huU (hm.elim (fun h => hSV h) (fun h => hTV h)))

end LinePackings
