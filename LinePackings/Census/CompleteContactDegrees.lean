module

public import LinePackings.Census.ContactDegrees
public import LinePackings.Census.OrderedPairs
import Mathlib.Data.List.Nodup

/-! # Complete stored contact incidence has exactly the actual degree

Every stored record has a genuine other endpoint, and every actual
neighbor has a stored endpoint pair. The existing incidence injection
is therefore surjective as well. The count is the original List.countP.
-/

public section

namespace LinePackings.Census

theorem degree_eq_card_contactNeighbors_of_complete {d N : ℕ} {X : Configuration d N}
    (state : RawState) (hreal : RealizesContactEdges X state.edges)
    (hPairs : (state.edges.map (fun e => orderedPair e.first e.second)).Nodup)
    (v : Fin N)
    (hComplete : ∀ w ∈ contactNeighbors X v,
      orderedPair v.val w.val ∈ state.edges.map (fun e => orderedPair e.first e.second)) :
    degree state v.val = (contactNeighbors X v).card := by
  classical
  let incident := state.edges.filter (fun e => e.first == v.val || e.second == v.val)
  obtain ⟨other,hInj,hSpec⟩ := exists_incident_neighbor_map state hreal hPairs v
  let f : Fin incident.length → (contactNeighbors X v) := fun i => ⟨other i,(hSpec i).1⟩
  have hf : Function.Injective f := fun i j h => hInj (congrArg Subtype.val h)
  have hSurj : Function.Surjective f := by
    intro w
    obtain ⟨e,he,hKey⟩ := List.mem_map.mp (hComplete w.val w.property)
    have hIncident : e ∈ incident := by
      apply List.mem_filter.mpr
      refine ⟨he,?_⟩
      rcases (orderedPair_eq_iff _ _ _ _).mp hKey with h | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr h.1))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr h.2))
    obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp hIncident
    let j : Fin incident.length := ⟨i,hi⟩
    have hOther : orderedPair v.val (other j).val = orderedPair v.val w.val :=
      (hSpec j).2.symm.trans (hie ▸ hKey)
    have hw : other j = w.val := by
      apply Fin.ext
      rcases (orderedPair_eq_iff _ _ _ _).mp hOther with h | h
      · exact h.2
      · exact h.2.trans h.1
    exact ⟨j,Subtype.ext hw⟩
  have hCard := Fintype.card_of_bijective (f := f) ⟨hf,hSurj⟩
  simpa only [degree,List.countP_eq_length_filter,Fintype.card_fin,Fintype.card_coe] using hCard

end LinePackings.Census
