module

public import LinePackings.Census.SignedEdgeRealizations
public import LinePackings.Geometry.Contact.ContactDegree
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Card

/-! # Exact stored incidence counts are bounded by actual contact degrees

A list with distinct projective endpoint pairs maps its incident records
injectively to actual neighbors. A missing genuine contact gives strict
slack, so the degree-five insertion guard cannot reject that new edge.
-/

public section

namespace LinePackings.Census

theorem exists_incident_neighbor_map {d N : ℕ} {X : Configuration d N} (state : RawState)
    (hreal : RealizesContactEdges X state.edges)
    (hPairs : (state.edges.map (fun e => orderedPair e.first e.second)).Nodup)
    (v : Fin N) :
    let incident := state.edges.filter (fun e => e.first == v.val || e.second == v.val)
    ∃ other : Fin incident.length → Fin N, Function.Injective other ∧
      ∀ i, other i ∈ contactNeighbors X v ∧
        orderedPair (incident[i.val]).first (incident[i.val]).second = orderedPair v.val (other i).val := by
  classical
  let incident := state.edges.filter (fun e => e.first == v.val || e.second == v.val)
  have hNeighbor (e : SignedEdge) (he : e ∈ incident) :
      ∃ w : Fin N, w ∈ contactNeighbors X v ∧ orderedPair e.first e.second = orderedPair v.val w.val := by
    obtain ⟨heOld,heIncident⟩ := List.mem_filter.mp he
    obtain ⟨a,b,hea,heb,hab,hInner⟩ := hreal e heOld
    have hAbs : |inner ℝ (X a) (X b)| = coherence X := by
      rw [hInner]
      cases e.negative <;> simp only [Bool.false_eq_true,ite_false,ite_true,abs_neg,
        abs_of_nonneg (coherence_nonneg X)]
    rcases Bool.or_eq_true_iff.mp heIncident with ha | hb
    · have hav : a = v := Fin.ext (hea.symm.trans (beq_iff_eq.mp ha))
      subst a
      exact ⟨b,mem_contactNeighbors.mpr ⟨hab.symm,hAbs⟩,
        by rw [hea,heb]⟩
    · have hbv : b = v := Fin.ext (heb.symm.trans (beq_iff_eq.mp hb))
      subst b
      refine ⟨a,mem_contactNeighbors.mpr ⟨hab,?_⟩,?_⟩
      · simpa only [real_inner_comm] using hAbs
      · rw [hea,heb,orderedPair_comm]
  let other (i : Fin incident.length) : Fin N :=
    Classical.choose (hNeighbor incident[i.val] (List.getElem_mem i.isLt))
  have hSpec (i : Fin incident.length) : other i ∈ contactNeighbors X v ∧
      orderedPair (incident[i.val]).first (incident[i.val]).second = orderedPair v.val (other i).val :=
    Classical.choose_spec (hNeighbor incident[i.val] (List.getElem_mem i.isLt))
  have hIncidentPairs : (incident.map (fun e => orderedPair e.first e.second)).Nodup :=
    hPairs.sublist ((List.filter_sublist).map _)
  have hKeyInjective : Function.Injective (fun i : Fin incident.length =>
      orderedPair (incident[i.val]).first (incident[i.val]).second) := by
    apply List.nodup_ofFn.mp
    rw [List.ofFn_getElem_eq_map incident (fun e : SignedEdge => orderedPair e.first e.second)]
    exact hIncidentPairs
  refine ⟨other,?_,hSpec⟩
  intro i j hij
  apply hKeyInjective
  exact (hSpec i).2.trans ((congrArg (fun w : Fin N => orderedPair v.val w.val) hij).trans (hSpec j).2.symm)

theorem degree_le_card_contactNeighbors {d N : ℕ} {X : Configuration d N} (state : RawState)
    (hreal : RealizesContactEdges X state.edges)
    (hPairs : (state.edges.map (fun e => orderedPair e.first e.second)).Nodup) (v : Fin N) :
    degree state v.val ≤ (contactNeighbors X v).card := by
  classical
  let incident := state.edges.filter (fun e => e.first == v.val || e.second == v.val)
  obtain ⟨other,hInjective,hSpec⟩ := exists_incident_neighbor_map state hreal hPairs v
  let f : Fin incident.length → (contactNeighbors X v) := fun i => ⟨other i,(hSpec i).1⟩
  have hf : Function.Injective f := fun i j h => hInjective (congrArg Subtype.val h)
  have hCard := Fintype.card_le_of_injective f hf
  simpa only [degree,List.countP_eq_length_filter,Fintype.card_fin,Fintype.card_coe] using hCard

theorem degree_lt_card_contactNeighbors_of_missing {d N : ℕ} {X : Configuration d N} (state : RawState)
    (hreal : RealizesContactEdges X state.edges)
    (hPairs : (state.edges.map (fun e => orderedPair e.first e.second)).Nodup)
    (v w : Fin N) (hw : w ∈ contactNeighbors X v)
    (hMissing : orderedPair v.val w.val ∉ state.edges.map (fun e => orderedPair e.first e.second)) :
    degree state v.val < (contactNeighbors X v).card := by
  classical
  let incident := state.edges.filter (fun e => e.first == v.val || e.second == v.val)
  obtain ⟨other,hInjective,hSpec⟩ := exists_incident_neighbor_map state hreal hPairs v
  let image := Finset.univ.image other
  have hSub : image ⊆ contactNeighbors X v := by
    intro a ha
    obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp ha
    exact (hSpec i).1
  have hNotMem : w ∉ image := by
    intro hwImage
    obtain ⟨i,_hi,hiw⟩ := Finset.mem_image.mp hwImage
    have he : incident[i.val] ∈ state.edges :=
      (List.mem_filter.mp (List.getElem_mem i.isLt : incident[i.val] ∈ incident)).1
    apply hMissing
    exact List.mem_map.mpr ⟨incident[i.val],he,(hSpec i).2.trans (congrArg (fun a : Fin N => orderedPair v.val a.val) hiw)⟩
  have hStrict : image ⊂ contactNeighbors X v :=
    (Finset.ssubset_iff_subset_ne).mpr ⟨hSub,fun h => hNotMem (h.symm ▸ hw)⟩
  have hCard := Finset.card_lt_card hStrict
  have hImageCard : image.card = incident.length := by
    rw [Finset.card_image_of_injective _ hInjective,Finset.card_univ,Fintype.card_fin]
  rw [hImageCard] at hCard
  simpa only [degree,List.countP_eq_length_filter] using hCard

theorem degree_lt_five_of_missing_contact {N : ℕ} {X : Configuration 3 N} (state : RawState)
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    (hreal : RealizesContactEdges X state.edges)
    (hPairs : (state.edges.map (fun e => orderedPair e.first e.second)).Nodup)
    (v w : Fin N) (hw : w ∈ contactNeighbors X v)
    (hMissing : orderedPair v.val w.val ∉ state.edges.map (fun e => orderedPair e.first e.second)) :
    degree state v.val < 5 :=
  (degree_lt_card_contactNeighbors_of_missing state hreal hPairs v w hw hMissing).trans_le
    (card_contactNeighbors_le_five hunit hc v)

end LinePackings.Census
