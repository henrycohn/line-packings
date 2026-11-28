module

public import LinePackings.Geometry.Contact.ContactStressNecessity
public import LinePackings.Geometry.Contact.TrivalentContactStress
public import LinePackings.Geometry.Contact.ContactStressBlocks
public import LinePackings.Geometry.Spherical.ProjectiveContacts
import LinePackings.Geometry.Contact.ExactSignedContactLift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Module

/-! # The complete pair equilibrium in one lifted contact star -/

@[expose] public section

namespace LinePackings

abbrev IncidentContact {d N : ℕ} (X : Configuration d N) (i : Fin N) :=
  {p : contactsAt X (coherence X) // p.val.val.1 = i ∨ p.val.val.2 = i}

def IncidentContact.other {d N : ℕ} {X : Configuration d N} {i : Fin N} (p : IncidentContact X i) : Fin N :=
  if p.val.val.val.1 = i then p.val.val.val.2 else p.val.val.val.1

theorem IncidentContact.endpoints {d N : ℕ} {X : Configuration d N} {i : Fin N}
    (p : IncidentContact X i) : (p.val.val.val = (i,p.other)) ∨ (p.val.val.val = (p.other,i)) := by
  by_cases h : p.val.val.val.1 = i
  · exact Or.inl (Prod.ext h (by simp only [other,h,ite_true]))
  · exact Or.inr (Prod.ext (by simp only [other,h,ite_false]) (p.property.resolve_left h))

theorem IncidentContact.other_injective {d N : ℕ} {X : Configuration d N} {i : Fin N} :
    Function.Injective (other : IncidentContact X i → Fin N) := by
  intro p q h
  have hp : p.val.val.val.1 < p.val.val.val.2 := p.val.val.property
  have hq : q.val.val.val.1 < q.val.val.val.2 := q.val.val.property
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rcases p.endpoints with he | he <;> rcases q.endpoints with hf | hf
  · rw [he,hf,h]
  · rw [he,h] at hp
    rw [hf] at hq
    exact False.elim (lt_asymm hp hq)
  · rw [he,h] at hp
    rw [hf] at hq
    exact False.elim (lt_asymm hp hq)
  · rw [he,hf,h]

theorem IncidentContact.contact_adj {d N : ℕ} {X : Configuration d N} {i : Fin N}
    (p : IncidentContact X i) : (projectiveContactGraph X).Adj i p.other := by
  have hp : p.val.val.val.1 < p.val.val.val.2 := p.val.val.property
  have hc : |inner ℝ (X p.val.val.val.1) (X p.val.val.val.2)| = coherence X := mem_contactsAt.mp p.val.property
  rcases p.endpoints with h | h
  · rw [h] at hp hc
    exact (projectiveContactGraph_adj_iff _ _ _).mpr ⟨ne_of_gt hp,hc⟩
  · rw [h] at hp hc
    exact (projectiveContactGraph_adj_iff _ _ _).mpr ⟨ne_of_lt hp,(congrArg abs (real_inner_comm _ _)).trans hc⟩

theorem IncidentContact.exists_of_adj {d N : ℕ} {X : Configuration d N} {i j : Fin N}
    (h : (projectiveContactGraph X).Adj i j) : ∃ p : IncidentContact X i, p.other = j := by
  obtain ⟨hne,hg⟩ := (projectiveContactGraph_adj_iff _ _ _).mp h
  rcases lt_or_gt_of_ne hne.symm with hij | hji
  · refine ⟨⟨⟨⟨(i,j),hij⟩,mem_contactsAt.mpr hg⟩,Or.inl rfl⟩,?_⟩
    simp only [other,ite_true]
  · have hg' : |inner ℝ (X j) (X i)| = coherence X := (congrArg abs (real_inner_comm _ _)).trans hg
    refine ⟨⟨⟨⟨(j,i),hji⟩,mem_contactsAt.mpr hg'⟩,Or.inr rfl⟩,?_⟩
    simp only [other,hne,ite_false]

theorem IncidentContact.gradient {d N : ℕ} {X : Configuration d N} {i : Fin N}
    (p : IncidentContact X i) :
    contactPairGradient X p.val.val i =
      inner ℝ (X i) (X p.other) • (X p.other - inner ℝ (X i) (X p.other) • X i) := by
  have hij : i ≠ p.other := ((projectiveContactGraph_adj_iff X i p.other).mp p.contact_adj).1.symm
  rcases p.endpoints with hp | hp
  · simp only [contactPairGradient,hp,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hij,add_zero]
  · simp only [contactPairGradient,hp,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hij,zero_add,
      real_inner_comm (X p.other) (X i)]

theorem contactPairGradient_incident {N : ℕ} {P : LinePacking 3 N} {i : Fin N}
    (p : IncidentContact P.val i) (e : OutgoingContactDart P (i,false))
    (he : e.val.snd.1 = p.other) :
    contactPairGradient P.val p.val.val i =
      (coherence P.val * Real.sqrt (1-(coherence P.val)^2)) • contactTangent P e.val := by
  let c := coherence P.val
  let j := p.other
  have htangent : contactTangentVector P e.val = Real.sqrt (1-c^2) • contactTangent P e.val := by
    rw [← norm_contactTangentVector,contactTangent,NormedSpace.norm_smul_normalize]
  have hadj := e.val.adj.2
  rw [e.property] at hadj
  change inner ℝ (P.val i) (liftedPoint P.val e.val.snd) = c at hadj
  rw [p.gradient,← smul_smul,← htangent]
  change inner ℝ (P.val i) (P.val j) • (P.val j - inner ℝ (P.val i) (P.val j) • P.val i) = _
  unfold contactTangentVector
  rw [e.property]
  have he' : e.val.snd.1 = j := he
  cases hb : e.val.snd.2
  · have hg : inner ℝ (P.val i) (P.val j) = c := by
      simpa only [liftedPoint,hb,Bool.false_eq_true,ite_false,he'] using hadj
    simp only [liftedPoint,hb,Bool.false_eq_true,ite_false,he',hg]
    rfl
  · have hg : inner ℝ (P.val i) (P.val j) = -c := by
      simp only [liftedPoint,hb,ite_true,he',inner_neg_right] at hadj
      exact neg_eq_iff_eq_neg.mp hadj
    simp only [liftedPoint,hb,ite_true,Bool.false_eq_true,ite_false,he',hg]
    change (-c) • (P.val j-(-c) • P.val i) = c • (-P.val j-c • P.val i)
    module

/-- Each incident contact pair is counted once at the positive lift of its
endpoint. Its gradient is a common positive scalar times the unit tangent. -/
theorem exists_incidentContact_outgoing_equiv {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (i : Fin N) :
    ∃ f : IncidentContact P.val i ≃ OutgoingContactDart P (i,false),
      ∀ p, contactPairGradient P.val p.val.val i =
        (coherence P.val * Real.sqrt (1-(coherence P.val)^2)) • contactTangent P (f p).val := by
  classical
  have hsheet (p : IncidentContact P.val i) :
      ∃! b, (liftedContactGraph P.val).Adj (i,false) (p.other,b) :=
    existsUnique_contact_lift_sheet P.val P.property.1 hc i p.other p.contact_adj false
  choose sheet hAdj hUnique using hsheet
  let f (p : IncidentContact P.val i) : OutgoingContactDart P (i,false) :=
    ⟨⟨((i,false),(p.other,sheet p)),hAdj p⟩,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      exact IncidentContact.other_injective (congrArg (fun e : OutgoingContactDart P (i,false) => e.val.snd.1) h)
    · intro e
      have hadj : (liftedContactGraph P.val).Adj (i,false) e.val.snd := by simpa only [e.property] using e.val.adj
      obtain ⟨p,hp⟩ := IncidentContact.exists_of_adj (lifted_contact_projective_adj P.property.1 hadj)
      have hb := hUnique p e.val.snd.2 (by simpa only [hp,Prod.eta] using hadj)
      refine ⟨p,Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext e.property.symm ?_))⟩
      exact Prod.ext hp hb.symm
  exact ⟨Equiv.ofBijective f hf,fun p => contactPairGradient_incident p (f p) rfl⟩

private theorem contactPairGradient_eq_zero_of_not_incident {d N : ℕ} {X : Configuration d N}
    (p : PackingPair N) (i : Fin N) (h : ¬ (p.val.1 = i ∨ p.val.2 = i)) : contactPairGradient X p i = 0 := by
  have hn := not_or.mp h
  simp only [contactPairGradient,Pi.add_apply,Pi.single_eq_of_ne (Ne.symm hn.1),
    Pi.single_eq_of_ne (Ne.symm hn.2),add_zero]

/-- At a single vertex the complete balance equation reduces to the incident pairs. -/
theorem incident_contact_equilibrium {d N : ℕ} {X : Configuration d N} (i : Fin N)
    [Fintype (IncidentContact X i)] (w : (contactsAt X (coherence X)) → ℝ)
    (hbalance : ∑ p, w p • contactPairGradient X p.val i = 0) :
    ∑ p : IncidentContact X i, w p.val • contactPairGradient X p.val.val i = 0 := by
  classical
  let incident (p : contactsAt X (coherence X)) := p.val.val.1 = i ∨ p.val.val.2 = i
  let g (p : contactsAt X (coherence X)) := w p • contactPairGradient X p.val i
  have hz : ∑ p : {p // ¬ incident p}, g p.val = 0 := Finset.sum_eq_zero (fun p _ => by
    dsimp only [g]
    rw [contactPairGradient_eq_zero_of_not_incident _ _ p.property,smul_zero])
  have h := (Fintype.sum_subtype_add_sum_subtype incident g).trans hbalance
  have hinst : Subtype.fintype incident = (inferInstance : Fintype (IncidentContact X i)) :=
    Subsingleton.elim _ _
  rw [hinst] at h
  simpa only [hz,add_zero] using h

/-- All incident weights satisfy the half-total bound and at a trivalent
vertex either every weight vanishes or each is strictly positive. -/
theorem incident_contact_stress_bounds {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (i : Fin N)
    [Fintype (IncidentContact P.val i)] (w : (contactsAt P.val (coherence P.val)) → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hbalance : ∑ p, w p • contactPairGradient P.val p.val i = 0) :
    (∀ p : IncidentContact P.val i, 2*w p.val ≤ ∑ q : IncidentContact P.val i, w q.val) ∧
    (Fintype.card (IncidentContact P.val i) = 3 →
      (∀ p : IncidentContact P.val i, w p.val = 0) ∨ (∀ p : IncidentContact P.val i, 0 < w p.val)) := by
  classical
  let : Fintype (OutgoingContactDart P (i,false)) := Fintype.ofFinite _
  obtain ⟨e,he⟩ := exists_incidentContact_outgoing_equiv P hc i
  let T (f : OutgoingContactDart P (i,false)) := contactTangent P f.val
  let u (f : OutgoingContactDart P (i,false)) := w (e.symm f).val
  have hu (f) : 0 ≤ u f := hw _
  have hsum := incident_contact_equilibrium i w hbalance
  have hpositive : 0 < coherence P.val * Real.sqrt (1-(coherence P.val)^2) :=
    mul_pos hc (Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff₀ hc.le).mpr P.property.coherence_lt_one)))
  have hT : ∑ f, u f • T f = 0 := by
    rw [← Equiv.sum_comp e]
    simp only [u,T,Equiv.symm_apply_apply]
    simp_rw [he,smul_comm (w _)] at hsum
    rw [← Finset.smul_sum,smul_eq_zero] at hsum
    exact hsum.resolve_left hpositive.ne'
  constructor
  · intro p
    have h := twice_weight_le_sum_of_unit_equilibrium T u (fun d => norm_contactTangent P d.val) hu hT (e p)
    rw [← Equiv.sum_comp e] at h
    simpa only [u,Equiv.symm_apply_apply] using h
  · intro hcard
    have hcard' : Fintype.card (OutgoingContactDart P (i,false)) = 3 := (Fintype.card_congr e).symm.trans hcard
    rcases trivalent_contact_stress_zero_or_positive P hc hstar (i,false) hcard' u hu hT with h | h
    · exact Or.inl (fun p => by simpa only [u,Equiv.symm_apply_apply] using h (e p))
    · exact Or.inr (fun p => by simpa only [u,Equiv.symm_apply_apply] using h (e p))

/-- A stress cannot have just one positive edge at a strict contact star. -/
theorem exists_second_positive_contact {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hs : StrictContactStars P.val) {i : Fin N} (w : (contactsAt P.val (coherence P.val)) → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hbalance : ∑ e, w e • contactPairGradient P.val e.val i = 0)
    (p : IncidentContact P.val i) (hp : 0 < w p.val) :
    ∃ q : IncidentContact P.val i, q ≠ p ∧ 0 < w q.val := by
  classical
  let : Fintype (IncidentContact P.val i) := Fintype.ofFinite _
  by_contra! h
  have hsum : (∑ q : IncidentContact P.val i, w q.val) = w p.val :=
    Finset.sum_eq_single p (fun q _ hq => le_antisymm (h q hq) (hw _)) (by simp)
  have hb := (incident_contact_stress_bounds P hc hs i w hw hbalance).1 p
  rw [hsum] at hb
  linarith only [hp,hb]

end LinePackings
