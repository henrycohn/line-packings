module

public import LinePackings.Geometry.Contact.ContactStressEntries
public import LinePackings.Geometry.Contact.ContactStressStars
public import LinePackings.Geometry.Contact.SignedContacts
import Mathlib.Data.Fintype.Pi

/-! # Propagating positive equilibrium weights on a signed contact pattern -/

@[expose] public section

namespace LinePackings.PatternStress

variable {N : ℕ}

abbrev Pattern (N : ℕ) := Fin N → Fin N → Option Bool
abbrev Edge (p : Pattern N) := {e : PackingPair N // p e.val.1 e.val.2 ≠ none}

def Incident (e : PackingPair N) (i : Fin N) : Prop := e.val.1 = i ∨ e.val.2 = i

instance (e : PackingPair N) (i : Fin N) : Decidable (Incident e i) := by
  unfold Incident
  infer_instance

theorem edge_iff {X : Configuration 3 N} {p : Pattern N}
    (hreal : RealizesSignedGraph X (coherence X) p) (e : PackingPair N) :
    p e.val.1 e.val.2 ≠ none ↔ e ∈ contactsAt X (coherence X) := by
  have h := hreal _ _ e.property.ne
  cases hp : p e.val.1 e.val.2 with
  | none =>
    rw [hp] at h
    simp only [mem_contactsAt, ne_eq, not_true_eq_false, false_iff]
    exact ne_of_lt h
  | some s =>
    rw [hp] at h
    simp only [mem_contactsAt, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    cases s
    · rw [show inner ℝ (X e.val.1) (X e.val.2) = coherence X from h, abs_of_nonneg (coherence_nonneg X)]
    · rw [show inner ℝ (X e.val.1) (X e.val.2) = -coherence X from h, abs_neg, abs_of_nonneg (coherence_nonneg X)]

noncomputable def contactEquiv {X : Configuration 3 N} {p : Pattern N}
    (hr : RealizesSignedGraph X (coherence X) p) : Edge p ≃ contactsAt X (coherence X) :=
  Equiv.subtypeEquivRight (edge_iff hr)

theorem contactEquiv_val {X : Configuration 3 N} {p : Pattern N}
    (hr : RealizesSignedGraph X (coherence X) p) (e : Edge p) :
    (contactEquiv hr e).val = e.val := rfl

def omittedEdges {p : Pattern N} {k : ℕ} (f : Fin (k+1) → Edge p) : Finset (Edge p) :=
  Finset.univ.filter fun e => e ∉ List.ofFn f

def hasOtherIncident {p : Pattern N} (rest : Finset (Edge p)) (e : Edge p) (v : Fin N) : Bool :=
  decide (∃ a ∈ rest, a ≠ e ∧ Incident a.val v)

/-- Delete all edges with a free endpoint. Every positive stress support survives. -/
def trimFreeEdges {p : Pattern N} (rest : Finset (Edge p)) : Finset (Edge p) :=
  rest.filter fun e => hasOtherIncident rest e e.val.val.1 && hasOtherIncident rest e e.val.val.2

def trimsToEmpty {p : Pattern N} : ℕ → Finset (Edge p) → Bool
  | 0, rest => decide (rest = ∅)
  | fuel + 1, rest => rest = ∅ || trimsToEmpty fuel (trimFreeEdges rest)

/-- Trivalent joins propagate positivity along the list. The omitted edges
form a forest, as witnessed by repeatedly removing leaf edges. -/
def SpansStress {p : Pattern N} {k : ℕ} (f : Fin (k+1) → Edge p) : Prop :=
  (∀ i : Fin k, ∃ j : Fin (k+1), j < i.succ ∧ ∃ v : Fin N,
    Incident (f j).val v ∧ Incident (f i.succ).val v ∧
    Fintype.card {e : Edge p // Incident e.val v} = 3) ∧
  trimsToEmpty (omittedEdges f).card (omittedEdges f) = true

instance {p : Pattern N} {k : ℕ} (f : Fin (k+1) → Edge p) : Decidable (SpansStress f) := by
  unfold SpansStress Incident
  infer_instance

private theorem exists_second_positive_at (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) (w : (contactsAt P.val (coherence P.val)) → ℝ)
    (hw : ∀ e, 0 ≤ w e) (heq : ∀ i, ∑ e, w e • contactPairGradient P.val e.val i = 0)
    {a : contactsAt P.val (coherence P.val)} (ha : 0 < w a)
    (i : Fin N) (hi : Incident a.val i) : ∃ b, b ≠ a ∧ Incident b.val i ∧ 0 < w b := by
  obtain ⟨q,hq,hpos⟩ := exists_second_positive_contact P hc hstar w hw (heq i) ⟨a,hi⟩ ha
  exact ⟨q.val,fun h => hq (Subtype.ext h),q.property,hpos⟩

private theorem survives_trimming {p : Pattern N} {active : Finset (Edge p)} (hn : active.Nonempty)
    (hstep : ∀ s, active ⊆ s → active ⊆ trimFreeEdges s) (fuel : ℕ)
    (s : Finset (Edge p)) (hs : active ⊆ s) : trimsToEmpty fuel s = false := by
  induction fuel generalizing s with
  | zero => simp [trimsToEmpty,(hn.mono hs).ne_empty]
  | succ n ih =>
    simpa only [trimsToEmpty,(hn.mono hs).ne_empty,decide_false,Bool.false_or] using
      ih (trimFreeEdges s) (hstep s hs)

theorem positive_on_spine {p : Pattern N} {k : ℕ} (f : Fin (k+1) → Edge p) (hf : SpansStress f)
    (P : LinePacking 3 N) (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (hr : RealizesSignedGraph P.val (coherence P.val) p)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hn : ∃ e, 0 < w e) (heq : ∀ i, ∑ e, w e • contactPairGradient P.val e.val i = 0) :
    ∀ i, 0 < w (contactEquiv hr (f i)) := by
  classical
  have link (a b : Edge p) (i : Fin N) (ha : Incident a.val i) (hb : Incident b.val i)
      (hd : Fintype.card {e : Edge p // Incident e.val i} = 3) :
      0 < w (contactEquiv hr a) ↔ 0 < w (contactEquiv hr b) := by
    let : Fintype (IncidentContact P.val i) := Fintype.ofFinite _
    let g : {e : Edge p // Incident e.val i} ≃ IncidentContact P.val i :=
      Equiv.subtypeEquiv (contactEquiv hr) (fun _ => Iff.rfl)
    have hc3 := (Fintype.card_congr g).symm.trans hd
    rcases (incident_contact_stress_bounds P hc hstar i w hw (heq i)).2 hc3 with h | h
    · rw [h ⟨contactEquiv hr a,ha⟩, h ⟨contactEquiv hr b,hb⟩]
    · exact iff_of_true (h ⟨contactEquiv hr a,ha⟩) (h ⟨contactEquiv hr b,hb⟩)
  have root (i : Fin (k+1)) : 0 < w (contactEquiv hr (f 0)) ↔ 0 < w (contactEquiv hr (f i)) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        obtain ⟨j,hj,v,ha,hb,hd⟩ := hf.1 i
        exact (ih j hj).trans (link _ _ v ha hb hd)
  obtain ⟨a,ha⟩ := hn
  let active : Finset (Edge p) := Finset.univ.filter fun e => 0 < w (contactEquiv hr e)
  have ha' : (contactEquiv hr).symm a ∈ active := by simpa [active] using ha
  have hstep (s : Finset (Edge p)) (hs : active ⊆ s) : active ⊆ trimFreeEdges s := by
    intro e he
    have hp : 0 < w (contactEquiv hr e) := (Finset.mem_filter.mp he).2
    have hother (i : Fin N) (hi : Incident e.val i) : hasOtherIncident s e i = true := by
      obtain ⟨b,hb,hbi,hp'⟩ := exists_second_positive_at P hc hstar w hw heq hp i hi
      let other := (contactEquiv hr).symm b
      have heq' : contactEquiv hr other = b := (contactEquiv hr).apply_symm_apply _
      have hmem : other ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq'.symm ▸ hp'⟩
      apply decide_eq_true
      exact ⟨other,hs hmem,fun hh => hb (heq'.symm.trans (congrArg (contactEquiv hr) hh)),hbi⟩
    exact Finset.mem_filter.mpr ⟨hs he,Bool.and_eq_true_iff.mpr
      ⟨hother _ (Or.inl rfl),hother _ (Or.inr rfl)⟩⟩
  have hex : ∃ i, 0 < w (contactEquiv hr (f i)) := by
    by_contra! hz
    have hsub : active ⊆ omittedEdges f := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro hmem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
      exact (hz i).not_gt (Finset.mem_filter.mp he).2
    have hfalse := survives_trimming ⟨_,ha'⟩ hstep (omittedEdges f).card _ hsub
    exact Bool.false_ne_true (hfalse.symm.trans hf.2)
  obtain ⟨i,hi⟩ := hex
  exact fun j => (root j).mp ((root i).mpr hi)

end LinePackings.PatternStress
