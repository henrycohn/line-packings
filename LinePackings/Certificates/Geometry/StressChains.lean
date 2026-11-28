module

public import LinePackings.Geometry.Contact.ContactStressStars
import LinePackings.Geometry.Contact.SignedContacts
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vertices of stress degree one and two

At a vertex with two positive incident weights the weights agree and their
oriented neighbors sum to twice the coherence times the vertex. Four
successive steps of this kind can only return to the antipode, at squared
coherence one half. These assertions concern the original packing.
-/

public section

namespace LinePackings

private theorem sum_on_pair {ι M : Type*} [Fintype ι] [AddCommMonoid M] (g : ι → M)
    {p q : ι} (hpq : p ≠ q) (h : ∀ a, a ≠ p → a ≠ q → g a = 0) :
    ∑ a, g a = g p + g q := by
  classical
  rw [← Finset.sum_pair hpq]
  apply (Finset.sum_subset (Finset.subset_univ _) _).symm
  intro a _ ha
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  exact h a ha.1 ha.2

/-- The balance equation on exactly two incident edges, in the original
representatives. Each signed contact inner product supplies its own sign. -/
theorem two_positive_contacts_balance {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hs : StrictContactStars P.val) {i : Fin N} (w : (contactsAt P.val (coherence P.val)) → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hbalance : ∑ e, w e • contactPairGradient P.val e.val i = 0)
    (p q : IncidentContact P.val i) (hpq : p ≠ q) (hp : 0 < w p.val)
    (hout : ∀ k : IncidentContact P.val i, k ≠ p → k ≠ q → w k.val = 0) :
    w p.val = w q.val ∧
    inner ℝ (P.val i) (P.val p.other) • P.val p.other +
      inner ℝ (P.val i) (P.val q.other) • P.val q.other =
      (2 * (coherence P.val)^2) • P.val i := by
  classical
  let : Fintype (IncidentContact P.val i) := Fintype.ofFinite _
  have hsum := sum_on_pair (fun k : IncidentContact P.val i => w k.val) hpq hout
  have hb := (incident_contact_stress_bounds P hc hs i w hw hbalance).1
  have hbp := hb p
  have hbq := hb q
  rw [hsum] at hbp hbq
  have he : w p.val = w q.val := by linarith only [hbp,hbq]
  refine ⟨he,?_⟩
  have hgrad := incident_contact_equilibrium i w hbalance
  rw [sum_on_pair _ hpq (fun k hkp hkq => by rw [hout k hkp hkq,zero_smul]),← he,
    ← smul_add,smul_eq_zero] at hgrad
  have h := hgrad.resolve_left (ne_of_gt hp)
  rw [p.gradient,q.gradient] at h
  have square (r : IncidentContact P.val i) :
      (inner ℝ (P.val i) (P.val r.other))^2 = (coherence P.val)^2 := by
    rw [← sq_abs,((projectiveContactGraph_adj_iff ..).mp r.contact_adj).2]
  rw [smul_sub,smul_sub,smul_smul,smul_smul,← sq,← sq,square p,square q] at h
  calc
    _ = (inner ℝ (P.val i) (P.val p.other) • P.val p.other - (coherence P.val)^2 • P.val i
        + (inner ℝ (P.val i) (P.val q.other) • P.val q.other - (coherence P.val)^2 • P.val i))
        + (2 * (coherence P.val)^2) • P.val i := by module
    _ = _ := by rw [h,zero_add]

/-- The pair of neighbors at stress degree two is coplanar with the center.
A certified nonzero orientation of these three labels therefore excludes this support. -/
theorem two_positive_contacts_tripleDet_eq_zero {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hs : StrictContactStars P.val) {i : Fin N} (w : (contactsAt P.val (coherence P.val)) → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hbalance : ∑ e, w e • contactPairGradient P.val e.val i = 0)
    (p q : IncidentContact P.val i) (hpq : p ≠ q) (hp : 0 < w p.val)
    (hout : ∀ k : IncidentContact P.val i, k ≠ p → k ≠ q → w k.val = 0) :
    tripleDet (P.val i) (P.val p.other) (P.val q.other) = 0 := by
  have h := congrArg (tripleDetForm (P.val i) (P.val p.other))
    (two_positive_contacts_balance P hc hs w hw hbalance p q hpq hp hout).2
  simp only [map_add,map_smul,tripleDetForm_apply,tripleDet_self_right,tripleDet_self_left,
    smul_eq_mul,mul_zero,zero_add] at h
  have hq := ((projectiveContactGraph_adj_iff ..).mp q.contact_adj).2
  exact (mul_eq_zero.mp h).resolve_left (fun hz => hc.ne' (by rw [← hq,hz,abs_zero]))

/-- Lifting the two contacts to neighbors of the same signed vertex removes
both edge signs and gives the second-order recurrence along the chain. -/
theorem two_positive_contacts_lifted_step {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hs : StrictContactStars P.val) (i : LiftedVertex N) (w : (contactsAt P.val (coherence P.val)) → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hbalance : ∑ e, w e • contactPairGradient P.val e.val i.1 = 0)
    (p q : IncidentContact P.val i.1) (hpq : p ≠ q) (hp : 0 < w p.val)
    (hout : ∀ k : IncidentContact P.val i.1, k ≠ p → k ≠ q → w k.val = 0)
    (u v : Bool) (hu : (liftedContactGraph P.val).Adj i (p.other,u))
    (hv : (liftedContactGraph P.val).Adj i (q.other,v)) :
    liftedPoint P.val (q.other,v) = (2 * coherence P.val) • liftedPoint P.val i -
      liftedPoint P.val (p.other,u) := by
  rcases i with ⟨i,s⟩
  let c := coherence P.val
  have hsquare := (two_positive_contacts_balance P hc hs w hw hbalance p q hpq hp hout).2
  have hsum : c • (liftedPoint P.val (p.other,u) + liftedPoint P.val (q.other,v)) =
      c • ((2*c) • liftedPoint P.val (i,s)) := by
    have mul_signed (r : IncidentContact P.val i) (b : Bool)
        (h : (liftedContactGraph P.val).Adj (i,s) (r.other,b)) :
        c • liftedPoint P.val (r.other,b) =
          signValue s • (inner ℝ (P.val i) (P.val r.other) • P.val r.other) := by
      have he := h.2
      cases s <;> cases b <;>
        simp only [liftedPoint,signValue,Bool.false_eq_true,ite_false,ite_true,inner_neg_left,
          inner_neg_right,neg_neg,c,one_smul,neg_one_smul,smul_neg] at he ⊢ <;>
        first | rw [he] | simp only [neg_eq_iff_eq_neg.mp he,neg_smul,neg_neg]
    rw [smul_add,mul_signed p u hu,mul_signed q v hv,← smul_add,hsquare]
    have he : liftedPoint P.val (i,s) = signValue s • P.val i := by cases s <;> simp [liftedPoint,signValue]
    rw [he]
    simp only [smul_smul,c]
    congr 1
    ring
  rw [← sub_eq_zero,← smul_sub,smul_eq_zero] at hsum
  have he := sub_eq_zero.mp (hsum.resolve_left hc.ne')
  exact eq_sub_of_add_eq' he

private theorem four_step_inner_lt {c : ℝ} (hl : 1/2 < c) (hu : c < 3/4) :
    8*c^4-8*c^2+1 < -c := by
  have h₁ : 0 < 2*c-1 := by linarith only [hl]
  have h₂ : 0 < 1+2*c-4*c^2 := by
    have h := mul_pos (sub_pos.mpr hu) (by linarith only [hl] : 0 < 1+4*c)
    nlinarith only [h]
  nlinarith only [mul_pos (mul_pos (by linarith only [hl] : 0 < c+1) h₁) h₂]

/-- In the packing range, a straight chain of four contact steps must end at
the other lift of its first line. At that endpoint the four-step inner
product determines the exceptional coherence. -/
theorem four_step_stress_chain {N : ℕ} (P : LinePacking 3 N)
    (hl : 1/2 < coherence P.val) (hu : coherence P.val < 3/4)
    (a b d e f : LiftedVertex N) (hab : (liftedContactGraph P.val).Adj a b)
    (h₁ : liftedPoint P.val d = (2*coherence P.val) • liftedPoint P.val b - liftedPoint P.val a)
    (h₂ : liftedPoint P.val e = (2*coherence P.val) • liftedPoint P.val d - liftedPoint P.val b)
    (h₃ : liftedPoint P.val f = (2*coherence P.val) • liftedPoint P.val e - liftedPoint P.val d) :
    f = liftedAntipode a ∧ (coherence P.val)^2 = 1/2 := by
  let c := coherence P.val
  have he : inner ℝ (liftedPoint P.val a) (liftedPoint P.val f) = 8*c^4-8*c^2+1 := by
    rw [h₃,h₂,h₁]
    simp only [inner_sub_right,real_inner_smul_right,hab.2,real_inner_self_eq_norm_sq,
      norm_liftedPoint P.property.1,one_pow,c]
    ring
  have hf : f = liftedAntipode a := by
    by_contra hn
    have h := liftedPoint_inner_le_coherence P.property.1 (Ne.symm hn)
    rw [liftedPoint_antipode,inner_neg_left,he] at h
    linarith only [h,four_step_inner_lt hl hu]
  refine ⟨hf,?_⟩
  rw [hf,liftedPoint_antipode,inner_neg_right,real_inner_self_eq_norm_sq,
    norm_liftedPoint P.property.1,one_pow] at he
  have hz : (2*c^2-1)^2 = 0 := by nlinarith only [he]
  change c^2 = 1/2
  linarith only [sq_eq_zero_iff.mp hz]

end LinePackings
