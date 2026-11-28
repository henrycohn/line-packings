module

public import LinePackings.Certificates.Geometry.SphericalStressSupportCycles
public import LinePackings.Certificates.Geometry.StressDarts
public import LinePackings.Certificates.Geometry.StressChains
import LinePackings.DimensionThree.Twelve.CoherenceBound
import LinePackings.DimensionThree.Twelve.Rhombicuboctahedron
import Mathlib.Tactic.Linarith

/-! # A degree-two stress support forces the exceptional coherence

Follow any positive edge and take the other positive edge at each successive
vertex. Equilibrium gives the great-circle recurrence through the three
interior vertices. After four steps its endpoint must be the antipode of
the initial lift. In particular this excludes all thirteen degree-two
pentagon masks in the twelve-line support certificates.
-/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

private theorem other_dart {S : ℕ → Prop} (h : TwoRegularSupport S) {d : ℕ} (hd : S d) :
    ∃ b, b ≠ d ∧ S b ∧ b/24 = d/24 ∧ ∀ k, S k → k/24 = d/24 → k = d ∨ k = b := by
  obtain ⟨a,b,hab,atoms⟩ := h (d/24) ⟨d,hd,rfl⟩
  rcases (atoms d).mp ⟨hd,rfl⟩ with rfl | rfl
  · exact ⟨b,hab.symm,(atoms b).mpr (Or.inr rfl) |>.1,
      (atoms b).mpr (Or.inr rfl) |>.2, fun k hk hv => (atoms k).mp ⟨hk,hv⟩⟩
  · exact ⟨a,hab,(atoms a).mpr (Or.inl rfl) |>.1,
      (atoms a).mpr (Or.inl rfl) |>.2, fun k hk hv => ((atoms k).mp ⟨hk,hv⟩).symm⟩

private theorem other_positive {N : ℕ} (hn : N ≤ 12) {X : Configuration 3 N}
    {w : (contactsAt X (coherence X)) → ℝ} (hw : ∀ e, 0 ≤ w e)
    (h : TwoRegularSupport (stressDarts X w)) {i : Fin N}
    (p : IncidentContact X i) (hp : 0 < w p.val) :
    ∃ q : IncidentContact X i, p ≠ q ∧ 0 < w q.val ∧
      ∀ k : IncidentContact X i, k ≠ p → k ≠ q → w k.val = 0 := by
  have tail (p : IncidentContact X i) := (contactDartCode_parts hn X i p.other).1
  obtain ⟨d, hdiff, ⟨j,q,hcode,hq⟩, hv, hrest⟩ := other_dart h ((stressDarts_code hn X w p).mpr hp)
  obtain rfl : j = i := Fin.ext ((contactDartCode_parts hn X j q.other).1.symm.trans
    ((congrArg (·/24) hcode.symm).trans (hv.trans (tail p))))
  refine ⟨q,fun he => hdiff (he ▸ hcode),hq,?_⟩
  intro k hkp hkq
  apply le_antisymm _ (hw _)
  by_contra! hk
  have hkS := (stressDarts_code hn X w k).mpr hk
  rcases hrest _ hkS ((tail k).trans (tail p).symm) with same | same
  · exact hkp (IncidentContact.other_injective (contactDartCode_injective hn X same).2)
  · exact hkq (IncidentContact.other_injective (contactDartCode_injective hn X (same.trans hcode)).2)

private theorem lift_incident {N : ℕ} {X : Configuration 3 N} {i : Fin N}
    (p : IncidentContact X i) (b : Bool) :
    ∃ s, (liftedContactGraph X).Adj (i,b) (p.other,s) := by
  obtain ⟨⟨j,s⟩,hj,h⟩ := exists_positive_lift_neighbor p.contact_adj
  change j = p.other at hj
  subst j
  cases b
  · exact ⟨s,h⟩
  · exact ⟨!s,(liftedContactGraph_antipodal_iff X (i,false) (p.other,s)).mpr h⟩

/-- This consequence only needs one positive edge. It applies equally to
a single cycle and to a union of cycles. -/
theorem TwoRegularSupport.coherence_sq {N : ℕ} (hn : N ≤ 12) (P : LinePacking 3 N)
    (hl : 1/2 < coherence P.val) (hu : coherence P.val < 3/4) (stars : StrictContactStars P.val)
    {w : (contactsAt P.val (coherence P.val)) → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hp : ∃ e, 0 < w e) (heq : ∀ i, ∑ e, w e • contactPairGradient P.val e.val i = 0)
    (h : TwoRegularSupport (stressDarts P.val w)) : (coherence P.val)^2 = 1/2 := by
  let X := P.val
  have hc : 0 < coherence X := lt_trans (by norm_num) hl
  let edge (a b : LiftedVertex N) := (liftedContactGraph X).Adj a b ∧
    ∃ p : IncidentContact X b.1, p.other = a.1 ∧ 0 < w p.val
  have advance (a b : LiftedVertex N) (hb : edge a b) :
      ∃ z, edge b z ∧ liftedPoint X z = (2*coherence X) • liftedPoint X b - liftedPoint X a := by
    obtain ⟨adj,p,ap,pw⟩ := hb
    obtain ⟨q,pq,qw,hout⟩ := other_positive hn hw h p pw
    obtain ⟨s,hs⟩ := lift_incident q b.2
    obtain ⟨r,rv,ro⟩ := incident_opposite q
    refine ⟨(q.other,s),⟨hs,r,ro,rv ▸ qw⟩, ?_⟩
    have prev : (liftedContactGraph X).Adj b (p.other,a.2) := by rw [ap]; exact adj.symm
    simpa only [ap] using two_positive_contacts_lifted_step P hc stars b w hw (heq _) p q pq pw
      hout a.2 s prev hs
  obtain ⟨e,ep⟩ := hp
  let p : IncidentContact X e.val.val.1 := ⟨e,Or.inl rfl⟩
  obtain ⟨s,hs⟩ := lift_incident p false
  obtain ⟨q,qv,qo⟩ := incident_opposite p
  let a : LiftedVertex N := (e.val.val.1,false)
  let b : LiftedVertex N := (p.other,s)
  have start : edge a b := ⟨hs,q,qo,qv ▸ ep⟩
  obtain ⟨d,hd,h₁⟩ := advance a b start
  obtain ⟨f,hf,h₂⟩ := advance b d hd
  obtain ⟨g,_,h₃⟩ := advance d f hf
  exact (four_step_stress_chain P hl hu a b d f g hs h₁ h₂ h₃).2

theorem not_twoRegular_twelve (P : LinePacking 3 12) (hc : coherence P.val ≤ coherence12)
    (stars : StrictContactStars P.val) {w : (contactsAt P.val (coherence P.val)) → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hp : ∃ e, 0 < w e)
    (heq : ∀ i, ∑ e, w e • contactPairGradient P.val e.val i = 0) :
    ¬ TwoRegularSupport (stressDarts P.val w) := by
  intro h
  have hl := twelve_coherence_gt_181_div_250 P.val P.property.1
  exact (twelve_coherence_sq_gt_half P.val P.property.1).ne'
    (h.coherence_sq (Nat.le_refl _) P (by linarith only [hl])
      (hc.trans_lt coherence12_lt_three_quarters) stars hw hp heq)

end LinePackings.Certificates
