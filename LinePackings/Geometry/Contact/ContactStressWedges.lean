module

public import LinePackings.Geometry.Contact.ContactStressMatching
public import LinePackings.Geometry.LiftedQuadrilateralAngles
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Two incident stress weights at a triangular or rhombic corner

The bisector of two unit tangents has projection at least `r` onto both
when their inner product is at least `2 r² − 1`. Projecting the entire
nonnegative equilibrium onto this bisector bounds the sum of their weights.
-/

public section
namespace LinePackings.Certificates.StressRestriction

open InnerProductGeometry

/-- A pair of rays making angle at most `2 arccos r` carries at most
`1/(1+r)` of the mass in a nonnegative equilibrium of unit rays. -/
theorem pair_mass_of_equilibrium {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ι → E) (w : ι → ℝ) (unit : ∀ i, ‖u i‖ = 1) (nonneg : ∀ i, 0 ≤ w i)
    (balance : ∑ i, w i • u i = 0) {a b : ι} (hne : a ≠ b)
    {r : ℝ} (hr : 0 < r) (angleBound : 2*r^2-1 ≤ inner ℝ (u a) (u b)) :
    (1+r)*(w a+w b) ≤ ∑ i, w i := by
  classical
  let z := u a + u b
  have sqz : ‖z‖^2 = 2 + 2*inner ℝ (u a) (u b) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z,inner_add_left,inner_add_right,real_inner_self_eq_norm_sq,unit,one_pow,
      real_inner_comm (u b) (u a)]
    ring
  have scale : 2*r ≤ ‖z‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by
    nlinarith only [sqz,angleBound])
  have positive : 0 < ‖z‖ := lt_of_lt_of_le (by positivity : 0 < 2*r) scale
  let v := NormedSpace.normalize z
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp positive)
  have both {x : E} (hx : inner ℝ z x = 1 + inner ℝ (u a) (u b)) : r ≤ inner ℝ v x := by
    have proj : inner ℝ v x = ‖z‖/2 := by
      rw [show v = ‖z‖⁻¹ • z by rfl,real_inner_smul_left,hx,← div_eq_inv_mul]
      apply (div_eq_div_iff positive.ne' (by norm_num : (2:ℝ) ≠ 0)).mpr
      nlinarith only [sqz]
    linarith only [proj,scale]
  have ha := both (x := u a) (by simp only [z,inner_add_left,real_inner_self_eq_norm_sq,
    unit,one_pow,real_inner_comm (u b) (u a)])
  have hb := both (x := u b) (by simp only [z,inner_add_left,real_inner_self_eq_norm_sq,
    unit,one_pow,add_comm])
  let mass (i : ι) := w i * (1+inner ℝ v (u i))
  have hm i : 0 ≤ mass i := mul_nonneg (nonneg i)
    (by linarith only [neg_one_le_real_inner_of_norm_eq_one hv (unit i)])
  have sum := congrArg (fun x => inner ℝ v x) balance
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at sum
  have total : ∑ i, mass i = ∑ i, w i := by
    simp only [mass,mul_add,mul_one,Finset.sum_add_distrib,sum,add_zero]
  have select : mass a + mass b ≤ ∑ i, mass i := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hm i)
  rw [← total]
  apply le_trans _ select
  calc
    _ = w a*(1+r)+w b*(1+r) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) ha) (nonneg a))
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hb) (nonneg b))

private theorem tangent_inner_from_angle {N : ℕ} (P : LinePacking 3 N) (e f : ContactDart P)
    (hc : 0 < coherence P.val)
    (h : angle (contactTangent P e) (contactTangent P f) ≤ 2*Real.arccos (coherence P.val/(1+coherence P.val))) :
    2*(coherence P.val/(1+coherence P.val))^2-1 ≤ inner ℝ (contactTangent P e) (contactTangent P f) := by
  let c := coherence P.val
  have hden : 0 < 1+c := by dsimp only [c]; linarith only [hc]
  have h0 : 0 ≤ c/(1+c) := div_nonneg hc.le hden.le
  have h1 : c/(1+c) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hpi : 2*Real.arccos (c/(1+c)) ≤ Real.pi := by linarith only [Real.arccos_le_pi_div_two.mpr h0]
  have bound := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hpi h
  rw [Real.cos_two_mul,Real.cos_arccos (le_trans (by norm_num) h0) h1,cos_angle,
    norm_contactTangent,norm_contactTangent,one_mul,div_one] at bound
  exact bound

/-- Either the two lifted neighbors are joined, or they have a second common
lifted neighbor giving the opposite corner of an equilateral quadrilateral. -/
@[expose] def ShortWedge {N : ℕ} (P : LinePacking 3 N) (i : Fin N) (a b : LiftedVertex N) : Prop :=
  (liftedContactGraph P.val).Adj a b ∨ ∃ z : LiftedVertex N, (i,false) ≠ z ∧
    (liftedContactGraph P.val).Adj a z ∧ (liftedContactGraph P.val).Adj z b

private theorem tangent_angle_eq {N : ℕ} (P : LinePacking 3 N) {i : Fin N}
    (a b : OutgoingContactDart P (i,false)) :
    angle (contactTangent P a.val) (contactTangent P b.val) =
      angle (liftedPoint P.val a.val.snd - coherence P.val • liftedPoint P.val (i,false))
        (liftedPoint P.val b.val.snd - coherence P.val • liftedPoint P.val (i,false)) := by
  simp only [contactTangent,angle_normalize_left,angle_normalize_right,contactTangentVector,
    a.property,b.property]

theorem tangent_inner_of_triangle {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    {i : Fin N} (a b : OutgoingContactDart P (i,false)) (h : (liftedContactGraph P.val).Adj a.val.snd b.val.snd) :
    inner ℝ (contactTangent P a.val) (contactTangent P b.val) = coherence P.val/(1+coherence P.val) := by
  let c := coherence P.val
  have h₀ : (liftedContactGraph P.val).Adj (i,false) a.val.snd := by simpa only [a.property] using a.val.adj
  have h₁ : (liftedContactGraph P.val).Adj (i,false) b.val.snd := by simpa only [b.property] using b.val.adj
  have hcos := cos_equal_contact_corner (norm_liftedPoint P.property.1 (i,false))
    (norm_liftedPoint P.property.1 a.val.snd) (norm_liftedPoint P.property.1 b.val.snd) h₀.2 h₁.2
  rw [← tangent_angle_eq P a b,cos_angle,norm_contactTangent,norm_contactTangent,one_mul,div_one,h.2] at hcos
  have hc1 : c < 1 := P.property.coherence_lt_one
  have pos : 0 < 1+c := by dsimp only [c]; linarith only [hc]
  have hden : 1-c^2 ≠ 0 := by nlinarith only [mul_pos (sub_pos.mpr hc1) pos]
  rw [hcos]
  change (c-c^2)/(1-c^2) = c/(1+c)
  field_simp [hden,pos.ne']
  ring

theorem tangent_inner_of_shortWedge {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    {i : Fin N} (a b : OutgoingContactDart P (i,false)) (hne : a.val.snd ≠ b.val.snd)
    (h : ShortWedge P i a.val.snd b.val.snd) :
    2*(coherence P.val/(1+coherence P.val))^2-1 ≤ inner ℝ (contactTangent P a.val) (contactTangent P b.val) := by
  rcases h with h | ⟨z,hz,ha,hb⟩
  · rw [tangent_inner_of_triangle P hc a b h]
    let r := coherence P.val/(1+coherence P.val)
    have pos : 0 < 1+coherence P.val := by linarith only [hc]
    have hr₀ : 0 ≤ r := div_nonneg hc.le pos.le
    have hr₁ : r ≤ 1 := (div_le_one pos).mpr (by linarith)
    change 2*r^2-1 ≤ r
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁) (by linarith only [hr₀] : 0 ≤ 2*r+1)]
  · apply tangent_inner_from_angle P a.val b.val hc
    rw [tangent_angle_eq]
    have h₀ : (liftedContactGraph P.val).Adj (i,false) a.val.snd := by simpa only [a.property] using a.val.adj
    have h₁ : (liftedContactGraph P.val).Adj (i,false) b.val.snd := by simpa only [b.property] using b.val.adj
    exact lifted_contact_quadrilateral_corner_le_twice_triangle P hc _ _ _ _ h₀ ha hb h₁.symm hz hne

/-- The actual equilibrium at a vertex supplies the mass bound for named signed contacts. -/
theorem incident_pair_mass {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    {i : Fin N} (eqm : ∑ e, w e • contactPairGradient P.val e.val i = 0)
    [Fintype (IncidentContact P.val i)] (p q : IncidentContact P.val i) (hpq : p ≠ q)
    (a b : OutgoingContactDart P (i,false)) (ha : a.val.snd.1 = p.other) (hb : b.val.snd.1 = q.other)
    {r : ℝ} (hr : 0 < r) (angleBound : 2*r^2-1 ≤ inner ℝ (contactTangent P a.val) (contactTangent P b.val)) :
    (1+r)*(w p.val+w q.val) ≤ ∑ e : IncidentContact P.val i, w e.val := by
  let c := coherence P.val
  let scale := c*Real.sqrt (1-c^2)
  have hscale : 0 < scale :=
    mul_pos hc (Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff₀ hc.le).mpr P.property.coherence_lt_one)))
  let T (e : IncidentContact P.val i) := scale⁻¹ • contactPairGradient P.val e.val.val i
  have dir {e : IncidentContact P.val i} (d : OutgoingContactDart P (i,false))
      (hg : contactPairGradient P.val e.val.val i = scale • contactTangent P d.val) :
      T e = contactTangent P d.val := by
    simp only [T,hg,smul_smul,inv_mul_cancel₀ hscale.ne',one_smul]
  obtain ⟨equiv,hgrad⟩ := exists_incidentContact_outgoing_equiv P hc i
  have unit e : ‖T e‖ = 1 := (congrArg norm (dir (equiv e) (hgrad e))).trans (norm_contactTangent P _)
  have balance : ∑ e : IncidentContact P.val i, w e.val • T e = 0 := by
    simp_rw [T,smul_comm (w _)]
    rw [← Finset.smul_sum,incident_contact_equilibrium i w eqm,smul_zero]
  apply pair_mass_of_equilibrium T (fun e => w e.val) unit (fun e => hw e.val) balance hpq hr
  rw [dir a (contactPairGradient_incident p a ha),dir b (contactPairGradient_incident q b hb)]
  exact angleBound

theorem incident_shortWedge_mass {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    {i : Fin N} (eqm : ∑ e, w e • contactPairGradient P.val e.val i = 0)
    [Fintype (IncidentContact P.val i)] (p q : IncidentContact P.val i) (hpq : p ≠ q)
    (a b : OutgoingContactDart P (i,false)) (ha : a.val.snd.1 = p.other) (hb : b.val.snd.1 = q.other)
    (h : ShortWedge P i a.val.snd b.val.snd) :
    (1+coherence P.val/(1+coherence P.val))*(w p.val+w q.val) ≤ ∑ e : IncidentContact P.val i, w e.val := by
  apply incident_pair_mass P hc w hw eqm p q hpq a b ha hb (div_pos hc (by linarith only [hc]))
  exact tangent_inner_of_shortWedge P hc a b (fun he => hpq
    (IncidentContact.other_injective (ha.symm.trans ((congrArg Prod.fst he).trans hb)))) h

/-- Integer row duals at twelve use 545 thousandths on a triangle and
705 thousandths on either certified short wedge. -/
theorem incident_pair_caps {N : ℕ} (P : LinePacking 3 N) (hc : 181/250 ≤ coherence P.val)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    {i : Fin N} (eqm : ∑ e, w e • contactPairGradient P.val e.val i = 0)
    [Fintype (IncidentContact P.val i)] (p q : IncidentContact P.val i) (hpq : p ≠ q)
    (a b : OutgoingContactDart P (i,false)) (ha : a.val.snd.1 = p.other) (hb : b.val.snd.1 = q.other) :
    let d := ∑ e : IncidentContact P.val i, w e.val
    ((liftedContactGraph P.val).Adj a.val.snd b.val.snd → w p.val+w q.val ≤ (109/200)*d) ∧
      (ShortWedge P i a.val.snd b.val.snd → w p.val+w q.val ≤ (141/200)*d) := by
  dsimp only
  let c := coherence P.val
  have hc₀ : 0 < c := by dsimp only [c]; linarith only [hc]
  have hp₀ : 0 ≤ w p.val+w q.val := add_nonneg (hw _) (hw _)
  have lower : 59/141 ≤ c/(1+c) := (le_div_iff₀ (by linarith only [hc₀] : 0 < 1+c)).mpr
    (by change 181/250 ≤ c at hc; linarith only [hc])
  constructor
  · intro h
    have angleBound : 2*(21/25:ℝ)^2-1 ≤ inner ℝ (contactTangent P a.val) (contactTangent P b.val) := by
      rw [tangent_inner_of_triangle P hc₀ a b h]
      linarith only [lower]
    have bound := incident_pair_mass P hc₀ w hw eqm p q hpq a b ha hb (by norm_num : 0 < (21/25:ℝ)) angleBound
    linarith only [bound,hp₀]
  · intro h
    have bound := incident_shortWedge_mass P hc₀ w hw eqm p q hpq a b ha hb h
    have le := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) lower) hp₀
    change (1+c/(1+c))*(w p.val+w q.val) ≤ _ at bound
    linarith only [bound,le]

/-- The same two certified caps in scaled stress-matrix entries, in the units used by the row checker. -/
theorem shortWedge_entry_caps {N : ℕ} (P : LinePacking 3 N) (hc : 181/250 ≤ coherence P.val)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    {i : Fin N} (eqm : ∑ e, w e • contactPairGradient P.val e.val i = 0)
    (p q : IncidentContact P.val i) (hpq : p ≠ q)
    (a b : OutgoingContactDart P (i,false)) (ha : a.val.snd.1 = p.other) (hb : b.val.snd.1 = q.other) :
    let M := contactStressMatrix P.val w
    let mass := coherence P.val * (|M i p.other| + |M i q.other|)
    ((liftedContactGraph P.val).Adj a.val.snd b.val.snd → mass ≤ (109/200)*M i i) ∧
      (ShortWedge P i a.val.snd b.val.snd → mass ≤ (141/200)*M i i) := by
  classical
  let : Fintype (IncidentContact P.val i) := Fintype.ofFinite _
  obtain ⟨triangle,quad⟩ := incident_pair_caps P hc w hw eqm p q hpq a b ha hb
  dsimp only
  rw [abs_entry_of_incident P.val w hw p,abs_entry_of_incident P.val w hw q,← mul_add,
    ← mul_assoc,← sq,contactStressMatrix_apply_diag]
  have scaled (r : ℝ) (h : w p.val+w q.val ≤ r * ∑ e : IncidentContact P.val i, w e.val) :
      (coherence P.val)^2 * (w p.val+w q.val) ≤ r * ((coherence P.val)^2 * ∑ e : IncidentContact P.val i, w e.val) := by
    rw [mul_left_comm r]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  exact ⟨fun h => scaled _ (triangle h), fun h => scaled _ (quad h)⟩

/-- Read both wedge tests in projective labels. In a quadrilateral either
sheet of the second common neighbor is allowed; equality of the two sign
products is precisely the condition that a lift closes. -/
theorem signed_pair_entry_caps {N : ℕ} (P : LinePacking 3 N) (hc : 181/250 ≤ coherence P.val)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    {i j k : Fin N} (eqm : ∑ e, w e • contactPairGradient P.val e.val i = 0) (hjk : j ≠ k)
    {s t : Bool} (hj : contactMatrix P.val i j = some s) (hk : contactMatrix P.val i k = some t) :
    let M := contactStressMatrix P.val w
    let mass := coherence P.val * (|M i j| + |M i k|)
    (contactMatrix P.val j k = some (s.xor t) → mass ≤ (109/200)*M i i) ∧
    (∀ z : Fin N, z ≠ i → ∀ a b : Bool, contactMatrix P.val z j = some a →
      contactMatrix P.val z k = some b → a.xor b = s.xor t → mass ≤ (141/200)*M i i) := by
  have hc₀ : 0 < coherence P.val := by linarith only [hc]
  have e := (contactMatrix_some_iff_positive_lift P.val P.property.1 hc₀ i j s).mp hj
  have f := (contactMatrix_some_iff_positive_lift P.val P.property.1 hc₀ i k t).mp hk
  let A : OutgoingContactDart P (i,false) := ⟨⟨((i,false),(j,s)),e⟩,rfl⟩
  let B : OutgoingContactDart P (i,false) := ⟨⟨((i,false),(k,t)),f⟩,rfl⟩
  obtain ⟨p,hp⟩ := IncidentContact.exists_of_adj (lifted_contact_projective_adj P.property.1 e)
  obtain ⟨q,hq⟩ := IncidentContact.exists_of_adj (lifted_contact_projective_adj P.property.1 f)
  have hpq : p ≠ q := fun h => hjk (hp.symm.trans ((congrArg IncidentContact.other h).trans hq))
  obtain ⟨tri,quad⟩ := shortWedge_entry_caps P hc w hw eqm p q hpq A B hp.symm hq.symm
  dsimp only
  rw [hp,hq] at tri quad
  constructor
  · exact fun h => tri ((liftedContactGraph_adj_iff_contactMatrix P.val P.property.1 hc₀ (j,s) (k,t)).mpr h)
  · intro z hz a b za zb parity
    apply quad
    refine Or.inr ⟨(z,a.xor s),fun he => hz (congrArg Prod.fst he).symm,?_,?_⟩
    · apply ((liftedContactGraph_adj_iff_contactMatrix P.val P.property.1 hc₀ (z,a.xor s) (j,s)).mpr _).symm
      simpa only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using za
    · apply (liftedContactGraph_adj_iff_contactMatrix P.val P.property.1 hc₀ (z,a.xor s) (k,t)).mpr
      have hbit : (a.xor s).xor t = b := by
        cases a <;> cases b <;> cases s <;> cases t <;> first | rfl | contradiction
      simpa only [hbit] using zb

/-- At the twelve-line threshold the two entries together are strictly smaller
than the actual positive diagonal. -/
theorem abs_pair_lt_diag_of_shortWedge {N : ℕ} (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hsq : 1/2 < (coherence P.val)^2) (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    {i : Fin N} (active : PositiveVertex P.val w i) (eqm : ∑ e, w e • contactPairGradient P.val e.val i = 0)
    (p q : IncidentContact P.val i) (hpq : p ≠ q)
    (a b : OutgoingContactDart P (i,false)) (ha : a.val.snd.1 = p.other) (hb : b.val.snd.1 = q.other)
    (h : ShortWedge P i a.val.snd b.val.snd) :
    |contactStressMatrix P.val w i p.other| + |contactStressMatrix P.val w i q.other| <
      contactStressMatrix P.val w i i := by
  classical
  let : Fintype (IncidentContact P.val i) := Fintype.ofFinite _
  let c := coherence P.val
  have hmass := incident_shortWedge_mass P hc w hw eqm p q hpq a b ha hb h
  have hden : 0 < 1+c := by dsimp only [c]; linarith only [hc]
  have factor : 1 < c*(1+c/(1+c)) := by
    field_simp [hden]
    nlinarith only [hsq]
  have total : 0 < ∑ e : IncidentContact P.val i, w e.val := by
    obtain ⟨e,he⟩ := (positiveVertex_iff P.val w i).mp active
    exact he.trans_le (Finset.single_le_sum (f := fun e : IncidentContact P.val i => w e.val)
      (fun a _ => hw a.val) (Finset.mem_univ e))
  have strict : w p.val + w q.val < c * ∑ e : IncidentContact P.val i, w e.val := by
    by_cases z : w p.val + w q.val = 0
    · rw [z]
      exact mul_pos hc total
    · have pos : 0 < w p.val + w q.val := lt_of_le_of_ne (add_nonneg (hw _) (hw _)) (Ne.symm z)
      calc
        _ < (c*(1+c/(1+c)))*(w p.val+w q.val) := lt_mul_of_one_lt_left pos factor
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmass hc.le
  rw [abs_entry_of_incident P.val w hw p,abs_entry_of_incident P.val w hw q,← mul_add,
    contactStressMatrix_apply_diag]
  have hmul := mul_lt_mul_of_pos_left strict hc
  simpa only [pow_two,mul_assoc,c] using hmul

end LinePackings.Certificates.StressRestriction
