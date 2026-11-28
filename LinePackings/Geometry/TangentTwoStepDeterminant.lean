module

public import LinePackings.Geometry.Circles.TwoCircleReconstruction
public import LinePackings.Geometry.Contact.PositiveContactAngleSums
import LinePackings.Geometry.EquilateralQuadrilaterals
import Mathlib.Tactic.FieldSimp
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The determinant sign of two consecutive tangent turns -/

public section

namespace LinePackings

open scoped Matrix

private theorem spaceCross_swap (a b : Space 3) : spaceCross a b = -spaceCross b a := by
  apply WithLp.ofLp_injective
  change a.ofLp ⨯₃ b.ofLp = -(b.ofLp ⨯₃ a.ofLp)
  rw [cross_anticomm]

private theorem norm_sq_spaceCross {a b : Space 3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : inner ℝ a b = 0) : ‖spaceCross a b‖^2 = 1 := by
  have hdot (x y : Space 3) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    simp only [PiLp.inner_apply,Real.inner_apply,dotProduct]
  rw [← real_inner_self_eq_norm_sq,hdot,spaceCross,WithLp.ofLp_toLp,cross_dot_cross]
  rw [← hdot,← hdot,← hdot,← hdot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    ha,hb,h,real_inner_comm a b,h]
  norm_num

private theorem tangent_decomposition {p a b : Space 3} (hp : ‖p‖ = 1) (ha : ‖a‖ = 1)
    (hpa : inner ℝ p a = 0) (hpb : inner ℝ p b = 0) :
    b = inner ℝ a b • a + tripleDet p a b • spaceCross p a := by
  have hap := (real_inner_comm p a).trans hpa
  have hbp := (real_inner_comm p b).trans hpb
  have h := eq_plane_add_cross (x := b) ha hp (by rw [hap]; norm_num)
  rw [hap,hbp] at h
  norm_num [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  rw [spaceCross_swap a p,tripleDet_cyclic b a p,tripleDet_cyclic a p b,tripleDet_swap_right,neg_smul,smul_neg,neg_neg] at h
  exact h.trans (by rw [real_inner_comm])

private theorem orient_det_eq_sin_arccos {p a b : Space 3} (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hpa : inner ℝ p a = 0) (hpb : inner ℝ p b = 0) (hdet : 0 ≤ tripleDet p a b) :
    tripleDet p a b = Real.sin (Real.arccos (inner ℝ a b)) := by
  let g := inner ℝ a b
  let d := tripleDet p a b
  have hz : inner ℝ a (spaceCross p a) = 0 := by
    rw [inner_spaceCross_eq_tripleDet,tripleDet_self_left]
  have h := congrArg (fun v : Space 3 => ‖v‖^2) (tangent_decomposition hp ha hpa hpb)
  rw [hb,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,ha,norm_sq_spaceCross hp ha hpa,real_inner_smul_left,real_inner_smul_right,hz] at h
  have heq : d^2 = 1-g^2 := by
    change 1^2 = g^2 * 1^2 + 2*(g*(d*0)) + d^2*1 at h
    linarith only [h]
  rw [Real.sin_arccos,← heq,Real.sqrt_sq hdet]

private theorem spaceCross_add_right (p a b : Space 3) :
    spaceCross p (a+b) = spaceCross p a+spaceCross p b := by
  apply WithLp.ofLp_injective
  exact map_add (crossProduct p.ofLp) a.ofLp b.ofLp

private theorem spaceCross_smul_right (p a : Space 3) (t : ℝ) : spaceCross p (t • a) = t • spaceCross p a := by
  apply WithLp.ofLp_injective
  exact map_smul (crossProduct p.ofLp) t a.ofLp

private theorem spaceCross_spaceCross_eq_neg {p a : Space 3} (hp : ‖p‖ = 1) (hpa : inner ℝ p a = 0) :
    spaceCross p (spaceCross p a) = -a := by
  have hdot (x y : Space 3) : x.ofLp ⬝ᵥ y.ofLp = inner ℝ x y := by
    simp only [PiLp.inner_apply,Real.inner_apply,dotProduct]
  apply WithLp.ofLp_injective
  change p.ofLp ⨯₃ (p.ofLp ⨯₃ a.ofLp) = -a.ofLp
  rw [cross_cross_eq_smul_sub_smul',hdot,hdot,hpa,real_inner_self_eq_norm_sq,hp,one_pow,zero_smul,one_smul,zero_sub]

/-- Dot products and oriented determinants along a chain of positive
tangent turns are the cosine and sine of the sum of the turn angles. -/
theorem inner_and_det_eq_cos_sin_sum_of_positive_tangent_turns {p : Space 3} (hp : ‖p‖ = 1)
    (v : ℕ → Space 3) (hnorm : ∀ i, ‖v i‖ = 1) (hperp : ∀ i, inner ℝ p (v i) = 0)
    (hpos : ∀ i, 0 < tripleDet p (v i) (v (i+1))) (n : ℕ) :
    let θ := ∑ i ∈ Finset.range n, Real.arccos (inner ℝ (v i) (v (i+1)))
    inner ℝ (v 0) (v n) = Real.cos θ ∧ tripleDet p (v 0) (v n) = Real.sin θ := by
  let rot (t : ℝ) (a : Space 3) := Real.cos t • a + Real.sin t • spaceCross p a
  let α (i : ℕ) := Real.arccos (inner ℝ (v i) (v (i+1)))
  have hrot (a : Space 3) (ha : inner ℝ p a = 0) (s t : ℝ) : rot t (rot s a) = rot (s+t) a := by
    simp only [rot,spaceCross_add_right,spaceCross_smul_right,spaceCross_spaceCross_eq_neg hp ha,
      Real.cos_add,Real.sin_add]
    module
  have hstep (i : ℕ) : v (i+1) = rot (α i) (v i) := by
    have h := tangent_decomposition hp (hnorm i) (hperp i) (hperp (i+1))
    have hc : Real.cos (α i) = inner ℝ (v i) (v (i+1)) := Real.cos_arccos
      (neg_one_le_real_inner_of_norm_eq_one (hnorm i) (hnorm (i+1)))
      (real_inner_le_one_of_norm_eq_one (hnorm i) (hnorm (i+1)))
    have hs : tripleDet p (v i) (v (i+1)) = Real.sin (α i) :=
      orient_det_eq_sin_arccos hp (hnorm i) (hnorm (i+1)) (hperp i) (hperp (i+1)) (hpos i).le
    simpa only [rot,hc,hs] using h
  have he (m : ℕ) : v m = rot (∑ i ∈ Finset.range m, α i) (v 0) := by
    induction m with
    | zero => simp only [Finset.range_zero,Finset.sum_empty,rot,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
    | succ m ih =>
      rw [hstep m,ih,hrot _ (hperp 0),Finset.sum_range_succ]
  let θ := ∑ i ∈ Finset.range n, α i
  change inner ℝ (v 0) (v n) = Real.cos θ ∧ tripleDet p (v 0) (v n) = Real.sin θ
  have horth : inner ℝ (v 0) (spaceCross p (v 0)) = 0 := by
    rw [inner_spaceCross_eq_tripleDet,tripleDet_self_left]
  have hcross : tripleDet p (v 0) (spaceCross p (v 0)) = 1 := by
    rw [tripleDet_cyclic,tripleDet_cyclic,← inner_spaceCross_eq_tripleDet,real_inner_self_eq_norm_sq]
    exact norm_sq_spaceCross hp (hnorm 0) (hperp 0)
  rw [he n]
  simp only [rot,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hnorm,one_pow,horth,mul_one,
    mul_zero,add_zero,tripleDet_add_right,tripleDet_smul_right,tripleDet_self_right,hcross,zero_add,θ,and_self]

/-- Two positive tangent turns whose angles add to less than (pi) have
a positive determinant between the first and third representatives. -/
theorem tripleDet_pos_of_two_positive_tangent_turns {p a b c : Space 3}
    (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hpa : inner ℝ p a = 0) (hpb : inner ℝ p b = 0) (hpc : inner ℝ p c = 0)
    (hab : 0 < tripleDet p a b) (hbc : 0 < tripleDet p b c)
    (hangle : Real.arccos (inner ℝ a b)+Real.arccos (inner ℝ b c) < Real.pi) :
    0 < tripleDet p a c := by
  let n := spaceCross p b
  let α := Real.arccos (inner ℝ a b)
  let β := Real.arccos (inner ℝ b c)
  have hcos (x y : Space 3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Real.cos (Real.arccos (inner ℝ x y)) = inner ℝ x y :=
    Real.cos_arccos (neg_one_le_real_inner_of_norm_eq_one hx hy) (real_inner_le_one_of_norm_eq_one hx hy)
  have han : a = inner ℝ a b • b + (-tripleDet p a b) • n := by
    have h := tangent_decomposition hp hb hpb hpa
    rwa [real_inner_comm a b,tripleDet_swap_right] at h
  have hcn : c = inner ℝ b c • b + tripleDet p b c • n := tangent_decomposition hp hb hpb hpc
  have hbase : tripleDet p b n = 1 := by
    rw [tripleDet_cyclic, tripleDet_cyclic,← inner_spaceCross_eq_tripleDet,
      real_inner_self_eq_norm_sq]
    exact norm_sq_spaceCross hp hb hpb
  have ha' (q : Space 3) : tripleDet p a q =
      inner ℝ a b * tripleDet p b q - tripleDet p a b * tripleDet p n q := by
    conv_lhs => rw [han]
    rw [tripleDet_cyclic, tripleDet_add_left,tripleDet_smul_left,tripleDet_smul_left]
    rw [← tripleDet_cyclic p b q,← tripleDet_cyclic p n q]
    ring
  have hformula : tripleDet p a c =
      inner ℝ a b * tripleDet p b c+tripleDet p a b * inner ℝ b c := by
    rw [ha' c]
    have he : tripleDet p n c = -inner ℝ b c := by
      conv_lhs => rw [hcn]
      rw [tripleDet_add_right,tripleDet_smul_right,tripleDet_smul_right,tripleDet_self_right,
        tripleDet_swap_right p b n,hbase]
      ring
    rw [he]
    ring
  have hca : Real.cos α = inner ℝ a b := hcos a b ha hb
  have hcb : Real.cos β = inner ℝ b c := hcos b c hb hc
  have hda : tripleDet p a b = Real.sin α := orient_det_eq_sin_arccos hp ha hb hpa hpb hab.le
  have hdb : tripleDet p b c = Real.sin β := orient_det_eq_sin_arccos hp hb hc hpb hpc hbc.le
  have hjoin : tripleDet p a c = Real.sin α*Real.cos β+Real.cos α*Real.sin β := by
    rw [hformula,hca,hcb,← hda,← hdb]
    ring
  rw [hjoin,← Real.sin_add]
  have hh : 0 < α := by
    have hd := orient_det_eq_sin_arccos hp ha hb hpa hpb hab.le
    change tripleDet p a b = Real.sin α at hd
    by_contra! h
    have h0 : α = 0 := le_antisymm h (Real.arccos_nonneg _)
    rw [h0,Real.sin_zero] at hd
    exact hab.ne' hd
  exact Real.sin_pos_of_pos_of_lt_pi (add_pos_of_pos_of_nonneg hh (Real.arccos_nonneg _)) hangle

private theorem consecutive_tangent_angle_gt_pi_div_three {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (u : LiftedVertex N) (e f : OutgoingContactDart P u) (hef : e ≠ f) :
    Real.pi/3 < Real.arccos (inner ℝ (contactTangent P e.val) (contactTangent P f.val)) := by
  let c := coherence P.val
  let angle := Real.arccos (inner ℝ (contactTangent P e.val) (contactTangent P f.val))
  have hc1 : c < 1 := P.property.coherence_lt_one
  have hplus : 0 < 1+c := by change 0 < 1+coherence P.val; linarith only [hc]
  have hsquare := mul_pos (sub_pos.mpr hc1) hplus
  have hden : 0 < 1-c^2 := by linarith only [hsquare]
  have hdif : e.val.snd ≠ f.val.snd := by
    intro h
    apply hef
    exact Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext (e.property.trans f.property.symm) h))
  have hpack := liftedPoint_inner_le_coherence P.property.1 hdif
  have hE : inner ℝ (liftedPoint P.val u) (liftedPoint P.val e.val.snd) = c := by
    simpa only [e.property] using e.val.adj.2
  have hF : inner ℝ (liftedPoint P.val u) (liftedPoint P.val f.val.snd) = c := by
    simpa only [f.property] using f.val.adj.2
  have hcos : Real.cos angle =
      (inner ℝ (liftedPoint P.val e.val.snd) (liftedPoint P.val f.val.snd)-c^2)/(1-c^2) := by
    unfold angle
    rw [← angle_eq_arccos_inner_of_norm_eq_one (norm_contactTangent P _) (norm_contactTangent P _)]
    simp only [contactTangent,InnerProductGeometry.angle_normalize_left,InnerProductGeometry.angle_normalize_right,
      contactTangentVector,e.property,f.property]
    exact cos_equal_contact_corner (norm_liftedPoint P.property.1 u) (norm_liftedPoint P.property.1 _)
      (norm_liftedPoint P.property.1 _) hE hF
  have hhalf : Real.cos angle < 1/2 := by
    rw [hcos]
    calc
      _ ≤ (c-c^2)/(1-c^2) := div_le_div_of_nonneg_right (sub_le_sub_right hpack _) hden.le
      _ = c/(1+c) := by field_simp; ring
      _ < 1/2 := (div_lt_iff₀ hplus).mpr (by linarith only [hc1])
  rw [← Real.cos_pi_div_three] at hhalf
  have h := Real.arccos_lt_arccos (Real.neg_one_le_cos angle) hhalf (Real.cos_le_one _)
  rw [Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _),
    Real.arccos_cos (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])] at h
  exact h

private theorem tripleDet_smul_mid (t : ℝ) (a b c : Space 3) :
    tripleDet a (t • b) c = t*tripleDet a b c := by
  rw [tripleDet_cyclic a (t • b) c,tripleDet_smul_left,← tripleDet_cyclic a b c]

/-- In the positive rotation of a degree-five star, the second successor
has a positive determinant with the original ray and the central lift. -/
theorem five_contact_rotation_second_step_det_pos {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (u : LiftedVertex N) [Fintype (OutgoingContactDart P u)]
    (w : Fin 5 ≃ OutgoingContactDart P u)
    (hw : ∀ i, ρ (w i).val = (w (finRotate 5 i)).val) :
    0 < tripleDet (liftedPoint P.val u) (liftedPoint P.val (w 0).val.snd)
      (liftedPoint P.val (w 2).val.snd) := by
  let T (i : Fin 5) := contactTangent P (w i).val
  let θ (i : Fin 5) := Real.arccos (inner ℝ (T i) (T (finRotate 5 i)))
  have hn : ∀ i : Fin 5, i ≠ finRotate 5 i := by decide +kernel
  have hgap (i : Fin 5) : Real.pi/3 < θ i :=
    consecutive_tangent_angle_gt_pi_div_three P hc u _ _ (w.injective.ne (hn i))
  have hs : u ∈ (liftedContactGraph P.val).support :=
    (SimpleGraph.mem_support _).mpr ⟨(w 0).val.snd,by simpa only [(w 0).property] using (w 0).val.adj⟩
  have hsum : ∑ i, θ i = 2*Real.pi := by
    have h := positive_contact_rotation_angle_sum P hc hstar ρ hρ u hs
    rw [← Equiv.sum_comp w] at h
    simpa only [θ,T,hw] using h
  have hexp : θ 0+θ 1+θ 2+θ 3+θ 4 = 2*Real.pi := by
    have h₁ : (0 : Fin 4).succ = (1 : Fin 5) := rfl
    have h₂ : (0 : Fin 3).succ.succ = (2 : Fin 5) := rfl
    have h₃ : (0 : Fin 2).succ.succ.succ = (3 : Fin 5) := rfl
    have h₄ : (0 : Fin 1).succ.succ.succ.succ = (4 : Fin 5) := rfl
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,h₁,h₂,h₃,h₄] at hsum
    linarith only [hsum]
  have hturn : θ 0+θ 1 < Real.pi := by linarith only [hexp,hgap 2,hgap 3,hgap 4]
  have hstep (i : Fin 5) : 0 < tripleDet (liftedPoint P.val u) (T i) (T (finRotate 5 i)) := by
    have h := ((hρ _ _).mp (hw i)).2.1
    simpa only [T,(w i).property] using h
  have hperp (i : Fin 5) : inner ℝ (liftedPoint P.val u) (T i) = 0 := by
    simpa only [T,(w i).property] using inner_contactTangent P (w i).val
  have hnorm (i : Fin 5) : ‖T i‖ = 1 := norm_contactTangent P (w i).val
  have hdet := tripleDet_pos_of_two_positive_tangent_turns (norm_liftedPoint P.property.1 u)
    (hnorm 0) (hnorm 1) (hnorm 2) (hperp 0) (hperp 1) (hperp 2) (hstep 0) (hstep 1) hturn
  let a := (w 0).val
  let b := (w 2).val
  have ha : 0 < ‖contactTangentVector P a‖ := norm_pos_iff.mpr (contactTangentVector_ne_zero P a)
  have hb : 0 < ‖contactTangentVector P b‖ := norm_pos_iff.mpr (contactTangentVector_ne_zero P b)
  change 0 < tripleDet (liftedPoint P.val u) (contactTangent P a) (contactTangent P b) at hdet
  rw [contactTangent,contactTangent,NormedSpace.normalize,NormedSpace.normalize,
    tripleDet_smul_mid,tripleDet_smul_right] at hdet
  have hv : 0 < tripleDet (liftedPoint P.val u) (contactTangentVector P a) (contactTangentVector P b) :=
    pos_of_mul_pos_right (pos_of_mul_pos_right hdet (inv_nonneg.mpr ha.le)) (inv_nonneg.mpr hb.le)
  simpa only [contactTangentVector,show a.fst = u from (w 0).property,show b.fst = u from (w 2).property,
    tripleDet_sub_middle,tripleDet_sub_right,tripleDet_smul_mid,tripleDet_smul_right,
    tripleDet_self_left,tripleDet_same_first,mul_zero,sub_zero] using hv

end LinePackings
