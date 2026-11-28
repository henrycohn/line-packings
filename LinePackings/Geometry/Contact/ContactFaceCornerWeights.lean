module

public import LinePackings.Geometry.Contact.ContactFaceWordCorners
public import LinePackings.Census.EightCatalogue
import LinePackings.Geometry.LiftedQuadrilateralAngles
import LinePackings.DimensionThree.Eleven.PentagonTrigonometry
import LinePackings.Geometry.Spherical.SphericalAngularLengths
import LinePackings.Geometry.Contact.ContactFaceBoundaryCycles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict angle bounds at the corners of actual contact faces -/

public section

namespace LinePackings

open InnerProductGeometry

theorem contact_triangle_angle_lt_two_pi_div_five {c : ℝ} (hc : 1/2 < c) :
    Real.arccos (c/(1+c)) < 2*Real.pi/5 := by
  have hden : 0 < 1+c := by linarith only [hc]
  have hthird : (1:ℝ)/3 < c/(1+c) := (lt_div_iff₀ hden).mpr (by linarith only [hc])
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hslt : Real.sqrt 5 < 7/3 := by
    by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.sqrt 5 + 7/3 by linarith only [h])
    linarith only [hs,hmul]
  have hcos : Real.cos (2*Real.pi/5) < c/(1+c) := by
    rw [cos_two_pi_div_five]
    linarith only [hthird,hslt]
  have h := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos
    ((div_le_iff₀ hden).mpr (by linarith))
  rw [Real.arccos_cos (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])] at h
  exact h

private theorem lifted_triangle_corner_eq {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (u a b : LiftedVertex N)
    (hua : (liftedContactGraph P.val).Adj u a) (hub : (liftedContactGraph P.val).Adj u b)
    (hab : (liftedContactGraph P.val).Adj a b) :
    angle (liftedPoint P.val a-coherence P.val • liftedPoint P.val u)
      (liftedPoint P.val b-coherence P.val • liftedPoint P.val u) =
      Real.arccos (coherence P.val/(1+coherence P.val)) := by
  let c := coherence P.val
  change 0 < c at hc
  have hc1 : c < 1 := P.property.coherence_lt_one
  have h := cos_equal_contact_corner (norm_liftedPoint P.property.1 u)
    (norm_liftedPoint P.property.1 a) (norm_liftedPoint P.property.1 b) hua.2 hub.2
  rw [hab.2] at h
  have hfrac : (c-c^2)/(1-c^2) = c/(1+c) := by
    have hpositive := mul_pos (sub_pos.mpr hc1) (show 0 < 1+c by linarith only [hc])
    have hnonzero : 1-c^2 ≠ 0 := by linarith only [hpositive]
    field_simp
    ring
  have ha := congrArg Real.arccos h
  rw [Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _),hfrac] at ha
  exact ha

private theorem cyclic_contact_corner_lt_weight {N n : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (v : Fin n → LiftedVertex N) (hinj : Function.Injective v)
    (hstep : ∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate n i))) (i : Fin n)
    (hlt : angle (liftedPoint P.val (v ((finRotate n).symm i))-coherence P.val • liftedPoint P.val (v i))
      (liftedPoint P.val (v (finRotate n i))-coherence P.val • liftedPoint P.val (v i)) < Real.pi) :
    angle (liftedPoint P.val (v ((finRotate n).symm i))-coherence P.val • liftedPoint P.val (v i))
      (liftedPoint P.val (v (finRotate n i))-coherence P.val • liftedPoint P.val (v i)) <
      (Census.faceCornerWeight n : ℝ) * Real.pi/5 := by
  have hc0 : 0 < coherence P.val := by linarith only [hc]
  have hprev := hstep ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at hprev
  have hα := contact_triangle_angle_lt_two_pi_div_five hc
  by_cases hthree : n = 3
  · subst n
    have htwo : ∀ j : Fin 3, finRotate 3 (finRotate 3 j) = (finRotate 3).symm j := by decide +kernel
    have hthird := hstep (finRotate 3 i)
    rw [htwo] at hthird
    rw [lifted_triangle_corner_eq P hc0 _ _ _ hprev.symm (hstep i) hthird.symm]
    simpa only [Census.faceCornerWeight,ite_true,Nat.cast_ofNat] using hα
  by_cases hfour : n = 4
  · subst n
    have hcycle : ∀ j : Fin 4,
        finRotate 4 (finRotate 4 (finRotate 4 j)) = (finRotate 4).symm j := by decide +kernel
    have hdiff : ∀ j : Fin 4, j ≠ finRotate 4 (finRotate 4 j) ∧
        finRotate 4 j ≠ (finRotate 4).symm j := by decide +kernel
    have hthird := hstep (finRotate 4 (finRotate 4 i))
    rw [hcycle] at hthird
    have hcorner := lifted_contact_quadrilateral_corner_le_twice_triangle P hc0 _ _ _ _
      (hstep i) (hstep (finRotate 4 i)) hthird hprev
      (hinj.ne (hdiff i).1) (hinj.ne (hdiff i).2)
    rw [angle_comm] at hcorner
    change _ < (4:ℝ)*Real.pi/5
    linarith only [hα,hcorner]
  · rw [Census.faceCornerWeight,ite_eq_right hthree,ite_eq_right hfour]
    simpa only [Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (5:ℝ) ≠ 0)] using hlt

/-- The positive rotation corner at the tail of a dart satisfies the weight
bound for the face on its positive side. -/
theorem contactFace_corner_angle_lt_weight {N : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (x : ContactFaceBase P) (e : ContactDart P) (he : L e = contactFace P x) :
    Real.arccos (inner ℝ (contactTangent P e) (contactTangent P (ρ e))) <
      (Census.faceCornerWeight (contactFaceVertices P x).ncard : ℝ) * Real.pi/5 := by
  have hc0 : 0 < coherence P.val := by linarith only [hc]
  have hu : e.fst ∈ contactFaceVertices P x :=
    ((hL e _).mp he).2.1 (fst_mem_sphereContactArc P e)
  obtain ⟨a,b,hab,hsucc,_,_,hsmall,hArcA,hArcB,hLa,_,_⟩ :=
    exists_contactFace_rotation_corner P hc0 hstar ρ hρ L hL x e.fst hu
  obtain ⟨f,_,hunique⟩ := existsUnique_positive_face_dart_at_vertex P hc0 hstar L hL x e.fst hu
  have hae : a.val = e := (hunique a.val ⟨a.property,hLa⟩).trans (hunique e ⟨rfl,he⟩).symm
  have hbe : b.val = ρ e := hsucc.symm.trans (congrArg ρ hae)
  have hangle : Real.arccos (inner ℝ (contactTangent P e) (contactTangent P (ρ e))) =
      angle (liftedPoint P.val a.val.snd-coherence P.val • liftedPoint P.val e.fst)
        (liftedPoint P.val b.val.snd-coherence P.val • liftedPoint P.val e.fst) := by
    calc
      _ = angle (contactTangent P a.val) (contactTangent P b.val) := by
        rw [hae,hbe,angle_eq_arccos_inner_of_norm_eq_one (norm_contactTangent P _) (norm_contactTangent P _)]
      _ = _ := by
        simp only [contactTangent,angle_normalize_left,angle_normalize_right,
          contactTangentVector,a.property,b.property]
  have haa : a.val.snd ∈ contactFaceVertices P x := hArcA (snd_mem_sphereContactArc P a.val)
  have hbb : b.val.snd ∈ contactFaceVertices P x := hArcB (snd_mem_sphereContactArc P b.val)
  have hne : a.val.snd ≠ b.val.snd := by
    intro h
    apply hab
    exact Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext (a.property.trans b.property.symm) h))
  obtain ⟨u,p,_,hlen,_,hcard,v,_,hinj,hrange,_,hstep,_,hlookup⟩ :=
    exists_contactFace_boundary_cycle P hc0 hstar x
  have hadjA : (liftedContactGraph P.val).Adj e.fst a.val.snd := by
    simpa only [a.property] using a.val.adj
  have hadjB : (liftedContactGraph P.val).Adj e.fst b.val.snd := by
    simpa only [b.property] using b.val.adj
  have hcorner := (contactFace_word_corner_iff P x hlen v hinj hrange hstep hlookup
    e.fst a.val.snd b.val.snd).mpr ⟨hu,haa,hbb,hadjA,hadjB,hne⟩
  have hlt : Real.arccos (inner ℝ (contactTangent P e) (contactTangent P (ρ e))) < Real.pi := by
    change Real.arccos (inner ℝ (contactTangent P a.val) (contactTangent P b.val)) < Real.pi at hsmall
    simpa only [hbe,hae] using hsmall
  rw [hangle] at hlt ⊢
  rw [← hcard]
  rcases hcorner with hleft | hright
  · obtain ⟨i,hi,ha,hb⟩ := (Census.mem_cyclicCorners_ofFn v _ _ _).mp hleft
    have h := cyclic_contact_corner_lt_weight P hc v hinj hstep i (by simpa only [hi,ha,hb] using hlt)
    simpa only [hi,ha,hb] using h
  · obtain ⟨i,hi,hb,ha⟩ := (Census.mem_cyclicCorners_ofFn v _ _ _).mp hright
    have h := cyclic_contact_corner_lt_weight P hc v hinj hstep i
      (by simpa only [hi,ha,hb,angle_comm] using hlt)
    simpa only [hi,ha,hb,angle_comm] using h

end LinePackings
