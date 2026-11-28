module

public import LinePackings.Geometry.Spherical.SphericalPolygonPerimeter
public import LinePackings.Geometry.Contact.ContactFaceAngularLengths
public import LinePackings.Geometry.Contact.ContactFaceWordDirections
import LinePackings.Geometry.Contact.ContactFaceSideMap
import LinePackings.Geometry.Contact.ContactFaceConeGeometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! # The perimeter bound for the actual faces of a strict contact packing -/

public section

namespace LinePackings

open InnerProductGeometry

theorem contactFace_perimeter_lt_two_pi {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val) (x : ContactFaceBase P) :
    ((contactFaceVertices P x).ncard : ℝ) * Real.arccos (coherence P.val) < 2*Real.pi := by
  obtain ⟨_,p,_,hn,_,hcard,v,_,hinj,_,_,hstep,hfront,_⟩ := exists_contactFace_boundary_cycle P hc hs x
  let σ := finRotate p.length
  let d (i : Fin p.length) : ContactDart P := ⟨(v i,v (σ i)),hstep i⟩
  let w := liftedPoint P.val ∘ v
  have hd (i : Fin p.length) : (d i).snd = (d (σ i)).fst := rfl
  have harc (i : Fin p.length) : sphereContactArc P (d i) ⊆ frontier (contactFace P x) := by
    intro z hz
    rw [hfront]
    exact Set.mem_iUnion.mpr ⟨i,hz⟩
  have hver i : liftedSpherePoint P (v i) ∈ closure (contactFace P x) :=
    frontier_subset_closure (harc i (fst_mem_sphereContactArc P (d i)))
  obtain ⟨a,ha⟩ := exists_hemisphere_closure_contactFace P hc hs x
  have hheight i : 0 < inner ℝ a.val (w i) := ha _ (hver i)
  have hw i : ‖w i‖ = 1 := norm_liftedPoint P.property.1 _
  have hwinj : Function.Injective w := (liftedPoint_injective P.property).comp hinj
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation P hc hs
  obtain ⟨L,hL,hpos,_,hneg,_,_,_,_⟩ := exists_contactFace_side_map P hc hs
  have dir := contactFace_word_direction_dichotomy P hc hs ρ hρ L hL x hn d hd hinj harc
  have corners i : tripleDet (w i) (w (σ i)) (w (σ (σ i))) ≠ 0 := by
    exact contactFace_word_turn_ne_zero P d hd ρ (fun e f h => ((hρ e f).mp h).2.1)
      (fun j => dir.elim (fun h => Or.inl (h.2 j)) (fun h => Or.inr (h.2 j))) i
  have hlen := cyclicAngularLength_lifted_contact_cycle P v hstep
  rw [← hcard, ← hlen]
  change ∑ i, angle (w i) (w (σ i)) < _
  rcases dir with ⟨hdir,_⟩ | ⟨hdir,_⟩
  · apply spherical_polygon_perimeter_lt σ a w hw hheight hwinj corners
    intro i j
    have hm : liftedSpherePoint P (v j) ∈ closure (L (d i)) := by rw [hdir i]; exact hver j
    exact hpos (d i) (liftedSpherePoint P (v j)) hm
  · have h := spherical_polygon_perimeter_lt σ (unitSphereAntipode a) (fun i => -w i)
      (fun i => (norm_neg _).trans (hw i))
      (fun i => by simpa only [unitSphereAntipode_val,inner_neg_left,inner_neg_right,neg_neg] using hheight i)
      (fun i j hh => hwinj (neg_inj.mp hh))
      (fun i => by rw [tripleDet_neg]; exact neg_ne_zero.mpr (corners i))
      (fun i j => by
        have hm : liftedSpherePoint P (v j) ∈ closure (L (d i).symm) := by rw [hdir i]; exact hver j
        rw [tripleDet_neg]
        exact neg_nonneg.mpr (hneg (d i) (liftedSpherePoint P (v j)) hm))
    simpa only [angle_neg_neg] using h

theorem contactFace_perimeter_le_two_pi {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val) (x : ContactFaceBase P) :
    ((contactFaceVertices P x).ncard : ℝ) * Real.arccos (coherence P.val) ≤ 2*Real.pi :=
  (contactFace_perimeter_lt_two_pi P hc hs x).le

private theorem contactFace_ncard_lt_of_angle {N k : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    (hangle : 2*Real.pi ≤ k*Real.arccos (coherence P.val)) (x : ContactFaceBase P) :
    (contactFaceVertices P x).ncard < k := by
  by_contra! hn
  have h : (k : ℝ) ≤ (contactFaceVertices P x).ncard := by exact_mod_cast hn
  exact (contactFace_perimeter_lt_two_pi P hc hs x).not_ge
    (hangle.trans (mul_le_mul_of_nonneg_right h (Real.arccos_nonneg _)))

/-- The equality endpoint occurs in the negative four-cycle filter for eleven lines. -/
theorem contactFace_ncard_le_seven_of_le {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    (hupper : coherence P.val ≤ Real.sqrt 2 / 2) (x : ContactFaceBase P) :
    (contactFaceVertices P x).ncard ≤ 7 := by
  have hangle := Real.arccos_le_arccos hupper
  rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hangle
  apply Nat.le_of_lt_succ (contactFace_ncard_lt_of_angle (k := 8) P hc hs ?_ x)
  norm_num only [Nat.cast_ofNat]
  linarith only [hangle]

theorem contactFace_ncard_le_seven {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    (hupper : coherence P.val < Real.sqrt 2 / 2) (x : ContactFaceBase P) :
    (contactFaceVertices P x).ncard ≤ 7 :=
  contactFace_ncard_le_seven_of_le P hc hs hupper.le x

/-- Nine edges at coherence at most 3/4 would wrap farther than a great circle. -/
theorem contactFace_ncard_le_eight {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    (hupper : coherence P.val ≤ 3 / 4) (x : ContactFaceBase P) :
    (contactFaceVertices P x).ncard ≤ 8 := by
  have hπ : 2 * Real.pi / 9 ≤ 7 / 10 := by linarith only [Real.pi_lt_d2]
  have hsq := (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 7/10)).mpr hπ
  have hcos : 3 / 4 ≤ Real.cos (2 * Real.pi / 9) := by
    linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / 9)]
  have hangle := Real.arccos_le_arccos (hupper.trans hcos)
  rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hangle
  apply Nat.le_of_lt_succ (contactFace_ncard_lt_of_angle (k := 9) P hc hs ?_ x)
  norm_num only [Nat.cast_ofNat]
  linarith only [hangle]

end LinePackings
