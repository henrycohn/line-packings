module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryCycles
public import LinePackings.Geometry.Spherical.SphericalAngularLengths
public import LinePackings.DimensionThree.Eight.RootBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Angular lengths of the original contact-face boundaries

Every edge of the complete actual face cycle has angle `arccos (coherence P)`.
For a packing competitive with the prescribed eight-line root, eight such
edges already have total length strictly greater than `2π`. The upper bound
for a convex spherical boundary is a separate remaining proof obligation.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem cyclicAngularLength_lifted_contact_cycle (P : LinePacking 3 N)
    {n : ℕ} (v : Fin n → LiftedVertex N)
    (hcontact : ∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate n i))) :
    cyclicAngularLength (fun i => liftedPoint P.val (v i)) =
      n * Real.arccos (coherence P.val) := by
  exact cyclicAngularLength_eq_card_mul_arccos _
    (fun _ => norm_liftedPoint P.property.1 _) (fun i => (hcontact i).2)

theorem exists_contactFace_boundary_cycle_with_angular_length (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    ∃ u : contactFaceVertices P x, ∃ p : (contactFaceBoundaryGraph P x).Walk u u,
      p.IsCycle ∧ 3 ≤ p.length ∧ p.length ≤ N ∧ p.length = (contactFaceVertices P x).ncard ∧
      ∃ v : Fin p.length → LiftedVertex N,
        (∀ i, v i = (p.getVert i.val).val) ∧ Function.Injective v ∧
        Set.range v = contactFaceVertices P x ∧ Function.Injective (fun i => (v i).1) ∧
        (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
        frontier (contactFace P x) = ⋃ i,
          {z : UnitSphere (Space 3) | z.val ∈ sphericalSegment (liftedPoint P.val (v i))
            (liftedPoint P.val (v (finRotate p.length i)))} ∧
        (∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
          (liftedContactGraph P.val).Adj a b ↔ ∃ i,
            (v i = a ∧ v (finRotate p.length i) = b) ∨
              (v i = b ∧ v (finRotate p.length i) = a)) ∧
        cyclicAngularLength (fun i => liftedPoint P.val (v i)) =
          (contactFaceVertices P x).ncard * Real.arccos (coherence P.val) := by
  obtain ⟨u, p, hp, hthree, hN, hcard, v, hget, hinj, hrange, hproj, hstep, hfront, hlookup⟩ :=
    exists_contactFace_boundary_cycle P hc hstar x
  refine ⟨u, p, hp, hthree, hN, hcard, v, hget, hinj, hrange, hproj,
    hstep, hfront, hlookup, ?_⟩
  rw [cyclicAngularLength_lifted_contact_cycle P v hstep, hcard]

theorem pi_div_four_lt_arccos_of_le_root8 {c t : ℝ} (hc : IsRoot8 c) (ht : t ≤ c) :
    Real.pi / 4 < Real.arccos t := by
  have hcsmall : c < (2 / 3 : ℝ) := by
    linarith only [(root8_narrow hc).2]
  have hsqrt : (2 / 3 : ℝ) < Real.sqrt 2 / 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith only [hs, hn]
  exact lt_of_not_ge fun h =>
    (not_le_of_gt (ht.trans_lt (hcsmall.trans hsqrt))) (Real.arccos_le_pi_div_four.mp h)

theorem two_pi_lt_contactFace_card_mul_arccos_of_eight_le (P : LinePacking 3 N)
    {c : ℝ} (hc : IsRoot8 c) (hcompetitive : coherence P.val ≤ c)
    (x : ContactFaceBase P) (hcard : 8 ≤ (contactFaceVertices P x).ncard) :
    2 * Real.pi < (contactFaceVertices P x).ncard * Real.arccos (coherence P.val) := by
  have hangle := pi_div_four_lt_arccos_of_le_root8 hc hcompetitive
  have hcard' : (8 : ℝ) ≤ (contactFaceVertices P x).ncard := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcard' (Real.arccos_nonneg (coherence P.val))
  linarith only [hangle, hmul]

end LinePackings
