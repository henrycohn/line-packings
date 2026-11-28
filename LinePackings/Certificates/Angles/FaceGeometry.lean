module

public import LinePackings.Certificates.Angles.PackedCorners
public import LinePackings.Certificates.Angles.Geometry
public import LinePackings.Certificates.Angles.Rhombus

/-! # Recovering corner angles from the complete signed contact graph -/

@[expose] public section
namespace LinePackings.Certificates.PackedCorners
open Census InnerProductGeometry Real

noncomputable def point {N : ℕ} (X : Configuration 3 N) (a : Fin (2*N)) : Space 3 :=
  liftedPoint X (decodeRotationVertex a)

structure Realization {N : ℕ} (X : Configuration 3 N) (c : ℝ) (e : CatalogueRotation N) : Prop where
  packing : IsLinePacking X
  coherence_eq : coherence X = c
  contacts : ∀ a b, e.LiftedContact a b ↔ a ≠ b ∧ inner ℝ (point X a) (point X b) = c

theorem realization_of_match {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry s.walk.length s.leaf.state) (hc : 0 < coherence s.packing.val) :
    Realization (s.inRotation w) (coherence s.packing.val) entry := by
  obtain ⟨hx,heq,_⟩ := s.rotation_facts hm
  refine ⟨hx, heq, ?_⟩
  intro a b
  let v := s.leaf.rotationLift w ∘ decodeRotationVertex
  have hinj : Function.Injective v := (s.leaf.rotationLift_injective w).comp (decodeRotationVertex_injective N)
  have he := s.leaf.rotationLift_adj_iff hc hm (decodeRotationVertex a) (decodeRotationVertex b)
  change (v a ≠ v b ∧ inner ℝ (liftedPoint s.packing.val (v a)) (liftedPoint s.packing.val (v b)) =
    coherence s.packing.val) ↔ _ at he
  have hpt j : liftedPoint s.packing.val (v j) = point (s.inRotation w) j :=
    s.leaf.liftedPoint_rotationLift w (decodeRotationVertex j)
  rw [hpt a,hpt b] at he
  exact he.symm.trans (and_congr (show v a ≠ v b ↔ a ≠ b from
    ⟨fun h e => h (congrArg v e), fun h => hinj.ne h⟩) Iff.rfl)

namespace Realization
variable {N : ℕ} {X : Configuration 3 N} {c : ℝ} {e : CatalogueRotation N}

theorem norm_point (H : Realization X c e) (a : Fin (2*N)) : ‖point X a‖ = 1 :=
  norm_liftedPoint H.packing.1 _

theorem injective (H : Realization X c e) : Function.Injective (point X) :=
  (liftedPoint_injective H.packing).comp (decodeRotationVertex_injective N)

theorem noncontact (H : Realization X c e) {a b : Fin (2*N)} (hne : a ≠ b)
    (h : ¬ e.LiftedContact a b) : inner ℝ (point X a) (point X b) < c := by
  apply lt_of_le_of_ne
  · exact (liftedPoint_inner_le_coherence H.packing.1 ((decodeRotationVertex_injective N).ne hne)).trans_eq
      H.coherence_eq
  · exact fun he => h ((H.contacts a b).mpr ⟨hne,he⟩)

end Realization

def Corner.valid {N : ℕ} (e : CatalogueRotation N) (z : Corner N) : Prop :=
  e.LiftedContact z.center z.left ∧ e.LiftedContact z.center z.right

instance {N : ℕ} (e : CatalogueRotation N) (z : Corner N) : Decidable (z.valid e) := by
  unfold Corner.valid
  infer_instance

noncomputable def Corner.radians {N : ℕ} (z : Corner N) (X : Configuration 3 N) (c : ℝ) : ℝ :=
  rotationCornerAngle X c z.center z.left z.right

theorem Corner.cos_radians {N : ℕ} {X : Configuration 3 N} {c : ℝ}
    {e : CatalogueRotation N} (H : Realization X c e) {z : Corner N} (hz : z.valid e) :
    cos (z.radians X c) = (inner ℝ (point X z.left) (point X z.right)-c^2)/(1-c^2) :=
  cos_equal_contact_corner (H.norm_point z.center) (H.norm_point z.left) (H.norm_point z.right)
    ((H.contacts ..).mp hz.1).2 ((H.contacts ..).mp hz.2).2

private theorem corner_cos_bound {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    (c-c^2)/(1-c^2) = c/(1+c) := by
  have hd : 0 < 1+c := add_pos_of_pos_of_nonneg zero_lt_one hc
  have he : 0 < 1-c^2 := by nlinarith only [mul_pos (sub_pos.mpr hc1) hd]
  field_simp [hd.ne',he.ne']
  ring

theorem Corner.triangle {N : ℕ} {X : Configuration 3 N} {c : ℝ} {e : CatalogueRotation N}
    (H : Realization X c e) {z : Corner N} (hz : z.valid e) (h : e.LiftedContact z.left z.right) :
    z.angle X c = LinePackings.Certificates.Angles.triangleFraction c := by
  have hc0 : 0 ≤ c := (coherence_nonneg X).trans_eq H.coherence_eq
  have hc1 : c < 1 := H.coherence_eq ▸ H.packing.coherence_lt_one
  have hx := Corner.cos_radians H hz
  rw [((H.contacts ..).mp h).2, corner_cos_bound hc0 hc1] at hx
  exact congrArg (· / π) ((arccos_eq_of_eq_cos (angle_nonneg _ _) (angle_le_pi _ _) hx.symm).symm)

theorem Corner.triangle_lt {N : ℕ} {X : Configuration 3 N} {c : ℝ} {e : CatalogueRotation N}
    (H : Realization X c e) {z : Corner N} (hz : z.valid e) (hne : z.left ≠ z.right)
    (h : ¬ e.LiftedContact z.left z.right) : LinePackings.Certificates.Angles.triangleFraction c < z.angle X c := by
  have hc0 : 0 ≤ c := (coherence_nonneg X).trans_eq H.coherence_eq
  have hc1 : c < 1 := H.coherence_eq ▸ H.packing.coherence_lt_one
  have hd : 0 < 1+c := add_pos_of_pos_of_nonneg zero_lt_one hc0
  have he : 0 < 1-c^2 := by nlinarith only [mul_pos (sub_pos.mpr hc1) hd]
  have hcos : cos (z.radians X c) < c/(1+c) := by
    rw [Corner.cos_radians H hz, ← corner_cos_bound hc0 hc1]
    exact (div_lt_div_iff_of_pos_right he).mpr (sub_lt_sub_right (H.noncontact hne h) _)
  have hx := arccos_lt_arccos (neg_one_le_cos _) hcos ((div_le_one hd).mpr (by linarith))
  rw [arccos_cos (x := z.radians X c) (angle_nonneg _ _) (angle_le_pi _ _)] at hx
  exact (div_lt_div_iff_of_pos_right pi_pos).mpr hx

/-- Flipping both signs or exchanging the two arguments preserves a Gram entry. -/
def samePair {N : ℕ} (a b u v : Fin (2*N)) : Prop :=
  (a = u ∧ b = v) ∨ (a = v ∧ b = u) ∨
  (decodeRotationVertex a = liftedAntipode (decodeRotationVertex u) ∧
   decodeRotationVertex b = liftedAntipode (decodeRotationVertex v)) ∨
  (decodeRotationVertex a = liftedAntipode (decodeRotationVertex v) ∧
   decodeRotationVertex b = liftedAntipode (decodeRotationVertex u))

instance {N : ℕ} (a b u v : Fin (2*N)) : Decidable (samePair a b u v) := by unfold samePair; infer_instance

theorem inner_of_samePair {N : ℕ} (X : Configuration 3 N) {a b u v : Fin (2*N)}
    (h : samePair a b u v) : inner ℝ (point X a) (point X b) = inner ℝ (point X u) (point X v) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rfl
  · exact real_inner_comm ..
  · simp only [point, ha, hb, liftedPoint_antipode, inner_neg_neg]
  · simp only [point, ha, hb, liftedPoint_antipode, inner_neg_neg]
    exact real_inner_comm ..

end LinePackings.Certificates.PackedCorners
