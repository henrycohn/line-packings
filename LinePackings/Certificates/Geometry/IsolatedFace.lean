module

public import LinePackings.Certificates.Geometry.IsolatedFaceAngles
public import LinePackings.Geometry.Contact.ContactFaceBoundaryCycles
public import LinePackings.Geometry.Contact.ContactFaceSideMap
import LinePackings.Geometry.Contact.ContactFaceWordDirections
import LinePackings.Geometry.Contact.ContactFaceCornerWeights

/-! # An isolated line lies in a contact face with at least six sides -/

public section
namespace LinePackings
open InnerProductGeometry

private theorem det_tangent_projections (x u v : Space 3) :
    tripleDet x (u-inner ℝ x u • x) (v-inner ℝ x v • x) = tripleDet u v x := by
  rw [tripleDet_sub_right, tripleDet_smul_right, tripleDet_self_left, mul_zero, sub_zero,
    tripleDet_sub_middle, tripleDet_cyclic x (inner ℝ x u • x) v, tripleDet_smul_left,
    tripleDet_self_left, mul_zero, sub_zero, tripleDet_cyclic]

/-- Every point of the open face that is strictly farther than the contact
distance from all its boundary lines sees at least six edges. -/
theorem six_le_contactFace_ncard_of_strict_slack {N : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (hs : StrictContactStars P.val)
    (x : ContactFaceBase P) (z : UnitSphere (Space 3)) (hz : z ∈ contactFace P x)
    (hslack : ∀ u ∈ contactFaceVertices P x,
      |inner ℝ z.val (liftedPoint P.val u)| < coherence P.val) :
    6 ≤ (contactFaceVertices P x).ncard := by
  have hc0 : 0 < coherence P.val := lt_trans (by norm_num) hc
  obtain ⟨_,p,_,hn,_,hcard,v,_,hinj,hrange,_,hedge,hfront,_⟩ :=
    exists_contactFace_boundary_cycle P hc0 hs x
  let : NeZero p.length := ⟨by omega⟩
  let σ := finRotate p.length
  let d (i : Fin p.length) : ContactDart P := ⟨(v i,v (σ i)),hedge i⟩
  let w (i : Fin p.length) := liftedPoint P.val (v i)
  let proj (i : Fin p.length) : sphereTangentPlane z :=
    ⟨w i - inner ℝ z.val (w i) • z.val,
      (mem_sphereTangentPlane z _).mpr (inner_tangentProjection (unitSphere_norm z))⟩
  have hclose i : |inner ℝ z.val (w i)| < coherence P.val := hslack _ (hrange ▸ Set.mem_range_self i)
  have hw i : ‖w i‖ = 1 := norm_liftedPoint P.property.1 _
  have hne i : proj i ≠ 0 := by
    intro h
    have ha := abs_lt.mp ((hclose i).trans P.property.coherence_lt_one)
    exact tangentProjection_ne_zero (unitSphere_norm z) (hw i) ha.1 ha.2 (congrArg Subtype.val h)
  have hArc i : sphereContactArc P (d i) ⊆ frontier (contactFace P x) := by
    intro y hy
    rw [hfront]
    exact Set.mem_iUnion.mpr ⟨i,hy⟩
  obtain ⟨ρ,_,hρ,_,_⟩ := exists_positive_contact_rotation P hc0 hs
  obtain ⟨L,hL,_,hneg,_,_,_,_,_⟩ := exists_contactFace_side_map P hc0 hs
  have hd i : tripleDet z.val (proj i).val (proj (σ i)).val =
      tripleDet (w i) (w (σ i)) z.val := det_tangent_projections ..
  have hsum : 2*Real.pi ≤ ∑ i, angle (proj i) (proj (σ i)) := by
    apply two_pi_le_tangent_turns σ z proj hne
    rcases contactFace_word_direction_dichotomy P hc0 hs ρ hρ L hL x hn d
      (fun _ => rfl) hinj hArc with ⟨hdir,_⟩ | ⟨hdir,_⟩
    · exact Or.inl fun i => (hd i) ▸ ((hL _ _).mp (hdir i)).2.2 z hz
    · exact Or.inr fun i => (hd i) ▸ hneg (d i) z ((hdir i).symm ▸ hz)
  have hangle i : angle (proj i) (proj (σ i)) < 2*Real.pi/5 := by
    exact (isolated_contact_edge_angle_lt (unitSphere_norm z) (hw i) (hw (σ i))
      hc0 (hedge i).2 (hclose i) (hclose (σ i))).trans (contact_triangle_angle_lt_two_pi_div_five hc)
  have hu := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hangle i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  by_contra! h
  have hlen : (p.length : ℝ) ≤ 5 := by exact_mod_cast (show p.length ≤ 5 by omega)
  have hbound := mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 2*Real.pi/5)
  linarith only [hsum, hu, hbound]

/-- The isolated-point exclusion for an actual packing. Taking an antipodal
representative also gives strict slack at the negative of each boundary point. -/
theorem six_le_contactFace_ncard_of_isolated {N : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (hs : StrictContactStars P.val)
    (x : ContactFaceBase P) (u : LiftedVertex N)
    (hu : (liftedContactGraph P.val).IsIsolated u)
    (hux : liftedSpherePoint P u ∈ contactFace P x) : 6 ≤ (contactFaceVertices P x).ncard := by
  apply six_le_contactFace_ncard_of_strict_slack P hc hs x _ hux
  intro v hv
  have htrace := frontier_contactFace_subset_trace P x ((mem_contactFaceVertices P x v).mp hv)
  have hsupp := (liftedSpherePoint_mem_trace_iff P v).mp htrace
  have hanti : liftedAntipode v ∈ (liftedContactGraph P.val).support := by
    obtain ⟨w,hw⟩ := (SimpleGraph.mem_support _).mp hsupp
    exact ((liftedContactGraph_antipodal_iff P.val v w).mpr hw).mem_support_left
  have bound (v' : LiftedVertex N) (hv' : v' ∈ (liftedContactGraph P.val).support) :
      inner ℝ (liftedPoint P.val u) (liftedPoint P.val v') < coherence P.val := by
    have hne : u ≠ v' := fun h => (SimpleGraph.notMem_support_iff_isIsolated _).mpr hu (h ▸ hv')
    exact (liftedPoint_inner_le_coherence P.property.1 hne).lt_of_ne fun he => hu v' ⟨hne,he⟩
  have hlo := bound _ hanti
  rw [liftedPoint_antipode,inner_neg_right] at hlo
  change |inner ℝ (liftedPoint P.val u) (liftedPoint P.val v)| < coherence P.val
  exact abs_lt.mpr ⟨by linarith only [hlo], bound _ hsupp⟩

end LinePackings
