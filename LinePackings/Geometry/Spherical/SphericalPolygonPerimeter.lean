module

public import LinePackings.Geometry.Topology.PolygonTurningAngles
public import LinePackings.Geometry.Contact.ContactTangentDirections
public import LinePackings.Geometry.Circles.TwoCircleReconstruction
import Mathlib.Tactic.Module

/-! # Perimeter of an oriented convex polygon in an open hemisphere

Project to the height-one plane. The forward direction of each planar edge
is its endpoint at the horizon on the sphere. The angular triangle inequality
bounds the perimeter by the turns of these directions. The oriented inward
normals of the planar edges have the same turns.
-/

public section

namespace LinePackings

open InnerProductGeometry Matrix

private theorem horizon_inner (x y : Space 3) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply,Real.inner_apply,dotProduct]

private theorem horizon_cross_cross (a b c : Space 3) :
    spaceCross (spaceCross a b) c = inner ℝ a c • b - inner ℝ b c • a := by
  apply WithLp.ofLp_injective
  change (a.ofLp ⨯₃ b.ofLp) ⨯₃ c.ofLp = _ • b.ofLp - _ • a.ofLp
  rw [cross_cross_eq_smul_sub_smul, horizon_inner, horizon_inner]

private theorem horizon_cross_sub (a b c : Space 3) :
    spaceCross (a-b) c = spaceCross a c - spaceCross b c := by
  apply WithLp.ofLp_injective
  exact LinearMap.congr_fun (map_sub crossProduct a.ofLp b.ofLp) c.ofLp

private theorem horizon_cross_smul (r : ℝ) (a b : Space 3) :
    spaceCross (r • a) b = r • spaceCross a b := by
  apply WithLp.ofLp_injective
  exact LinearMap.congr_fun (map_smul crossProduct r a.ofLp) b.ofLp

private theorem horizon_angle {a : UnitSphere (Space 3)} (v w : sphereTangentPlane a) :
    angle (spaceCross v.val a.val) (spaceCross w.val a.val) = angle v w := by
  have h (p q : sphereTangentPlane a) :
      inner ℝ (spaceCross p.val a.val) (spaceCross q.val a.val) = inner ℝ p q := by
    rw [horizon_inner,spaceCross,spaceCross,WithLp.ofLp_toLp,WithLp.ofLp_toLp,cross_dot_cross]
    simp only [← horizon_inner,real_inner_self_eq_norm_sq,unitSphere_norm,one_pow,mul_one,
      (mem_sphereTangentPlane a q.val).mp q.property,mul_zero,sub_zero]
    rfl
  have hnorm (p : sphereTangentPlane a) : ‖spaceCross p.val a.val‖ = ‖p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using h p p
  rw [angle,angle,h,hnorm,hnorm]

private theorem normalize_pair_independent {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hli : ∀ t : ℝ, t • x ≠ y) :
    LinearIndependent ℝ ![NormedSpace.normalize x, NormedSpace.normalize y] := by
  apply (LinearIndependent.pair_iff' (fun h => hx ((NormedSpace.normalize_eq_zero_iff _).mp h))).mpr
  intro t he
  apply hli (‖y‖ * (t * ‖x‖⁻¹))
  have h := congrArg (fun z : ℂ => ‖y‖ • z) he
  simpa only [NormedSpace.normalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul] using h

private theorem angle_lt_angle_add_of_tripleDet {x y z : Space 3} (h : tripleDet x y z ≠ 0) :
    angle x z < angle x y + angle y z := by
  have hw : tripleDetForm z x y ≠ 0 := by rwa [tripleDetForm_apply, tripleDet_cyclic z x y]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hw (map_zero _)
  apply (angle_le_angle_add_angle x y z).lt_of_ne
  intro he
  rcases (angle_eq_angle_add_angle_iff hy).mp he with hπ | hspan
  · obtain ⟨_, r, _, rfl⟩ := angle_eq_pi_iff.mp hπ
    exact h (by rw [tripleDet_smul_right, tripleDet_self_left, mul_zero])
  · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hspan
    apply hw
    rw [← hab]
    simp only [NNReal.smul_def, map_add, map_smul, tripleDetForm_apply, tripleDet_self_right,
      tripleDet_self_left, smul_zero, add_zero]

/-- Strict corners in an open hemisphere make the spherical perimeter strictly smaller
than a great circle, including when a later side-length bound is attained. -/
theorem spherical_polygon_perimeter_lt {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (a : UnitSphere (Space 3)) (v : ι → Space 3) (hv : ∀ i, ‖v i‖ = 1)
    (height : ∀ i, 0 < inner ℝ a.val (v i)) (hinj : Function.Injective v)
    (hcorner : ∀ i, tripleDet (v i) (v (σ i)) (v (σ (σ i))) ≠ 0)
    (hside : ∀ i j, 0 ≤ tripleDet (v i) (v (σ i)) (v j)) :
    ∑ i, angle (v i) (v (σ i)) < 2*Real.pi := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using (mul_pos zero_lt_two Real.pi_pos)
  let t (i : ι) := (inner ℝ a.val (v i))⁻¹
  let z (i : ι) := t i • v i
  let d (i : ι) := z (σ i) - z i
  let q (i : ι) := spaceCross (z i) (z (σ i))
  have ht i : 0 < t i := inv_pos.mpr (height i)
  have hh i : inner ℝ a.val (z i) = 1 := by
    change inner ℝ a.val (t i • v i) = 1
    rw [real_inner_smul_right]
    exact inv_mul_cancel₀ (height i).ne'
  have ha : inner ℝ a.val a.val = 1 := by rw [real_inner_self_eq_norm_sq,unitSphere_norm,one_pow]
  let Z (i : ι) : sphereTangentPlane a := ⟨z i - a.val, (mem_sphereTangentPlane a _).mpr
    (by rw [inner_sub_right,hh,ha,sub_self])⟩
  let u (i : ι) : sphereTangentPlane a := ⟨q i - inner ℝ a.val (q i) • a.val,
    (mem_sphereTangentPlane a _).mpr (by rw [inner_sub_right,real_inner_smul_right,ha,mul_one,sub_self])⟩
  have hcross i : spaceCross (u i).val a.val = d i := by
    change spaceCross (q i - inner ℝ a.val (q i) • a.val) a.val = _
    rw [horizon_cross_sub,horizon_cross_smul]
    have hself : spaceCross a.val a.val = 0 := by
      apply WithLp.ofLp_injective
      exact cross_self _
    rw [hself,smul_zero,sub_zero]
    dsimp only [q,d]
    rw [horizon_cross_cross,real_inner_comm a.val (z i),real_inner_comm a.val (z (σ i)),hh,hh,one_smul,one_smul]
  have htr i j : tripleDet (z i) (z (σ i)) (z j) =
      t i * (t (σ i) * (t j * tripleDet (v i) (v (σ i)) (v j))) := by
    dsimp only [z]
    rw [tripleDet_smul_left, tripleDet_cyclic, tripleDet_smul_left,
      tripleDet_cyclic, tripleDet_smul_left, tripleDet_cyclic (v j) (v i) (v (σ i))]
  have hturn i : tripleDet (z i) (z (σ i)) (z (σ (σ i))) ≠ 0 := by
    rw [htr]
    exact mul_ne_zero (ht i).ne' (mul_ne_zero (ht _).ne' (mul_ne_zero (ht _).ne' (hcorner i)))
  have independent (i : ι) (c : ℝ) : c • u i ≠ u (σ i) := by
    intro he
    have h := congrArg (fun w : sphereTangentPlane a => spaceCross w.val a.val) he
    change spaceCross (c • (u i).val) a.val = spaceCross (u (σ i)).val a.val at h
    rw [horizon_cross_smul, hcross, hcross] at h
    have heq : z (σ (σ i)) = c • (z (σ i) - z i) + z (σ i) := (eq_add_of_sub_eq h.symm)
    apply hturn i
    rw [heq,tripleDet_add_right,tripleDet_smul_right,tripleDet_sub_right,
      tripleDet_self_right,tripleDet_self_left,sub_self,mul_zero,zero_add]
  have une i : u i ≠ 0 := by
    intro hz
    have h := independent (σ.symm i) 0
    apply h
    rw [zero_smul,σ.apply_symm_apply,hz]
  have hdet i j : inner ℝ (u i) (Z j-Z i) = tripleDet (z i) (z (σ i)) (z j) := by
    change inner ℝ (q i - inner ℝ a.val (q i) • a.val) ((z j-a.val)-(z i-a.val)) = _
    rw [show (z j-a.val)-(z i-a.val) = z j-z i by abel, inner_sub_left,
      real_inner_smul_left, inner_sub_right a.val, hh, hh, sub_self, mul_zero, sub_zero,
      inner_sub_right, real_inner_comm (z j) (q i), real_inner_comm (z i) (q i)]
    simp only [q, inner_spaceCross_eq_tripleDet, tripleDet_cyclic (z j),
      tripleDet_same_first,sub_zero]
  have zinj : Function.Injective Z := by
    intro i j he
    have hz : z i = z j := sub_left_inj.mp (congrArg Subtype.val he)
    have htij : t i = t j := by
      simpa only [z,norm_smul,Real.norm_eq_abs,abs_of_pos (ht _),hv,mul_one] using congrArg norm hz
    apply hinj
    change t i • v i = t j • v j at hz
    rw [htij] at hz
    exact (smul_right_injective _ (ht j).ne') hz
  obtain ⟨U⟩ := exists_sphereTangentPlane_complex_isometry a
  let P := fun i => NormedSpace.normalize (U (u i))
  have hU i : U (u i) ≠ 0 := fun h => une i (U.injective (h.trans (map_zero U).symm))
  have hline i : LinearIndependent ℝ ![P i,P (σ i)] :=
    normalize_pair_independent (hU i) (hU _) (fun c h =>
      independent i c (U.injective ((map_smul U c (u i)).trans h)))
  have hnorm i : ‖P i‖ = 1 := NormedSpace.norm_normalize (hU i)
  have hsides i j : inner ℝ (P i) (U (Z j)-U (Z i)) =
      ‖U (u i)‖⁻¹ * tripleDet (z i) (z (σ i)) (z j) := by
    simp only [P,NormedSpace.normalize,real_inner_smul_left,← map_sub,U.inner_map_map,hdet]
  have hsum := sum_angle_le_two_pi_of_supporting_normals σ (U ∘ Z) P (U.injective.comp zinj)
    hnorm hline (fun i j => by
      change 0 ≤ inner ℝ (P i) (U (Z j)-U (Z i))
      rw [hsides, htr]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonneg (ht _).le (mul_nonneg (ht _).le (mul_nonneg (ht _).le (hside i j)))))
    (fun i => by
      change inner ℝ (P i) (U (Z (σ i))-U (Z i)) = 0
      rw [hsides,tripleDet_self_right,mul_zero])
  have hhor i : v (σ i) ∈ sphericalSegment (v i) (d i) := by
    let a' := inner ℝ a.val (v (σ i))
    refine ⟨hv _,a'*t i,a',(mul_pos (height _) (ht i)).le,(height _).le,?_⟩
    dsimp only [d,z]
    rw [smul_sub,← smul_smul,smul_smul a' (t (σ i)),show a'*t (σ i) = 1 from
      mul_inv_cancel₀ (height _).ne',one_smul]
    abel
  have hstrict (i : ι) : tripleDet (v (σ i)) (d i) (d (σ i)) ≠ 0 := by
    have hd : tripleDet (z (σ i)) (d i) (d (σ i)) ≠ 0 := by
      dsimp only [d]
      rw [tripleDet_sub_middle, tripleDet_same_first, tripleDet_sub_right,
        tripleDet_self_left, sub_zero, zero_sub, tripleDet_swap_left, neg_neg]
      exact hturn i
    change tripleDet (t (σ i) • v (σ i)) (d i) (d (σ i)) ≠ 0 at hd
    rw [tripleDet_smul_left] at hd
    exact right_ne_zero_of_mul hd
  apply (sum_edge_angles_lt_horizon_turns σ v d hhor
    (fun i => angle_lt_angle_add_of_tripleDet (hstrict i))).trans_le
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [P,angle_normalize_left,angle_normalize_right]
  rw [← hcross,← hcross,horizon_angle]
  exact (U.toLinearIsometry.angle_map _ _).symm

theorem spherical_polygon_perimeter_le {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (a : UnitSphere (Space 3)) (v : ι → Space 3) (hv : ∀ i, ‖v i‖ = 1)
    (height : ∀ i, 0 < inner ℝ a.val (v i)) (hinj : Function.Injective v)
    (hcorner : ∀ i, tripleDet (v i) (v (σ i)) (v (σ (σ i))) ≠ 0)
    (hside : ∀ i j, 0 ≤ tripleDet (v i) (v (σ i)) (v j)) :
    ∑ i, angle (v i) (v (σ i)) ≤ 2*Real.pi :=
  (spherical_polygon_perimeter_lt σ a v hv height hinj hcorner hside).le

end LinePackings
