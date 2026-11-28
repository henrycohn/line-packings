module

public import LinePackings.Geometry.Contact.SimultaneousContactMotion
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A nonnegative equilibrium stress at a local minimizer

The convex hull of the contact gradients contains zero. Its nearest point
would otherwise give a single tangent direction decreasing every contact.
-/

@[expose] public section

namespace LinePackings

private theorem exists_equilibrium_weights {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : ι → E)
    (h : ∀ w : E, ∃ i, 0 ≤ inner ℝ w (g i)) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • g i = 0 := by
  classical
  let K := convexHull ℝ (Set.range g)
  have hconv : Convex ℝ K := convex_convexHull _ _
  have hmem (i : ι) : g i ∈ K := subset_convexHull _ _ (Set.mem_range_self i)
  have hk : IsCompact K := (Set.finite_range g).isCompact_convexHull ℝ
  have hzero : (0 : E) ∈ K := by
    by_contra hnot
    obtain ⟨z,hz,hnorm⟩ := exists_norm_eq_iInf_of_complete_convex
      ⟨_,hmem (Classical.choice ‹Nonempty ι›)⟩ hk.isComplete hconv (0 : E)
    have hz0 : z ≠ 0 := fun heq => hnot (heq ▸ hz)
    obtain ⟨i,hi⟩ := h (-z)
    have hp := (norm_eq_iInf_iff_real_inner_le_zero hconv hz).mp hnorm (g i) (hmem i)
    simp only [zero_sub,inner_sub_right,inner_neg_left,real_inner_self_eq_norm_sq] at hp
    have hzpos := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    rw [inner_neg_left] at hi
    linarith only [hp,hi,hzpos]
  change (0 : E) ∈ convexHull ℝ (Set.range g) at hzero
  rw [convexHull_range_eq_exists_affineCombination] at hzero
  obtain ⟨s,w,hw0,hw1,hsum⟩ := hzero
  rw [Finset.affineCombination_eq_linear_combination s g w hw1] at hsum
  let a (i : ι) := if i ∈ s then w i else 0
  refine ⟨a,fun i => by by_cases hi : i ∈ s <;> simp [a,hi,hw0],?_,?_⟩
  · simpa only [a,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] using hw1
  · simpa only [a,ite_smul,zero_smul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] using hsum

/-- The affine strict alternative for contact derivatives. The extra row
`(0,-1)` ensures that a homogeneous descent has positive last coordinate. -/
theorem exists_strict_affine_descent {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : ι → E) (q : ι → ℝ)
    (hstress : ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → (∃ i, 0 < a i) →
      (∑ i, a i • g i) = 0 → ∑ i, a i * q i < 0) :
    ∃ u : E, ∀ i, inner ℝ u (g i) + q i < 0 := by
  classical
  let rows : Option ι → WithLp 2 (E × ℝ)
    | none => WithLp.toLp 2 (0,-1)
    | some i => WithLp.toLp 2 (g i,q i)
  by_contra hno
  have hstop (w : WithLp 2 (E × ℝ)) : ∃ i, 0 ≤ inner ℝ w (rows i) := by
    by_contra! hneg
    let t := (WithLp.ofLp w).2
    let u := (WithLp.ofLp w).1
    have hlast := hneg none
    simp only [rows,WithLp.prod_inner_apply,inner_zero_right,Real.inner_apply,
      zero_add,mul_neg,mul_one] at hlast
    have ht : 0 < t := neg_lt_zero.mp hlast
    apply hno
    refine ⟨t⁻¹ • u,fun i => ?_⟩
    have hi := hneg (some i)
    simp only [rows,WithLp.prod_inner_apply,Real.inner_apply] at hi
    change inner ℝ u (g i) + t*q i < 0 at hi
    rw [real_inner_smul_left,← div_eq_inv_mul]
    have hi' : inner ℝ u (g i)/t < -q i := (div_lt_iff₀ ht).mpr (by linarith only [hi])
    linarith only [hi']
  obtain ⟨a,ha,hnorm,hsum⟩ := exists_equilibrium_weights rows hstop
  have hfirst := congrArg (WithLp.fstₗ 2 ℝ E ℝ) hsum
  rw [map_sum,map_zero] at hfirst
  simp only [map_smul,Fintype.sum_option] at hfirst
  change a none • (0:E) + ∑ i, a (some i) • g i = 0 at hfirst
  rw [smul_zero,zero_add] at hfirst
  have hsecond := congrArg (WithLp.sndₗ 2 ℝ E ℝ) hsum
  rw [map_sum,map_zero] at hsecond
  simp only [map_smul,Fintype.sum_option] at hsecond
  change a none * (-1) + ∑ i, a (some i) * q i = 0 at hsecond
  simp only [mul_neg,mul_one] at hsecond
  have hpositive : ∃ i, 0 < a (some i) := by
    by_contra! hn
    have hz (i : ι) : a (some i) = 0 := le_antisymm (hn i) (ha (some i))
    simp only [Fintype.sum_option,hz,Finset.sum_const_zero,add_zero] at hnorm
    simp only [hz,zero_mul,Finset.sum_const_zero,add_zero] at hsecond
    linarith only [hnorm,hsecond]
  have hlt := hstress (fun i => a (some i)) (fun i => ha (some i)) hpositive hfirst
  linarith only [hlt,hsecond,ha none]

/-- Gradient of half the squared inner product, projected to the unit sphere
at both endpoints. All other entries are zero. -/
noncomputable def contactPairGradient {d N : ℕ} (X : Configuration d N) (p : PackingPair N) :
    Configuration d N :=
  let a := inner ℝ (X p.val.1) (X p.val.2)
  Pi.single p.val.1 (a • (X p.val.2 - a • X p.val.1)) +
    Pi.single p.val.2 (a • (X p.val.1 - a • X p.val.2))

theorem gradient_inner_eq {d N : ℕ} (X W : Configuration d N) (p : PackingPair N) :
    let U : Configuration d N := fun i => W i - inner ℝ (X i) (W i) • X i
    inner ℝ (WithLp.toLp 2 W) (WithLp.toLp 2 (contactPairGradient X p)) =
      inner ℝ (X p.val.1) (X p.val.2) *
        (inner ℝ (U p.val.1) (X p.val.2) + inner ℝ (X p.val.1) (U p.val.2)) := by
  have hsingle (k : Fin N) (v : Space d) :
      ∑ l, inner ℝ (W l) ((Pi.single k v : Configuration d N) l) = inner ℝ (W k) v := by
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl,inner_zero_right]
    · simp only [Finset.mem_univ,not_true_eq_false,false_implies]
  dsimp only
  rw [PiLp.inner_apply]
  change (∑ k : Fin N, inner ℝ (W k) (contactPairGradient X p k)) = _
  simp only [contactPairGradient,Pi.add_apply,inner_add_right,Finset.sum_add_distrib,hsingle,
    real_inner_smul_right,real_inner_smul_left,inner_sub_right,inner_sub_left]
  simp only [real_inner_comm (W p.val.1) (X p.val.1),real_inner_comm (W p.val.2) (X p.val.2),
    real_inner_comm (W p.val.2) (X p.val.1)]
  ring

/-- Positive coherence and local minimality imply a convex combination of
the complete contact gradients vanishes at every vertex. -/
theorem exists_contact_equilibrium_weights {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (hmin : IsLocalMinOn coherence {Y : Configuration d N | ∀ i, ‖Y i‖ = 1} X) :
    ∃ a : (contactsAt X (coherence X)) → ℝ, (∀ p, 0 ≤ a p) ∧ ∑ p, a p = 1 ∧
      ∀ i, ∑ p, a p • contactPairGradient X p.val i = 0 := by
  classical
  let E := PiLp 2 (fun _ : Fin N => Space d)
  let S := contactsAt X (coherence X)
  let : Nonempty S := (contactsAt_self_nonempty hc).to_subtype
  let g : S → E := fun p => WithLp.toLp 2 (contactPairGradient X p.val)
  have hstop (W : E) : ∃ p : S, 0 ≤ inner ℝ W (g p) := by
    by_contra! hneg
    let U : Configuration d N := fun i => W i - inner ℝ (X i) (W i) • X i
    have hperp (i : Fin N) : inner ℝ (X i) (U i) = 0 := by
      simp only [U,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit,one_pow,
        mul_one,sub_self]
    apply not_isLocalMinOn_coherence_of_strict_contact_derivatives hunit hc U hperp _ hmin
    intro i j hij hcontact
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · let p : S := ⟨⟨(i,j),hlt⟩,mem_contactsAt.mpr hcontact⟩
      have he := gradient_inner_eq X (WithLp.ofLp W) p.val
      exact he ▸ hneg p
    · let p : S := ⟨⟨(j,i),hgt⟩,mem_contactsAt.mpr ((congrArg abs (real_inner_comm _ _)).trans hcontact)⟩
      have hp : inner ℝ (X j) (X i) * (inner ℝ (U j) (X i) + inner ℝ (X j) (U i)) < 0 :=
        gradient_inner_eq X (WithLp.ofLp W) p.val ▸ hneg p
      simpa only [real_inner_comm (X i) (X j),real_inner_comm (X i) (U j),
        real_inner_comm (U i) (X j),add_comm] using hp
  obtain ⟨a,ha,hasum,heq⟩ := exists_equilibrium_weights g hstop
  refine ⟨a,ha,hasum,fun i => ?_⟩
  let eval : E →ₗ[ℝ] Space d := PiLp.projₗ 2 (fun _ : Fin N => Space d) i
  have hi := congrArg eval heq
  rw [map_sum,map_zero] at hi
  simp only [map_smul] at hi
  exact hi

end LinePackings
