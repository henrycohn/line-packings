module

public import LinePackings.Geometry.Contact.PackingContacts
public import LinePackings.Congruence
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary consequences of a strictly spanning contact star

In three dimensions a nonempty strictly spanning star has at least three
neighbors. Testing the star against the negative tangent toward an incident
neighbor also rules out stars dominated by that neighbor. Both conclusions
use only inner products and finite-dimensional linear algebra.
-/

@[expose] public section

namespace LinePackings

open Module Submodule

noncomputable section

def contactNeighbors {d N : ℕ} (X : Configuration d N) (i : Fin N) : Finset (Fin N) :=
  {j | j ≠ i ∧ |inner ℝ (X i) (X j)| = coherence X}

theorem mem_contactNeighbors {d N : ℕ} {X : Configuration d N} {i j : Fin N} :
    j ∈ contactNeighbors X i ↔ j ≠ i ∧ |inner ℝ (X i) (X j)| = coherence X := by
  classical
  simp [contactNeighbors]

/-- Every nonempty contact star has a positive derivative in every unit
tangent direction. This is the algebraic strict-semicircle condition. -/
def StrictContactStars {d N : ℕ} (X : Configuration d N) : Prop :=
  ∀ i, (contactNeighbors X i).Nonempty →
    ∀ u : Space d, ‖u‖ = 1 → inner ℝ (X i) u = 0 →
      ∃ j ∈ contactNeighbors X i, 0 < inner ℝ (X i) (X j) * inner ℝ u (X j)

theorem strictContactStars_signs_reindex {d N : ℕ} {X : Configuration d N}
    (e : Equiv.Perm (Fin N)) (ε : Fin N → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hX : StrictContactStars X) : StrictContactStars (fun i => ε i • X (e i)) := by
  let Y : Configuration d N := fun i => ε i • X (e i)
  have hcong : Congruent X Y :=
    (congruent_reindex X e).trans (congruent_signs (X ∘ e) ε hε)
  have hmem (i j : Fin N) :
      j ∈ contactNeighbors Y i ↔ e j ∈ contactNeighbors X (e i) := by
    simp only [mem_contactNeighbors, ← hcong.coherence_eq,
      Y, real_inner_smul_left, real_inner_smul_right]
    rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
      simp [hi, hj, e.injective.eq_iff]
  intro i hne u hu hperp
  obtain ⟨j, hj⟩ := hne
  have hvnorm : ‖ε i • u‖ = 1 := by
    rcases hε i with hi | hi <;> simp [hi, hu]
  have hvperp : inner ℝ (X (e i)) (ε i • u) = 0 := by
    change inner ℝ (ε i • X (e i)) u = 0 at hperp
    simpa only [real_inner_smul_left, real_inner_smul_right] using hperp
  obtain ⟨k, hk, hkpos⟩ := hX (e i) ⟨e j, (hmem i j).mp hj⟩ (ε i • u) hvnorm hvperp
  refine ⟨e.symm k, (hmem i (e.symm k)).mpr (by simpa using hk), ?_⟩
  change 0 < inner ℝ (ε i • X (e i)) (ε (e.symm k) • X (e (e.symm k))) *
    inner ℝ u (ε (e.symm k) • X (e (e.symm k)))
  simp only [real_inner_smul_left, real_inner_smul_right,
    Equiv.apply_symm_apply] at hkpos ⊢
  rcases hε i with hi | hi <;> rcases hε (e.symm k) with hj | hj <;>
    simpa only [hi, hj, one_mul, neg_mul, mul_neg, neg_neg] using hkpos

theorem exists_unit_orthogonal_pair (x y : Space 3) :
    ∃ u : Space 3, ‖u‖ = 1 ∧ inner ℝ x u = 0 ∧ inner ℝ y u = 0 := by
  let V : Submodule ℝ (Space 3) := span ℝ (Set.range (![x,y] : Fin 2 → Space 3))
  have hV : V ≠ ⊤ := by
    intro h
    have hd := finrank_le_of_span_eq_top h
    norm_num [Space, finrank_euclideanSpace] at hd
  have hperp : Vᗮ ≠ ⊥ := fun h => hV (V.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v, hv, hvzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  have hx : x ∈ V := subset_span ⟨0, rfl⟩
  have hy : y ∈ V := subset_span ⟨1, rfl⟩
  refine ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hvzero, ?_, ?_⟩
  · simp only [NormedSpace.normalize, real_inner_smul_right,
      V.inner_right_of_mem_orthogonal hx hv, mul_zero]
  · simp only [NormedSpace.normalize, real_inner_smul_right,
      V.inner_right_of_mem_orthogonal hy hv, mul_zero]

theorem three_le_card_contactNeighbors {N : ℕ} {X : Configuration 3 N} (i : Fin N)
    (hne : (contactNeighbors X i).Nonempty)
    (hstar : ∀ u : Space 3, ‖u‖ = 1 → inner ℝ (X i) u = 0 →
      ∃ j ∈ contactNeighbors X i, 0 < inner ℝ (X i) (X j) * inner ℝ u (X j)) :
    3 ≤ (contactNeighbors X i).card := by
  obtain ⟨j, hj⟩ := hne
  obtain ⟨u, hu, hiu, hju⟩ := exists_unit_orthogonal_pair (X i) (X j)
  obtain ⟨k, hk, hkpos⟩ := hstar u hu hiu
  obtain ⟨l, hl, hlpos⟩ := hstar (-u) (by simpa using hu) (by simp [hiu])
  have hzero : inner ℝ u (X j) = 0 := by rwa [real_inner_comm]
  have hjk : j ≠ k := by rintro rfl; simp [hzero] at hkpos
  have hjl : j ≠ l := by rintro rfl; simp [hzero] at hlpos
  have hkl : k ≠ l := by
    rintro rfl
    simp only [inner_neg_left] at hlpos
    nlinarith
  exact Finset.two_lt_card_iff.mpr ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩

/-- The unit-vector star test also applies to every nonzero tangent vector. -/
theorem exists_positive_contact_derivative {d N : ℕ} {X : Configuration d N} {i : Fin N}
    (hstar : ∀ u : Space d, ‖u‖ = 1 → inner ℝ (X i) u = 0 →
      ∃ j ∈ contactNeighbors X i, 0 < inner ℝ (X i) (X j) * inner ℝ u (X j))
    {v : Space d} (hv : v ≠ 0) (htangent : inner ℝ (X i) v = 0) :
    ∃ j ∈ contactNeighbors X i, 0 < inner ℝ (X i) (X j) * inner ℝ v (X j) := by
  obtain ⟨j, hj, hpos⟩ := hstar (NormedSpace.normalize v)
    (NormedSpace.norm_normalize hv)
    (by simp only [NormedSpace.normalize, real_inner_smul_right, htangent, mul_zero])
  refine ⟨j, hj, ?_⟩
  simp only [NormedSpace.normalize, real_inner_smul_left] at hpos
  have hn : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  have heq : inner ℝ (X i) (X j) * (‖v‖⁻¹ * inner ℝ v (X j)) =
      ‖v‖⁻¹ * (inner ℝ (X i) (X j) * inner ℝ v (X j)) := by ring
  rw [heq] at hpos
  exact (mul_pos_iff_of_pos_left hn).mp hpos

/-- For every incident neighbor there is a second neighbor whose triangle
product is strictly less than the product of three positive contacts. -/
theorem exists_contact_triangle_lt {d N : ℕ} {X : Configuration d N} {i j : Fin N}
    (hunit : ∀ k, ‖X k‖ = 1) (hc : 0 < coherence X) (hc1 : coherence X < 1)
    (hj : j ∈ contactNeighbors X i)
    (hstar : ∀ u : Space d, ‖u‖ = 1 → inner ℝ (X i) u = 0 →
      ∃ k ∈ contactNeighbors X i, 0 < inner ℝ (X i) (X k) * inner ℝ u (X k)) :
    ∃ k ∈ contactNeighbors X i, k ≠ j ∧
      inner ℝ (X i) (X j) * inner ℝ (X i) (X k) * inner ℝ (X j) (X k) <
        coherence X ^ 3 := by
  let c := coherence X
  let g := inner ℝ (X i) (X j)
  have hgabs : |g| = c := (mem_contactNeighbors.mp hj).2
  have hgsq : g^2 = c^2 := by nlinarith [sq_abs g]
  have hg : g ≠ 0 := by intro h; simp [h] at hgabs; exact hc.ne' hgabs.symm
  have hc2 : c^2 < 1 := by dsimp [c]; nlinarith
  let v : Space d := c^2 • X i - g • X j
  have hperp : inner ℝ (X i) v = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hunit, one_pow, mul_one]
    change c^2 - g*g = 0
    nlinarith
  have hv : v ≠ 0 := by
    intro hvzero
    have ht := congrArg (fun u => inner ℝ (X j) u) hvzero
    simp only [v, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hunit, one_pow, mul_one, inner_zero_right] at ht
    rw [real_inner_comm] at ht
    have heq : g * (c^2-1) = 0 := by change c^2*g-g=0 at ht; nlinarith
    exact (mul_ne_zero hg (by linarith : c^2-1 ≠ 0)) heq
  obtain ⟨k, hk, hkpos⟩ := exists_positive_contact_derivative hstar hv hperp
  have hksq : inner ℝ (X i) (X k)^2 = c^2 := by
    have hkabs := (mem_contactNeighbors.mp hk).2
    nlinarith [sq_abs (inner ℝ (X i) (X k))]
  have hlt : g * inner ℝ (X i) (X k) * inner ℝ (X j) (X k) < c^4 := by
    simp only [v, inner_sub_left, real_inner_smul_left] at hkpos
    nlinarith [congrArg (fun t : ℝ => c^2*t) hksq]
  have hkj : k ≠ j := by
    intro h
    subst k
    simp only [real_inner_self_eq_norm_sq, hunit, one_pow, mul_one] at hlt
    change g*g < c^4 at hlt
    nlinarith [mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hc2)]
  refine ⟨k, hk, hkj, hlt.trans ?_⟩
  change c^4 < c^3
  have hp : 0 < c^3 * (1-c) := mul_pos (pow_pos hc 3) (sub_pos.mpr hc1)
  nlinarith

end
end LinePackings
