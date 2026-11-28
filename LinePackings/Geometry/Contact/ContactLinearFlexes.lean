module

public import LinePackings.Geometry.Contact.ContactStars
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # Fixing rotations on a contact flex with position-column velocities -/

public section

namespace LinePackings

@[expose] noncomputable def positionColumnMap {N : ℕ} (X : Configuration 3 N) : Space 3 →ₗ[ℝ] (Fin N → ℝ) :=
  LinearMap.pi fun i => innerₗ (Space 3) (X i)

theorem positionColumnMap_apply {N : ℕ} (X : Configuration 3 N) (a : Space 3) (i : Fin N) :
    positionColumnMap X a i = inner ℝ (X i) a := rfl

theorem eq_zero_of_inner_zero_on_spanning_triple {v : Fin 3 → Space 3}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) {x : Space 3}
    (h : ∀ i, inner ℝ (v i) x = 0) : x = 0 := by
  have hker : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker (innerₗ (Space 3) x) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact LinearMap.mem_ker.mpr ((real_inner_comm x (v i)).symm.trans (h i)))
  rw [hspan] at hker
  exact inner_self_eq_zero.mp (LinearMap.mem_ker.mp (hker Submodule.mem_top))

theorem positionColumnMap_injective_of_span {N : ℕ} {X : Configuration 3 N} (seed : Fin 3 → Fin N)
    (hspan : Submodule.span ℝ (Set.range (X ∘ seed)) = ⊤) : Function.Injective (positionColumnMap X) := by
  intro a b h
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_zero_on_spanning_triple hspan
  intro i
  have hi := congrFun h (seed i)
  rw [positionColumnMap_apply,positionColumnMap_apply] at hi
  change inner ℝ (X (seed i)) (a-b) = 0
  rw [inner_sub_right,hi,sub_self]

private theorem contact_linear_flex_skew_on_vertices {N : ℕ} {X : Configuration 3 N}
    (hstar : StrictContactStars X) (hactive : ∀ i, (contactNeighbors X i).Nonempty)
    (A : Space 3 →ₗ[ℝ] Space 3) (htan : ∀ i, inner ℝ (X i) (A (X i)) = 0)
    (hflex : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X →
      inner ℝ (A (X i)) (X j)+inner ℝ (X i) (A (X j)) = 0) :
    ∀ i j, inner ℝ (A (X i)) (X j)+inner ℝ (X i) (A (X j)) = 0 := by
  let S := A+A.adjoint
  have hS (i j : Fin N) : inner ℝ (S (X i)) (X j) =
      inner ℝ (A (X i)) (X j)+inner ℝ (X i) (A (X j)) := by
    simp only [S,LinearMap.add_apply,inner_add_left,LinearMap.adjoint_inner_left]
  have hz (i : Fin N) : S (X i) = 0 := by
    by_contra hne
    let u := NormedSpace.normalize (S (X i))
    have hperp : inner ℝ (X i) u = 0 := by
      rw [show u = ‖S (X i)‖⁻¹ • S (X i) from rfl,real_inner_smul_right,
        real_inner_comm (S (X i)) (X i),hS,real_inner_comm (X i) (A (X i)),htan,zero_add,mul_zero]
    obtain ⟨j,hj,hpos⟩ := hstar i (hactive i) u (NormedSpace.norm_normalize hne) hperp
    obtain ⟨hij,hcontact⟩ := mem_contactNeighbors.mp hj
    have hzero := hflex i j hij.symm hcontact
    change 0 < inner ℝ (X i) (X j) * inner ℝ (‖S (X i)‖⁻¹ • S (X i)) (X j) at hpos
    rw [real_inner_smul_left,hS,hzero,mul_zero,mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  intro i j
  rw [← hS,hz,inner_zero_left]

/-- The three rotation gauges kill a contact flex whose coordinate columns
all lie in the position span. The spanning seed need not be a contact
triangle. The full strict stars force skewness on all active vertices. -/
theorem contact_flex_eq_zero_of_position_columns {N : ℕ} {X V : Configuration 3 N}
    (hstar : StrictContactStars X) (hactive : ∀ i, (contactNeighbors X i).Nonempty)
    (seed : Fin 3 → Fin N) (hspan : Submodule.span ℝ (Set.range (X ∘ seed)) = ⊤)
    (htan : ∀ i, inner ℝ (X i) (V i) = 0)
    (hflex : ∀ i j, i ≠ j → |inner ℝ (X i) (X j)| = coherence X →
      inner ℝ (V i) (X j)+inner ℝ (X i) (V j) = 0)
    (hgauge : ∀ i j : Fin 3, i < j → inner ℝ (X (seed j)) (V (seed i)) = 0)
    (hcolumn : ∀ k : Fin 3, (fun i => V i k) ∈ LinearMap.range (positionColumnMap X)) : V = 0 := by
  choose a ha using hcolumn
  let A : Space 3 →ₗ[ℝ] Space 3 := {
    toFun := fun x => WithLp.toLp 2 (fun k => inner ℝ x (a k))
    map_add' := fun x y => WithLp.ofLp_injective 2 (funext fun k => inner_add_left x y (a k))
    map_smul' := fun r x => WithLp.ofLp_injective 2 (funext fun k => real_inner_smul_left x (a k) r) }
  have hv (i : Fin N) : A (X i) = V i := WithLp.ofLp_injective 2 (funext fun k => congrFun (ha k) i)
  have hskew := contact_linear_flex_skew_on_vertices hstar hactive A
    (fun i => (hv i).symm ▸ htan i) (fun i j hij hcontact => by simpa only [hv] using hflex i j hij hcontact)
  have hzero (i : Fin 3) : V (seed i) = 0 := by
    apply eq_zero_of_inner_zero_on_spanning_triple hspan
    intro j
    rcases lt_trichotomy i j with h | rfl | h
    · exact hgauge i j h
    · exact htan _
    · have he := hskew (seed i) (seed j)
      rw [hv,hv,real_inner_comm (X (seed j)) (V (seed i)),hgauge j i h,add_zero] at he
      exact he
  have hker : Submodule.span ℝ (Set.range (X ∘ seed)) ≤ LinearMap.ker A :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact LinearMap.mem_ker.mpr ((hv (seed i)).trans (hzero i)))
  rw [hspan] at hker
  funext i
  exact (hv i).symm.trans (LinearMap.mem_ker.mp (hker Submodule.mem_top))

end LinePackings
