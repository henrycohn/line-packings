module

public import LinePackings.Certificates.Geometry.StressFourCycle
import LinePackings.Geometry.Contact.ContactLinearFlexes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A local test for a linear velocity field to be a rotation

The symmetric part vanishes on the center of a flexing contact star.
Its quadratic form on the remaining tangent plane vanishes on each
supported neighbor direction. Three distinct projective directions
force a binary quadratic to vanish identically.
-/

public section
namespace LinePackings

private theorem span_of_tripleDet {p a b : Space 3} (h : tripleDet p a b ≠ 0) :
    Submodule.span ℝ (Set.range ![p,a,b]) = ⊤ :=
  (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr h)).2

private theorem zero_of_perp_three {p a b z : Space 3} (h : tripleDet p a b ≠ 0)
    (hp : inner ℝ z p = 0) (ha : inner ℝ z a = 0) (hb : inner ℝ z b = 0) : z = 0 :=
  eq_zero_of_inner_zero_on_spanning_triple (span_of_tripleDet h) (by
    intro i; fin_cases i
    · exact (real_inner_comm _ _).trans hp
    · exact (real_inner_comm _ _).trans ha
    · exact (real_inner_comm _ _).trans hb)

/-- A linear velocity map tangent at the center and three neighbors and
preserving the indicated edge products is a single infinitesimal rotation
when the three projected neighbor lines are pairwise distinct. -/
theorem rotation_axis_of_three_neighbor_directions (B : Space 3 →ₗ[ℝ] Space 3)
    {p a b d : Space 3} (hab : tripleDet p a b ≠ 0) (had : tripleDet p a d ≠ 0)
    (hbd : tripleDet p b d ≠ 0)
    (hp : inner ℝ p (B p) = 0) (ha : inner ℝ a (B a) = 0)
    (hb : inner ℝ b (B b) = 0) (hd : inner ℝ d (B d) = 0)
    (hpa : inner ℝ (B p) a + inner ℝ p (B a) = 0)
    (hpb : inner ℝ (B p) b + inner ℝ p (B b) = 0) :
    ∃ axis : Space 3, ∀ z, B z = spaceCross axis z := by
  let S := B+B.adjoint
  have hS (x y : Space 3) : inner ℝ (S x) y = inner ℝ (B x) y + inner ℝ x (B y) := by
    simp only [S,LinearMap.add_apply,inner_add_left,LinearMap.adjoint_inner_left]
  have symm (x y : Space 3) : inner ℝ (S x) y = inner ℝ (S y) x := by
    rw [hS,hS,real_inner_comm (B x) y,real_inner_comm x (B y),add_comm]
  have null (x : Space 3) (h : inner ℝ x (B x) = 0) : inner ℝ (S x) x = 0 := by
    have h' : inner ℝ (B x) x = 0 := (real_inner_comm _ _).trans h
    rw [hS,h,h',add_zero]
  have hz : S p = 0 := zero_of_perp_three hab (null p hp) ((hS _ _).trans hpa) ((hS _ _).trans hpb)
  have hleft (x : Space 3) : inner ℝ (S x) p = 0 := by rw [symm,hz,inner_zero_left]
  have span := span_of_tripleDet hab
  have hrange : Set.range ![p,a,b] = ({p,a,b} : Set (Space 3)) := by
    ext v
    simp only [Matrix.range_cons,Matrix.range_empty,Set.mem_union,Set.mem_insert_iff,
      Set.mem_singleton_iff,Set.mem_empty_iff_false,or_false]
  have hm : d ∈ Submodule.span ℝ ({p,a,b} : Set (Space 3)) := by
    rw [← hrange,span]; exact Submodule.mem_top
  obtain ⟨α,β,γ,hrep⟩ := Submodule.mem_span_triple.mp hm
  have hβ : β ≠ 0 := by
    intro h
    apply hbd
    rw [← hrep,h,zero_smul,add_zero,tripleDet_add_right,tripleDet_smul_right,tripleDet_smul_right,
      tripleDet_self_left,tripleDet_self_right,mul_zero,mul_zero,add_zero]
  have hγ : γ ≠ 0 := by
    intro h
    apply had
    rw [← hrep,h,zero_smul,add_zero,tripleDet_add_right,tripleDet_smul_right,tripleDet_smul_right,
      tripleDet_self_left,tripleDet_self_right,mul_zero,mul_zero,add_zero]
  have hquad := null d hd
  rw [← hrep] at hquad
  simp only [map_add,map_smul,hz,smul_zero,zero_add,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hleft,null a ha,null b hb,symm b a,
    mul_zero,zero_add,add_zero] at hquad
  have hmix : inner ℝ (S a) b = 0 := by
    have he : (2*β*γ)*inner ℝ (S a) b = 0 := by linear_combination hquad
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hβ) hγ)
  have hza := zero_of_perp_three hab (hleft a) (null a ha) hmix
  have hzb := zero_of_perp_three hab (hleft b) ((symm b a).trans hmix) (null b hb)
  have ker : Submodule.span ℝ (Set.range ![p,a,b]) ≤ LinearMap.ker S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i
    · exact hz
    · exact hza
    · exact hzb
  rw [span] at ker
  apply exists_rotation_axis B
  intro u v
  rw [← hS,LinearMap.mem_ker.mp (ker (Submodule.mem_top (x := u))),inner_zero_left]

/-- Two distinct branch positions with spanning supported neighbors also
force skewness. Off their common plane a tangent velocity tests the remaining
quadratic component; on the plane the symmetric part already vanishes. -/
theorem rotation_axis_of_two_spanning_stars (B : Space 3 →ₗ[ℝ] Space 3)
    {p q : Space 3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : |inner ℝ p q| < 1)
    (a b : Fin 3 → Space 3) (hsa : Submodule.span ℝ (Set.range a) = ⊤)
    (hsb : Submodule.span ℝ (Set.range b) = ⊤)
    (hpa : ∀ j, inner ℝ (B p) (a j) + inner ℝ p (B (a j)) = 0)
    (hqb : ∀ j, inner ℝ (B q) (b j) + inner ℝ q (B (b j)) = 0)
    (hta : ∀ j, inner ℝ (a j) (B (a j)) = 0) :
    ∃ axis : Space 3, ∀ z, B z = spaceCross axis z := by
  let S := B+B.adjoint
  have hS (x y : Space 3) : inner ℝ (S x) y = inner ℝ (B x) y + inner ℝ x (B y) := by
    simp only [S,LinearMap.add_apply,inner_add_left,LinearMap.adjoint_inner_left]
  have symm (x y : Space 3) : inner ℝ (S x) y = inner ℝ (S y) x := by
    rw [hS,hS,real_inner_comm (B x) y,real_inner_comm x (B y),add_comm]
  have hzp : S p = 0 := eq_zero_of_inner_zero_on_spanning_triple hsa
    (fun j => (real_inner_comm _ _).trans ((hS p _).trans (hpa j)))
  have hzq : S q = 0 := eq_zero_of_inner_zero_on_spanning_triple hsb
    (fun j => (real_inner_comm _ _).trans ((hS q _).trans (hqb j)))
  have hden : 1 - (inner ℝ p q)^2 ≠ 0 := (sub_pos.mpr
    (by simpa only [sq_abs,one_pow] using (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr hpq)).ne'
  have hker : Submodule.span ℝ (Set.range a) ≤ LinearMap.ker S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    by_cases hdet : tripleDet p q (a j) = 0
    · have decomp := eq_plane_add_cross (x := a j) hp hq hden
      dsimp only at decomp
      rw [tripleDet_cyclic (a j) p q,hdet,zero_div,zero_smul,add_zero] at decomp
      rw [decomp,map_add,map_smul,map_smul,hzp,hzq,smul_zero,smul_zero,zero_add]
    · apply zero_of_perp_three hdet
      · rw [symm,hzp,inner_zero_left]
      · rw [symm,hzq,inner_zero_left]
      · rw [hS,hta j,add_zero]
        exact (real_inner_comm _ _).trans (hta j)
  rw [hsa] at hker
  apply exists_rotation_axis B
  intro y z
  rw [← hS,LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := y))),inner_zero_left]

end LinePackings
