module

public import LinePackings.Geometry.Convex.ConeGluing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! # Literal positive two-ray sectors and their plane topology

Positive coefficients define the sector on its entire vector-space carrier.
For an independent pair in a two-dimensional normed real space, the coefficient map is
a homeomorphism. Its open and closed orthants give exactly the sector and
the pointed cone, including the correct local closure inside an open ball.
-/

@[expose] public section

namespace LinePackings

section Algebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def positivePairSector (p q : E) : Set E :=
  {x | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a • p+b • q = x}

theorem positivePairSector_subset_coneHull_pair (p q : E) :
    positivePairSector p q ⊆ (PointedCone.hull ℝ ({p,q} : Set E) : Set E) := by
  rintro x ⟨a,b,ha,hb,hx⟩
  exact mem_coneHull_pair.mpr ⟨a,b,ha.le,hb.le,hx⟩

theorem positivePairSector_nonempty (p q : E) : (positivePairSector p q).Nonempty :=
  ⟨p+q,1,1,zero_lt_one,zero_lt_one,by simp only [one_smul]⟩

theorem positivePairSector_smul_mem {p q x : E} {t : ℝ} (ht : 0 < t)
    (hx : x ∈ positivePairSector p q) : t • x ∈ positivePairSector p q := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact ⟨t*a,t*b,mul_pos ht ha,mul_pos ht hb,by rw [smul_add,smul_smul,smul_smul]⟩

theorem convex_positivePairSector (p q : E) : Convex ℝ (positivePairSector p q) := by
  rintro x ⟨a,b,ha,hb,rfl⟩ y ⟨c,d,hc,hd,rfl⟩ α β hα hβ hsum
  refine ⟨α*a+β*c,α*b+β*d,?_,?_,?_⟩
  · exact (convex_Ioi (0 : ℝ)) ha hc hα hβ hsum
  · exact (convex_Ioi (0 : ℝ)) hb hd hα hβ hsum
  · module

theorem image_positivePairSector (f : E →ₗ[ℝ] F) (p q : E) :
    f '' positivePairSector p q = positivePairSector (f p) (f q) := by
  ext z
  constructor
  · rintro ⟨_,⟨a,b,ha,hb,rfl⟩,rfl⟩
    exact ⟨a,b,ha,hb,by rw [map_add,map_smul,map_smul]⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨a • p+b • q,⟨a,b,ha,hb,rfl⟩,by rw [map_add,map_smul,map_smul]⟩

theorem mem_positivePairSector_iff_pos_smul_openSegment {p q x : E} :
    x ∈ positivePairSector p q ↔ ∃ t : ℝ, 0 < t ∧ ∃ y ∈ openSegment ℝ p q, t • y = x := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    have hs : 0 < a+b := add_pos ha hb
    have hcoeff (c : ℝ) : (a+b)*(c/(a+b)) = c := by
      rw [mul_comm,div_mul_cancel₀ c (ne_of_gt hs)]
    refine ⟨a+b,hs,(a/(a+b)) • p+(b/(a+b)) • q,?_,?_⟩
    · exact ⟨a/(a+b),b/(a+b),div_pos ha hs,div_pos hb hs,
        by rw [← add_div,div_self (ne_of_gt hs)],rfl⟩
    · rw [smul_add,smul_smul,smul_smul,hcoeff,hcoeff]
  · rintro ⟨t,ht,y,⟨a,b,ha,hb,_,rfl⟩,rfl⟩
    exact positivePairSector_smul_mem ht ⟨a,b,ha,hb,rfl⟩

theorem mem_coneHull_pair_of_ne_zero_iff_pos_smul_segment {p q x : E} (hx : x ≠ 0) :
    x ∈ PointedCone.hull ℝ ({p,q} : Set E) ↔
      ∃ t : ℝ, 0 < t ∧ ∃ y ∈ segment ℝ p q, t • y = x := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,heq⟩ := mem_coneHull_pair.mp h
    have hs : 0 < a+b := by
      by_contra hnot
      have hab : a+b ≤ 0 := le_of_not_gt hnot
      have ha0 : a = 0 := le_antisymm ((le_add_of_nonneg_right hb).trans hab) ha
      have hb0 : b = 0 := le_antisymm ((le_add_of_nonneg_left ha).trans hab) hb
      simp only [ha0,hb0,zero_smul,zero_add] at heq
      exact hx heq.symm
    have hcoeff (c : ℝ) : (a+b)*(c/(a+b)) = c := by
      rw [mul_comm,div_mul_cancel₀ c (ne_of_gt hs)]
    refine ⟨a+b,hs,(a/(a+b)) • p+(b/(a+b)) • q,?_,?_⟩
    · exact ⟨a/(a+b),b/(a+b),div_nonneg ha hs.le,div_nonneg hb hs.le,
        by rw [← add_div,div_self (ne_of_gt hs)],rfl⟩
    · rw [smul_add,smul_smul,smul_smul,hcoeff,hcoeff]
      exact heq
  · rintro ⟨t,ht,y,⟨a,b,ha,hb,_,heq⟩,hxy⟩
    have hy : y ∈ PointedCone.hull ℝ ({p,q} : Set E) := mem_coneHull_pair.mpr ⟨a,b,ha,hb,heq⟩
    exact hxy ▸ PointedCone.smul_mem _ ht.le hy

end Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exists_pair_coefficient_homeomorph (hdim : Module.finrank ℝ V = 2)
    {p q : V} (hli : LinearIndependent ℝ ![p,q]) :
    ∃ U : (Fin 2 → ℝ) ≃ₜ V, (∀ a, U a = a 0 • p+a 1 • q) ∧
      U '' (Set.univ.pi fun _ : Fin 2 => Set.Ioi (0 : ℝ)) = positivePairSector p q ∧
      U '' (Set.univ.pi fun _ : Fin 2 => Set.Ici (0 : ℝ)) =
        (PointedCone.hull ℝ ({p,q} : Set V) : Set V) := by
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ V := by simp [hdim]
  let b : Module.Basis (Fin 2) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : (fun i => b i) = ![p,q] := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  let U : (Fin 2 → ℝ) ≃ₜ V := b.equivFunL.symm.toHomeomorph
  have hvalue (a : Fin 2 → ℝ) : U a = a 0 • p+a 1 • q := by
    change b.equivFun.symm a = _
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_two,congrFun hb 0,congrFun hb 1]
    rfl
  refine ⟨U,hvalue,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a 0,a 1,ha 0 trivial,ha 1 trivial,(hvalue a).symm⟩
    · rintro ⟨a,b,ha,hb,heq⟩
      refine ⟨![a,b],?_,(hvalue ![a,b]).trans heq⟩
      intro i _
      fin_cases i
      · exact ha
      · exact hb
  · ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact mem_coneHull_pair.mpr ⟨a 0,a 1,ha 0 trivial,ha 1 trivial,(hvalue a).symm⟩
    · intro hz
      obtain ⟨a,b,ha,hb,heq⟩ := mem_coneHull_pair.mp hz
      refine ⟨![a,b],?_,(hvalue ![a,b]).trans heq⟩
      intro i _
      fin_cases i
      · exact ha
      · exact hb

theorem isOpen_positivePairSector (hdim : Module.finrank ℝ V = 2)
    {p q : V} (hli : LinearIndependent ℝ ![p,q]) :
    IsOpen (positivePairSector p q) := by
  obtain ⟨U,_,hopen,_⟩ := exists_pair_coefficient_homeomorph hdim hli
  rw [← hopen]
  exact U.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi)

theorem closure_positivePairSector (hdim : Module.finrank ℝ V = 2)
    {p q : V} (hli : LinearIndependent ℝ ![p,q]) :
    closure (positivePairSector p q) = (PointedCone.hull ℝ ({p,q} : Set V) : Set V) := by
  obtain ⟨U,_,hopen,hclosed⟩ := exists_pair_coefficient_homeomorph hdim hli
  rw [← hopen,← U.image_closure,closure_pi_set]
  simpa only [closure_Ioi] using hclosed

theorem interior_coneHull_pair (hdim : Module.finrank ℝ V = 2)
    {p q : V} (hli : LinearIndependent ℝ ![p,q]) :
    interior (PointedCone.hull ℝ ({p,q} : Set V) : Set V) = positivePairSector p q := by
  obtain ⟨U,_,hopen,hclosed⟩ := exists_pair_coefficient_homeomorph hdim hli
  rw [← hclosed,← U.image_interior,interior_pi_set Set.finite_univ]
  simpa only [interior_Ici] using hopen

theorem zero_not_mem_positivePairSector (hdim : Module.finrank ℝ V = 2)
    {p q : V} (hli : LinearIndependent ℝ ![p,q]) :
    (0 : V) ∉ positivePairSector p q := by
  obtain ⟨U,hvalue,hopen,_⟩ := exists_pair_coefficient_homeomorph hdim hli
  have hzero : U 0 = 0 := by simp only [hvalue,Pi.zero_apply,zero_smul,zero_add]
  rw [← hopen]
  rintro ⟨a,ha,ha0⟩
  have heq : a = 0 := U.injective (ha0.trans hzero.symm)
  have hpos := ha 0 trivial
  rw [heq] at hpos
  exact lt_irrefl (0 : ℝ) hpos

theorem ball_inter_positivePairSector_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E) {η : ℝ} (hη : 0 < η) : (Metric.ball (0 : E) η ∩ positivePairSector p q).Nonempty := by
  let z := p+q
  have hz : z ∈ positivePairSector p q := ⟨1,1,zero_lt_one,zero_lt_one,by simp only [one_smul]; rfl⟩
  have hden : 0 < 1+‖z‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z)
  let t := η/(1+‖z‖)
  have ht : 0 < t := div_pos hη hden
  refine ⟨t • z,?_,positivePairSector_smul_mem ht hz⟩
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  calc
    t*‖z‖ < t*(1+‖z‖) := mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) ht
    _ = η := div_mul_cancel₀ η (ne_of_gt hden)

theorem ball_inter_closure_positivePairSector (hdim : Module.finrank ℝ V = 2)
    {p q : V} (hli : LinearIndependent ℝ ![p,q]) (η : ℝ) :
    Metric.ball (0 : V) η ∩ closure (Metric.ball 0 η ∩ positivePairSector p q) =
      Metric.ball 0 η ∩ (PointedCone.hull ℝ ({p,q} : Set V) : Set V) := by
  rw [← closure_positivePairSector hdim hli]
  apply Set.Subset.antisymm
  · rintro z ⟨hz,hcl⟩
    exact ⟨hz,closure_mono Set.inter_subset_right hcl⟩
  · rintro z ⟨hz,hcl⟩
    exact ⟨hz,Metric.isOpen_ball.inter_closure ⟨hz,hcl⟩⟩

end LinePackings
