module

public import LinePackings.Certificates.Map.SupportStatement
public import LinePackings.Certificates.Map.OrientReal
public import LinePackings.Certificates.Geometry.Coordinates
public import LinePackings.Certificates.Geometry.RotationDarts
public import LinePackings.Geometry.Contact.ContactLinearFlexes
import LinePackings.Geometry.Circles.TwoCircleReconstruction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The number of free velocities in a stress-support forest

Velocities vanish on the positive support and at the isolated lines.
A second fixed neighbor with a nonzero determinant fixes the vertex.
Each forest root needs one additional scalar, its velocity in the
direction perpendicular to its position and the position of its fixed
neighbor. A child needs no additional scalar.
-/

@[expose] public section

namespace LinePackings.Certificates

open LinePackings.Certificates.Map

/-- Tangent contact flexes fixing the indicated support, with inactive
lines held fixed. The contact equations use the actual packing. -/
noncomputable def pinnedFlex {N : ℕ} (X : Configuration 3 N) (t : ℕ) (S : ℕ → Prop) :
    Submodule ℝ (Configuration 3 N) where
  carrier := {V | (∀ i, inner ℝ (X i) (V i) = 0) ∧
    (∀ i j, (projectiveContactGraph X).Adj i j →
      inner ℝ (X i) (V j) + inner ℝ (X j) (V i) = 0) ∧
    (∀ (i : Fin N), nv t ≤ i.val → V i = 0) ∧
    ∀ d, S d → ∀ (i : Fin N), i.val = d / 24 → V i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro V W ⟨ht,he,hi,hs⟩ ⟨ht',he',hi',hs'⟩
    refine ⟨fun i => ?_,fun i j hj => ?_,fun i h => ?_,fun d h i hf => ?_⟩
    · simp only [Pi.add_apply,inner_add_right,ht,ht',add_zero]
    · simp only [Pi.add_apply,inner_add_right]
      linarith only [he i j hj,he' i j hj]
    · rw [Pi.add_apply,hi _ h,hi' _ h,add_zero]
    · rw [Pi.add_apply,hs _ h i hf,hs' _ h i hf,add_zero]
  smul_mem' := by
    rintro r V ⟨ht,he,hi,hs⟩
    refine ⟨fun i => ?_,fun i j hj => ?_,fun i h => ?_,fun d h i hf => ?_⟩
    · simp only [Pi.smul_apply,real_inner_smul_right,ht,mul_zero]
    · simp only [Pi.smul_apply,real_inner_smul_right,← mul_add,he i j hj,mul_zero]
    · rw [Pi.smul_apply,hi _ h,smul_zero]
    · rw [Pi.smul_apply,hs _ h i hf,smul_zero]

private theorem zero_from_three {x a b v : Space 3} (hd : tripleDet x a b ≠ 0)
    (hx : inner ℝ x v = 0) (ha : inner ℝ a v = 0) (hb : inner ℝ b v = 0) : v = 0 := by
  have hspan := (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).mpr
    (isUnit_iff_ne_zero.mpr hd)).2
  exact eq_zero_of_inner_zero_on_spanning_triple (v := ![x,a,b]) hspan (by
    intro i; fin_cases i
    · exact hx
    · exact ha
    · exact hb)

private theorem zero_from_cross {x a v : Space 3} (hx : ‖x‖ = 1) (ha : ‖a‖ = 1)
    (hxa : |inner ℝ x a| < 1) (hvx : inner ℝ x v = 0) (hva : inner ℝ a v = 0)
    (hvn : inner ℝ (spaceCross x a) v = 0) : v = 0 := by
  have hdet : tripleDet v x a = 0 :=
    (inner_spaceCross_eq_tripleDet v x a).symm.trans ((real_inner_comm _ _).trans hvn)
  have hdiv : 1 - (inner ℝ x a)^2 ≠ 0 := (sub_pos.mpr
    (by simpa only [sq_abs,one_pow] using (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr hxa)).ne'
  have h := eq_plane_add_cross (x := v) hx ha hdiv
  simpa only [(real_inner_comm _ _).trans hvx,(real_inner_comm _ _).trans hva,hdet,mul_zero,sub_zero,
    zero_div,zero_smul,add_zero] using h

private theorem pinned_neighbor {N t : ℕ} {S : ℕ → Prop} {X : Configuration 3 N}
    (V : pinnedFlex X t S) {i j : Fin N} (hij : (projectiveContactGraph X).Adj i j) (hj : V.val j = 0) :
    inner ℝ (X j) (V.val i) = 0 := by
  have h := V.property.2.1 i j hij
  simpa only [hj,inner_zero_right,zero_add] using h

/-- A guarded incidence test avoids a natural number beyond the twelve
vertex slots being read as the first dart of another row. -/
private theorem neighbor_bounds {N t : ℕ} {e : Census.CatalogueRotation N} (ht : Census.PackedDartsAgree N t e)
    (hn : N ≤ 12) {v a : ℕ} (ha : a < nv t) (h : Nbr t v a) : v < nv t := by
  have h12 := ha.trans_le ((ht.order ▸ ht.fits).trans hn)
  rcases h with hp | hm
  · have hb := (ht.ends _ hp).1
    omega
  · have hb := (ht.ends _ hm).1
    omega

theorem rotation_neighbor_adj {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : Census.RotationWitness N} {e : Census.CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : Census.PackedDartsAgree N t e)
    (hc : 0 < coherence (s.inRotation w)) (i j : Fin N) (h : Nbr t i.val j.val) :
    (projectiveContactGraph (s.inRotation w)).Adj i j := by
  apply (projectiveContactGraph_adj_iff ..).mpr
  rcases h with hp | hn
  · obtain ⟨hij,he⟩ := (s.rotation_dart_iff hm ht hc i j false).mp hp
    exact ⟨hij.symm,by simpa only [Bool.false_eq_true,ite_false,gram,Matrix.gram_apply,abs_of_pos hc] using congrArg abs he⟩
  · obtain ⟨hij,he⟩ := (s.rotation_dart_iff hm ht hc i j true).mp hn
    exact ⟨hij.symm,by simpa only [ite_true,gram,Matrix.gram_apply,abs_neg,abs_of_pos hc] using congrArg abs he⟩

/-- For each forest choose one linear measurement per root. Equilibrium
does not enter the count: the only constraints on velocities are actual
contact flex equations and the fixed support. -/
theorem finrank_pinnedFlex_le_roots {N cap t : ℕ} (hn : N ≤ 12) {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : Census.RotationWitness N} {e : Census.CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : Census.PackedDartsAgree N t e)
    (hc : 0 < coherence (s.inRotation w))
    (horient : ∀ i j k : Fin N, Nz t i.val j.val k.val →
      tripleDet (s.inRotation w i) (s.inRotation w j) (s.inRotation w k) ≠ 0)
    {S : ℕ → Prop} (hs : ∀ d, S d → Dart t d)
    {U : List ℕ} {roots : ℕ} (hforest : Forest t S U roots)
    (hcover : ∀ v, v < nv t → Forced t S v ∨ v ∈ U) :
    Module.finrank ℝ (pinnedFlex (s.inRotation w) t S) ≤ roots := by
  classical
  let X := s.inRotation w
  let Z := pinnedFlex X t S
  have hnN : nv t ≤ N := ht.order ▸ ht.fits
  let vertex (v : ℕ) (hv : v < nv t) : Fin N := ⟨v,hv.trans_le hnN⟩
  have hX : IsLinePacking X := (s.rotation_facts hm).1
  have edge {v a : ℕ} (hv : v < nv t) (ha : a < nv t) (h : Nbr t v a) :
      (projectiveContactGraph X).Adj (vertex v hv) (vertex a ha) :=
    rotation_neighbor_adj s hm ht hc _ _ h
  have forced {v : ℕ} (h : Forced t S v) :
      ∃ hv : v < nv t, ∀ V : Z, V.val (vertex v hv) = 0 := by
    induction h with
    | @supp d hd => exact ⟨(ht.ends _ (hs _ hd)).1,fun V => V.property.2.2.2 _ hd _ rfl⟩
    | @step v a b _ _ hva hvb hdet ia ib =>
      obtain ⟨ha,hza⟩ := ia
      obtain ⟨hb,hzb⟩ := ib
      have hv := neighbor_bounds ht hn ha hva
      exact ⟨hv,fun V => zero_from_three (horient (vertex v hv) (vertex a ha) (vertex b hb) hdet)
        (V.property.1 _) (pinned_neighbor V (edge hv ha hva) (hza V))
        (pinned_neighbor V (edge hv hb hvb) (hzb V))⟩
  have forest : ∃ gauges : List (Fin N × Space 3), gauges.length = roots ∧
      ∀ v ∈ U, ∃ hv : v < nv t, ∀ V : Z,
        (∀ g ∈ gauges, inner ℝ g.2 (V.val g.1) = 0) → V.val (vertex v hv) = 0 := by
    clear hcover
    induction hforest with
    | nil => exact ⟨[],rfl,by simp⟩
    | @root U r v a _ fa na _ ih =>
      obtain ⟨g,hg,hU⟩ := ih
      obtain ⟨ha,hza⟩ := forced fa
      have hv := neighbor_bounds ht hn ha na
      let i := vertex v hv
      let j := vertex a ha
      let normal := spaceCross (X i) (X j)
      refine ⟨(i,normal)::g,by simp only [List.length_cons,hg],?_⟩
      intro v' h
      rcases List.mem_cons.mp h with rfl | hold
      · refine ⟨hv,fun V hV => ?_⟩
        have hadj := edge hv ha na
        have hnij := ((projectiveContactGraph_adj_iff ..).mp hadj).1
        exact zero_from_cross (hX.1 i) (hX.1 j) ((abs_inner_le_coherence X hnij.symm).trans_lt hX.coherence_lt_one)
          (V.property.1 i) (pinned_neighbor V hadj (hza V)) (hV _ List.mem_cons_self)
      · obtain ⟨hv',hz⟩ := hU _ hold
        exact ⟨hv',fun V hV => hz V fun g' h' => hV _ (List.mem_cons_of_mem _ h')⟩
    | @child U r v a p _ fa na _ hp np hd ih =>
      obtain ⟨g,hg,hU⟩ := ih
      obtain ⟨ha,hza⟩ := forced fa
      obtain ⟨hp',hzp⟩ := hU _ hp
      have hv := neighbor_bounds ht hn ha na
      refine ⟨g,hg,fun v' h => ?_⟩
      rcases List.mem_cons.mp h with rfl | hold
      · exact ⟨hv,fun V hV => zero_from_three (horient (vertex _ hv) (vertex _ ha) (vertex _ hp') hd)
          (V.property.1 _) (pinned_neighbor V (edge hv ha na) (hza V))
          (pinned_neighbor V (edge hp' hv np).symm (hzp V hV))⟩
      · exact hU _ hold
  obtain ⟨g,hg,hU⟩ := forest
  let L : Z →ₗ[ℝ] (Fin g.length → ℝ) := LinearMap.pi fun j =>
    (innerₗ (Space 3) (g.get j).2).comp ((LinearMap.proj (g.get j).1).comp Z.subtype)
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro V hV
    have hmeasure (g' : Fin N × Space 3) (hmem : g' ∈ g) : inner ℝ g'.2 (V.val g'.1) = 0 := by
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hmem
      exact congrFun hV j
    apply Subtype.ext
    funext i
    by_cases hi : i.val < nv t
    · rcases hcover i.val hi with f | u
      · obtain ⟨_,hz⟩ := forced f
        exact hz V
      · obtain ⟨_,hz⟩ := hU _ u
        exact hz V hmeasure
    · exact V.property.2.2.1 i (Nat.le_of_not_gt hi)
  simpa only [Module.finrank_pi,Fintype.card_fin,hg] using LinearMap.finrank_le_finrank_of_injective hL

end LinePackings.Certificates
