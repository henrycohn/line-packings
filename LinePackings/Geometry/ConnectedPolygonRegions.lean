module

public import LinePackings.Geometry.Topology.CyclicPolygonRegions
public import LinePackings.Geometry.Topology.PolygonLocalSides
public import LinePackings.Geometry.ConnectedBoundaryRegions
public import LinePackings.Geometry.TwoLocalSides
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Instances.AddCircle.Real

/-! # The two actual complementary components of the marked planar curve

All previous parity witnesses and closure identities are retained. Actual
local neighborhoods prove connectivity of both whole regions. They are
path connected and precisely the two complementary components; the odd
one is bounded and the even one is unbounded. No disk claim is assumed.
-/

public section

namespace LinePackings

private theorem cyclicPolygon_region_local_sides {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    {U V : Set ℂ} (ho : IsOpen U) (he : IsOpen V) (hd : Disjoint U V)
    (hu : U ∪ V = (Set.range c)ᶜ) (hfU : frontier U = Set.range c) (hfV : frontier V = Set.range c) :
    ∀ z ∈ Set.range c, ∀ N : Set ℂ, IsOpen N → z ∈ N →
      ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
        IsPathConnected (U ∩ W) ∧ IsPathConnected (V ∩ W) := by
  intro z hz N hN hzN
  obtain ⟨W,S,T,hW,hzW,hWN,hS,hT,hSp,hTp,hdis,hcover⟩ :=
    exists_cyclicPolygon_local_sides hn c hc hseg z hz N hN hzN
  have hzU : z ∈ closure U := frontier_subset_closure (hfU.symm ▸ hz)
  have hzV : z ∈ closure V := frontier_subset_closure (hfV.symm ▸ hz)
  have hcases := local_sides_eq_of_two_preconnected_pieces ho he hd hu hW hzW hzU hzV
    hSp.isConnected.isPreconnected hTp.isConnected.isPreconnected hcover
  refine ⟨W,hW,hzW,hWN,?_⟩
  rcases hcases with ⟨hUW,hVW⟩ | ⟨hUW,hVW⟩
  · rw [hUW,hVW]; exact ⟨hSp,hTp⟩
  · rw [hUW,hVW]; exact ⟨hTp,hSp⟩

theorem exists_cyclicPolygon_connected_parity_regions {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) :
    ∃ α : ℂ, α ≠ 0 ∧ Function.Injective (fun i : Fin n => (α*cyclicPolygon c i).im) ∧
    ∃ U V : Set ℂ,
      U = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 1} ∧
      V = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 0} ∧
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
      U ∪ V = (Set.range c)ᶜ ∧ frontier U = Set.range c ∧ frontier V = Set.range c ∧
      IsCompact (closure U) ∧ closure U = Vᶜ ∧ closure V = Uᶜ ∧
      closure U ∩ closure V = Set.range c ∧ closure U ∪ closure V = Set.univ ∧
      interior (closure U) = U ∧ interior (closure V) = V ∧
      IsLocallyConstant (fun z : {z : ℂ // z ∉ Set.range c} =>
        polygonRayParity (fun i => α*cyclicPolygon c i) (α*z.val)) ∧
      IsConnected U ∧ IsConnected V ∧ IsPathConnected U ∧ IsPathConnected V ∧ U ≠ V ∧
      ¬ Bornology.IsBounded V ∧
      (∀ z ∈ Set.range c, ∀ N : Set ℂ, IsOpen N → z ∈ N →
        ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
          IsPathConnected (U ∩ W) ∧ IsPathConnected (V ∩ W)) ∧
      (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
      (∀ x ∈ V, connectedComponentIn (Set.range c)ᶜ x = V) ∧
      (∀ x, x ∉ Set.range c →
        (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) ∧
      Set.range (fun x : {z : ℂ // z ∉ Set.range c} => connectedComponentIn (Set.range c)ᶜ x.val) =
        {U,V} := by
  let : LocallyPathConnectedSpace ℂ := LocallyPathConnectedSpace.of_bases
    (fun _ => Metric.nhds_basis_ball) (fun _ _ hr => Metric.isPathConnected_ball hr)
  obtain ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,
    hcompact,hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant⟩ :=
    exists_cyclicPolygon_parity_regions hn c hc.injective hseg
  have hgerms := cyclicPolygon_region_local_sides hn c hc.injective hseg ho he hd hu hfU hfV
  have hproperU : U ≠ Set.univ := by
    intro hbad
    obtain ⟨v,hv⟩ := hV
    exact Set.disjoint_left.mp hd (hbad.symm ▸ Set.mem_univ v) hv
  have hproperV : V ≠ Set.univ := by
    intro hbad
    obtain ⟨u,hu⟩ := hU
    exact Set.disjoint_left.mp hd hu (hbad.symm ▸ Set.mem_univ u)
  have hCU : IsConnected U := by
    apply isConnected_of_preconnected_frontier_of_local_sides ho hU hproperU
    · rw [hfU]; exact isPreconnected_range hc.continuous
    · intro z hz
      obtain ⟨W,hW,hzW,_,hUW,_⟩ := hgerms z (hfU ▸ hz) Set.univ isOpen_univ (Set.mem_univ z)
      exact ⟨W,hW,hzW,hUW.isConnected.isPreconnected⟩
  have hCV : IsConnected V := by
    apply isConnected_of_preconnected_frontier_of_local_sides he hV hproperV
    · rw [hfV]; exact isPreconnected_range hc.continuous
    · intro z hz
      obtain ⟨W,hW,hzW,_,_,hVW⟩ := hgerms z (hfV ▸ hz) Set.univ isOpen_univ (Set.mem_univ z)
      exact ⟨W,hW,hzW,hVW.isConnected.isPreconnected⟩
  have hne : U ≠ V := by
    intro hbad
    obtain ⟨u,hu⟩ := hU
    exact Set.disjoint_left.mp hd hu (hbad ▸ hu)
  have hVunbounded : ¬ Bornology.IsBounded V := by
    intro hbounded
    have hb := hcompact.isBounded.union hbounded
    rw [hcompU,Set.compl_union_self] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  have hcomponentU (x : ℂ) (hx : x ∈ U) : connectedComponentIn (Set.range c)ᶜ x = U := by
    rw [← hu]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint ho he hd hCU.isPreconnected hx
  have hcomponentV (x : ℂ) (hx : x ∈ V) : connectedComponentIn (Set.range c)ᶜ x = V := by
    rw [← hu,Set.union_comm U V]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint he ho hd.symm hCV.isPreconnected hx
  have hboundedU : Bornology.IsBounded U := hcompact.isBounded.subset subset_closure
  have hcharacterization (x : ℂ) (hx : x ∉ Set.range c) :
      Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U := by
    have hm : x ∈ U ∪ V := by rw [hu]; exact hx
    rcases hm with hxU | hxV
    · rw [hcomponentU x hxU]
      exact ⟨fun _ => hxU,fun _ => hboundedU⟩
    · rw [hcomponentV x hxV]
      exact ⟨fun h => False.elim (hVunbounded h),
        fun h => False.elim (Set.disjoint_left.mp hd h hxV)⟩
  refine ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,hcompact,
    hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant,hCU,hCV,
    ho.isConnected_iff_isPathConnected.mp hCU,he.isConnected_iff_isPathConnected.mp hCV,
    hne,hVunbounded,hgerms,hcomponentU,hcomponentV,hcharacterization,?_⟩
  ext D
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x.val ∈ U ∪ V := by rw [hu]; exact x.property
    exact hx.elim (fun h => Or.inl (hcomponentU _ h)) (fun h => Or.inr (hcomponentV _ h))
  · rintro (hD | hD)
    · subst D
      obtain ⟨u,huU⟩ := hU
      have huB : u ∉ Set.range c := by have hm : u ∈ U ∪ V := Or.inl huU; rw [hu] at hm; exact hm
      exact ⟨⟨u,huB⟩,hcomponentU _ huU⟩
    · subst D
      obtain ⟨v,hvV⟩ := hV
      have hvB : v ∉ Set.range c := by have hm : v ∈ U ∪ V := Or.inr hvV; rw [hu] at hm; exact hm
      exact ⟨⟨v,hvB⟩,hcomponentV _ hvV⟩

end LinePackings
