module

public import LinePackings.Geometry.Circles.CircleSupportingFaces
public import LinePackings.Geometry.Convex.PlanarHeightPencil
public import LinePackings.Geometry.Convex.SupportingPencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exactly two exposed chord neighbors at every circle-hull vertex

The origin is a proved interior point in the eventual translated chart.
The complete supporting pencil has two attained endpoints. Cosphericity
limits each endpoint's entire active set to the vertex and one neighbor;
the parameterization excludes every other exposed chord.
-/

public section

namespace LinePackings

theorem exists_unit_height_cospherical_vertex_support {S : Set ℂ}
    (hcos : EuclideanGeometry.Cospherical S) (hzero : (0 : ℂ) ∈ interior (convexHull ℝ S))
    {p : ℂ} (hp : p ∈ S) :
    ∃ f : ℂ →L[ℝ] ℝ, f ≠ 0 ∧ (∀ x ∈ S, f x ≤ 1) ∧
      {x ∈ S | f x = 1} = {p} ∧ f p = 1 := by
  have hproper : ({p} : Set ℂ) ≠ convexHull ℝ S := by
    intro h
    rw [← h,interior_singleton] at hzero
    exact hzero
  obtain ⟨f,hf,hbound,hsection⟩ := exists_unit_height_exposer hzero
    (isExposed_singleton_of_cospherical hcos hp) (Set.singleton_nonempty p) hproper
  have hfp : f p = 1 := by
    have h : p ∈ ({p} : Set ℂ) := Set.mem_singleton p
    rw [hsection] at h
    exact h.2
  refine ⟨f,hf,fun x hx => hbound x (subset_convexHull ℝ S hx),?_,hfp⟩
  ext x
  constructor
  · rintro ⟨hx,hfx⟩
    rw [hsection]
    exact ⟨subset_convexHull ℝ S hx,hfx⟩
  · rintro rfl
    exact ⟨hp,hfp⟩

theorem cospherical_unit_section_eq_segment {S : Set ℂ}
    (hcos : EuclideanGeometry.Cospherical S) {p q : ℂ}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) (f : ℂ →L[ℝ] ℝ)
    (hbound : ∀ x ∈ S, f x ≤ 1) (hfp : f p = 1) (hfq : f q = 1) :
    {x ∈ convexHull ℝ S | f x = 1} = segment ℝ p q := by
  have hf : f ≠ 0 := by
    intro hz
    simp only [hz,zero_apply,zero_ne_one] at hfp
  have hactive : {x ∈ S | f x = 1} = ({p,q} : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨hx,hfx⟩
      exact eq_or_eq_of_cospherical_level hcos hp hq hx hpq f hf hfp hfq hfx
    · rintro (hx | hx)
      · rw [hx]
        exact ⟨hp,hfp⟩
      · have hxq : x = q := hx
        rw [hxq]
        exact ⟨hq,hfq⟩
  rw [supporting_section_eq_convexHull f hbound,hactive,convexHull_pair]

theorem exists_two_exposed_chord_neighbors_of_origin_interior {S : Set ℂ}
    (hfinite : S.Finite) (hcard : 3 ≤ S.ncard) (hcos : EuclideanGeometry.Cospherical S)
    (hzero : (0 : ℂ) ∈ interior (convexHull ℝ S)) {p : ℂ} (hp : p ∈ S) :
    ∃ q r : ℂ, q ∈ S ∧ r ∈ S ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ∀ w ∈ S, (p ≠ w ∧ IsExposed ℝ (convexHull ℝ S) (segment ℝ p w)) ↔ w = q ∨ w = r := by
  obtain ⟨f₀,_,hf₀,hactive,hfp⟩ := exists_unit_height_cospherical_vertex_support hcos hzero hp
  obtain ⟨g,hg,hgp,hparam⟩ := exists_planar_unit_height_pencil f₀ hfp
  have hvanish : ∀ x ∈ S, f₀ x = 1 → g x = 0 := by
    intro x hx hfx
    have hxp : x = p := by
      have hmem : x ∈ {x ∈ S | f₀ x = 1} := ⟨hx,hfx⟩
      rwa [hactive,Set.mem_singleton_iff] at hmem
    rw [hxp,hgp]
  obtain ⟨a,b,ha,hb,hinterval,⟨q,hq,hgq,hfq,hqa⟩,⟨r,hr,hgr,hfr,hrb⟩,hstrict⟩ :=
    exists_supporting_pencil_interval_of_interior hfinite hzero f₀ g hf₀ hg hvanish
  have hpq : p ≠ q := by
    intro heq
    rw [← heq,hgp] at hgq
    exact (lt_irrefl (0 : ℝ)) hgq
  have hpr : p ≠ r := by
    intro heq
    rw [← heq,hgp] at hgr
    exact (lt_irrefl (0 : ℝ)) hgr
  have hqr : q ≠ r := by
    intro heq
    rw [heq] at hgq
    exact (lt_asymm hgq hgr)
  have hright : ∀ x ∈ S, (f₀+a • g) x ≤ 1 :=
    (hinterval a).mpr ⟨by linarith only [ha,hb],le_rfl⟩
  have hleft : ∀ x ∈ S, (f₀+(-b) • g) x ≤ 1 :=
    (hinterval (-b)).mpr ⟨le_rfl,by linarith only [ha,hb]⟩
  have hpRight : (f₀+a • g) p = 1 := supporting_pencil_preserves_active f₀ g hvanish a hp hfp
  have hpLeft : (f₀+(-b) • g) p = 1 := supporting_pencil_preserves_active f₀ g hvanish (-b) hp hfp
  have hrightSection := cospherical_unit_section_eq_segment hcos hp hq hpq (f₀+a • g) hright hpRight hqa
  have hleftSection := cospherical_unit_section_eq_segment hcos hp hr hpr (f₀+(-b) • g) hleft hpLeft hrb
  have hqExposed : IsExposed ℝ (convexHull ℝ S) (segment ℝ p q) := by
    rw [← hrightSection]
    exact isExposed_supporting_section _ (linear_le_on_convexHull _ hright)
  have hrExposed : IsExposed ℝ (convexHull ℝ S) (segment ℝ p r) := by
    rw [← hleftSection]
    exact isExposed_supporting_section _ (linear_le_on_convexHull _ hleft)
  refine ⟨q,r,hq,hr,hpq,hpr,hqr,?_⟩
  intro w hw
  constructor
  · rintro ⟨hpw,hwExposed⟩
    obtain ⟨f,_,hf,hsection⟩ := exists_unit_height_exposer hzero hwExposed
      ⟨p,left_mem_segment ℝ p w⟩ (segment_ne_convexHull_of_cospherical hcos hcard hp hw)
    have hfp' : f p = 1 := by
      have h := left_mem_segment ℝ p w
      rw [hsection] at h
      exact h.2
    have hfw : f w = 1 := by
      have h := right_mem_segment ℝ p w
      rw [hsection] at h
      exact h.2
    obtain ⟨t,ht,_⟩ := (hparam f).mp hfp'
    have hbounds : -b ≤ t ∧ t ≤ a := (hinterval t).mp (by
      intro x hx
      rw [← ht]
      exact hf x (subset_convexHull ℝ S hx))
    rw [ht] at hfw
    by_cases htleft : t = -b
    · have hwseg : w ∈ segment ℝ p r := by
        rw [← hleftSection]
        exact ⟨subset_convexHull ℝ S hw,htleft ▸ hfw⟩
      have hwpair : w ∈ ({p,r} : Set ℂ) := by
        rw [← cospherical_inter_segment hcos hp hr]
        exact ⟨hw,hwseg⟩
      rcases hwpair with hwp | hwr
      · exact False.elim (hpw hwp.symm)
      · exact Or.inr hwr
    by_cases htright : t = a
    · have hwseg : w ∈ segment ℝ p q := by
        rw [← hrightSection]
        exact ⟨subset_convexHull ℝ S hw,htright ▸ hfw⟩
      have hwpair : w ∈ ({p,q} : Set ℂ) := by
        rw [← cospherical_inter_segment hcos hp hq]
        exact ⟨hw,hwseg⟩
      rcases hwpair with hwp | hwq
      · exact False.elim (hpw hwp.symm)
      · exact Or.inl hwq
    have hinactive : f₀ w < 1 := by
      apply lt_of_le_of_ne (hf₀ w hw)
      intro heq
      have hmem : w ∈ {x ∈ S | f₀ x = 1} := ⟨hw,heq⟩
      rw [hactive,Set.mem_singleton_iff] at hmem
      exact hpw hmem.symm
    have hless := hstrict t (lt_of_le_of_ne hbounds.1 (Ne.symm htleft))
      (lt_of_le_of_ne hbounds.2 htright) w hw hinactive
    exact False.elim ((ne_of_lt hless) hfw)
  · rintro (rfl | rfl)
    · exact ⟨hpq,hqExposed⟩
    · exact ⟨hpr,hrExposed⟩

end LinePackings
