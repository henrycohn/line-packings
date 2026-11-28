module

public import LinePackings.Geometry.PrefixArcCircles
public import LinePackings.Geometry.Circles.CircleSplitArcs

/-! # The two complete circle boundaries along the same proper arc

The first closing interval traverses the entire supplied arc backwards;
the second traverses it forwards. Both original circle intervals retain
every old value, including the closing seam. The exact common image is
the whole supplied arc, without any filled-region assumption.
-/

public section

namespace LinePackings

theorem arc_inter_curve_eq_endpoints {E : Type*} {p : ℝ}
    (c : AddCircle p → E) (a b : AddCircle p) (A : unitInterval → E)
    (hA0 : A 0 = c a) (hA1 : A 1 = c b)
    (havoid : ∀ t, t ≠ 0 → t ≠ 1 → A t ∉ Set.range c) :
    Set.range A ∩ Set.range c = {c a,c b} := by
  apply Set.Subset.antisymm
  · rintro z ⟨⟨t,rfl⟩,hz⟩
    by_cases ht0 : t = 0
    · exact Set.mem_insert_iff.mpr (Or.inl ((congrArg A ht0).trans hA0))
    · by_cases ht1 : t = 1
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr ((congrArg A ht1).trans hA1)))
      · exact False.elim (havoid t ht0 ht1 hz)
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · rw [hz]
      exact ⟨⟨0,hA0⟩,Set.mem_range_self a⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨⟨1,hA1⟩,Set.mem_range_self b⟩

theorem exists_split_arc_circles {E : Type*} [TopologicalSpace E] [T2Space E]
    {p m l : ℝ} (hm : 0 < m) (hmp : m < p) (hl : 0 < l)
    (c : AddCircle p → E) (hc : Topology.IsClosedEmbedding c) (a : AddCircle p)
    (A : unitInterval → E) (hA : Topology.IsClosedEmbedding A)
    (hA0 : A 0 = c a) (hA1 : A 1 = c ((m : AddCircle p)+a))
    (havoid : ∀ t, t ≠ 0 → t ≠ 1 → A t ∉ Set.range c) :
    ∃ F : AddCircle (m+l) → E, ∃ G : AddCircle (p-m+l) → E,
      Topology.IsClosedEmbedding F ∧ Topology.IsClosedEmbedding G ∧
      (∀ x ∈ Set.Icc 0 m, F (x : AddCircle (m+l)) = c ((x : AddCircle p)+a)) ∧
      (∀ t : unitInterval, F ((m+l*(t : ℝ) : ℝ) : AddCircle (m+l)) = A (unitInterval.symm t)) ∧
      (∀ x ∈ Set.Icc 0 (p-m), G (x : AddCircle (p-m+l)) = c (((m+x : ℝ) : AddCircle p)+a)) ∧
      (∀ t : unitInterval, G ((p-m+l*(t : ℝ) : ℝ) : AddCircle (p-m+l)) = A t) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc 0 m ∪ Set.range A ∧
      Set.range G = (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc m p ∪ Set.range A ∧
      Set.range F ∩ Set.range G = Set.range A ∧
      Set.range F ∪ Set.range G = Set.range c ∪ Set.range A ∧
      Set.range A ∩ Set.range c = {c a,c ((m : AddCircle p)+a)} ∧
      ∀ t : unitInterval, F ((m+l*(t : ℝ) : ℝ) : AddCircle (m+l)) =
        G ((p-m+l*(unitInterval.symm t : ℝ) : ℝ) : AddCircle (p-m+l)) := by
  let B (t : unitInterval) := A (unitInterval.symm t)
  have hB : Topology.IsClosedEmbedding B := hA.comp unitInterval.symmHomeomorph.isClosedEmbedding
  have hB0 : B 0 = c ((m : AddCircle p)+a) := by
    change A (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,hA1]
  have hB1 : B 1 = c a := by
    change A (unitInterval.symm 1) = _
    rw [unitInterval.symm_one,hA0]
  have hBavoid (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : B t ∉ Set.range c :=
    havoid (unitInterval.symm t) (fun h => ht1 (unitInterval.symm_eq_zero.mp h))
      (fun h => ht0 (unitInterval.symm_eq_one.mp h))
  have hBrange : Set.range B = Set.range A := unitInterval.symm_bijective.surjective.range_comp A
  obtain ⟨F,⟨hF,hFleft,hFclose,hFrange⟩,_⟩ :=
    existsUnique_prefix_arc_circle hm hmp hl c hc a B hB hB0 hB1 hBavoid
  let q := p-m
  let b : AddCircle p := (m : AddCircle p)+a
  have hq : 0 < q := sub_pos.mpr hmp
  have hqp : q < p := by change p-m < p; linarith only [hm]
  have hcend : c ((q : AddCircle p)+b) = c a := congrArg c (addCircle_complement_add a)
  obtain ⟨G,⟨hG,hGleft,hGclose,hGrange⟩,_⟩ := existsUnique_prefix_arc_circle hq hqp hl c hc b
    A hA (hA0.trans hcend.symm) hA1 havoid
  have hleftG (x : ℝ) (hx : x ∈ Set.Icc 0 (p-m)) :
      G (x : AddCircle (p-m+l)) = c (((m+x : ℝ) : AddCircle p)+a) := by
    have h := hGleft x hx
    rw [AddCircle.coe_add]
    exact h.trans (congrArg c (by simpa only [add_assoc] using
      (add_left_comm (x : AddCircle p) (m : AddCircle p) a)))
  have hGrange' : Set.range G =
      (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc m p ∪ Set.range A := by
    exact hGrange.trans (congrArg (fun S => S ∪ Set.range A) (circle_suffix_arc_image c a))
  rw [hBrange] at hFrange
  have harcInter := circle_split_arc_inter (hm.trans hmp) hm.le hmp.le c hc.injective a
  have harcUnion := circle_split_arc_union (hm.trans hmp) hm.le hmp.le c a
  have hpair : {c a,c ((m : AddCircle p)+a)} ⊆ Set.range A := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz | hz
    · exact ⟨0,hA0.trans hz.symm⟩
    · exact ⟨1,hA1.trans (Set.mem_singleton_iff.mp hz).symm⟩
  have hinter : Set.range F ∩ Set.range G = Set.range A := by
    rw [hFrange,hGrange']
    apply Set.Subset.antisymm
    · rintro z ⟨hz₁,hz₂⟩
      rcases hz₁ with hleft | hA
      · rcases hz₂ with hright | hA
        · exact hpair (harcInter ▸ ⟨hleft,hright⟩)
        · exact hA
      · exact hA
    · intro z hz
      exact ⟨Or.inr hz,Or.inr hz⟩
  have hunion : Set.range F ∪ Set.range G = Set.range c ∪ Set.range A := by
    rw [hFrange,hGrange']
    ext z
    constructor
    · rintro ((hleft | hA) | (hright | hA))
      · exact Or.inl (harcUnion ▸ Or.inl hleft)
      · exact Or.inr hA
      · exact Or.inl (harcUnion ▸ Or.inr hright)
      · exact Or.inr hA
    · rintro (hcurve | hA)
      · have h := harcUnion.symm ▸ hcurve
        exact h.elim (fun hleft => Or.inl (Or.inl hleft)) (fun hright => Or.inr (Or.inl hright))
      · exact Or.inl (Or.inr hA)
  refine ⟨F,G,hF,hG,hFleft,hFclose,hleftG,hGclose,hFrange,hGrange',hinter,hunion,
    arc_inter_curve_eq_endpoints c a ((m : AddCircle p)+a) A hA0 hA1 havoid,?_⟩
  intro t
  exact (hFclose t).trans (hGclose (unitInterval.symm t)).symm

theorem exists_nat_split_arc_circles {E : Type*} [TopologicalSpace E] [T2Space E]
    {n m q l : ℕ} (hm : 0 < m) (hq : 0 < q) (hl : 0 < l) (hsum : m+q = n)
    (c : AddCircle (n : ℝ) → E) (hc : Topology.IsClosedEmbedding c) (a : AddCircle (n : ℝ))
    (A : unitInterval → E) (hA : Topology.IsClosedEmbedding A)
    (hA0 : A 0 = c a) (hA1 : A 1 = c (((m : ℝ) : AddCircle (n : ℝ))+a))
    (havoid : ∀ t, t ≠ 0 → t ≠ 1 → A t ∉ Set.range c) :
    ∃ F : AddCircle ((m+l : ℕ) : ℝ) → E, ∃ G : AddCircle ((q+l : ℕ) : ℝ) → E,
      Topology.IsClosedEmbedding F ∧ Topology.IsClosedEmbedding G ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+l : ℕ) : ℝ)) = c ((x : AddCircle (n : ℝ))+a)) ∧
      (∀ t : unitInterval, F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = A (unitInterval.symm t)) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), G (x : AddCircle ((q+l : ℕ) : ℝ)) = c ((((m : ℝ)+x : ℝ) : AddCircle (n : ℝ))+a)) ∧
      (∀ t : unitInterval, G (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)) = A t) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+a)) '' Set.Icc 0 (m : ℝ) ∪ Set.range A ∧
      Set.range G = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+a)) '' Set.Icc (m : ℝ) (n : ℝ) ∪ Set.range A ∧
      Set.range F ∩ Set.range G = Set.range A ∧
      Set.range F ∪ Set.range G = Set.range c ∪ Set.range A ∧
      Set.range A ∩ Set.range c = {c a,c (((m : ℝ) : AddCircle (n : ℝ))+a)} ∧
      ∀ t : unitInterval,
        F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) =
          G (((q : ℝ)+(l : ℝ)*(unitInterval.symm t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmnR : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega : m < n)
  have hsR : (m : ℝ)+(q : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hdiff : (n : ℝ)-(m : ℝ) = (q : ℝ) := by linarith only [hsR]
  have h := exists_split_arc_circles hmR hmnR (Nat.cast_pos.mpr hl) c hc a A hA hA0 hA1 havoid
  rw [hdiff] at h
  have hml : ((m+l : ℕ) : ℝ) = (m : ℝ)+(l : ℝ) := Nat.cast_add m l
  have hql : ((q+l : ℕ) : ℝ) = (q : ℝ)+(l : ℝ) := Nat.cast_add q l
  rw [hml,hql]
  exact h

end LinePackings
