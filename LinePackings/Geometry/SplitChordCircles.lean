module

public import LinePackings.Geometry.PrefixChordCircles
public import LinePackings.Geometry.Circles.CircleSplitArcs

/-! # The two embedded circles obtained from one old curve and its chord

Both full old arcs and both opposite closing parameters are retained. The
whole child images intersect in exactly the entire chord and their union is
the whole old curve together with that chord. No filled region is assumed.
-/

public section

namespace LinePackings

theorem exists_split_chord_circles {p m : ℝ} (hm : 0 < m) (hmp : m < p)
    (c : AddCircle p → ℂ) (hc : Topology.IsClosedEmbedding c) (a : AddCircle p)
    (havoid : Disjoint (openSegment ℝ (c a) (c ((m : AddCircle p)+a))) (Set.range c)) :
    ∃ F : AddCircle (m+1) → ℂ, ∃ G : AddCircle (p-m+1) → ℂ,
      Topology.IsClosedEmbedding F ∧ Topology.IsClosedEmbedding G ∧
      (∀ x ∈ Set.Icc 0 m, F (x : AddCircle (m+1)) = c ((x : AddCircle p)+a)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F ((m+t : ℝ) : AddCircle (m+1)) =
        AffineMap.lineMap (c ((m : AddCircle p)+a)) (c a) t) ∧
      (∀ x ∈ Set.Icc 0 (p-m), G (x : AddCircle (p-m+1)) = c (((m+x : ℝ) : AddCircle p)+a)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, G ((p-m+t : ℝ) : AddCircle (p-m+1)) =
        AffineMap.lineMap (c a) (c ((m : AddCircle p)+a)) t) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc 0 m ∪
        segment ℝ (c a) (c ((m : AddCircle p)+a)) ∧
      Set.range G = (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc m p ∪
        segment ℝ (c a) (c ((m : AddCircle p)+a)) ∧
      Set.range F ∩ Set.range G = segment ℝ (c a) (c ((m : AddCircle p)+a)) ∧
      Set.range F ∪ Set.range G = Set.range c ∪ segment ℝ (c a) (c ((m : AddCircle p)+a)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        F ((m+t : ℝ) : AddCircle (m+1)) =
          G ((p-m+(1-t) : ℝ) : AddCircle (p-m+1)) := by
  let q := p-m
  let b : AddCircle p := (m : AddCircle p)+a
  have hq : 0 < q := sub_pos.mpr hmp
  have hqp : q < p := by change p-m < p; linarith only [hm]
  have hend : (q : AddCircle p)+b = a := addCircle_complement_add a
  have hcend : c ((q : AddCircle p)+b) = c a := congrArg c hend
  have havoid' : Disjoint (openSegment ℝ (c b) (c ((q : AddCircle p)+b))) (Set.range c) := by
    rw [hcend,openSegment_symm]
    exact havoid
  obtain ⟨F,⟨hF,hFleft,hFclose,hFrange⟩,_⟩ := existsUnique_prefix_chord_circle hm hmp c hc a havoid
  obtain ⟨G,⟨hG,hGleft,hGclose,hGrange⟩,_⟩ := existsUnique_prefix_chord_circle hq hqp c hc b havoid'
  have hleftG (x : ℝ) (hx : x ∈ Set.Icc 0 (p-m)) :
      G (x : AddCircle (p-m+1)) = c (((m+x : ℝ) : AddCircle p)+a) := by
    have h := hGleft x hx
    rw [AddCircle.coe_add]
    exact h.trans (congrArg c (by simpa only [add_assoc] using
      (add_left_comm (x : AddCircle p) (m : AddCircle p) a)))
  have hcloseG (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      G ((p-m+t : ℝ) : AddCircle (p-m+1)) = AffineMap.lineMap (c a) (c ((m : AddCircle p)+a)) t := by
    have h := hGclose t ht
    rw [hcend] at h
    exact h
  have hGrange' : Set.range G =
      (fun x : ℝ => c ((x : AddCircle p)+a)) '' Set.Icc m p ∪
        segment ℝ (c a) (c ((m : AddCircle p)+a)) := by
    calc
      Set.range G = ((fun x : ℝ => c ((x : AddCircle p)+((m : AddCircle p)+a))) '' Set.Icc 0 (p-m)) ∪
          segment ℝ (c b) (c ((q : AddCircle p)+b)) := hGrange
      _ = _ := by rw [circle_suffix_arc_image,hcend,segment_symm ℝ (c b) (c a)]
  have harcInter := circle_split_arc_inter (hm.trans hmp) hm.le hmp.le c hc.injective a
  have harcUnion := circle_split_arc_union (hm.trans hmp) hm.le hmp.le c a
  have hpair : {c a,c ((m : AddCircle p)+a)} ⊆ segment ℝ (c a) (c ((m : AddCircle p)+a)) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · rw [h]
      exact left_mem_segment ℝ _ _
    · rw [Set.mem_singleton_iff.mp h]
      exact right_mem_segment ℝ _ _
  have hinter : Set.range F ∩ Set.range G = segment ℝ (c a) (c ((m : AddCircle p)+a)) := by
    rw [hFrange,hGrange']
    apply Set.Subset.antisymm
    · intro z hz
      rcases hz.1 with hA | hD
      · rcases hz.2 with hB | hD
        · exact hpair (harcInter ▸ ⟨hA,hB⟩)
        · exact hD
      · exact hD
    · intro z hz
      exact ⟨Or.inr hz,Or.inr hz⟩
  have hunion : Set.range F ∪ Set.range G =
      Set.range c ∪ segment ℝ (c a) (c ((m : AddCircle p)+a)) := by
    rw [hFrange,hGrange']
    ext z
    constructor
    · rintro ((hA | hD) | (hB | hD))
      · exact Or.inl (harcUnion ▸ Or.inl hA)
      · exact Or.inr hD
      · exact Or.inl (harcUnion ▸ Or.inr hB)
      · exact Or.inr hD
    · rintro (hC | hD)
      · have h := harcUnion.symm ▸ hC
        exact h.elim (fun hA => Or.inl (Or.inl hA)) (fun hB => Or.inr (Or.inl hB))
      · exact Or.inl (Or.inr hD)
  refine ⟨F,G,hF,hG,hFleft,hFclose,hleftG,hcloseG,hFrange,hGrange',hinter,hunion,?_⟩
  intro t ht
  have ht' : 1-t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2,by linarith only [ht.1]⟩
  exact (hFclose t ht).trans ((hcloseG (1-t) ht').trans
    (AffineMap.lineMap_apply_one_sub (c a) (c ((m : AddCircle p)+a)) t)).symm

theorem exists_nat_split_chord_circles {n m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hsum : m+q = n) (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (a : AddCircle (n : ℝ))
    (havoid : Disjoint (openSegment ℝ (c a) (c (((m : ℝ) : AddCircle (n : ℝ))+a))) (Set.range c)) :
    ∃ F : AddCircle ((m+1 : ℕ) : ℝ) → ℂ, ∃ G : AddCircle ((q+1 : ℕ) : ℝ) → ℂ,
      Topology.IsClosedEmbedding F ∧ Topology.IsClosedEmbedding G ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+1 : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+a)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F (((m : ℝ)+t : ℝ) : AddCircle ((m+1 : ℕ) : ℝ)) =
        AffineMap.lineMap (c (((m : ℝ) : AddCircle (n : ℝ))+a)) (c a) t) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), G (x : AddCircle ((q+1 : ℕ) : ℝ)) =
        c ((((m : ℝ)+x : ℝ) : AddCircle (n : ℝ))+a)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, G (((q : ℝ)+t : ℝ) : AddCircle ((q+1 : ℕ) : ℝ)) =
        AffineMap.lineMap (c a) (c (((m : ℝ) : AddCircle (n : ℝ))+a)) t) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+a)) '' Set.Icc 0 (m : ℝ) ∪
        segment ℝ (c a) (c (((m : ℝ) : AddCircle (n : ℝ))+a)) ∧
      Set.range G = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+a)) '' Set.Icc (m : ℝ) (n : ℝ) ∪
        segment ℝ (c a) (c (((m : ℝ) : AddCircle (n : ℝ))+a)) ∧
      Set.range F ∩ Set.range G = segment ℝ (c a) (c (((m : ℝ) : AddCircle (n : ℝ))+a)) ∧
      Set.range F ∪ Set.range G = Set.range c ∪ segment ℝ (c a) (c (((m : ℝ) : AddCircle (n : ℝ))+a)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        F (((m : ℝ)+t : ℝ) : AddCircle ((m+1 : ℕ) : ℝ)) =
          G (((q : ℝ)+(1-t) : ℝ) : AddCircle ((q+1 : ℕ) : ℝ)) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmn : m < n := by omega
  have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hsR : (m : ℝ)+(q : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hdiff : (n : ℝ)-(m : ℝ) = (q : ℝ) := by linarith only [hsR]
  have h := exists_split_chord_circles hmR hmnR c hc a havoid
  rw [hdiff] at h
  have hmcast : ((m+1 : ℕ) : ℝ) = (m : ℝ)+1 := by rw [Nat.cast_add,Nat.cast_one]
  have hqcast : ((q+1 : ℕ) : ℝ) = (q : ℝ)+1 := by rw [Nat.cast_add,Nat.cast_one]
  rw [hmcast,hqcast]
  exact h


end LinePackings
