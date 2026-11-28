module

public import LinePackings.Geometry.Contact.ContactFacetConeSections

/-! # Literal unions of original facets and their cones

Both unions are empty for an empty index family. The cone union is a set,
not a replacement convex hull; equality with its hull is proved only under
nonemptiness and an independently established convexity hypothesis.
-/

public section

namespace LinePackings

variable {N : ℕ}

@[expose] def facetBlockSphere (P : LinePacking 3 N) (J : Set (contactCoreFacets P)) :
    Set (UnitSphere (Space 3)) :=
  ⋃ F ∈ J, {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val}

@[expose] def facetBlockCone (P : LinePacking 3 N) (J : Set (contactCoreFacets P)) :
    Set (Space 3) :=
  ⋃ F ∈ J, (PointedCone.hull ℝ F.val : Set (Space 3))

theorem mem_facetBlockSphere (P : LinePacking 3 N) (J : Set (contactCoreFacets P))
    (z : UnitSphere (Space 3)) :
    z ∈ facetBlockSphere P J ↔ ∃ F ∈ J, z.val ∈ NormedSpace.normalize '' F.val := by
  simp only [facetBlockSphere,Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]

theorem mem_facetBlockCone (P : LinePacking 3 N) (J : Set (contactCoreFacets P)) (x : Space 3) :
    x ∈ facetBlockCone P J ↔ ∃ F ∈ J, x ∈ PointedCone.hull ℝ F.val := by
  simp only [facetBlockCone,Set.mem_iUnion,exists_prop,SetLike.mem_coe]

theorem facetBlockSphere_empty (P : LinePacking 3 N) : facetBlockSphere P ∅ = ∅ := by
  ext z
  simp only [mem_facetBlockSphere,Set.mem_empty_iff_false,false_and,exists_false]

theorem facetBlockCone_empty (P : LinePacking 3 N) : facetBlockCone P ∅ = ∅ := by
  ext x
  simp only [mem_facetBlockCone,Set.mem_empty_iff_false,false_and,exists_false]

theorem facetBlockSphere_singleton (P : LinePacking 3 N) (F : contactCoreFacets P) :
    facetBlockSphere P {F} = {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} := by
  ext z
  simp only [mem_facetBlockSphere,Set.mem_singleton_iff,exists_eq_left,Set.mem_ofPred_eq]

theorem facetBlockCone_singleton (P : LinePacking 3 N) (F : contactCoreFacets P) :
    facetBlockCone P {F} = (PointedCone.hull ℝ F.val : Set (Space 3)) := by
  ext x
  simp only [mem_facetBlockCone,Set.mem_singleton_iff,exists_eq_left,SetLike.mem_coe]

theorem facetBlockSphere_insert (P : LinePacking 3 N) (J : Set (contactCoreFacets P))
    (G : contactCoreFacets P) :
    facetBlockSphere P (insert G J) = facetBlockSphere P J ∪
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val} := by
  ext z
  simp only [mem_facetBlockSphere,Set.mem_insert_iff,Set.mem_union,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F,rfl | hF,hz⟩
    · exact Or.inr hz
    · exact Or.inl ⟨F,hF,hz⟩
  · rintro (⟨F,hF,hz⟩ | hz)
    · exact ⟨F,Or.inr hF,hz⟩
    · exact ⟨G,Or.inl rfl,hz⟩

theorem facetBlockCone_insert (P : LinePacking 3 N) (J : Set (contactCoreFacets P))
    (G : contactCoreFacets P) :
    facetBlockCone P (insert G J) = facetBlockCone P J ∪ (PointedCone.hull ℝ G.val : Set (Space 3)) := by
  ext x
  simp only [mem_facetBlockCone,Set.mem_insert_iff,Set.mem_union]
  constructor
  · rintro ⟨F,rfl | hF,hx⟩
    · exact Or.inr hx
    · exact Or.inl ⟨F,hF,hx⟩
  · rintro (⟨F,hF,hx⟩ | hx)
    · exact ⟨F,Or.inr hF,hx⟩
    · exact ⟨G,Or.inl rfl,hx⟩

theorem normalize_facet_subset_facetBlockSphere (P : LinePacking 3 N)
    {J : Set (contactCoreFacets P)} {F : contactCoreFacets P} (hF : F ∈ J) :
    {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} ⊆ facetBlockSphere P J :=
  fun _ hz => (mem_facetBlockSphere P J _).mpr ⟨F,hF,hz⟩

theorem facet_cone_subset_facetBlockCone (P : LinePacking 3 N)
    {J : Set (contactCoreFacets P)} {F : contactCoreFacets P} (hF : F ∈ J) :
    (PointedCone.hull ℝ F.val : Set (Space 3)) ⊆ facetBlockCone P J :=
  fun _ hx => (mem_facetBlockCone P J _).mpr ⟨F,hF,hx⟩

theorem facetBlockCone_unit_section (P : LinePacking 3 N) (J : Set (contactCoreFacets P)) :
    {z : UnitSphere (Space 3) | z.val ∈ facetBlockCone P J} = facetBlockSphere P J := by
  ext z
  simp only [Set.mem_ofPred_eq,mem_facetBlockCone,mem_facetBlockSphere]
  constructor
  · rintro ⟨F,hF,hz⟩
    exact ⟨F,hF,(Set.ext_iff.mp (contactCoreFacet_cone_unit_section P F.property) z).mp hz⟩
  · rintro ⟨F,hF,hz⟩
    exact ⟨F,hF,(Set.ext_iff.mp (contactCoreFacet_cone_unit_section P F.property) z).mpr hz⟩

theorem zero_mem_facetBlockCone_iff (P : LinePacking 3 N) (J : Set (contactCoreFacets P)) :
    (0 : Space 3) ∈ facetBlockCone P J ↔ J.Nonempty := by
  rw [mem_facetBlockCone]
  exact ⟨fun ⟨F,hF,_⟩ => ⟨F,hF⟩,fun ⟨F,hF⟩ => ⟨F,hF,(PointedCone.hull ℝ F.val).zero_mem⟩⟩

theorem smul_mem_facetBlockCone (P : LinePacking 3 N) {J : Set (contactCoreFacets P)}
    {t : ℝ} (ht : 0 ≤ t) {x : Space 3} (hx : x ∈ facetBlockCone P J) :
    t • x ∈ facetBlockCone P J := by
  obtain ⟨F,hF,hx⟩ := (mem_facetBlockCone P J x).mp hx
  exact (mem_facetBlockCone P J _).mpr ⟨F,hF,PointedCone.smul_mem _ ht hx⟩

theorem normalize_mem_facetBlockCone_iff (P : LinePacking 3 N) (J : Set (contactCoreFacets P))
    (x : Space 3) : NormedSpace.normalize x ∈ facetBlockCone P J ↔ x ∈ facetBlockCone P J := by
  simp only [mem_facetBlockCone,normalize_mem_pointedCone_iff]

theorem coneHull_facetBlockCone (P : LinePacking 3 N) {J : Set (contactCoreFacets P)}
    (hne : J.Nonempty) (hconv : Convex ℝ (facetBlockCone P J)) :
    (PointedCone.hull ℝ (facetBlockCone P J) : Set (Space 3)) = facetBlockCone P J := by
  rw [coneHull_eq_nonnegativeRayUnion ⟨0,(zero_mem_facetBlockCone_iff P J).mpr hne⟩ hconv]
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,t,ht,rfl⟩
    exact smul_mem_facetBlockCone P ht hy
  · intro x hx
    exact ⟨x,hx,1,zero_le_one,one_smul ℝ x⟩

end LinePackings
