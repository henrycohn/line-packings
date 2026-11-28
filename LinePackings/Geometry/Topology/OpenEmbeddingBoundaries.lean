module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Closure

/-! # Whole interior and frontier images under open embeddings

Interiors transport directly. Frontier transport additionally uses the
closedness of the entire image, so no boundary outside the open range is
lost. The actual facet application supplies this by compactness.
-/

public section

namespace LinePackings

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem image_frontier_of_isOpenEmbedding {f : X → Y} (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hclosed : IsClosed (f '' C)) : f '' frontier C = frontier (f '' C) := by
  have hpre := hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous (f '' C)
  rw [Set.preimage_image_eq _ hf.injective] at hpre
  calc
    f '' frontier C = f '' (f ⁻¹' frontier (f '' C)) := congrArg (Set.image f) hpre.symm
    _ = frontier (f '' C) := Set.image_preimage_eq_of_subset
      (hclosed.frontier_subset.trans (Set.image_subset_range _ _))

theorem image_interior_of_isOpenEmbedding {f : X → Y} (hf : Topology.IsOpenEmbedding f)
    (C : Set X) : f '' interior C = interior (f '' C) := by
  have hpre := hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous (f '' C)
  rw [Set.preimage_image_eq _ hf.injective] at hpre
  calc
    f '' interior C = f '' (f ⁻¹' interior (f '' C)) := congrArg (Set.image f) hpre.symm
    _ = interior (f '' C) := Set.image_preimage_eq_of_subset
      (interior_subset.trans (Set.image_subset_range _ _))

end LinePackings
