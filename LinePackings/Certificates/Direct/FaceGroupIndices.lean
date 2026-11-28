module

public import LinePackings.Certificates.Direct.FaceCases

@[expose] public section

namespace LinePackings.DirectSubgraphs

/-- Enumerate only the stored indices and retain those that the grouped lookup finds. -/
def faceGroupIndices {N : ℕ} {bounds : ScaledIntervals.Bounds} {table : List ℕ}
    (groups : Array (List (FaceCase N bounds table))) (limit : ℕ) : List ℕ :=
  (groups.toList.flatMap (List.map FaceCase.index)).filter
    (fun i => (findFaceCase? groups limit i).isSome)

theorem mem_faceGroupIndices_iff {N : ℕ} {bounds : ScaledIntervals.Bounds} {table : List ℕ}
    {groups : Array (List (FaceCase N bounds table))} {limit i : ℕ} :
    i ∈ faceGroupIndices groups limit ↔ ∃ c, findFaceCase? groups limit i = some c := by
  rw [faceGroupIndices, List.mem_filter, Option.isSome_iff_exists]
  refine ⟨And.right, fun ⟨c, hc⟩ => ⟨?_, c, hc⟩⟩
  have hindex := index_of_findFaceCase? hc
  unfold findFaceCase? at hc
  split at hc
  · obtain ⟨g, hg, hfind⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨hb, rfl⟩ := Array.getElem?_eq_some_iff.mp hg
    exact List.mem_flatMap.mpr ⟨_, Array.getElem_mem_toList hb,
      List.mem_map.mpr ⟨c, List.mem_of_find?_eq_some hfind, hindex⟩⟩
  · contradiction

end LinePackings.DirectSubgraphs
