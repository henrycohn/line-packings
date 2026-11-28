module

public import LinePackings.Census.EightCatalogue

/-! # The remaining corner-weight budget of a face prefix -/

public section

namespace LinePackings.Census

private theorem faceCornerWeight_le_five (n : ℕ) : faceCornerWeight n ≤ 5 := by
  unfold faceCornerWeight
  split
  · decide
  · split <;> decide

private theorem weight_sum_le_five_mul_count (cycle v : ℕ) (faces : List (List ℕ)) :
    ((faces.filter (fun face => (face.map (quotient cycle)).contains v)).map
      (fun face => faceCornerWeight face.length)).sum ≤
      5 * (faces.flatMap (fun face => face.map (quotient cycle))).count v := by
  induction faces with
  | nil => simp
  | cons face faces ih =>
    simp only [List.filter_cons, List.flatMap_cons, List.count_append]
    split
    next h =>
      have hcount := List.count_pos_iff.mpr (List.contains_iff_mem.mp h)
      have hweight := faceCornerWeight_le_five face.length
      simp only [List.map_cons, List.sum_cons]
      omega
    next => omega

theorem cornerWeight_le_five_mul_corners (cycle : ℕ) (s : RawState) (v : ℕ) :
    cornerWeight cycle s v ≤ 5 * corners cycle s v :=
  weight_sum_le_five_mul_count cycle v s.faces

/-- Every added corner contributes at most five to the final weight.
The bound uses all faces that could still meet the vertex. -/
theorem ten_lt_cornerWeight_budget {cycle v limit : ℕ} {partialState complete : RawState}
    {suffix : List (List ℕ)} (hfaces : complete.faces = partialState.faces ++ suffix)
    (hcorners : corners cycle complete v ≤ limit)
    (hweight : 10 < cornerWeight cycle complete v) :
    10 < cornerWeight cycle partialState v + 5 * (limit - corners cycle partialState v) := by
  have hsum := weight_sum_le_five_mul_count cycle v suffix
  unfold corners at hcorners ⊢
  unfold cornerWeight at hweight ⊢
  simp only [hfaces, List.flatMap_append, List.count_append,
    List.filter_append, List.map_append, List.sum_append] at hcorners hweight
  omega

/-- A completion in which no further face meets a vertex leaves its weight fixed. -/
theorem cornerWeight_eq_of_unvisited_suffix {cycle v : ℕ} {partialState complete : RawState}
    {suffix : List (List ℕ)} (hfaces : complete.faces = partialState.faces ++ suffix)
    (hsealed : ∀ face ∈ suffix, v ∉ face.map (quotient cycle)) :
    cornerWeight cycle complete v = cornerWeight cycle partialState v := by
  have hempty : suffix.filter (fun face => (face.map (quotient cycle)).contains v) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro face hf
    obtain ⟨hmem, hhit⟩ := List.mem_filter.mp hf
    exact hsealed face hmem (List.contains_iff_mem.mp hhit)
  simp only [cornerWeight, hfaces, List.filter_append, hempty, List.append_nil]

end LinePackings.Census
