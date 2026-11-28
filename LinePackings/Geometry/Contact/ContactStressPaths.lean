module

public import LinePackings.Geometry.Contact.ContactStressMatching

/-! # Disjoint three-vertex paths in a principal stress block -/

@[expose] public section
namespace LinePackings.Certificates.StressRestriction

private theorem weighted_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {c : ℝ} (diag : ∀ i, 0 < M i i)
    (entries : ∀ i j, i ≠ j → 2*c*|M i j| ≤ M i i) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (i : ι) {u : ℝ} (upper : ∀ j ∈ nonzeroNeighbors M i, r j ≤ u) :
    2*c * (∑ j ∈ nonzeroNeighbors M i, |M i j| * r j) ≤
      ((nonzeroNeighbors M i).card : ℝ) * (M i i*u) := by
  calc
    _ = ∑ j ∈ nonzeroNeighbors M i, (2*c*|M i j|)*r j := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ ≤ ∑ _j ∈ nonzeroNeighbors M i, M i i*u := Finset.sum_le_sum fun j hj =>
      mul_le_mul (entries i j (mem_nonzeroNeighbors.mp hj).1.symm) (upper j hj) (hr j) (diag i).le
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

/-- Degree at most two with no adjacent middle vertices means each connected component
is a vertex, an edge, or a three-vertex path. The scaling is one on endpoints and `√2`
on middle vertices. -/
theorem exists_short_path_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (diag : ∀ i, 0 < M i i)
    {c : ℝ} (hc : 0 < c) (hc₂ : 1/2 < c^2)
    (entries : ∀ i j, i ≠ j → 2*c*|M i j| ≤ M i i)
    (degree : ∀ i, (nonzeroNeighbors M i).card ≤ 2)
    (separate : ∀ i, (nonzeroNeighbors M i).card = 2 →
      ∀ j ∈ nonzeroNeighbors M i, (nonzeroNeighbors M j).card ≠ 2) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
      ∀ i, (∑ j ∈ nonzeroNeighbors M i, |M i j| * r j) < M i i * r i := by
  let r (i : ι) : ℝ := if (nonzeroNeighbors M i).card = 2 then Real.sqrt 2 else 1
  have hs : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have sqs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₁ : (1:ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr i : 0 < r i := by dsimp only [r]; split <;> first | exact hs | norm_num
  have small : Real.sqrt 2 < 2*c := (sq_lt_sq₀ hs.le (by positivity)).mp (by nlinarith only [sqs,hc₂])
  have large : 2 < 2*c*Real.sqrt 2 := by
    calc (2:ℝ) = Real.sqrt 2 * Real.sqrt 2 := by simpa only [pow_two] using sqs.symm
         _ < _ := mul_lt_mul_of_pos_right small hs
  refine ⟨r, hr, ?_⟩
  intro i
  apply (mul_lt_mul_iff_of_pos_left (mul_pos (by norm_num : (0:ℝ) < 2) hc)).mp
  by_cases hmid : (nonzeroNeighbors M i).card = 2
  · have upper (j : ι) (hj : j ∈ nonzeroNeighbors M i) : r j ≤ 1 := by simp [r,separate i hmid j hj]
    have bound := weighted_row_bound M diag entries r (fun j => (hr j).le) i upper
    simp only [hmid,Nat.cast_ofNat,mul_one] at bound
    refine bound.trans_lt ?_
    rw [show r i = Real.sqrt 2 by simp [r,hmid]]
    calc 2*M i i < (2*c*Real.sqrt 2)*M i i := mul_lt_mul_of_pos_right large (diag i)
         _ = _ := by ring
  · have upper (j : ι) (_ : j ∈ nonzeroNeighbors M i) : r j ≤ Real.sqrt 2 := by
      dsimp only [r]
      split <;> first | exact le_rfl | exact h₁.le
    have bound := weighted_row_bound M diag entries r (fun j => (hr j).le) i upper
    have degreeOne : (nonzeroNeighbors M i).card ≤ 1 := by have := degree i; omega
    have cardOne : ((nonzeroNeighbors M i).card : ℝ) ≤ 1 := by exact_mod_cast degreeOne
    have bound' := bound.trans (mul_le_of_le_one_left (mul_nonneg (diag i).le hs.le) cardOne)
    rw [show r i = 1 by simp [r,hmid],mul_one]
    refine bound'.trans_lt ?_
    rw [mul_comm (2*c)]
    exact mul_lt_mul_of_pos_left small (diag i)

theorem posDef_of_short_paths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (sym : M.IsSymm) (diag : ∀ i, 0 < M i i)
    {c : ℝ} (hc : 0 < c) (hc₂ : 1/2 < c^2)
    (entries : ∀ i j, i ≠ j → 2*c*|M i j| ≤ M i i)
    (degree : ∀ i, (nonzeroNeighbors M i).card ≤ 2)
    (separate : ∀ i, (nonzeroNeighbors M i).card = 2 →
      ∀ j ∈ nonzeroNeighbors M i, (nonzeroNeighbors M j).card ≠ 2) : M.PosDef := by
  obtain ⟨r, hr, strict⟩ := exists_short_path_scaling M diag hc hc₂ entries degree separate
  exact posDef_scaled_dominance M sym r hr strict

/-- Check the induced paths from the finite signed graph, then apply the quantitative
bounds from the actual equilibrium. -/
theorem posDef_of_pattern_short_paths {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → Fin n → Option Bool} (hs : HasStressSigns M p)
    (sym : M.IsSymm) (diag : ∀ i, 0 < M i i)
    {c : ℝ} (hc : 0 < c) (hc₂ : 1/2 < c^2)
    (entries : ∀ i j, i ≠ j → 2*c*|M i j| ≤ M i i)
    (u : Fin k ↪ Fin n)
    (test : let adj := patternNeighbors (fun a b => p (u a) (u b));
      (∀ i, (adj i).card ≤ 2) ∧ (∀ i, (adj i).card = 2 → ∀ j ∈ adj i, (adj j).card ≠ 2)) :
    (M.submatrix u u).PosDef := by
  have signs : HasStressSigns (M.submatrix u u) (fun a b => p (u a) (u b)) :=
    fun i j hij => hs _ _ (u.injective.ne hij)
  apply posDef_of_short_paths _ (sym.submatrix u) (fun i => diag (u i)) hc hc₂
    (fun i j h => entries _ _ (u.injective.ne h))
  · simpa only [neighbors_eq_of_pattern signs] using test.1
  · simpa only [neighbors_eq_of_pattern signs] using test.2

end LinePackings.Certificates.StressRestriction
