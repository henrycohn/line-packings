module

public import LinePackings.Certificates.Geometry.SphericalStressRestrictionDarts
public import LinePackings.Certificates.Geometry.SphericalStressSigns
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # Positive principal blocks on disjoint edges and short paths

For a nonnegative contact equilibrium with coherence `c`, twice the weight of an
edge is at most the total weight at either endpoint. In the scaled stress matrix
this says `2*c*|Mij| ≤ Mii`. Gershgorin's theorem then proves positivity on an
induced matching when `c > 1/2`. Giving a two-edge path's middle vertex weight
`√2` gives the same argument on disjoint paths of at most two edges when
`c² > 1/2`.
-/

@[expose] public section
namespace LinePackings.Certificates.StressRestriction

open Matrix

/-- The quantitative row estimate holds at every vertex, including zero rows. -/
theorem twice_coherence_mul_abs_entry_le_diag {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ p, 0 ≤ w p)
    (eqm : ∀ i, ∑ p, w p • contactPairGradient P.val p.val i = 0)
    {i j : Fin N} (hij : i ≠ j) :
    2*coherence P.val*|contactStressMatrix P.val w i j| ≤ contactStressMatrix P.val w i i := by
  classical
  let : Fintype (IncidentContact P.val i) := Fintype.ofFinite _
  rw [contactStressMatrix_apply_diag]
  by_cases h : PositiveEdge P.val w i j
  · obtain ⟨e,_,between⟩ := h
    have inc : e.val.val.1 = i ∨ e.val.val.2 = i :=
      between.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (congrArg Prod.snd h))
    have budget := (incident_contact_stress_bounds P hc hs i w hw (eqm i)).1 ⟨e,inc⟩
    obtain ⟨hab,he⟩ := entry_of_between P.val w e between
    rw [he,abs_mul,abs_neg,abs_of_nonneg (hw e),hab]
    calc
      _ = (coherence P.val)^2*(2*w e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left budget (sq_nonneg _)
  · rw [entry_zero P.val w hw hij h,abs_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ => hw p.val)

theorem abs_entry_of_incident {N : ℕ} (X : Configuration 3 N)
    (w : (contactsAt X (coherence X)) → ℝ) (hw : ∀ e, 0 ≤ w e)
    {i : Fin N} (e : IncidentContact X i) :
    |contactStressMatrix X w i e.other| = coherence X * w e.val := by
  obtain ⟨hg,hm⟩ := entry_of_between X w e.val e.endpoints
  rw [hm,abs_mul,abs_neg,abs_of_nonneg (hw _),hg,mul_comm]

/-- All nonzero entries in one row correspond to distinct incident contacts.
The absolute values of the off-diagonal entries sum exactly to the coherence
times the total incident weight. -/
theorem sum_abs_offDiag {N : ℕ} (X : Configuration 3 N)
    (w : (contactsAt X (coherence X)) → ℝ) (hw : ∀ e, 0 ≤ w e) (i : Fin N)
    [Fintype (IncidentContact X i)] :
    (∑ j ∈ Finset.univ.erase i, |contactStressMatrix X w i j|) =
      coherence X * ∑ e : IncidentContact X i, w e.val := by
  classical
  let f : IncidentContact X i ↪ Fin N := ⟨IncidentContact.other,IncidentContact.other_injective⟩
  have subset : Finset.univ.map f ⊆ Finset.univ.erase i := by
    intro j hj
    obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_erase.mpr ⟨e.contact_adj.ne.symm,Finset.mem_univ _⟩
  rw [← Finset.sum_subset subset, Finset.sum_map, Finset.mul_sum]
  · exact Finset.sum_congr rfl (fun e _ => abs_entry_of_incident X w hw e)
  · intro j hj off
    have hji := (Finset.mem_erase.mp hj).1
    have absent : ¬PositiveEdge X w i j := by
      rintro ⟨e,_,he⟩
      have hg := (entry_of_between X w e he).1
      obtain ⟨a,ha⟩ := IncidentContact.exists_of_adj ((projectiveContactGraph_adj_iff X i j).mpr ⟨hji,hg⟩)
      exact off (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ha⟩)
    rw [entry_zero X w hw hji.symm absent,abs_zero]

theorem coherence_mul_sum_abs_offDiag_le {N : ℕ} (X : Configuration 3 N)
    (w : (contactsAt X (coherence X)) → ℝ) (hw : ∀ e, 0 ≤ w e) (i : Fin N)
    (S : Finset (Fin N)) (hi : i ∉ S) :
    coherence X * (∑ j ∈ S, |contactStressMatrix X w i j|) ≤ contactStressMatrix X w i i := by
  classical
  let : Fintype (IncidentContact X i) := Fintype.ofFinite _
  have sub : S ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun eq => hi (eq ▸ hj),Finset.mem_univ _⟩
  rw [contactStressMatrix_apply_diag, sq, mul_assoc, ← sum_abs_offDiag X w hw i]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)) (coherence_nonneg X)

/-- A positive-support diagonal strictly dominates each one of its off-diagonal entries. -/
theorem abs_entry_lt_diag {N m : ℕ} (P : LinePacking 3 N)
    (hc : 1/2 < coherence P.val) (stars : StrictContactStars P.val)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ p, 0 ≤ w p)
    (eqm : ∀ i, ∑ p, w p • contactPairGradient P.val p.val i = 0)
    {f : Fin m ↪ Fin N} (support : IsSupport P.val w f) {i j : Fin m} (hij : i ≠ j) :
    |(contactStressMatrix P.val w).submatrix f f i j| < (contactStressMatrix P.val w).submatrix f f i i := by
  have hc₀ : 0 < coherence P.val := by linarith only [hc]
  have bound := twice_coherence_mul_abs_entry_le_diag P hc₀ stars w hw eqm (f.injective.ne hij)
  by_cases h : contactStressMatrix P.val w (f i) (f j) = 0
  · rw [submatrix_apply,h,abs_zero]
    exact diag_pos P.val w hw hc₀ support i
  · change |contactStressMatrix P.val w (f i) (f j)| < _
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left (abs_pos.mpr h) (by linarith only [hc])) bound

noncomputable def nonzeroNeighbors {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (i : ι) : Finset ι :=
  (Finset.univ.erase i).filter (fun j => M i j ≠ 0)

theorem mem_nonzeroNeighbors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {i j : ι} : j ∈ nonzeroNeighbors M i ↔ j ≠ i ∧ M i j ≠ 0 := by
  simp [nonzeroNeighbors]

private theorem sum_neighbors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i : ι) (r : ι → ℝ) :
    ∑ j ∈ Finset.univ.erase i, |M i j| * r j = ∑ j ∈ nonzeroNeighbors M i, |M i j| * r j := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hn
  have z : M i j = 0 := by
    by_contra h
    exact hn (mem_nonzeroNeighbors.mpr ⟨(Finset.mem_erase.mp hj).1,h⟩)
  rw [z,abs_zero,zero_mul]

private theorem posDef_diagonal_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (sym : M.IsSymm)
    (rows : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) : M.PosDef := by
  have herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact sym
  apply herm.posDef_iff_eigenvalues_pos.mpr
  intro k
  have eig : Module.End.HasEigenvalue M.toLin' (herm.eigenvalues k) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by
      rw [Matrix.spectrum_toLin']
      exact herm.eigenvalues_mem_spectrum_real k)
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball eig
  simp only [Metric.mem_closedBall,Real.dist_eq,Real.norm_eq_abs] at hi
  linarith only [(abs_le.mp hi).1,rows i]

/-- Positive scaling reduces the assertion to strict diagonal dominance of an ordinary symmetric matrix. -/
theorem posDef_scaled_dominance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (sym : M.IsSymm) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (rows : ∀ i, (∑ j ∈ nonzeroNeighbors M i, |M i j| * r j) < M i i*r i) : M.PosDef := by
  let D := Matrix.diagonal r
  have invertible : IsUnit D := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (hr i).ne')
  have starD : star D = D := by simp [D, Matrix.star_eq_conjTranspose]
  apply invertible.posDef_star_left_conjugate_iff.mp
  rw [starD]
  have entry (i j) : (D*M*D) i j = r i * M i j * r j := by
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  apply posDef_diagonal_dominant
  · ext i j
    rw [Matrix.transpose_apply,entry,entry,sym.apply i j]
    ring
  · intro i
    calc
      _ = r i * ∑ j ∈ Finset.univ.erase i, |M i j| * r j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [entry,abs_mul,abs_mul,abs_of_pos (hr i),abs_of_pos (hr j),mul_assoc]
      _ = _ := congrArg (r i * ·) (sum_neighbors M i r)
      _ < r i * (M i i*r i) := mul_lt_mul_of_pos_left (rows i) (hr i)
      _ = _ := by rw [entry,mul_assoc]

/-- A symmetric matrix with positive diagonals dominating every individual
off-diagonal entry is positive definite on any induced matching, including isolates. -/
theorem posDef_of_matching {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (sym : M.IsSymm) (diag : ∀ i, 0 < M i i)
    (dominates : ∀ i j, i ≠ j → |M i j| < M i i)
    (matching_ : ∀ i, (nonzeroNeighbors M i).card ≤ 1) : M.PosDef := by
  apply posDef_scaled_dominance M sym (fun _ => 1) (fun _ => zero_lt_one)
  intro i
  simp only [mul_one]
  rcases (nonzeroNeighbors M i).eq_empty_or_nonempty with h | ⟨j,hj⟩
  · simpa only [h,Finset.sum_empty] using diag i
  · have one : nonzeroNeighbors M i = {j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj,fun k hk => Finset.card_le_one.mp (matching_ i) k hk j hj⟩
    rw [one,Finset.sum_singleton]
    exact dominates i j (mem_nonzeroNeighbors.mp hj).1.symm

/-- The entirely combinatorial neighbor set used for finite certificates. -/
def patternNeighbors {n : ℕ} (p : Fin n → Fin n → Option Bool) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).filter fun j => (p i j).isSome

theorem neighbors_eq_of_pattern {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → Fin n → Option Bool}
    (h : HasStressSigns M p) (i : Fin n) : nonzeroNeighbors M i = patternNeighbors p i := by
  ext j
  simp only [mem_nonzeroNeighbors,patternNeighbors,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true]
  apply and_congr_right
  intro hji
  have hs := h i j hji.symm
  cases he : p i j with
  | none => simp only [he] at hs; simp [hs]
  | some b =>
    simp only [he] at hs
    have hne : M i j ≠ 0 := fun hz => (lt_irrefl (0:ℝ)) (by simpa only [hz,mul_zero] using hs)
    simp [hne]

/-- Read an induced matching from the signed support pattern on any chosen injective list of labels. -/
theorem posDef_of_pattern_matching {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {p : Fin n → Fin n → Option Bool} (hs : HasStressSigns M p)
    (sym : M.IsSymm) (diag : ∀ i, 0 < M i i) (dom : ∀ i j, i ≠ j → |M i j| < M i i)
    (u : Fin k ↪ Fin n)
    (test : ∀ i, (patternNeighbors (fun a b => p (u a) (u b)) i).card ≤ 1) :
    (M.submatrix u u).PosDef := by
  have signs : HasStressSigns (M.submatrix u u) (fun a b => p (u a) (u b)) :=
    fun i j hij => hs _ _ (u.injective.ne hij)
  apply posDef_of_matching _ (sym.submatrix u) (fun i => diag (u i)) (fun i j h => dom _ _ (u.injective.ne h))
  exact fun i => (neighbors_eq_of_pattern signs i).symm ▸ test i

end LinePackings.Certificates.StressRestriction
