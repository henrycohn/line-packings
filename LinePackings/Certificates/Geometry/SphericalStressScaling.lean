module

public import LinePackings.Certificates.Geometry.SphericalStress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted row bounds for positive stress minors

The height of each neighbor is bounded by a sum of nonnegative integer
coefficients. Each coefficient pays for a known upper bound on the total
contact weight of the corresponding neighbor set. The resulting strict row
inequalities imply that the chosen principal matrix is positive definite.
-/

@[expose] public section
namespace LinePackings.Certificates.StressScaling
open Matrix

noncomputable def off {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else |M i j|

theorem off_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : 0 ≤ off M i j := by
  unfold off
  split <;> simp [abs_nonneg]

/-- Strict weighted diagonal dominance; off-diagonal signs are unrestricted. -/
theorem posDef_of_scaled_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (symm : M.IsSymm)
    (h : Fin n → ℝ) (hp : ∀ i, 0 ≤ h i)
    (rows : ∀ i, ∑ j, off M i j * h j < M i i * h i) : M.PosDef := by
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then M i i else -|M i j|
  have hc : C.IsSymm := by
    ext i j
    change (if j=i then _ else _) = (if i=j then _ else _)
    by_cases eq : i = j
    · subst j; rfl
    · rw [ite_eq_right eq,ite_eq_right (Ne.symm eq),symm.apply i j]
  have hoff (i j : Fin n) (hij : i ≠ j) : C i j ≤ 0 := by
    change (if i=j then _ else _) ≤ 0
    rw [ite_eq_right hij]
    exact neg_nonpos.mpr (abs_nonneg _)
  have slack i : 0 < (C *ᵥ h) i := by
    have entry (j : Fin n) :
        C i j * h j = (if j = i then M i i*h i else 0) - off M i j * h j := by
      by_cases eq : i=j
      · subst j; simp [C,off]
      · simp [C,off,eq,Ne.symm eq]
    change 0 < ∑ j, C i j*h j
    simp only [entry, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact sub_pos.mpr (rows i)
  have pos : C.PosDef := posDef_of_dirichlet_heights hc hoff h hp
    (fun i => (slack i).le) (fun i => Or.inl (slack i))
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr symm,fun x hx => ?_⟩
  let y i := |x i|
  have hne : y ≠ 0 := fun he => hx (funext fun i => abs_eq_zero.mp (congrFun he i))
  have hy := (Matrix.posDef_iff_dotProduct_mulVec.mp pos).2 hne
  apply hy.trans_le
  simp only [star_trivial,dotProduct,mulVec,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases eq : i = j
  · subst j
    change |x i| * ((if i=i then _ else _) * |x i|) ≤ _
    rw [ite_eq_left rfl]
    apply le_of_eq
    calc
      _ = M i i * |x i|^2 := by ring
      _ = _ := by rw [sq_abs]; ring
  · have neg := neg_abs_le (x i*(M i j*x j))
    simpa [C,y,eq,abs_mul] using neg

/-- One multiplier for the sum of off-diagonal absolute entries at its
set of neighbors. The bound is expressed in thousandths of the diagonal
after multiplication by the coherence. -/
structure Charge where
  mask : ℕ
  amount : ℕ
  cap : ℕ

def paid (L : List Charge) (j : ℕ) := (L.map fun t => if t.mask.testBit j then t.amount else 0).sum
def cost (L : List Charge) := (L.map fun t => t.amount*t.cap).sum

noncomputable def mass {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (mask : ℕ) :=
  ∑ j, if mask.testBit j.val then off M i j else 0

private theorem charge_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (c : ℝ)
    (L : List Charge) (hc : ∀ t ∈ L, 1000*c*mass M i t.mask ≤ t.cap * M i i) :
    1000*c*(∑ j, off M i j*(paid L j.val : ℕ)) ≤ (cost L : ℕ)*M i i := by
  induction L with
  | nil => simp [paid,cost]
  | cons t ts ih =>
    have sub := ih (fun u hu => hc u (List.mem_cons_of_mem t hu))
    have new := mul_le_mul_of_nonneg_left (hc t List.mem_cons_self) (Nat.cast_nonneg (α := ℝ) t.amount)
    have he (j : Fin n) : (paid (t::ts) j.val : ℝ) =
        (if t.mask.testBit j.val then (t.amount:ℝ) else 0) + (paid ts j.val : ℝ) := by
      simp [paid,apply_ite (fun x : ℕ => (x:ℝ))]
    have hsum : (∑ j, off M i j*(if t.mask.testBit j.val then (t.amount:ℝ) else 0)) =
        (t.amount : ℝ)*mass M i t.mask := by
      rw [mass,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split <;> simp [mul_comm]
    rw [show cost (t::ts) = t.amount*t.cap + cost ts from rfl]
    simp only [he, mul_add, Finset.sum_add_distrib, hsum, Nat.cast_add, Nat.cast_mul]
    linarith only [sub,new]

theorem posDef_of_charges {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (symm : M.IsSymm)
    (diag : ∀ i, 0 < M i i) {c : ℝ} (hc : 0 < c) (lower : ℕ) (hl : (lower : ℝ) ≤ 1000*c)
    (height : Fin n → ℕ) (charges : Fin n → List Charge)
    (covers : ∀ i j, off M i j ≠ 0 → height j ≤ paid (charges i) j.val)
    (bounds : ∀ i t, t ∈ charges i → 1000*c*mass M i t.mask ≤ t.cap * M i i)
    (strict : ∀ i, cost (charges i) < lower*height i) : M.PosDef := by
  apply posDef_of_scaled_rows M symm (fun i => (height i : ℝ)) (fun _ => Nat.cast_nonneg _)
  intro i
  have cover : (∑ j, off M i j*(height j : ℝ)) ≤ ∑ j, off M i j*(paid (charges i) j.val : ℕ) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : off M i j = 0
    · rw [h,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (covers i j h)) (off_nonneg M i j)
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000) hc.le)
  calc
    _ ≤ 1000*c*(∑ j, off M i j * (paid (charges i) j.val : ℕ)) :=
      mul_le_mul_of_nonneg_left cover (by positivity)
    _ ≤ _ := charge_bound M i c (charges i) (bounds i)
    _ < (lower : ℝ) * height i * M i i :=
      mul_lt_mul_of_pos_right (by exact_mod_cast strict i) (diag i)
    _ ≤ 1000*c*(M i i*height i) := by
      rw [mul_assoc (lower:ℝ),mul_comm (height i:ℝ)]
      exact mul_le_mul_of_nonneg_right hl (mul_nonneg (diag i).le (Nat.cast_nonneg _))

end LinePackings.Certificates.StressScaling
