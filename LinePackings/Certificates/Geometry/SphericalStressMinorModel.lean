module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPolynomial
public import LinePackings.Geometry.Contact.SignedContacts
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Signed stress minors on positive edge and diagonal variables

A chosen incident edge with magnitude w rewrites the diagonal as w+(d-w).
Both variables are strictly positive. Sharing the same w between both ends of
an edge preserves the cancellation in dᵢdⱼ-w² during symbolic elimination.
-/

@[expose] public section
namespace LinePackings.Certificates.StressMinor
open Lean.Grind.CommRing Matrix

def edgeIndex {n : ℕ} (i j : Fin n) : ℕ := 16 + 16 * min i.val j.val + max i.val j.val

private theorem edgeIndex_lt {n : ℕ} (hn : n ≤ 12) (i j : Fin n) : edgeIndex i j ≤ 271 := by
  unfold edgeIndex
  omega

/-- A four-bit label at a vertex proposes the neighbouring diagonal shift.
An absent edge or a self-loop uses the original diagonal. -/
def partner {n : ℕ} (p : Fin n → Fin n → Option Bool) (code : ℕ) (i : Fin n) : Option (Fin n) :=
  let j := (code >>> (4*i.val)) % 16
  if h : j < n then
    let u : Fin n := ⟨j,h⟩
    if i ≠ u ∧ (p i u).isSome then some u else none
  else none

private theorem partner_spec {n : ℕ} {p : Fin n → Fin n → Option Bool} {code : ℕ} {i j : Fin n}
    (h : partner p code i = some j) : i ≠ j ∧ (p i j).isSome := by
  dsimp only [partner] at h
  split at h
  · split at h
    · cases h
      assumption
    · contradiction
  · contradiction

def entryExpr {n : ℕ} (p : Fin n → Fin n → Option Bool) (mate : ℕ) (i j : Fin n) : Expr :=
  if i = j then
    match partner p mate i with
    | none => .var i.val
    | some u => .add (.var i.val) (.var (edgeIndex i u))
  else
    match p i j with
    | none => .intCast 0
    | some true => .var (edgeIndex i j)
    | some false => .neg (.var (edgeIndex i j))

private noncomputable def mag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (code : ℕ) : ℝ :=
  let u := (code-16)/16
  let v := (code-16)%16
  if hu : u < n then
    if hv : v < n then
      let x := A ⟨u,hu⟩ ⟨v,hv⟩
      if x = 0 then 1 else |x|
    else 1
  else 1

private theorem mag_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (code : ℕ) : 0 < mag A code := by
  dsimp only [mag]
  split <;> try exact zero_lt_one
  split <;> try exact zero_lt_one
  split
  · exact zero_lt_one
  · exact abs_pos.mpr ‹_›

private theorem mag_edge {n : ℕ} (hn : n ≤ 12) {A : Matrix (Fin n) (Fin n) ℝ} (hs : A.IsSymm)
    (i j : Fin n) (h : A i j ≠ 0) : mag A (edgeIndex i j) = |A i j| := by
  have ordered (u v : Fin n) (hord : u ≤ v) (hnz : A u v ≠ 0) :
      mag A (edgeIndex u v) = |A u v| := by
    have uv : u.val ≤ v.val := hord
    have d : (edgeIndex u v - 16)/16 = u.val := by
      unfold edgeIndex
      rw [min_eq_left uv,max_eq_right uv]
      omega
    have r : (edgeIndex u v - 16)%16 = v.val := by
      unfold edgeIndex
      rw [min_eq_left uv,max_eq_right uv]
      omega
    simp only [mag,d,r,dite_eq_left u.isLt,dite_eq_left v.isLt,Fin.eta,ite_eq_right hnz]
  rcases le_total i j with hj | hi
  · exact ordered i j hj h
  · have key : edgeIndex i j = edgeIndex j i := by simp only [edgeIndex,min_comm i.val j.val,max_comm i.val j.val]
    rw [key,ordered j i hi (hs.apply i j ▸ h),hs.apply i j]

private noncomputable def value {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → Fin n → Option Bool)
    (mate code : ℕ) : ℝ :=
  if hi : code < n then
    let i : Fin n := ⟨code,hi⟩
    match partner p mate i with
    | none => A i i
    | some j => A i i - |A i j|
  else mag A code

private theorem existsContext (f : ℕ → ℝ) (pos : ∀ i, 0 < f i) (k : ℕ) :
    ∃ ctx : Lean.RArray ℝ, (∀ i, 0 < ctx.get i) ∧ ∀ i, i ≤ k → ctx.get i = f i := by
  induction k with
  | zero =>
    refine ⟨.leaf (f 0), fun _ => pos 0, fun i hi => ?_⟩
    rw [Nat.le_zero.mp hi]
  | succ k ih =>
    obtain ⟨ctx,hp,he⟩ := ih
    let a := Lean.RArray.branch (k+1) ctx (.leaf (f (k+1)))
    have lookup (i : ℕ) : a.get i = if i < k+1 then ctx.get i else f (k+1) := by
      simp only [a,Lean.RArray.get_eq_getImpl,Lean.RArray.getImpl]
    refine ⟨a,fun i => ?_,fun i hi => ?_⟩
    · rw [lookup]
      split <;> first | exact hp _ | exact pos _
    · rw [lookup]
      split
      · exact he _ (by omega)
      · congr 1
        omega

/-- The sign of a mixed minor, on the literal signed support.
All diagonal comparisons are supplied by the equilibrium half-weight bound. -/
theorem sign_of_minor {n k : ℕ} (hn : n ≤ 12) (A : Matrix (Fin n) (Fin n) ℝ)
    (hs : A.IsSymm) (diag : ∀ i, 0 < A i i) (dominates : ∀ i j, i ≠ j → |A i j| < A i i)
    (p : Fin n → Fin n → Option Bool)
    (edges : ∀ i j, i ≠ j → match p i j with
      | none => A i j = 0
      | some s => signValue s * A i j < 0)
    (mate : ℕ) (r c : Fin k → Fin n) (negative : Bool)
    (check : hasSign negative k (fun i j => entryExpr p mate (r i) (c j)) = true) :
    if negative then (A.submatrix r c).det < 0 else 0 < (A.submatrix r c).det := by
  have vp (v : ℕ) : 0 < value A p mate v := by
    dsimp only [value]
    split
    · split
      · exact diag _
      · exact sub_pos.mpr (dominates _ _ (partner_spec ‹_›).1)
    · exact mag_pos A v
  obtain ⟨ctx,hpos,hctx⟩ := existsContext _ vp 271
  have edge (i j : Fin n) (nz : A i j ≠ 0) : ctx.get (edgeIndex i j) = |A i j| := by
    rw [hctx _ (edgeIndex_lt hn i j),value,dite_eq_right (by unfold edgeIndex; omega : ¬edgeIndex i j < n)]
    exact mag_edge hn hs i j nz
  have model (i j : Fin n) : (entryExpr p mate i j).denote ctx = A i j := by
    by_cases eq : i = j
    · subst j
      simp only [entryExpr,ite_true]
      have val := hctx i.val (by omega : i.val ≤ 271)
      simp only [value,dite_eq_left i.isLt,Fin.eta] at val
      cases h : partner p mate i with
      | none =>
        rw [h] at val
        exact val
      | some u =>
        rw [h] at val
        obtain ⟨hi,hp⟩ := partner_spec h
        have nz : A i u ≠ 0 := by
          have he := edges i u hi
          cases hm : p i u with
          | none => simp [hm] at hp
          | some b =>
            rw [hm] at he
            change signValue b * A i u < 0 at he
            intro hz
            rw [hz,mul_zero] at he
            exact he.false
        change ctx.get i.val + ctx.get (edgeIndex i u) = A i i
        rw [val,edge _ _ nz,sub_add_cancel]
    · simp only [entryExpr,ite_eq_right eq]
      have he := edges i j eq
      cases hp : p i j with
      | none =>
        rw [hp] at he
        change ((0 : ℤ) : ℝ) = A i j
        simpa only [Int.cast_zero] using he.symm
      | some b =>
        rw [hp] at he
        cases b
        · have lt : A i j < 0 := by simpa only [signValue,Bool.false_eq_true,ite_false,one_mul] using he
          change -ctx.get (edgeIndex i j) = A i j
          rw [edge _ _ lt.ne,abs_of_neg lt,neg_neg]
        · have gt : 0 < A i j := by simpa only [signValue,ite_true,neg_one_mul,neg_lt_zero] using he
          exact (edge _ _ gt.ne').trans (abs_of_pos gt)
  have det := hasSign_sound (fun i j => entryExpr p mate (r i) (c j)) ctx hpos check
  have map_eq : Matrix.map (fun i j => entryExpr p mate (r i) (c j)) (fun e => e.denote ctx) = A.submatrix r c :=
    Matrix.ext fun i j => model (r i) (c j)
  rwa [map_eq] at det

def shiftedEntryExpr {n : ℕ} (p : Fin n → Fin n → Option Bool) (S : Fin n → Finset (Fin n))
    (i j : Fin n) : Expr :=
  if i = j then .add (.var i.val) (sumExpr n fun v =>
    if v ∈ S i then .var (edgeIndex i v) else .intCast 0)
  else entryExpr p 0 i j

/-- The scaled diagonal may have several positive edge terms. The same
edge variable occurs in both signed off-diagonal entries and in each
diagonal to which it contributes. -/
theorem sign_of_minor_of_shifts {n k : ℕ} (hn : n ≤ 12) (A : Matrix (Fin n) (Fin n) ℝ)
    (hs : A.IsSymm) (p : Fin n → Fin n → Option Bool)
    (edges : ∀ i j, i ≠ j → match p i j with
      | none => A i j = 0
      | some b => signValue b * A i j < 0)
    (S : Fin n → Finset (Fin n))
    (valid : ∀ i j, j ∈ S i → i ≠ j ∧ (p i j).isSome)
    (dominates : ∀ i, (∑ v ∈ S i, |A i v|) < A i i)
    (r c : Fin k → Fin n) (negative : Bool)
    (check : hasSign negative k (fun i j => shiftedEntryExpr p S (r i) (c j)) = true) :
    if negative then (A.submatrix r c).det < 0 else 0 < (A.submatrix r c).det := by
  let f (v : ℕ) : ℝ := if h : v < n then
    A ⟨v,h⟩ ⟨v,h⟩ - ∑ j ∈ S ⟨v,h⟩, |A ⟨v,h⟩ j| else mag A v
  have hp (v : ℕ) : 0 < f v := by
    unfold f
    split
    · exact sub_pos.mpr (dominates _)
    · exact mag_pos A v
  obtain ⟨ctx, hpos, hctx⟩ := existsContext f hp 271
  have edge (i j : Fin n) (nz : A i j ≠ 0) : ctx.get (edgeIndex i j) = |A i j| := by
    rw [hctx _ (edgeIndex_lt hn i j)]
    dsimp only [f]
    rw [dite_eq_right (by unfold edgeIndex; omega : ¬edgeIndex i j < n)]
    exact mag_edge hn hs i j nz
  have model (i j : Fin n) : (shiftedEntryExpr p S i j).denote ctx = A i j := by
    by_cases h : i = j
    · subst j
      simp only [shiftedEntryExpr, ite_true]
      change ctx.get i.val + (sumExpr n (fun v =>
        if v ∈ S i then Expr.var (edgeIndex i v) else .intCast 0)).denote ctx = A i i
      have hdiag := hctx i.val (by omega : i.val ≤ 271)
      simp only [f, dite_eq_left i.isLt, Fin.eta] at hdiag
      have terms : (∑ v, (if v ∈ S i then Expr.var (edgeIndex i v) else .intCast 0).denote ctx) =
          ∑ v ∈ S i, |A i v| := by
        have eval : (∑ v, (if v ∈ S i then Expr.var (edgeIndex i v) else .intCast 0).denote ctx) =
            ∑ v, if v ∈ S i then ctx.get (edgeIndex i v) else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hmem : v ∈ S i
          · rw [ite_eq_left hmem, ite_eq_left hmem]
            rfl
          · rw [ite_eq_right hmem, ite_eq_right hmem]
            exact Int.cast_zero
        rw [eval]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) ?_
        intro v hv
        have ⟨hne, present⟩ := valid i v hv
        have hval := edges i v hne
        have nz : A i v ≠ 0 := by
          cases hentry : p i v with
          | none => simp only [hentry, Option.isSome_none, Bool.false_eq_true] at present
          | some b =>
              rw [hentry] at hval
              change signValue b * A i v < 0 at hval
              intro hz
              rw [hz, mul_zero] at hval
              exact hval.false
        exact edge i v nz
      rw [hdiag, eval_sumExpr, terms, sub_add_cancel]
    · simp only [shiftedEntryExpr, entryExpr, ite_eq_right h]
      have he := edges i j h
      cases hp : p i j with
      | none =>
          rw [hp] at he
          exact (Int.cast_zero : ((0 : ℤ) : ℝ) = 0).trans he.symm
      | some b =>
          rw [hp] at he
          cases b
          · have lt : A i j < 0 := by simpa only [signValue, Bool.false_eq_true, ite_false, one_mul] using he
            change -ctx.get (edgeIndex i j) = A i j
            rw [edge _ _ lt.ne, abs_of_neg lt, neg_neg]
          · have gt : 0 < A i j := by simpa only [signValue, ite_true, neg_one_mul, neg_lt_zero] using he
            exact (edge _ _ gt.ne').trans (abs_of_pos gt)
  have det := hasSign_sound (fun i j => shiftedEntryExpr p S (r i) (c j)) ctx hpos check
  have hmodel : Matrix.map (fun i j => shiftedEntryExpr p S (r i) (c j))
      (fun e => e.denote ctx) = A.submatrix r c := Matrix.ext fun i j => model (r i) (c j)
  rwa [hmodel] at det

end LinePackings.Certificates.StressMinor
