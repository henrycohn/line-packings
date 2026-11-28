module

public import LinePackings.Certificates.Geometry.SphericalStressKernel
public import LinePackings.Certificates.Geometry.SphericalStressSchur
public import LinePackings.Census.PackedDiskBridge.Rows

/-! # Sign arithmetic for positive Schur elimination

Two bit matrices encode the possible signs of the negated off-diagonal
entries. A single sign is strict, both signs allow any real value, and
no signs means zero. A pivot adds the signed outer product of its row
to the other entries. Twelve 16-bit lanes suffice for all line counts.
-/

@[expose] public section

namespace LinePackings.Certificates.Schur
open Census.PackedDisk Matrix

def Signed (positive negative : Bool) (x : ℝ) : Prop :=
  if positive then (if negative then True else 0 < x)
  else (if negative then x < 0 else x = 0)

private theorem signed_add {p n q m : Bool} {x y : ℝ} (hx : Signed p n x) (hy : Signed q m y) :
    Signed (p || q) (n || m) (x+y) := by
  cases p <;> cases n <;> cases q <;> cases m <;> simp_all [Signed,add_pos,add_neg]

private theorem signed_mul {p n q m : Bool} {x y : ℝ} (hx : Signed p n x) (hy : Signed q m y) :
    Signed ((p && q) || (n && m)) ((p && m) || (n && q)) (x*y) := by
  cases p <;> cases n <;> cases q <;> cases m <;>
    simp_all [Signed,mul_pos_of_neg_of_neg,mul_neg_of_neg_of_pos,mul_neg_of_pos_of_neg]

private theorem signed_div_pos {p n : Bool} {x d : ℝ} (hx : Signed p n x) (hd : 0 < d) :
    Signed p n (x/d) := by
  cases p <;> cases n <;> simp_all [Signed,div_neg_of_neg_of_pos]

theorem outer_testBit {u v i j : ℕ} (hu : u < 4096) (hv : v < 4096) (hi : i < 12) (hj : j < 12) :
    (outer u v).testBit (16*i+j) = (u.testBit i && v.testBit j) := by
  rw [outer, Nat.mul_comm, spread_eq_pack hu, Lanes.mul_pack, Lanes.testBit_pack]
  · rw [dite_eq_left hi]
    cases u.testBit i <;> simp
  · intro r
    cases u.testBit r.val <;> simp
    omega
  · omega

theorem clear_testBit (word mask i : ℕ) :
    (clear word mask).testBit i = (word.testBit i && !mask.testBit i) := by
  simp only [clear,Nat.testBit_xor,Nat.testBit_and]
  cases word.testBit i <;> cases mask.testBit i <;> rfl

def SignState.Models {n : ℕ} (S : SignState) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, S.live.testBit i.val = false → ∀ j, M i j = 0) ∧
  (∀ i : Fin n, S.live.testBit i.val = true → S.fresh.testBit i.val = true → 0 < M i i) ∧
  ∀ i j : Fin n, i ≠ j → S.live.testBit i.val = true → S.live.testBit j.val = true →
    Signed (S.positive.testBit (16*i.val+j.val)) (S.negative.testBit (16*i.val+j.val)) (-M i j)

private theorem row_lt (A i : ℕ) : row A i < 4096 := by
  rw [row_eq_field]
  exact Nat.mod_lt _ (by decide)

private theorem next_live (S : SignState) (p i : ℕ) :
    (S.next p).live.testBit i = (S.live.testBit i && decide (p ≠ i)) := by
  change (clear S.live (2^p)).testBit i = _
  rw [clear_testBit,Nat.testBit_two_pow,decide_not]

theorem SignState.Models.next {n : ℕ} (hn : n ≤ 12) {S : SignState} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : S.Models M) (symm : M.IsSymm) {p : Fin n} (live : S.live.testBit p.val = true)
    (hp : 0 < M p p) : (S.next p.val).Models (pivot M p) := by
  obtain ⟨inactive, fresh, bounds⟩ := h
  have lt12 (i : Fin n) : i.val < 12 := i.isLt.trans_le hn
  have active {i : Fin n} (hi : (S.next p.val).live.testBit i.val = true) :
      S.live.testBit i.val = true ∧ p ≠ i := by
    simpa only [next_live,Bool.and_eq_true,decide_eq_true_eq,Fin.val_ne_iff] using hi
  refine ⟨?_,?_,?_⟩
  · intro i hi j
    by_cases he : p = i
    · subst i
      simp [pivot, mul_div_cancel_left₀, hp.ne']
    · have he' : p.val ≠ i.val := fun hv => he (Fin.ext hv)
      have hd : S.live.testBit i.val = false := by simpa [next_live, he'] using hi
      simp only [pivot, inactive i hd, zero_mul, zero_div, sub_zero]
  · intro i hi unchanged
    obtain ⟨alive, hpi⟩ := active hi
    change (clear S.fresh (row S.positive p.val ||| row S.negative p.val)).testBit i.val = true at unchanged
    simp only [clear_testBit, Nat.testBit_or, row_testBit (lt12 i), Bool.and_eq_true,
      Bool.not_eq_true', Bool.or_eq_false_iff] at unchanged
    have hz := bounds p i hpi live alive
    rw [unchanged.2.1, unchanged.2.2] at hz
    have hx : M p i = 0 := neg_eq_zero.mp hz
    simpa only [pivot, hx, mul_zero, zero_div, sub_zero] using fresh i alive unchanged.1
  · intro i j hij hi hj
    obtain ⟨li,hpi⟩ := active hi
    obtain ⟨lj,hpj⟩ := active hj
    have hu := bounds p i hpi live li
    have hv := bounds p j hpj live lj
    have h0 := bounds i j hij li lj
    have hadd := signed_add h0 (signed_div_pos (signed_mul hu hv) hp)
    have eq : -(pivot M p i j) = -M i j + (-M p i)*(-M p j)/M p p := by
      rw [pivot, symm.apply p i]
      ring
    rw [eq]
    unfold SignState.next
    simp only [Nat.testBit_or, outer_testBit (row_lt ..) (row_lt ..) (lt12 i) (lt12 j), row_testBit (lt12 i),
      row_testBit (lt12 j)]
    exact hadd

end LinePackings.Certificates.Schur
