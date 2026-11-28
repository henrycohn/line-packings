module

public import LinePackings.Census.PackedDisk.Table

/-! # Traversing selected rows of a packed catalogue in source order -/

@[expose] public section
namespace LinePackings.Census.PackedDisk

private theorem nthN_eq_headD_drop (xs : List Nat) (i : Nat) :
    nthN xs i = (xs.drop i).headD 0 := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Test the selected entries in source order, advancing the cursor through blocks of
256 maps. Dropping already resolved rows introduces no new certificate data. -/
noncomputable def checkSortedRows (p : Nat → Bool) : List Nat → List Nat → Nat → Bool
  | [], _, _ => true
  | i :: tail, blocks, first =>
    let b := i >>> 8
    if b < first then false else
      match blocks.drop (b-first) with
      | [] => false
      | w :: ws =>
        p ((w >>> (1760*(i &&& 255))) &&& ((1 <<< 1760)-1)) &&
          checkSortedRows p tail (w :: ws) b

theorem checkSortedRows_sound (p : Nat → Bool) (tab : List Nat) (indices : List Nat) (first : Nat)
    (hh : checkSortedRows p indices (tab.drop first) first = true) :
    ∀ i ∈ indices, p (entry tab i) = true := by
  induction indices generalizing first with
  | nil => simp
  | cons j tail ih =>
    let b := j >>> 8
    unfold checkSortedRows at hh
    by_cases h : b < first
    · simp only [show j >>> 8 < first from h, ite_true, Bool.false_eq_true] at hh
    · have hd : (tab.drop first).drop (b-first) = tab.drop b := by
        rw [List.drop_drop, show first + (b-first) = b by omega]
      change (if b < first then false else _) = true at hh
      rw [ite_eq_right h,hd] at hh
      cases hb : tab.drop b with
      | nil => simp only [hb, Bool.false_eq_true] at hh
      | cons w ws =>
        rw [hb] at hh
        obtain ⟨hrow,hrest⟩ := Bool.and_eq_true_iff.mp hh
        intro i hi
        rcases List.mem_cons.mp hi with rfl | htail
        · unfold entry
          change p
            ((nthN tab b >>> (1760*(i &&& 255))) &&& ((1 <<< 1760)-1)) = true
          rw [nthN_eq_headD_drop,hb]
          exact hrow
        · exact ih b (hb ▸ hrest) i htail

end LinePackings.Census.PackedDisk
