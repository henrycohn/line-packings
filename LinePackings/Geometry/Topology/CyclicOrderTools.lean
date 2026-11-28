module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.NormNum

/-! # Cyclic index invariance and reversal

The successor is the standard finite rotation. Reversal swaps each old
edge's endpoints through one bijective reindexing, preserving whole edge
unions and the complete unordered consecutive-pair lookup.
-/

public section

namespace LinePackings

theorem finRotate_ne_self_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  let : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  intro h
  have hz : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have hv := congrArg Fin.val hz
  norm_num only [Fin.coe_ofNat_eq_mod,Nat.mod_eq_of_lt (by omega : 1 < n),Nat.zero_mod] at hv

theorem finRotate_twice_ne_self_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  let : NeZero n := ⟨by omega⟩
  rw [finRotate_apply,finRotate_apply]
  intro h
  have hz : (1 : Fin n)+1 = 0 := add_left_cancel (by simpa only [add_assoc,add_zero] using h)
  have hv := congrArg Fin.val hz
  norm_num only [Fin.val_add,Fin.coe_ofNat_eq_mod,Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n),Nat.zero_mod] at hv

theorem iff_zero_of_finRotate_invariant {n : ℕ} (hn : 0 < n) (P : Fin n → Prop)
    (hP : ∀ i, P i ↔ P (finRotate n i)) (i : Fin n) :
    P i ↔ P ⟨0,hn⟩ := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hiter (k : ℕ) : P ((finRotate n)^[k] 0) ↔ P 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ',Function.comp_apply]
      exact (hP ((finRotate n)^[k] 0)).symm.trans ih
  have horbit : (finRotate n)^[i.val] (0 : Fin n) = i := by
    rw [← finCycle_eq_finRotate_iterate]
    simp only [finCycle_apply,zero_add]
  rw [← horbit]
  exact hiter i.val

theorem finRotate_rev_finRotate {n : ℕ} (i : Fin n) :
    finRotate n (Fin.rev (finRotate n i)) = Fin.rev i := by
  let : NeZero n := i.neZero
  have hrev : Fin.rev (finRotate n i) = (finRotate n).symm (Fin.rev i) := by
    rw [finRotate_apply,Fin.rev_add,finRotate_symm_apply]
  rw [hrev,(finRotate n).apply_symm_apply]

theorem range_comp_finRev {n : ℕ} {α : Type*} (v : Fin n → α) :
    Set.range (fun i => v (Fin.rev i)) = Set.range v := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.rev i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.rev i,congrArg v (Fin.rev_rev i)⟩

theorem iUnion_cyclic_reverse {n : ℕ} {α β : Type*} (v : Fin n → α)
    (B : α → α → Set β) (hB : ∀ a b, B a b = B b a) :
    (⋃ i, B (v (Fin.rev i)) (v (Fin.rev (finRotate n i)))) =
      ⋃ i, B (v i) (v (finRotate n i)) := by
  let κ : Equiv.Perm (Fin n) := (finRotate n).trans Fin.revPerm
  have hκ (i : Fin n) : finRotate n (κ i) = Fin.rev i := finRotate_rev_finRotate i
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨κ i,?_⟩
    rw [hκ,hB]
    exact hi
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := κ.surjective j
    refine ⟨i,?_⟩
    rw [hκ,hB] at hj
    exact hj

theorem exists_cyclic_pair_reverse_iff {n : ℕ} {α : Type*} (v : Fin n → α) (p q : α) :
    (∃ i, (v (Fin.rev i) = p ∧ v (Fin.rev (finRotate n i)) = q) ∨
      (v (Fin.rev i) = q ∧ v (Fin.rev (finRotate n i)) = p)) ↔
    ∃ i, (v i = p ∧ v (finRotate n i) = q) ∨ (v i = q ∧ v (finRotate n i) = p) := by
  let κ : Equiv.Perm (Fin n) := (finRotate n).trans Fin.revPerm
  have hκ (i : Fin n) : finRotate n (κ i) = Fin.rev i := finRotate_rev_finRotate i
  constructor
  · rintro ⟨i,h | h⟩
    · exact ⟨κ i,Or.inr ⟨h.2,(hκ i).symm ▸ h.1⟩⟩
    · exact ⟨κ i,Or.inl ⟨h.2,(hκ i).symm ▸ h.1⟩⟩
  · rintro ⟨j,h⟩
    obtain ⟨i,rfl⟩ := κ.surjective j
    rw [hκ] at h
    rcases h with h | h
    · exact ⟨i,Or.inr ⟨h.2,h.1⟩⟩
    · exact ⟨i,Or.inl ⟨h.2,h.1⟩⟩

end LinePackings
