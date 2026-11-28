module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Lean.Elab.Tactic.Omega

/-! # Consecutive old visits cannot reverse direction without repetition

A simple visit sequence begins with positions zero and one. Between two
consecutive positive visits there is no other visit position. A reversal
would put the preceding or following visit strictly between such a pair.
-/

public section

namespace LinePackings

theorem strictMono_of_old_visit_intervals {q : ℕ} (hq : 2 ≤ q) (a : Fin q → ℕ)
    (hinj : Function.Injective a) (hzero : a ⟨0,by omega⟩ = 0) (hone : a ⟨1,by omega⟩ = 1)
    (hgap : ∀ i : Fin q, ∀ hi : i.val+1 < q,
      a i ≠ 0 → a ⟨i.val+1,hi⟩ ≠ 0 → ∀ j : Fin q,
      min (a i) (a ⟨i.val+1,hi⟩) < a j → a j < max (a i) (a ⟨i.val+1,hi⟩) → False) :
    StrictMono a := by
  have hpos (i : Fin q) (hi : 0 < i.val) : a i ≠ 0 := by
    intro h
    have heq := congrArg Fin.val (hinj (h.trans hzero.symm))
    change i.val = 0 at heq
    omega
  have hne (i j : Fin q) (hij : i.val ≠ j.val) : a i ≠ a j :=
    fun h => hij (congrArg Fin.val (hinj h))
  have hgap' (i j : Fin q) (hij : j.val = i.val+1) (hi : a i ≠ 0) (hj : a j ≠ 0)
      (t : Fin q) (hlo : min (a i) (a j) < a t) (hhi : a t < max (a i) (a j)) : False := by
    have hbound : i.val+1 < q := hij ▸ j.isLt
    have heq : (⟨i.val+1,hbound⟩ : Fin q) = j := Fin.ext hij.symm
    apply hgap i hbound hi (heq.symm ▸ hj) t
    · exact heq.symm ▸ hlo
    · exact heq.symm ▸ hhi
  have hstep (k : ℕ) (hk : k+1 < q) : a ⟨k,by omega⟩ < a ⟨k+1,hk⟩ := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk0 : k = 0
      · subst k
        rw [hzero,hone]
        exact Nat.zero_lt_one
      · by_cases hk1 : k = 1
        · subst k
          have htwo := hpos (⟨2,hk⟩ : Fin q) (by change 0 < 2; omega)
          have hneq := hne (⟨2,hk⟩ : Fin q) ⟨1,by omega⟩ (by change (2 : ℕ) ≠ 1; omega)
          rw [hone] at hneq ⊢
          change 1 < a ⟨2,hk⟩
          omega
        · have hk2 : 2 ≤ k := by omega
          let ip : Fin q := ⟨k-1,by omega⟩
          let ic : Fin q := ⟨k,by omega⟩
          let ix : Fin q := ⟨k+1,hk⟩
          have hp : a ip < a ic := by
            have h := ih (k-1) (by omega) (by omega : k-1+1 < q)
            simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using h
          have hpc : ic.val = ip.val+1 := by dsimp only [ic,ip]; omega
          have hcx : ix.val = ic.val+1 := rfl
          have hpi := hpos ip (by dsimp only [ip]; omega)
          have hci := hpos ic (by dsimp only [ic]; omega)
          have hxi := hpos ix (by dsimp only [ix]; omega)
          have hnx := hne ic ix (by dsimp only [ic,ix]; omega)
          have hnpx := hne ip ix (by dsimp only [ip,ix]; omega)
          change a ic < a ix
          by_contra hnot
          have hxc : a ix < a ic := by omega
          rcases lt_or_gt_of_ne hnpx with hpx | hxp
          · exact hgap' ip ic hpc hpi hci ix
              (by rw [min_eq_left hp.le]; exact hpx)
              (by rw [max_eq_right hp.le]; exact hxc)
          · exact hgap' ic ix hcx hci hxi ip
              (by rw [min_eq_right hxc.le]; exact hxp)
              (by rw [max_eq_left hxc.le]; exact hp)
  cases q with
  | zero => omega
  | succ q =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact hstep i.val i.succ.isLt


theorem strictMono_fin_snoc {q : ℕ} (a : Fin q → ℕ) (b : ℕ)
    (ha : StrictMono a) (hb : ∀ i, a i < b) : StrictMono (Fin.snoc a b) := by
  cases q with
  | zero =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact Fin.elim0 i
  | succ q =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]
      exact hb (Fin.last q)
    · rw [Fin.snoc_castSucc,Fin.succ_castSucc,Fin.snoc_castSucc]
      exact ha (show j.castSucc < j.succ from Nat.lt_succ_self j.val)

end LinePackings
