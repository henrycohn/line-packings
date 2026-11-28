module

public import LinePackings.Geometry.Topology.CyclicFirstReturn
public import Mathlib.Combinatorics.SimpleGraph.Dart

/-! # A shared first dart forces every subsequent old prefix dart

Both cycles have distinct vertices. An old edge with the current source
has only the forward and backward boundary orientations; the backward
choice would repeat the preceding vertex in the other simple cycle.
The original face clock and the supplied root of the parent are retained.
-/

public section

namespace LinePackings

theorem finRotate_pow_zero_val {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) :
    (((finRotate n)^k) (⟨0,hn⟩ : Fin n)).val = k := by
  rw [finRotate_pow_val]
  change (0+k)%n = k
  rw [zero_add,Nat.mod_eq_of_lt hk]

theorem finRotate_pow_period {n : ℕ} (i : Fin n) : ((finRotate n)^n) i = i := by
  apply Fin.ext
  rw [finRotate_pow_val,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem directed_cycle_old_prefix {V : Type*} (G : SimpleGraph V) {n L : ℕ}
    (hn : 0 < n) (hL : 0 < L)
    (d : Fin n → G.Dart) (hd : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hdi : Function.Injective (fun i => (d i).fst))
    (f : Fin L → G.Dart) (hf : ∀ i, (f i).snd = (f (finRotate L i)).fst)
    (hfi : Function.Injective (fun i => (f i).fst))
    (root : Fin n) (hfirst : f ⟨0,hL⟩ = d root) (r : Fin L)
    (hbefore : ∀ k, k < r.val → ∃ j, f (((finRotate L)^k) ⟨0,hL⟩) = d j ∨
      f (((finRotate L)^k) ⟨0,hL⟩) = (d j).symm) :
    r.val < n ∧
      (∀ k, k < r.val → f (((finRotate L)^k) ⟨0,hL⟩) = d (((finRotate n)^k) root)) ∧
      ∀ k, k ≤ r.val → (f (((finRotate L)^k) ⟨0,hL⟩)).fst =
        (d (((finRotate n)^k) root)).fst := by
  let F (k : ℕ) : Fin L := ((finRotate L)^k) ⟨0,hL⟩
  let D (k : ℕ) : Fin n := ((finRotate n)^k) root
  have hFstep (k : ℕ) : (f (F k)).snd = (f (F (k+1))).fst :=
    (hf (F k)).trans (congrArg (fun i => (f i).fst) (finRotate_apply_pow ⟨0,hL⟩ k))
  have hDstep (k : ℕ) : (d (D k)).snd = (d (D (k+1))).fst :=
    (hd (D k)).trans (congrArg (fun i => (d i).fst) (finRotate_apply_pow root k))
  have hprefix (k : ℕ) (hk : k < r.val) : f (F k) = d (D k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk0 : k = 0
      · subst k
        exact hfirst
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hprev := ih (k-1) (Nat.sub_lt hkpos (by decide : 0 < 1)) (by omega)
        have hfs := hFstep (k-1)
        have hds := hDstep (k-1)
        rw [Nat.sub_add_cancel hkpos] at hfs hds
        have hsource : (f (F k)).fst = (d (D k)).fst :=
          hfs.symm.trans ((congrArg (fun e : G.Dart => e.snd) hprev).trans hds)
        obtain ⟨j,hj | hj⟩ := hbefore k hk
        · change f (F k) = d j at hj
          rw [hj] at hsource
          exact hj.trans (congrArg d (hdi hsource))
        · change f (F k) = (d j).symm at hj
          rw [hj] at hsource
          change (d j).snd = (d (D k)).fst at hsource
          have hjprev : j = D (k-1) := (finRotate n).injective (hdi
            ((hd j).symm.trans (hsource.trans (hds.symm.trans (hd (D (k-1)))))))
          rw [hjprev] at hj
          have hback : (f (F (k+1))).fst = (f (F (k-1))).fst := by
            rw [← hFstep k,hj,hprev]
            rfl
          have hclock := congrArg Fin.val (hfi hback)
          change (F (k+1)).val = (F (k-1)).val at hclock
          rw [finRotate_pow_zero_val hL (k+1) (by omega),
            finRotate_pow_zero_val hL (k-1) (by omega)] at hclock
          omega
  have hvertices (k : ℕ) (hk : k ≤ r.val) : (f (F k)).fst = (d (D k)).fst := by
    by_cases hk0 : k = 0
    · subst k
      exact congrArg (fun e : G.Dart => e.fst) hfirst
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hfs := hFstep (k-1)
      have hds := hDstep (k-1)
      rw [Nat.sub_add_cancel hkpos] at hfs hds
      exact hfs.symm.trans ((congrArg (fun e : G.Dart => e.snd)
        (hprefix (k-1) (by omega))).trans hds)
  have hrn : r.val < n := by
    by_contra hnot
    have hnle : n ≤ r.val := by omega
    have hsame : (f (F n)).fst = (f (F 0)).fst := by
      rw [hvertices n hnle]
      change (d (((finRotate n)^n) root)).fst = (f ⟨0,hL⟩).fst
      rw [finRotate_pow_period,hfirst]
    have hclock := congrArg Fin.val (hfi hsame)
    change (F n).val = (F 0).val at hclock
    rw [finRotate_pow_zero_val hL n (hnle.trans_lt r.isLt),
      finRotate_pow_zero_val hL 0 hL] at hclock
    omega
  exact ⟨hrn,hprefix,hvertices⟩


theorem directed_cycle_eq_of_old_edges {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (hn : 0 < n) (d f : Fin n → G.Dart)
    (hd : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (hf : ∀ i, (f i).snd = (f (finRotate n i)).fst)
    (hdi : Function.Injective (fun i => (d i).fst))
    (hfi : Function.Injective (fun i => (f i).fst))
    (hfirst : f ⟨0,hn⟩ = d ⟨0,hn⟩)
    (hold : ∀ i, ∃ j, f i = d j ∨ f i = (d j).symm) : f = d := by
  let r : Fin n := ⟨n-1,Nat.sub_lt hn (by decide : 0 < 1)⟩
  obtain ⟨_,_,hvertices⟩ := directed_cycle_old_prefix G hn hn d hd hdi f hf hfi
    ⟨0,hn⟩ hfirst r (fun k _ => hold (((finRotate n)^k) ⟨0,hn⟩))
  have hv (i : Fin n) : (f i).fst = (d i).fst := by
    have h := hvertices i.val (by dsimp only [r]; omega)
    have hclock : ((finRotate n)^i.val) (⟨0,hn⟩ : Fin n) = i :=
      Fin.ext (finRotate_pow_zero_val hn i.val i.isLt)
    rw [hclock] at h
    exact h
  funext i
  apply SimpleGraph.Dart.ext
  exact Prod.ext (hv i) ((hf i).trans ((hv (finRotate n i)).trans (hd i).symm))


theorem finRotate_pow_add_apply {n : ℕ} (i : Fin n) (a b : ℕ) :
    ((finRotate n)^b) (((finRotate n)^a) i) = ((finRotate n)^(a+b)) i := by
  rw [Nat.add_comm a b,pow_add,Equiv.Perm.mul_apply]

end LinePackings
