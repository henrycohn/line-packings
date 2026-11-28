module

public import LinePackings.Geometry.Topology.CyclicOrderTools
import Lean.Elab.Tactic.Omega

/-! # Shared edges have the same direction in rooted cyclic subwords

The actual old visits are increasing in both words and fix positions zero
and one. A common consecutive pair therefore cannot be traversed backward.
-/

public section

namespace LinePackings

private theorem finRotate_val_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  let : NeZero n := i.neZero
  rw [finRotate_apply]
  simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod]

private theorem finRotate_zero_eq_one {n : ℕ} (hn : 2 ≤ n) :
    finRotate n ⟨0,by omega⟩ = ⟨1,by omega⟩ := by
  apply Fin.ext
  rw [finRotate_val_mod]
  simp only [Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1 < n)]

private theorem finRotate_wrap_of_decreasing {n : ℕ} (a b : Fin n)
    (hRotate : finRotate n a = b) (hDecrease : b < a) : b.val = 0 ∧ a.val+1 = n := by
  have h := congrArg Fin.val hRotate
  rw [finRotate_val_mod] at h
  have ha := a.isLt
  have hDecrease' : b.val < a.val := hDecrease
  by_cases hlt : a.val+1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have heq : a.val+1 = n := by omega
    rw [heq,Nat.mod_self] at h
    exact ⟨h.symm,heq⟩

theorem rooted_cyclic_visits_not_reverse {n L q : ℕ} (hn : 3 ≤ n) (hL : 3 ≤ L) (hq : 2 ≤ q)
    (s : Fin q → Fin L) (v : Fin q → Fin n) (hs : StrictMono s) (hv : StrictMono v)
    (hs0 : s ⟨0,by omega⟩ = ⟨0,by omega⟩) (hs1 : s ⟨1,by omega⟩ = ⟨1,by omega⟩)
    (hv0 : v ⟨0,by omega⟩ = ⟨0,by omega⟩) (hv1 : v ⟨1,by omega⟩ = ⟨1,by omega⟩)
    (a b : Fin q) (hFace : finRotate L (s a) = s b) (hBoundary : finRotate n (v b) = v a) : False := by
  rcases lt_trichotomy a b with hab | hab | hba
  · obtain ⟨hZero,hLast⟩ := finRotate_wrap_of_decreasing (v b) (v a) hBoundary (hv hab)
    have ha : a = ⟨0,by omega⟩ := hv.injective ((Fin.ext hZero).trans hv0.symm)
    rw [ha,hs0] at hFace
    have hb : b = ⟨1,by omega⟩ := hs.injective
      (hFace.symm.trans ((finRotate_zero_eq_one (by omega : 2 ≤ L)).trans hs1.symm))
    rw [hb,hv1] at hLast
    change 1+1 = n at hLast
    omega
  · subst b
    exact finRotate_ne_self_of_two_le (by omega : 2 ≤ L) (s a) hFace
  · obtain ⟨hZero,hLast⟩ := finRotate_wrap_of_decreasing (s a) (s b) hFace (hs hba)
    have hb : b = ⟨0,by omega⟩ := hs.injective ((Fin.ext hZero).trans hs0.symm)
    rw [hb,hv0] at hBoundary
    have ha : a = ⟨1,by omega⟩ := hv.injective
      (hBoundary.symm.trans ((finRotate_zero_eq_one (by omega : 2 ≤ n)).trans hv1.symm))
    rw [ha,hs1] at hLast
    change 1+1 = L at hLast
    omega

theorem cyclic_shared_edge_orientation {α : Type*} {n L q : ℕ}
    (hn : 3 ≤ n) (hL : 3 ≤ L) (hq : 2 ≤ q)
    (boundary : Fin n → α) (face : Fin L → α) (hBoundary : Function.Injective boundary)
    (s : Fin q → Fin L) (v : Fin q → Fin n) (hs : StrictMono s) (hv : StrictMono v)
    (hs0 : s ⟨0,by omega⟩ = ⟨0,by omega⟩) (hs1 : s ⟨1,by omega⟩ = ⟨1,by omega⟩)
    (hv0 : v ⟨0,by omega⟩ = ⟨0,by omega⟩) (hv1 : v ⟨1,by omega⟩ = ⟨1,by omega⟩)
    (hMatch : ∀ i, face (s i) = boundary (v i))
    (hOld : ∀ i, face i ∈ Set.range boundary → ∃ j, s j = i)
    (i : Fin L) (j : Fin n)
    (hEdge : (face i = boundary j ∧ face (finRotate L i) = boundary (finRotate n j)) ∨
      (face i = boundary (finRotate n j) ∧ face (finRotate L i) = boundary j)) :
    face i = boundary j ∧ face (finRotate L i) = boundary (finRotate n j) := by
  rcases hEdge with h | h
  · exact h
  · obtain ⟨a,ha⟩ := hOld i ⟨finRotate n j,h.1.symm⟩
    obtain ⟨b,hb⟩ := hOld (finRotate L i) ⟨j,h.2.symm⟩
    have hVa : v a = finRotate n j := hBoundary
      ((hMatch a).symm.trans ((congrArg face ha).trans h.1))
    have hVb : v b = j := hBoundary
      ((hMatch b).symm.trans ((congrArg face hb).trans h.2))
    have hFace : finRotate L (s a) = s b := by rw [ha,hb]
    have hBoundary' : finRotate n (v b) = v a := by rw [hVb,hVa]
    exact False.elim (rooted_cyclic_visits_not_reverse hn hL hq s v hs hv hs0 hs1 hv0 hv1 a b hFace hBoundary')

end LinePackings
