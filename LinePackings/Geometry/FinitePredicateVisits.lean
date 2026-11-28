module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic
import Lean.Elab.Tactic.Omega

/-! # The complete chronological sequence of a finite predicate's visits

The literal predicate contains the initial two positions. Sorting its full
finite set gives every visit exactly once and excludes another visit
strictly between consecutive positions. No visit list is supplied.
-/

public section

namespace LinePackings

theorem exists_finite_predicate_visits {L : ℕ} (hL : 2 ≤ L) (H : Fin L → Prop)
    (hzero : H ⟨0,by omega⟩) (hone : H ⟨1,by omega⟩) :
    ∃ q, ∃ hq : 2 ≤ q, q ≤ L ∧ ∃ s : Fin q → Fin L,
      StrictMono s ∧ s ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ s ⟨1,by omega⟩ = ⟨1,by omega⟩ ∧
      (∀ i, H (s i)) ∧ (∀ r, H r ↔ ∃ i, s i = r) ∧
      ∀ i : Fin q, ∀ hi : i.val+1 < q, ∀ r : Fin L,
        (s i).val < r.val → r.val < (s ⟨i.val+1,hi⟩).val → ¬ H r := by
  classical
  let S : Finset (Fin L) := Finset.univ.filter H
  have hmem (r : Fin L) : r ∈ S ↔ H r := by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  have hq' : 2 ≤ S.card := by
    have hlt : 1 < S.card := Finset.one_lt_card.mpr
      ⟨⟨0,by omega⟩,(hmem _).mpr hzero,⟨1,by omega⟩,(hmem _).mpr hone,by
        intro h
        have hv := congrArg Fin.val h
        change (0 : ℕ) = 1 at hv
        omega⟩
    exact hlt
  let e : Fin S.card ↪o Fin L := S.orderEmbOfFin rfl
  have hs : StrictMono e := e.strictMono
  have hvisit (i : Fin S.card) : H (e i) := (hmem _).mp (S.orderEmbOfFin_mem rfl i)
  have hcover (r : Fin L) (hr : H r) : ∃ i, e i = r := by
    have hrange : r ∈ Set.range e := (S.range_orderEmbOfFin rfl).symm ▸ (hmem r).mpr hr
    exact hrange
  obtain ⟨i0,hi0⟩ := hcover ⟨0,by omega⟩ hzero
  have hi0eq : i0 = (⟨0,by omega⟩ : Fin S.card) := by
    apply Fin.ext
    change i0.val = 0
    have hle : e i0 ≤ e ⟨0,by omega⟩ := by
      rw [hi0]
      exact Nat.zero_le _
    have hindex := e.le_iff_le.mp hle
    change i0.val ≤ 0 at hindex
    omega
  have he0 : e ⟨0,by omega⟩ = (⟨0,by omega⟩ : Fin L) := hi0eq ▸ hi0
  obtain ⟨i1,hi1⟩ := hcover ⟨1,by omega⟩ hone
  have he1pos : 1 ≤ (e ⟨1,by omega⟩).val := by
    have h := hs (show (⟨0,by omega⟩ : Fin S.card) < ⟨1,by omega⟩ from by change (0 : ℕ) < 1; omega)
    rw [he0] at h
    exact h
  have hi1le : i1.val ≤ 1 := by
    have hle : e i1 ≤ e ⟨1,by omega⟩ := by rw [hi1]; exact he1pos
    exact e.le_iff_le.mp hle
  have hi1ne : i1.val ≠ 0 := by
    intro hz
    have hidx : i1 = (⟨0,by omega⟩ : Fin S.card) := Fin.ext hz
    rw [hidx,he0] at hi1
    have hv := congrArg Fin.val hi1
    change (0 : ℕ) = 1 at hv
    omega
  have hi1eq : i1 = (⟨1,by omega⟩ : Fin S.card) := Fin.ext (by change i1.val = 1; omega)
  have he1 : e ⟨1,by omega⟩ = (⟨1,by omega⟩ : Fin L) := hi1eq ▸ hi1
  have hcard : S.card ≤ L := by
    have h := Finset.card_le_card (Finset.subset_univ S)
    simpa only [Finset.card_univ,Fintype.card_fin] using h
  refine ⟨S.card,hq',hcard,e,hs,he0,he1,hvisit,?_,?_⟩
  · intro r
    exact ⟨hcover r,fun ⟨i,hi⟩ => hi ▸ hvisit i⟩
  · intro i hi r hlo hhi hr
    obtain ⟨j,hj⟩ := hcover r hr
    have hij : i < j := hs.lt_iff_lt.mp (hj.symm ▸ hlo)
    have hji : j < (⟨i.val+1,hi⟩ : Fin S.card) := hs.lt_iff_lt.mp (hj.symm ▸ hhi)
    change i.val < j.val at hij
    change j.val < i.val+1 at hji
    omega

end LinePackings
