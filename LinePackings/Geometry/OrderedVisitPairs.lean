module

public import LinePackings.Geometry.OrderedVisitSequences
import Mathlib.Data.List.ChainOfFn

/-! # Consecutive positive visits, including the original closing visit

The list drops only the initial zero visit. Completeness of the original
visit enumeration excludes an old vertex strictly between consecutive
entries, including the final entry at the original periods.
-/

public section

namespace LinePackings

theorem closed_visit_pair_chain {q L n : ℕ} (hq : 2 ≤ q)
    (s : Fin q → Fin L) (v : Fin q → Fin n)
    (hs1 : (s ⟨1,by omega⟩).val = 1)
    (hv1 : (v ⟨1,by omega⟩).val = 1)
    (H : Fin L → Prop) (hcover : ∀ k, H k → ∃ i, s i = k)
    (hsc : StrictMono (Fin.snoc (fun i => (s i).val) L))
    (hvc : StrictMono (Fin.snoc (fun i => (v i).val) n)) :
    let pairs := List.ofFn (fun i : Fin q =>
      ((Fin.snoc (fun j : Fin q => (s j).val) L : Fin (q+1) → ℕ) i.succ,
       (Fin.snoc (fun j : Fin q => (v j).val) n : Fin (q+1) → ℕ) i.succ))
    ∃ hne : pairs ≠ [],
      pairs.head hne = (1,1) ∧
      (∀ p ∈ pairs, 0 < p.1 ∧ p.1 ≤ L ∧ 0 < p.2 ∧ p.2 ≤ n) ∧
      pairs.IsChain (fun a b => a.1 < b.1 ∧ a.2 < b.2 ∧
        ∀ k : Fin L, a.1 < k.val → k.val < b.1 → ¬ H k) ∧
      pairs.getLast hne = (L,n) := by
  let sc : Fin (q+1) → ℕ := Fin.snoc (fun i => (s i).val) L
  let vc : Fin (q+1) → ℕ := Fin.snoc (fun i => (v i).val) n
  let a (i : Fin q) : ℕ × ℕ := (sc i.succ,vc i.succ)
  change ∃ hne : List.ofFn a ≠ [], _
  have hne : List.ofFn a ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at hlen
    omega
  have hfirstIndex : (⟨0,by omega⟩ : Fin q).succ = (⟨1,by omega⟩ : Fin q).castSucc := Fin.ext rfl
  have hfirst : a ⟨0,by omega⟩ = (1,1) := by
    change (sc (⟨0,by omega⟩ : Fin q).succ,vc (⟨0,by omega⟩ : Fin q).succ) = (1,1)
    rw [hfirstIndex]
    simp only [sc,vc,Fin.snoc_castSucc,hs1,hv1]
  refine ⟨hne,?_,?_,?_,?_⟩
  · rw [List.head_ofFn]
    exact hfirst
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    have hi0 : (⟨0,by omega⟩ : Fin q).succ ≤ i.succ := by change 1 ≤ i.val+1; omega
    have hslo := hsc.monotone hi0
    have hvlo := hvc.monotone hi0
    have hshi := hsc.monotone (Fin.le_last i.succ)
    have hvhi := hvc.monotone (Fin.le_last i.succ)
    have hsFirst := congrArg Prod.fst hfirst
    have hvFirst := congrArg Prod.snd hfirst
    change sc (⟨0,by omega⟩ : Fin q).succ = 1 at hsFirst
    change vc (⟨0,by omega⟩ : Fin q).succ = 1 at hvFirst
    change sc _ ≤ sc _ at hslo hshi
    change vc _ ≤ vc _ at hvlo hvhi
    rw [hsFirst] at hslo
    rw [hvFirst] at hvlo
    simp only [sc,Fin.snoc_last] at hshi
    simp only [vc,Fin.snoc_last] at hvhi
    exact ⟨by change 0 < sc i.succ; omega,hshi,by change 0 < vc i.succ; omega,hvhi⟩
  · apply List.isChain_ofFn.mpr
    intro i hi
    let j : Fin q := ⟨i,by omega⟩
    let k : Fin q := ⟨i+1,hi⟩
    have hjk : j.succ < k.succ := by change i+1 < i+1+1; omega
    refine ⟨hsc hjk,hvc hjk,?_⟩
    intro t hlo hhi ht
    obtain ⟨w,hw⟩ := hcover t ht
    have hwclock : sc w.castSucc = t.val := by simp only [sc,Fin.snoc_castSucc,hw]
    have hlo' : sc j.succ < sc w.castSucc := by rw [hwclock]; exact hlo
    have hhi' : sc w.castSucc < sc k.succ := by rw [hwclock]; exact hhi
    have hwi := hsc.lt_iff_lt.mp hlo'
    have hiw := hsc.lt_iff_lt.mp hhi'
    change i+1 < w.val at hwi
    change w.val < i+1+1 at hiw
    omega
  · rw [List.getLast_ofFn]
    have hlastIndex : (⟨q-1,by omega⟩ : Fin q).succ = Fin.last q := by
      apply Fin.ext
      change q-1+1 = q
      omega
    change (sc (⟨q-1,by omega⟩ : Fin q).succ,vc (⟨q-1,by omega⟩ : Fin q).succ) = (L,n)
    rw [hlastIndex]
    simp only [sc,vc,Fin.snoc_last]

end LinePackings
