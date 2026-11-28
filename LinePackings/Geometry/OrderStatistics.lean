module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Powerset

/-! Finite decreasing order statistics, defined as maxima of subset minima. -/

@[expose] public section

namespace LinePackings

noncomputable section

/-- The `k`-th largest entry, with zero-based indexing. -/
def orderStatistic {ι : Type*} [Fintype ι] (k : Fin (Fintype.card ι))
    (v : ι → NNReal) : NNReal := by
  classical
  exact Finset.univ.sup (fun s : {s : Finset ι // s.card = k.val + 1} =>
    s.val.inf' (Finset.card_pos.mp (by rw [s.property]; omega)) v)

theorem continuous_orderStatistic {ι : Type*} [Fintype ι] (k : Fin (Fintype.card ι)) :
    Continuous (orderStatistic k) := by
  classical
  unfold orderStatistic
  apply Continuous.finset_sup_apply
  intro s _
  apply Continuous.finset_inf'_apply
  intro i _
  exact continuous_apply i

theorem orderStatistic_le {ι : Type*} [Fintype ι] (k : Fin (Fintype.card ι))
    {v : ι → NNReal} {c : NNReal} (h : ∀ i, v i ≤ c) : orderStatistic k v ≤ c := by
  classical
  unfold orderStatistic
  apply Finset.sup_le
  intro s _
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.val.card by rw [s.property]; omega)
  exact (Finset.inf'_le v hi).trans (h i)

theorem orderStatistic_eq_of_contacts {ι : Type*} [Fintype ι]
    (k : Fin (Fintype.card ι)) {v : ι → NNReal} {c : NNReal}
    (h : ∀ i, v i ≤ c)
    (hcard : k.val < (Finset.univ.filter (fun i => v i = c)).card) :
    orderStatistic k v = c := by
  classical
  apply le_antisymm (orderStatistic_le k h)
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  let t : {s : Finset ι // s.card = k.val + 1} := ⟨s, hsize⟩
  have hmem : t ∈ (Finset.univ : Finset {s : Finset ι // s.card = k.val + 1}) :=
    Finset.mem_univ t
  unfold orderStatistic
  apply Finset.le_sup_of_le hmem
  apply Finset.le_inf'
  intro i hi
  exact (Finset.mem_filter.mp (hs hi)).2.ge

theorem orderStatistic_lt_of_contacts {ι : Type*} [Fintype ι]
    (k : Fin (Fintype.card ι)) {v : ι → NNReal} {c : NNReal}
    (hc : 0 < c) (h : ∀ i, v i ≤ c)
    (hcard : (Finset.univ.filter (fun i => v i = c)).card ≤ k.val) :
    orderStatistic k v < c := by
  classical
  unfold orderStatistic
  apply (Finset.sup_lt_iff hc).mpr
  intro s _
  apply (Finset.inf'_lt_iff _).mpr
  have hlt : (Finset.univ.filter (fun i => v i = c)).card < s.val.card := by
    rw [s.property]
    omega
  obtain ⟨i, hi, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨i, hi, lt_of_le_of_ne (h i) ?_⟩
  intro heq
  exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)

/-- Losing at least one maximal entry and adding none strictly improves the
whole decreasing list, even when smaller entries increase. -/
theorem lex_orderStatistic_of_contacts {ι : Type*} [Fintype ι]
    {v w : ι → NNReal} {c : NNReal} (hc : 0 < c)
    (hv : ∀ i, v i ≤ c) (hw : ∀ i, w i ≤ c)
    (hproper : (Finset.univ.filter (fun i => w i = c)) ⊂
      (Finset.univ.filter (fun i => v i = c))) :
    Pi.Lex (· < ·) (· < ·) (fun k => orderStatistic k w)
      (fun k => orderStatistic k v) := by
  classical
  have hcounts := Finset.card_lt_card hproper
  have htotal := Finset.card_le_univ (Finset.univ.filter (fun i => v i = c))
  let k : Fin (Fintype.card ι) :=
    ⟨(Finset.univ.filter (fun i => w i = c)).card, hcounts.trans_le htotal⟩
  refine ⟨k, ?_, ?_⟩
  · intro j hj
    have hjw : j.val < (Finset.univ.filter (fun i => w i = c)).card := hj
    exact (orderStatistic_eq_of_contacts j hw hjw).trans
      (orderStatistic_eq_of_contacts j hv (hjw.trans hcounts)).symm
  · exact (orderStatistic_lt_of_contacts k hc hw le_rfl).trans_eq
      (orderStatistic_eq_of_contacts k hv hcounts).symm

end

end LinePackings
