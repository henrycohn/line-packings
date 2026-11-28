module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega

/-! Balanced subsets of positive weights: antichains, LYM, and parity. -/

@[expose] public section
namespace LinePackings
open Finset
open scoped FinsetFamily Classical

variable {ι : Type*} [Fintype ι]

/-- All subsets with exactly half the total weight. -/
noncomputable def balancedSubsets (w : ι → ℝ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter (fun s => ∑ i ∈ s, w i = (∑ i, w i) / 2)

theorem mem_balancedSubsets (w : ι → ℝ) (s : Finset ι) :
    s ∈ balancedSubsets w ↔ ∑ i ∈ s, w i = (∑ i, w i) / 2 := by
  classical
  simp only [balancedSubsets, mem_filter, mem_univ, true_and]

/-- Positive weights make every proper inclusion increase the subset sum. -/
theorem balancedSubsets_antichain (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    IsAntichain (· ⊆ ·) (balancedSubsets w : Set (Finset ι)) := by
  classical
  intro s hs t ht hne hst
  have hn : ¬t ⊆ s := fun hts => hne (Finset.Subset.antisymm hst hts)
  obtain ⟨i, hit, his⟩ := Finset.not_subset.mp hn
  have hlt := Finset.sum_lt_sum_of_subset hst hit his (hw i) (fun j _ _ => (hw j).le)
  rw [(mem_balancedSubsets w s).mp hs, (mem_balancedSubsets w t).mp ht] at hlt
  exact (lt_irrefl _) hlt

/-- The LYM inequality for balanced subsets, using Mathlib's permutation-counting theorem. -/
theorem balancedSubsets_LYM (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ s ∈ balancedSubsets w, ((Fintype.card ι).choose s.card : ℝ)⁻¹ ≤ 1 :=
  Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (balancedSubsets_antichain w hw)

theorem balancedSubsets_card_le (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (balancedSubsets w).card ≤ (Fintype.card ι).choose (Fintype.card ι / 2) :=
  (balancedSubsets_antichain w hw).sperner

/-- Complementation preserves balance, including for arbitrary real weights. -/
theorem compl_mem_balancedSubsets_iff [DecidableEq ι] (w : ι → ℝ) (s : Finset ι) :
    sᶜ ∈ balancedSubsets w ↔ s ∈ balancedSubsets w := by
  rw [mem_balancedSubsets, mem_balancedSubsets]
  have h := Finset.sum_compl_add_sum s w
  constructor <;> intro hs <;> linarith only [h, hs]

/-- A distinguished index splits the balanced family into equally sized halves,
paired by complementation. In particular the count is even when the index set
is nonempty; no positivity is needed for this parity assertion. -/
theorem balancedSubsets_card_even [Nonempty ι] (w : ι → ℝ) :
    Even (balancedSubsets w).card := by
  classical
  let i : ι := Classical.choice inferInstance
  let A := (balancedSubsets w).filter (fun s => i ∈ s)
  let B := (balancedSubsets w).filter (fun s => i ∉ s)
  have heq : A.card = B.card := by
    apply Finset.card_bij (fun s _ => sᶜ)
    · intro s hs
      obtain ⟨hbal, hi⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨(compl_mem_balancedSubsets_iff w s).mpr hbal,
        by simpa only [Finset.mem_compl, not_not] using hi⟩
    · intro s _ t _ hst
      exact compl_injective hst
    · intro t ht
      obtain ⟨hbal, hi⟩ := Finset.mem_filter.mp ht
      refine ⟨tᶜ, ?_, compl_compl t⟩
      exact Finset.mem_filter.mpr ⟨(compl_mem_balancedSubsets_iff w t).mpr hbal,
        Finset.mem_compl.mpr hi⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := balancedSubsets w) (fun s => i ∈ s)
  exact ⟨A.card, by change A.card + B.card = _ at hsum; omega⟩

/-- Three positive weights admit at most two balanced subsets. -/
theorem balancedSubsets_card_three (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hc : Fintype.card ι = 3) :
    (balancedSubsets w).card ≤ 2 := by
  have hb := balancedSubsets_card_le w hw
  rw [hc] at hb
  norm_num at hb
  let : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hc]; decide)
  obtain ⟨k, hk⟩ := balancedSubsets_card_even w
  omega

private theorem inv_choose_four_lower {k : ℕ} (hk : k ≤ 4) :
    (1 / 6 : ℝ) ≤ ((4 : ℕ).choose k : ℝ)⁻¹ := by
  interval_cases k <;> norm_num [Nat.choose]

private theorem inv_choose_four_strict {k : ℕ} (hk : k ≤ 4) (hne : k ≠ 2) :
    (1 / 6 : ℝ) < ((4 : ℕ).choose k : ℝ)⁻¹ := by
  interval_cases k <;> first | exact (hne rfl).elim | norm_num [Nat.choose]

/-- Six balanced subsets of four positive weights must be all six pairs.
The strict form of the LYM comparison excludes every other layer. -/
theorem balancedSubsets_four_eq_pairs [DecidableEq ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hc : Fintype.card ι = 4)
    (hsize : 6 ≤ (balancedSubsets w).card) :
    balancedSubsets w = (Finset.univ : Finset ι).powersetCard 2 := by
  classical
  have hlower (s : Finset ι) : (1 / 6 : ℝ) ≤ ((Fintype.card ι).choose s.card : ℝ)⁻¹ := by
    rw [hc]
    exact inv_choose_four_lower (by simpa only [hc] using s.card_le_univ)
  have hcard : (6 : ℝ) ≤ (balancedSubsets w).card := by exact_mod_cast hsize
  have hall (s : Finset ι) (hs : s ∈ balancedSubsets w) : s.card = 2 := by
    by_contra hn
    have hstrict : (1 / 6 : ℝ) < ((Fintype.card ι).choose s.card : ℝ)⁻¹ := by
      rw [hc]
      exact inv_choose_four_strict (by simpa only [hc] using s.card_le_univ) hn
    have hsum := Finset.sum_lt_sum (fun t (_ : t ∈ balancedSubsets w) => hlower t)
      ⟨s, hs, hstrict⟩
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hlym := balancedSubsets_LYM w hw
    linarith only [hcard, hsum, hlym]
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hall s hs⟩
  · simpa only [Finset.card_powersetCard, Finset.card_univ, hc,
      show (4 : ℕ).choose 2 = 6 by decide] using hsize

/-- The six-pair equality case forces all four positive weights to agree. -/
theorem balancedSubsets_four_weights_equal [DecidableEq ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hc : Fintype.card ι = 4)
    (hsize : 6 ≤ (balancedSubsets w).card) : ∀ i j, w i = w j := by
  classical
  have hp := balancedSubsets_four_eq_pairs w hw hc hsize
  have hpair (i j : ι) (hij : i ≠ j) : w i + w j = (∑ k, w k) / 2 := by
    have hmem : ({i, j} : Finset ι) ∈ balancedSubsets w := by
      rw [hp]
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    simpa only [Finset.sum_pair hij] using (mem_balancedSubsets w {i, j}).mp hmem
  intro i j
  have hlt : ({i, j} : Finset ι).card < (Finset.univ : Finset ι).card := by
    have hb : ({i, j} : Finset ι).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, hc]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hik : i ≠ k := by intro h; subst k; exact hk (by simp)
  have hjk : j ≠ k := by intro h; subst k; exact hk (by simp)
  exact add_right_cancel ((hpair i k hik).trans (hpair j k hjk).symm)

/-- Restricting a balanced subset to the nonzero and zero coordinates is
injective. The latter coordinates are free, giving the needed counting bound. -/
theorem balancedSubsets_card_le_nonzero (w : ι → ℝ) :
    (balancedSubsets w).card ≤
      (balancedSubsets (fun i : {i // w i ≠ 0} => w i.val)).card *
        2 ^ Fintype.card {i // w i = 0} := by
  classical
  let P := {i // w i ≠ 0}
  let Z := {i // w i = 0}
  have hsum (s : Finset ι) :
      (∑ i ∈ s.subtype (fun i => w i ≠ 0), w i.val) = ∑ i ∈ s, w i := by
    rw [Finset.sum_subtype_eq_sum_filter, Finset.sum_filter_ne_zero]
  have htotal : (∑ i : P, w i.val) = ∑ i, w i := by
    have hu : (Finset.univ : Finset ι).subtype (fun i => w i ≠ 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_subtype, Finset.mem_univ]
    simpa only [hu] using hsum Finset.univ
  let f : (balancedSubsets w) →
      (balancedSubsets (fun i : P => w i.val)) × Finset Z := fun s =>
    (⟨s.val.subtype (fun i => w i ≠ 0), by
      apply (mem_balancedSubsets _ _).mpr
      rw [hsum, htotal]
      exact (mem_balancedSubsets w s.val).mp s.property⟩,
      s.val.subtype (fun i => w i = 0))
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    ext i
    by_cases hi : w i = 0
    · have he := congrArg Prod.snd h
      have hm := Finset.ext_iff.mp he (⟨i, hi⟩ : Z)
      simpa only [f, P, Z, Finset.mem_subtype] using hm
    · have he := congrArg (fun x => x.1.val) h
      have hm := Finset.ext_iff.mp he (⟨i, hi⟩ : P)
      simpa only [f, P, Z, Finset.mem_subtype] using hm
  have hb := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_finset, P, Z] using hb

/-- Twelve balanced signs on five nonnegative weights, at least three of them
nonzero, force one zero weight and four equal positive weights. -/
theorem balancedSubsets_five_shape (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : Fintype.card ι = 5) (hsupport : 3 ≤ Fintype.card {i // w i ≠ 0})
    (hsize : 12 ≤ (balancedSubsets w).card) :
    ∃ k, w k = 0 ∧ (∀ i, w i = 0 → i = k) ∧
      ∀ i j, i ≠ k → j ≠ k → w i = w j := by
  classical
  let P := {i // w i ≠ 0}
  let Z := {i // w i = 0}
  let v : P → ℝ := fun i => w i.val
  have hv : ∀ i, 0 < v i := fun i => lt_of_le_of_ne (hw i.val) i.property.symm
  have hzero : Fintype.card Z = 5 - Fintype.card P := by
    simpa only [not_not, hc, P, Z] using
      Fintype.card_subtype_compl (fun i => w i ≠ 0)
  have hupper : Fintype.card P ≤ 5 := by
    simpa only [hc, P] using Fintype.card_subtype_le (fun i => w i ≠ 0)
  have hbound : (balancedSubsets w).card ≤ (balancedSubsets v).card * 2 ^ Fintype.card Z :=
    balancedSubsets_card_le_nonzero w
  change 3 ≤ Fintype.card P at hsupport
  have hp : Fintype.card P = 4 := by
    have hcases : Fintype.card P = 3 ∨ Fintype.card P = 4 ∨ Fintype.card P = 5 := by omega
    rcases hcases with h3 | h4 | h5
    · have hb := balancedSubsets_card_three v hv h3
      rw [h3] at hzero
      norm_num at hzero
      rw [hzero] at hbound
      norm_num at hbound
      omega
    · exact h4
    · have hb := balancedSubsets_card_le v hv
      rw [h5] at hb hzero
      norm_num [Nat.choose] at hb hzero
      rw [hzero] at hbound
      norm_num at hbound
      omega
  have hz : Fintype.card Z = 1 := by omega
  have hpossize : 6 ≤ (balancedSubsets v).card := by
    rw [hz] at hbound
    norm_num at hbound
    omega
  have heq := balancedSubsets_four_weights_equal v hv hp hpossize
  obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.mp hz
  refine ⟨k.val, k.property, fun i hi => congrArg Subtype.val (hk ⟨i, hi⟩), ?_⟩
  intro i j hi hj
  have hin : w i ≠ 0 := fun h => hi (congrArg Subtype.val (hk ⟨i, h⟩))
  have hjn : w j ≠ 0 := fun h => hj (congrArg Subtype.val (hk ⟨j, h⟩))
  exact heq ⟨i, hin⟩ ⟨j, hjn⟩

end LinePackings
