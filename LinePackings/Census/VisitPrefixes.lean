module

public import Mathlib.Data.List.Basic
import Mathlib.Data.List.Pairwise

/-! # Ordered actual visits give the runtime position prefixes

Filtering by the current face index keeps exactly the old visits already
passed. The last boundary index is the literal left fold used below.
-/

public section

namespace LinePackings.Census

theorem visit_second_lt_of_first_lt (visits : List (ℕ × ℕ))
    (hOrder : visits.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2))
    (p q : ℕ × ℕ) (hp : p ∈ visits) (hq : q ∈ visits) (hFirst : p.1 < q.1) : p.2 < q.2 := by
  induction visits with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons a visits ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp hOrder
    rcases List.mem_cons.mp hp with hpEq | hpTail
    · rcases List.mem_cons.mp hq with hqEq | hqTail
      · have h := congrArg Prod.fst (hpEq.trans hqEq.symm)
        omega
      · rw [hpEq]
        exact (hHead q hqTail).2
    · rcases List.mem_cons.mp hq with hqEq | hqTail
      · have h := (hHead p hpTail).1
        have hqFirst := congrArg Prod.fst hqEq
        omega
      · exact ih hTail hpTail hqTail

theorem filter_visits_succ_of_mem (visits : List (ℕ × ℕ))
    (hOrder : visits.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2))
    (p : ℕ × ℕ) (hp : p ∈ visits) :
    visits.filter (fun q => q.1 < p.1+1) = visits.filter (fun q => q.1 < p.1)++[p] := by
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp hp
  obtain ⟨_hBefore,hAfter,hCross⟩ := List.pairwise_append.mp hOrder
  have hBefore (q : ℕ × ℕ) (hq : q ∈ before) : q.1 < p.1 :=
    (hCross q hq p (List.mem_cons_self ..)).1
  have hAfter' (q : ℕ × ℕ) (hq : q ∈ after) : p.1 < q.1 :=
    ((List.pairwise_cons.mp hAfter).1 q hq).1
  have hKeep0 : before.filter (fun q => q.1 < p.1) = before :=
    List.filter_eq_self.mpr (fun q hq => decide_eq_true (hBefore q hq))
  have hKeep1 : before.filter (fun q => q.1 < p.1+1) = before :=
    List.filter_eq_self.mpr (fun q hq => decide_eq_true (Nat.lt_succ_of_lt (hBefore q hq)))
  have hDrop0 : after.filter (fun q => q.1 < p.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp only [decide_eq_true_eq]
    have h := hAfter' q hq
    omega
  have hDrop1 : after.filter (fun q => q.1 < p.1+1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp only [decide_eq_true_eq]
    have h := hAfter' q hq
    omega
  simp only [List.filter_append,hKeep0,hKeep1,List.filter_cons,Nat.lt_irrefl,Nat.lt_succ_self,
    decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,hDrop0,hDrop1,List.append_nil]

theorem filter_visits_succ_of_absent (visits : List (ℕ × ℕ)) (r : ℕ)
    (hAbsent : ∀ p ∈ visits, p.1 ≠ r) :
    visits.filter (fun p => p.1 < r+1) = visits.filter (fun p => p.1 < r) := by
  apply List.filter_congr
  intro p hp
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h := hAbsent p hp
  omega

theorem fold_visit_index_lt (visits : List (ℕ × ℕ)) (start upper : ℕ)
    (hStart : start < upper) (hVisits : ∀ p ∈ visits, p.2 < upper) :
    visits.foldl (fun _ p => p.2) start < upper := by
  induction visits generalizing start with
  | nil => exact hStart
  | cons p visits ih =>
    exact ih p.2 (hVisits p (List.mem_cons_self ..))
      (fun q hq => hVisits q (List.mem_cons_of_mem _ hq))

theorem filter_visits_before_last (visits : List (ℕ × ℕ)) (last : ℕ × ℕ)
    (hOrder : (visits++[last]).Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2)) :
    (visits++[last]).filter (fun p => p.1 < last.1) = visits := by
  have hBefore (p : ℕ × ℕ) (hp : p ∈ visits) : p.1 < last.1 :=
    ((List.pairwise_append.mp hOrder).2.2 p hp last (List.mem_singleton_self _)).1
  have hKeep : visits.filter (fun p => p.1 < last.1) = visits :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (hBefore p hp))
  simp only [List.filter_append,hKeep,List.filter_cons,List.filter_nil,Nat.lt_irrefl,
    decide_false,Bool.false_eq_true,ite_false,List.append_nil]

theorem filter_visits_initial (visits : List (ℕ × ℕ))
    (hOrder : visits.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2))
    (hFirst : visits.head? = some (1,1)) :
    visits.filter (fun p => p.1 < 2) = [(1,1)] := by
  cases visits with
  | nil => cases hFirst
  | cons p visits =>
    have hp : p = (1,1) := Option.some.inj hFirst
    subst p
    have hDrop : visits.filter (fun p => p.1 < 2) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      simp only [decide_eq_true_eq]
      have h := ((List.pairwise_cons.mp hOrder).1 p hp).1
      dsimp only at h
      omega
    simp only [List.filter_cons,hDrop]
    rfl

end LinePackings.Census
