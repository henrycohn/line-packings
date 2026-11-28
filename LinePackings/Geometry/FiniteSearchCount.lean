module

public import LinePackings.Geometry.FiniteSearch
public import Mathlib.Data.Finset.Card

/-! # Covering reachable terminal states by counting

A successful count bounds the number of distinct eligible terminal states.
Different paths to the same state are counted with multiplicity. A finite
collection of sufficiently many distinct reachable examples then exhausts
the eligible terminals.
-/

@[expose] public section

namespace LinePackings.FiniteSearch

variable {α : Type*}

def sumCounts (f : α → Option ℕ) : List α → Option ℕ
  | [] => some 0
  | a :: tail => do return (← f a) + (← sumCounts f tail)

/-- Failed expansions and unfinished nonterminal branches propagate failure. -/
def countTree (terminal : α → Bool) (children : α → Option (List α))
    (eligible : α → Bool) : ℕ → α → Option ℕ
  | 0, a => if terminal a then some (eligible a).toNat else none
  | depth + 1, a =>
    if terminal a then some (eligible a).toNat
    else (children a).bind (sumCounts (countTree terminal children eligible depth))

def EligibleFrom (terminal : α → Bool) (children : α → Option (List α))
    (eligible : α → Bool) (a b : α) : Prop :=
  Relation.ReflTransGen (Step terminal children) a b ∧ terminal b = true ∧ eligible b = true

private theorem cover_sum {β : Type*} {P : α → β → Prop} {f : α → Option ℕ}
    (hf : ∀ a n, f a = some n → ∃ S : Finset β, S.card ≤ n ∧ ∀ b, P a b → b ∈ S)
    {l : List α} {n : ℕ} (h : sumCounts f l = some n) :
    ∃ S : Finset β, S.card ≤ n ∧ ∀ a ∈ l, ∀ b, P a b → b ∈ S := by
  classical
  induction l generalizing n with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons a l ih =>
    cases ha : f a with
    | none => simp [sumCounts, ha] at h
    | some k =>
      cases hl : sumCounts f l with
      | none => simp [sumCounts, ha, hl] at h
      | some m =>
        obtain rfl : k + m = n := by simpa [sumCounts, ha, hl] using h
        obtain ⟨S, hs, hS⟩ := hf a k ha
        obtain ⟨T, ht, hT⟩ := ih hl
        refine ⟨S ∪ T, (Finset.card_union_le ..).trans (Nat.add_le_add hs ht), ?_⟩
        intro x hx b hb
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Finset.mem_union_left _ (hS _ hb)
        · exact Finset.mem_union_right _ (hT _ hx _ hb)

private theorem cover_terminal {t : α → Bool} {c : α → Option (List α)} {e : α → Bool}
    {a : α} (ha : t a = true) :
    ∃ S : Finset α, S.card ≤ (e a).toNat ∧ ∀ b, EligibleFrom t c e a b → b ∈ S := by
  classical
  cases he : e a with
  | false =>
    refine ⟨∅, by simp, ?_⟩
    rintro b ⟨hp, _, hb⟩
    obtain rfl := eq_of_terminal_reachable ha hp
    simp [he] at hb
  | true =>
    refine ⟨{a}, by simp, ?_⟩
    rintro b ⟨hp, _, _⟩
    exact Finset.mem_singleton.mpr (eq_of_terminal_reachable ha hp).symm

theorem finite_cover_of_countTree {t : α → Bool} {c : α → Option (List α)} {e : α → Bool}
    {d n : ℕ} {a : α} (h : countTree t c e d a = some n) :
    ∃ S : Finset α, S.card ≤ n ∧ ∀ b, EligibleFrom t c e a b → b ∈ S := by
  induction d generalizing a n with
  | zero =>
    cases ht : t a with
    | false => simp [countTree, ht] at h
    | true =>
      obtain rfl : (e a).toNat = n := by simpa [countTree, ht] using h
      exact cover_terminal ht
  | succ d ih =>
    cases ht : t a with
    | true =>
      obtain rfl : (e a).toNat = n := by simpa [countTree, ht] using h
      exact cover_terminal ht
    | false =>
      cases hc : c a with
      | none => simp [countTree, ht, hc] at h
      | some next =>
        have hsum : sumCounts (countTree t c e d) next = some n := by
          simpa only [countTree, ht, Bool.false_eq_true, ↓reduceIte, hc, Option.bind_some] using h
        obtain ⟨S, hn, hS⟩ := cover_sum (P := EligibleFrom t c e) (fun _ _ h => ih h) hsum
        refine ⟨S, hn, ?_⟩
        rintro b ⟨hp, hb, he⟩
        rcases hp.cases_head with rfl | ⟨x, hx, htail⟩
        · simp [ht] at hb
        · obtain ⟨_, ys, hys, hmem⟩ := hx
          obtain rfl := Option.some.inj (hys.symm.trans hc)
          exact hS _ hmem _ ⟨htail, hb, he⟩

/-- Each member of the lower bound is an actual eligible terminal of this root. -/
theorem mem_of_countTree_of_card {t : α → Bool} {c : α → Option (List α)} {e : α → Bool}
    {d n : ℕ} {a b : α} {known : Finset α} (hc : countTree t c e d a = some n)
    (hk : ∀ x ∈ known, EligibleFrom t c e a x) (hn : n ≤ known.card)
    (hb : EligibleFrom t c e a b) : b ∈ known := by
  obtain ⟨S, hS, hcover⟩ := finite_cover_of_countTree hc
  have heq := Finset.eq_of_subset_of_card_le (fun x hx => hcover x (hk x hx)) (hS.trans hn)
  exact heq.symm ▸ hcover b hb

end LinePackings.FiniteSearch
