module

public import LinePackings.Arithmetic.ScaledGramReplay
import LinePackings.Optimality.LinePackingBounds
import Mathlib.Tactic.Linarith

/-! # Gram obstructions inherited by every supergraph

Unspecified pairs start in the packing interval. A listed signed edge is
required at its actual endpoints. An instruction may only use a four-cycle
whose contacts the partial pattern supplies.
-/

public section

namespace LinePackings.GramCertificates

variable {N : ℕ}
abbrev Pattern (N : ℕ) := Fin N → Fin N → Option Bool

def Extends (p q : Pattern N) : Prop := ∀ i j s, p i j = some s → q i j = some s

private theorem matches_extends {p q : Pattern N} (h : Extends p q)
    {t : SignedFourCycle N} {s : Bool} (ht : t.Matches p s) : t.Matches q s :=
  ⟨ht.1, fun i => h _ _ _ (ht.2 i)⟩

private theorem apply_extends {p q : Pattern N} (h : Extends p q) (a : Action N) (B : Box N)
    (hok : a.apply p B ≠ .invalid) : a.apply q B = a.apply p B := by
  cases a with
  | positiveDiagonal t | reflection t k =>
    simp only [Action.apply] at hok ⊢
    split at hok
    next ht => rw [ite_eq_left ⟨matches_extends h ht.1,ht.2⟩, ite_eq_left ht]
    next => contradiction
  | negativeDiagonal t | negativeDeterminant t =>
    simp only [Action.apply] at hok ⊢
    split at hok
    next ht => rw [ite_eq_left (matches_extends h ht), ite_eq_left ht]
    next => contradiction

private theorem replay_extends {p q : Pattern N} (he : Extends p q) {B : Box N}
    {actions : List (Action N)} (h : replay p actions B = true) : replay q actions B = true := by
  induction actions generalizing B with
  | nil => exact h
  | cons a rest ih =>
    simp only [replay] at h ⊢
    cases ha : a.apply p B with
    | invalid => simp [ha] at h
    | excluded =>
      rw [apply_extends he a B (by rw [ha]; intro he; cases he), ha]
    | refined B' =>
      rw [apply_extends he a B (by rw [ha]; intro he; cases he), ha]
      exact ih (by simpa only [ha] using h)

/-- A pattern may omit actual contacts. All inner products still obey the
same global packing bound. -/
theorem false_of_partial_check {p : Pattern N} {X : Configuration 3 N} {c : ℝ}
    {I : RationalBounds.Interval} {cert : Certificate N}
    (hX : IsLinePacking X) (hbound : coherence X ≤ c)
    (he : ∀ i j s, i ≠ j → p i j = some s → SignedEntry (gram X i j) c (some s))
    (hI : RationalBounds.Mem I c) (h : cert.check p I = true) : False := by
  classical
  let q : Pattern N := fun i j => match p i j with
    | some s => some s
    | none => if gram X i j = c then some false else if gram X i j = -c then some true else none
  have hq : Extends p q := fun i j s hs => by simp only [q, hs]
  have hab i j (hij : i ≠ j) : |gram X i j| ≤ c := (abs_inner_le_coherence X hij).trans hbound
  have hr : RealizesSignedGraph X c q := by
    intro i j hij
    cases hp : p i j with
    | some s => simpa only [q, hp] using he i j s hij hp
    | none =>
      simp only [q, hp]
      split
      next hh => exact hh
      next hn =>
        split
        next hh => exact hh
        next hn' =>
          apply lt_of_le_of_ne (hab i j hij)
          intro heq
          rcases le_total 0 (gram X i j) with hl | hl
          · exact hn ((abs_of_nonneg hl).symm.trans heq)
          · rw [abs_of_nonpos hl] at heq
            exact hn' (neg_eq_iff_eq_neg.mp heq)
  have initial_mem {J : RationalBounds.Interval} (hc : RationalBounds.Mem J c) :
      (initial p J).Mem X c := by
    refine ⟨hc,fun i j => ?_⟩
    by_cases hij : i = j
    · have hh := (mem_initial hX.1 hr hc).2 i j
      simpa only [initial,hij,ite_true] using hh
    · cases hp : p i j with
      | some s =>
        have hh := (mem_initial hX.1 hr hc).2 i j
        simpa only [initial,hij,ite_false,hq i j s hp,hp] using hh
      | none =>
        have hb := abs_le.mp ((hab i j hij).trans hc.2)
        simpa only [initial,hij,ite_false,hp,RationalBounds.Mem,Rat.cast_neg] using hb
  induction cert generalizing I with
  | leaf actions => exact false_of_replay hX hr (initial_mem hI) (replay_extends hq h)
  | split mid l r ihl ihr =>
    simp only [Certificate.check, Bool.and_eq_true_iff] at h
    rcases le_total c (mid : ℝ) with hl | hr'
    · exact ihl (I := (I.1,mid)) ⟨hI.1,hl⟩ h.1.2
    · exact ihr (I := (mid,I.2)) ⟨hr',hI.2⟩ h.2

end LinePackings.GramCertificates
