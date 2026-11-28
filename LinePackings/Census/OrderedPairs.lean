module

public import LinePackings.Census.Peeling
import Lean.Elab.Tactic.Omega

/-! # Exact unordered endpoint pairs in the literal edge encoding -/

public section

namespace LinePackings.Census

theorem orderedPair_comm (a b : ℕ) : orderedPair a b = orderedPair b a :=
  Prod.ext (Nat.min_comm _ _) (Nat.max_comm _ _)

theorem orderedPair_eq_iff (a b c d : ℕ) :
    orderedPair a b = orderedPair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hmin := congrArg Prod.fst h
    have hmax := congrArg Prod.snd h
    change min a b = min c d at hmin
    change max a b = max c d at hmax
    omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact orderedPair_comm _ _

theorem orderedPair_eq_iff_of_injective {α : Type*} (f : α → ℕ)
    (hf : Function.Injective f) (a b c d : α) :
    orderedPair (f a) (f b) = orderedPair (f c) (f d) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [orderedPair_eq_iff]
  constructor
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact Or.inl ⟨hf ha,hf hb⟩
    · exact Or.inr ⟨hf ha,hf hb⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem signedEdge_comm (a b : ℕ) (s : Bool) : signedEdge a b s = signedEdge b a s := by
  simp only [signedEdge,Nat.min_comm,Nat.max_comm]

end LinePackings.Census
