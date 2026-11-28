module

public import LinePackings.Census.PolygonBudgetCount

/-! # Passing certificates through a disk traversal

A leaf can consume part of an input stream. A successful traversal calls
the leaf function on every reachable terminal, passing the unused suffix
from one child to the next. The streaming and literal searches agree.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge

def foldTree {α σ : Type} (stop : α → Bool) (kids : α → Option (List α))
    (leaf : α → σ → Option σ) : ℕ → α → σ → Option σ
  | 0, s, a => if stop s then leaf s a else none
  | d+1, s, a => if stop s then leaf s a else
      (kids s).bind fun xs => xs.foldlM (fun acc t => foldTree stop kids leaf d t acc) a

theorem called_of_foldlM {α σ : Type} {f : σ → α → Option σ} {xs : List α}
    {a z : σ} (h : xs.foldlM f a = some z) {x : α} (hx : x ∈ xs) :
    ∃ b c, f b x = some c := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    obtain ⟨b, hy, hys⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, b, hy⟩
    · exact ih hys hx

theorem called_of_foldTree {α σ : Type} {stop : α → Bool} {kids : α → Option (List α)}
    {leaf : α → σ → Option σ} {d : ℕ} {s t : α} {a z : σ}
    (h : foldTree stop kids leaf d s a = some z)
    (hr : Relation.ReflTransGen (FiniteSearch.Step stop kids) s t) (ht : stop t = true) :
    ∃ b c, leaf t b = some c := by
  induction d generalizing s a z with
  | zero =>
    cases hs : stop s with
    | false => simp only [foldTree, hs, Bool.false_eq_true, ite_false, reduceCtorEq] at h
    | true =>
      obtain rfl := FiniteSearch.eq_of_terminal_reachable hs hr
      exact ⟨a, z, by simpa only [foldTree, hs, ite_true] using h⟩
  | succ d ih =>
    cases hs : stop s with
    | true =>
      obtain rfl := FiniteSearch.eq_of_terminal_reachable hs hr
      exact ⟨a, z, by simpa only [foldTree, hs, ite_true] using h⟩
    | false =>
      rcases hr.cases_head with rfl | ⟨u, ⟨_, xs, hk, hu⟩, hp⟩
      · simp only [ht, Bool.true_eq_false] at hs
      · simp only [foldTree, hs, Bool.false_eq_true, ite_false, hk, Option.bind_some] at h
        obtain ⟨b, c, hh⟩ := called_of_foldlM h hu
        exact ih hh hp

open PeelingCount

/-- Fold whole-face successors directly, retaining only the current state
and the part of the certificate still needed. -/
def stream {σ : Type} (c : Config) (leaf : State → σ → Option σ) : ℕ → State → σ → Option σ
  | 0, s, a => if s.regions.isEmpty || blockedByBudget c s then leaf s a else none
  | d+1, s, a => if s.regions.isEmpty || blockedByBudget c s then leaf s a else
      foldChildren c (fun acc _ t => stream c leaf d t acc) a s

theorem stream_eq_foldTree {σ : Type} {b : Bounds} {K : ℕ} (hc : K ≤ b.order)
    (fastLeaf : State → σ → Option σ) (rawLeaf : RawState → σ → Option σ)
    (hl : ∀ {f s}, Refines b K f s → fastLeaf f = rawLeaf s)
    {f : State} {s : RawState} (hr : Refines b K f s) (d : ℕ) (a : σ) :
    stream (config b K) fastLeaf d f a = foldTree (budgetTerminal b K) (children b K) rawLeaf d s a := by
  induction d generalizing f s a with
  | zero =>
    have hg : (f.regions.isEmpty || blockedByBudget (config b K) f) = budgetTerminal b K s := by
      rw [hr.regions, hr.blockedByBudget_eq]; rfl
    simp only [stream, foldTree, hg, hl hr]
  | succ d ih =>
    have hg : (f.regions.isEmpty || blockedByBudget (config b K) f) = budgetTerminal b K s := by
      rw [hr.regions, hr.blockedByBudget_eq]; rfl
    simp only [stream, foldTree, hg, hl hr]
    split
    · rfl
    · rw [foldChildren_eq_fold hc hr
        (fun a t => stream (config b K) fastLeaf d t a)
        (fun a t => foldTree (budgetTerminal b K) (children b K) rawLeaf d t a)
        (fun a _ _ ht => ih ht a) a]
end LinePackings.Census.PackedDiskBridge
