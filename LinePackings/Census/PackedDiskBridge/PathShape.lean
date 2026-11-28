module

public import LinePackings.Census.PackedDiskBridge.RawPaths
import Mathlib.Data.List.Nodup

/-! # Labels and positions along one accepted face path

The anchor is the position of the most recent visit to the old boundary.
After that visit every vertex is new. Keeping this fact explicit
distinguishes reusing an old side from inserting a chord.
-/

public section
namespace LinePackings.Census.PackedDiskBridge

theorem quotient_lt_fresh {K fresh v : ℕ} (hk : 2*K ≤ fresh) (hv : v < fresh) :
    quotient K v < fresh-K := by
  unfold quotient
  split <;> omega

structure PathShape (N K cap baseFresh : ℕ) (D : Disk) (p : Path) (fuel anchor : ℕ) : Prop where
  length_ge : 2 ≤ p.word.length
  fuel_eq : p.word.length + fuel = cap
  head : p.word.head? = some D.first
  last : p.word.getLast? = some p.last
  latest : p.positions.getLast? = some (anchor,p.lastOld)
  anchor_lt : anchor < p.word.length
  index_lt : p.lastOld < D.boundary.length
  index_pos : 1 ≤ p.lastOld
  first_visit : p.lastOld = 1 → anchor = 1
  visits : ∀ e ∈ p.positions, e.1 < p.word.length
  at_old : anchor+1 = p.word.length → D.boundary[p.lastOld]? = some p.last
  at_fresh : anchor+1 < p.word.length → baseFresh ≤ p.last
  assigned : ∀ v ∈ p.word, v < p.fresh
  fresh_ge : baseFresh ≤ p.fresh
  fresh_le : p.fresh ≤ N+K
  seen_eq : p.seen = p.word.map (quotient K)
  distinct : p.seen.Nodup

theorem PathShape.start {N K cap : ℕ} {s : RawState} {a b : ℕ} {tail : List ℕ}
    {pending : List (List ℕ)} (hc : 3 ≤ cap) (hN : s.nextVertex ≤ N+K)
    (ha : a < s.nextVertex) (hb : b < s.nextVertex)
    (hne : quotient K a ≠ quotient K b) :
    PathShape N K cap s.nextVertex ⟨a::b::tail,pending,a,boundaryEdges (a::b::tail)⟩
      (startPath K s a b) (cap-2) 1 := by
  constructor <;> simp_all [startPath]
  omega

private theorem nodup_snoc {l : List ℕ} {v : ℕ} (hd : l.Nodup) (hv : v ∉ l) :
    (l ++ [v]).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hd, List.nodup_singleton _, ?_⟩
  intro x hx y hy he
  exact hv (List.mem_singleton.mp hy ▸ he ▸ hx)

theorem PathShape.visitOld {N K cap baseFresh fuel anchor i v : ℕ} {D : Disk} {p : Path}
    (h : PathShape N K cap baseFresh D p (fuel+1) anchor)
    (hi : p.lastOld < i) (hi' : i < D.boundary.length) (hv : D.boundary[i]? = some v)
    (hb : ∀ x ∈ D.boundary, x < baseFresh) (hn : p.seen.contains (quotient K v) = false)
    (s : RawState) : PathShape N K cap baseFresh D (p.visitOld K i v s) fuel p.word.length := by
  have hp : p.word ≠ [] := by have := h.length_ge; rintro he; simp_all
  have hbound := Nat.lt_of_lt_of_le (hb v (List.mem_of_getElem? hv)) h.fresh_ge
  have hseen : quotient K v ∉ p.seen := fun hv =>
    Bool.false_ne_true (hn.symm.trans (List.contains_iff_mem.mpr hv))
  have hlen := h.length_ge
  have hfuel := h.fuel_eq
  have hpos := h.index_pos
  constructor
  · change 2 ≤ (p.word++[v]).length
    simp only [List.length_append, List.length_singleton]
    omega
  · simp only [Path.visitOld, List.length_append, List.length_singleton]; omega
  · simpa only [Path.visitOld, List.head?_append_of_ne_nil _ hp] using h.head
  · simp [Path.visitOld]
  · simp [Path.visitOld]
  · simp [Path.visitOld]
  · exact hi'
  · change 1 ≤ i; omega
  · change i = 1 → p.word.length = 1; omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Nat.lt_trans (h.visits e he) (by simp [Path.visitOld])
    · obtain rfl := List.mem_singleton.mp he
      simp [Path.visitOld]
  · exact fun _ => hv
  · simp [Path.visitOld]
  · intro x hx
    exact (List.mem_append.mp hx).elim (h.assigned x) (fun e => List.mem_singleton.mp e ▸ hbound)
  · exact h.fresh_ge
  · exact h.fresh_le
  · simp only [Path.visitOld, h.seen_eq, List.map_append, List.map_singleton]
  · exact nodup_snoc h.distinct hseen

theorem PathShape.visitFresh {N K cap baseFresh fuel anchor : ℕ} {D : Disk} {p : Path}
    (h : PathShape N K cap baseFresh D p (fuel+1) anchor) (hbase : 2*K ≤ baseFresh)
    (hn : p.fresh < N+K) (s : RawState) :
    PathShape N K cap baseFresh D (p.visitFresh K s) fuel anchor := by
  have hp : p.word ≠ [] := by have := h.length_ge; rintro he; simp_all
  have hlen := h.length_ge
  have hfuel := h.fuel_eq
  have hname := Nat.le_trans hbase h.fresh_ge
  have hseen : quotient K p.fresh ∉ p.seen := by
    rw [h.seen_eq]
    rintro hm
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
    have small := quotient_lt_fresh hname (h.assigned v hv)
    have hf : quotient K p.fresh = p.fresh-K := by
      unfold quotient
      split <;> omega
    omega
  constructor
  · change 2 ≤ (p.word++[p.fresh]).length
    simp only [List.length_append, List.length_singleton]
    omega
  · simp only [Path.visitFresh, List.length_append, List.length_singleton]; omega
  · simpa only [Path.visitFresh, List.head?_append_of_ne_nil _ hp] using h.head
  · simp [Path.visitFresh]
  · exact h.latest
  · exact Nat.lt_trans h.anchor_lt (by simp [Path.visitFresh])
  · exact h.index_lt
  · exact h.index_pos
  · exact h.first_visit
  · exact fun e he => Nat.lt_trans (h.visits e he) (by simp [Path.visitFresh])
  · intro he
    have := h.anchor_lt
    simp only [Path.visitFresh, List.length_append, List.length_singleton] at he
    omega
  · exact fun _ => h.fresh_ge
  · intro x hx
    rcases List.mem_append.mp hx with hv | hv
    · exact Nat.lt_trans (h.assigned x hv) (Nat.lt_succ_self _)
    · obtain rfl := List.mem_singleton.mp hv
      exact Nat.lt_succ_self _
  · exact Nat.le_trans h.fresh_ge (Nat.le_succ _)
  · exact hn
  · simp only [Path.visitFresh, h.seen_eq, List.map_append, List.map_singleton]
  · exact nodup_snoc h.distinct hseen

end LinePackings.Census.PackedDiskBridge
