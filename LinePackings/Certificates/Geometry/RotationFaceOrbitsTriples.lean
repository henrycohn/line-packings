module

public import Mathlib.Data.List.Rotate

/-! # Transporting ordered triples around a face

A change of starting dart only cyclically permutes a triple of distinct
positions. Reading the boundary backwards exchanges its first and last
positions. In particular these operations preserve or reverse, respectively,
the determinant sign of an ordered triple of vertices.
-/

public section
namespace List

private theorem ordered_mod_rotation {i j k n : ℕ} (hij : i < j) (hjk : j < k) (hkn : k < n) (s : ℕ) :
    let a := (i+s)%n
    let b := (j+s)%n
    let c := (k+s)%n
    (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  let m := s % n
  have hn : 0 < n := by omega
  have hm : m < n := Nat.mod_lt _ hn
  have wrap (x : ℕ) (hx : x < n) : (x+s)%n = if x+m < n then x+m else x+m-n := by
    rw [← Nat.add_mod_mod x s n]
    change (x+m)%n = _
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x+m), Nat.mod_eq_of_lt (by omega : x+m-n < n)]
  dsimp only
  rw [wrap i (by omega),wrap j (by omega),wrap k hkn]
  split_ifs <;> omega

/-- An increasing triple on either presentation of a cyclic face has the
same value of every predicate invariant under a cyclic permutation. -/
theorem IsRotated.ordered_triples {α : Type*} {f g : List α} (h : f.IsRotated g)
    {R : α → α → α → Prop} (hcyc : ∀ a b c, R a b c → R b c a)
    (hf : ∀ i j k : Fin f.length, i < j → j < k → R (f.get i) (f.get j) (f.get k))
    (i j k : Fin g.length) (hij : i < j) (hjk : j < k) : R (g.get i) (g.get j) (g.get k) := by
  obtain ⟨s,rfl⟩ := h
  have hkn : k.val < f.length := (List.length_rotate f s) ▸ k.isLt
  let ix (v : Fin (f.rotate s).length) : Fin f.length := ⟨(v.val+s)%f.length, Nat.mod_lt _ (by omega)⟩
  have he (v : Fin (f.rotate s).length) : (f.rotate s).get v = f.get (ix v) :=
    List.getElem_rotate f s v.val v.isLt
  rw [he i,he j,he k]
  have order := ordered_mod_rotation (show i.val < j.val from hij) (show j.val < k.val from hjk) hkn s
  rcases order with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact hf (ix i) (ix j) (ix k) h₁ h₂
  · exact hcyc _ _ _ (hcyc _ _ _ (hf (ix j) (ix k) (ix i) h₁ h₂))
  · exact hcyc _ _ _ (hf (ix k) (ix i) (ix j) h₁ h₂)

/-- Reversing the face reverses the order of each triple. -/
theorem ordered_triples_reverse {α : Type*} {f : List α} {R : α → α → α → Prop}
    (hf : ∀ i j k : Fin f.length, i < j → j < k → R (f.get i) (f.get j) (f.get k))
    (i j k : Fin f.reverse.length) (hij : i < j) (hjk : j < k) :
    R (f.reverse.get k) (f.reverse.get j) (f.reverse.get i) := by
  let ix (v : Fin f.reverse.length) : Fin f.length :=
    ⟨f.length-1-v.val, by have := v.isLt; simp only [List.length_reverse] at this; omega⟩
  have he (v : Fin f.reverse.length) : f.reverse.get v = f.get (ix v) :=
    List.getElem_reverse v.isLt
  have lt {u v : Fin f.reverse.length} (h : u < v) : ix v < ix u := by
    have hv : v.val < f.length := v.isLt.trans_eq List.length_reverse
    change u.val < v.val at h
    change f.length-1-v.val < f.length-1-u.val
    omega
  rw [he k,he j,he i]
  exact hf _ _ _ (lt hjk) (lt hij)

end List
