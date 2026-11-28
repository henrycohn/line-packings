module

public import LinePackings.Census.CatalogueRotation
public import LinePackings.Geometry.FiniteSearch

/-! # Compact proposals for marked catalogue matches

A table lookup proposes a permutation, its inverse, signs and catalogue
index. The Boolean checker tests that proposal against the actual state.
The hash needs no injectivity assumption.
-/

@[expose] public section

namespace LinePackings.Census

structure PackedHints where
  size : ℕ
  offsets : ℕ
  slots : ℕ

def faceHistoryCode (faces : List (List ℕ)) : ℕ :=
  faces.foldl (fun a face => (face.foldl (fun b v => (b <<< 5) + (v+1)) a) <<< 5) 1

def PackedHints.code (t : PackedHints) (N : ℕ) (faces : List (List ℕ)) : ℕ :=
  let h := faceHistoryCode faces
  let bucket := (h % 1000003) % t.size
  let k := (h % 1000033 + ((t.offsets >>> (16*bucket)) % 65536)) % t.size
  (t.slots >>> ((9*N+17)*k)) % (1 <<< (9*N+17))

def readRotationWitness (N encoded : ℕ) : Option (RotationWitness N) :=
  if encoded = 0 then none else
    let w := encoded-1
    let f (i : Fin N) := (w >>> (4*i.val)) % 16
    let g (i : Fin N) := (w >>> (4*N+4*i.val)) % 16
    if h : ∀ i, f i < N ∧ g i < N then
      let a (i : Fin N) : Fin N := ⟨f i,(h i).1⟩
      let b (i : Fin N) : Fin N := ⟨g i,(h i).2⟩
      if inv : (∀ i, b (a i) = i) ∧ (∀ i, a (b i) = i) then
        some ⟨w >>> (9*N+1), ⟨a,b,inv.1,inv.2⟩, fun i => w.testBit (8*N+i.val), w.testBit (9*N)⟩
      else none
    else none

def acceptsPackedRotation {N : ℕ} (lookup : ℕ → Option (CatalogueRotation N))
    (t : PackedHints) (cycle : ℕ) (s : RawState) : Bool :=
  failsCornerWeight cycle s || (readRotationWitness N (t.code N s.faces)).any
    (fun w => (lookup w.which).any fun e => decide (w.Matches e cycle s))

theorem packed_rotation_accepted {N : ℕ} {lookup : ℕ → Option (CatalogueRotation N)}
    {t : PackedHints} {cycle : ℕ} {s : RawState} (h : acceptsPackedRotation lookup t cycle s = true) :
    (∃ v < s.nextVertex-cycle, cornerWeight cycle s v ≤ 10) ∨
    ∃ w : RotationWitness N, ∃ e, lookup w.which = some e ∧ w.Matches e cycle s := by
  rcases Bool.or_eq_true_iff.mp h with hc | hr
  · exact Or.inl (exists_le_cornerWeight_of_fails hc)
  · right
    cases hw : readRotationWitness N (t.code N s.faces) with
    | none => simp only [hw,Option.any_none,Bool.false_eq_true] at hr
    | some w =>
      cases he : lookup w.which with
      | none => simp only [hw,Option.any_some,he,Option.any_none,Bool.false_eq_true] at hr
      | some e =>
        exact ⟨w,e,he,of_decide_eq_true (by simpa only [hw,Option.any_some,he] using hr)⟩

end LinePackings.Census
