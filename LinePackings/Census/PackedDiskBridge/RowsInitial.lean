module

public import LinePackings.Census.PackedDiskBridge.Regions
public import LinePackings.Census.PackedDiskBridge.Rows

/-! # The signed cycle and quotient labels at the root of the packed census
-/

section
deriving instance DecidableEq for LinePackings.Census.PackedDisk.PS
end

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge

open PackedDisk

/-- The raw cycle as a pending first face, with exactly its boundary edges installed.
Its only negative edge closes the projective cycle. -/
def initialPathState (k : Nat) : PS where
  P := edgeMask false (initial k).edges
  M := edgeMask true (initial k).edges
  V := Lanes.pack 12 (fun i => degree (initial k) i)
  B := packWord (List.range (2*k))
  H := markers (List.range (2*k))
  L := 2*k
  rest := []
  path := packWord [0,1]
  plen := 2
  u := 1
  sa := 0
  lo := 1
  fr := 0
  frH := 0
  frn := 0
  kr := []
  nx := 2*k
  seen := 3
  seenN := 3 ||| (3 <<< k)
  faces := []

/-- The literal initial state agrees in all twenty fields, including both signs, the
vertex counts, the face path and the two encodings of the boundary. -/
theorem root_eq_initialPathState (N : Nat) {k : Nat} (hk : 3 ≤ k) (hn : k ≤ 12) :
    root (mkPar N k) = initialPathState k := by
  have checked : ∀ j : Fin 13, 3 ≤ j.val → root (mkPar j.val j.val) = initialPathState j.val := by
    decide +kernel
  exact checked ⟨k,by omega⟩ hk

/-- The quotient and sheet tables agree with the disk labelling convention, at every
representable disk vertex including fresh interior vertices. -/
theorem mkPar_label (N : Nat) {k v : Nat} (hk : 3 ≤ k) (hn : k ≤ 12) (hv : v < 24) :
    (((mkPar N k).qt >>> (5*v)) &&& 31) = quotient k v ∧
      (mkPar N k).sh.testBit v = sheet k v := by
  have check : ∀ k : Fin 13, 3 ≤ k.val → ∀ v : Fin 24,
      (((mkPar k.val k.val).qt >>> (5*v.val)) &&& 31) = quotient k.val v.val ∧
        (mkPar k.val k.val).sh.testBit v.val = sheet k.val v.val := by decide +kernel
  exact check ⟨k,by omega⟩ hk ⟨v,hv⟩

end LinePackings.Census.PackedDiskBridge
