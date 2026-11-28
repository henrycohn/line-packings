module

public import LinePackings.Census.PackedDisk.Kernel

/-! # Compact census witnesses

A disk has two signed copies of each boundary vertex. The certificate stores only
one image for each projective vertex. The ordinary leaf test checks the reconstructed
images, the bijection, and every corner. Each word also holds the table index and
the global orientation.
-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- Restore the second copy of the boundary, reversing each low sheet bit. -/
def expandHint (cycle indexBits word : Nat) : Nat :=
  let index := word &&& ((1 <<< indexBits) - 1)
  let orientation := (word >>> indexBits) &&& 1
  let images := word >>> (indexBits + 1)
  let width := 5 * cycle
  let mask := (1 <<< width) - 1
  let boundary := images &&& mask
  let opposite := boundary ^^^ (mask / 31)
  let lifts := boundary ||| (opposite <<< width) ||| ((images >>> width) <<< (2 * width))
  index ||| (orientation <<< 16) ||| (lifts <<< 17)

/-- Read a block of fixed-width words, least significant first. -/
def readWords (decode : Nat → Nat) (width : Nat) (tail : List Nat) : Nat → Nat → List Nat
  | 0, _ => tail
  | count + 1, block =>
    decode (block &&& ((1 <<< width) - 1)) :: readWords decode width tail count (block >>> width)

def readHints (cycle indexBits width : Nat) (tail : List Nat) (count block : Nat) : List Nat :=
  readWords (expandHint cycle indexBits) width tail count block

/-- The sentinel makes failure distinguishable from consumption of every hint. -/
def unpackWords (decode : Nat → Nat) (width : Nat) (blocks : List (Nat × Nat)) : List Nat :=
  blocks.foldr (fun b tail => readWords decode width tail b.1 b.2) [SENT]

def unpackHints (cycle indexBits width : Nat) (blocks : List (Nat × Nat)) : List Nat :=
  unpackWords (expandHint cycle indexBits) width blocks

/-- A block-local dictionary shares signed vertex images between different maps and leaves.
Each entry stores one five-bit signed image per projective vertex. -/
noncomputable def indexedHint (dictionary : List Nat) (imageWidth cycle indexBits word : Nat) : Nat :=
  let tagWidth := indexBits + 1
  let index := word >>> tagWidth
  let block := nthN dictionary (index >>> 7)
  let images := (block >>> (imageWidth * (index &&& 127))) &&& ((1 <<< imageWidth) - 1)
  expandHint cycle indexBits ((word &&& ((1 <<< tagWidth) - 1)) ||| (images <<< tagWidth))

noncomputable def unpackIndexed (dictionary : List Nat) (imageWidth cycle indexBits width : Nat)
    (blocks : List (Nat × Nat)) : List Nat :=
  unpackWords (indexedHint dictionary imageWidth cycle indexBits) width blocks

end LinePackings.Census.PackedDisk
