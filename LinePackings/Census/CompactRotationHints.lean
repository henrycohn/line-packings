module

public import LinePackings.Census.PackedCatalogueHints
import Mathlib.Data.Nat.Factorial.Basic

/-! # Compact proposals for signed catalogue matches

The table stores the permutation's rank in a mixed-radix representation.
Decoding constructs both maps used by the ordinary checked rotation witness.
-/

@[expose] public section
namespace LinePackings.Census

namespace CompactRotationHints

def unpackPermutation : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, forward, inverse => (forward, inverse)
  | remaining+1, rank, pool, i, forward, inverse =>
    let position := 4 * (rank % (remaining+1))
    let label := (pool >>> position) % 16
    let rest := (pool % (1 <<< position)) ||| ((pool >>> (position+4)) <<< position)
    unpackPermutation remaining (rank / (remaining+1)) rest (i+1)
      (forward ||| (label <<< (4*i))) (inverse ||| (i <<< (4*label)))

def expandWord (N permBits proposed : ℕ) : ℕ :=
  if proposed = 0 then 0
  else
    let word := proposed-1
    let (forward, inverse) := unpackPermutation N (word % (1 <<< permBits)) 0xfedcba9876543210 0 0 0
    (((word >>> permBits) <<< (8*N)) ||| (inverse <<< (4*N)) ||| forward) + 1

def expandDigits (oldWidth newWidth : ℕ) (decode : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, bits =>
    (expandDigits oldWidth newWidth decode n (bits >>> oldWidth) <<< newWidth) |||
      decode (bits % (1 <<< oldWidth))

end CompactRotationHints

open CompactRotationHints (expandWord expandDigits)

/-- Materialize the ordinary lookup table from the compact disk representation. -/
def PackedHints.expanded (t : PackedHints) (N indexBits : ℕ) : PackedHints :=
  let offsetBits := (t.size-1).log2+1
  let permBits := (N.factorial-1).log2+1
  ⟨t.size, expandDigits offsetBits 16 id t.size t.offsets,
    expandDigits (permBits+N+1+indexBits) (9*N+17) (expandWord N permBits) t.size t.slots⟩

end LinePackings.Census
