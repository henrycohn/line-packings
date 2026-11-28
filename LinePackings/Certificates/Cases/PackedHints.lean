module

/-! # Transport for packed map certificates

A page is a sequence of literal byte strings and backward copies. Mathlib's
`eval%` materializes the proposed pages as numeral literals during elaboration.
The kernel concatenates them in a balanced tree and verifies each map with
the resulting hint. A page contains at most 8192 bits.
-/

@[expose] public section

namespace LinePackings.Certificates.PackedHints

/-- Join a high word to a field of the supplied byte width. -/
def join (bytes high low : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft high (8 * bytes)) low

/-- A literal token carries 1–128 bytes. A copy token copies 4–131 bytes from
the preceding 4096 bytes of this page. -/
def page : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, code, acc =>
    let head := code % 256
    let tail := code >>> 8
    if head < 128 then
      let bits := 8 * (head + 1)
      let chunk := tail % (1 <<< bits)
      page n (tail >>> bits) ((acc <<< bits) ||| chunk)
    else
      let bytes := head - 124
      let distance := tail % 4096 + 1
      let chunk := (acc >>> (8 * (distance - bytes))) % (1 <<< (8 * bytes))
      page n (tail >>> 12) (join bytes acc chunk)

/-- Merge adjacent digits, least significant first. -/
def pairs (bits : Nat) : List Nat → List Nat
  | lo :: hi :: rest => (lo ||| (hi <<< bits)) :: pairs bits rest
  | rest => rest

/-- Balanced concatenation spends one pass at each binary level. -/
def concatenate : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | _, _, [x] => x
  | 0, _, _ => 0
  | n+1, bits, x :: y :: rest =>
    concatenate n (bits * 2) ((x ||| (y <<< bits)) :: pairs bits rest)

/-- A hint consists of 1024-byte pages. Each group has 32 pages except
possibly the most significant group. Keeping the quoted page literals bounded
also bounds the cost of emitting each numeral in a standalone kernel export. -/
def fromPages (groups : List (List Nat)) : Nat :=
  let words := groups.map fun pages => concatenate pages.length 8192 pages
  concatenate words.length 262144 words

end LinePackings.Certificates.PackedHints
