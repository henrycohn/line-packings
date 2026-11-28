module

public import LinePackings.Census.EdgeEncoding

/-! # Reconstructing a raw disk state at a proposed census cut -/

@[expose] public section
namespace LinePackings.Census

/-- Five-bit labels separated by zero digits give the ordered face history. -/
def decodeFaceHistory (code : ℕ) : List (List ℕ) :=
  read (code.log2 / 5) code [] []
where
  read : ℕ → ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | 0, _, word, faces => if word.isEmpty then faces else word::faces
  | n+1, w, word, faces =>
    let v := w % 32
    if v = 0 then read n (w >>> 5) [] (if word.isEmpty then faces else word::faces)
    else read n (w >>> 5) ((v-1)::word) faces

/-- Reconstruct the exact ordered edge lists from the initial boundary and
the ordered face prefix. A cut check compares the entire resulting state. -/
def rawStateOfFaces (cycle : ℕ) (regions : List (List ℕ)) (fresh : ℕ) (faces : List (List ℕ)) : RawState :=
  let raw := (initial cycle).diskEdges ++ faces.flatMap boundaryEdges
  ⟨regions,fresh,faces,raw.eraseDups,(raw.map (edgeCode cycle)).eraseDups⟩

/-- Decode a proposed cut state from its two packed sequences of face words. -/
def rawStateOfEncodedFaces (cycle regions fresh faces : ℕ) : RawState :=
  rawStateOfFaces cycle (decodeFaceHistory regions) fresh (decodeFaceHistory faces)

end LinePackings.Census
