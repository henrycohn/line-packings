module

public import LinePackings.Census.CatalogueRotation
public import LinePackings.Geometry.Gram.PackedGramCertificates

/-! # Compact signed rotations for a catalogue

Each face word has a four-bit length followed by five-bit lifted labels.
Out-of-range labels and trailing digits reject. Edges use the same two-bit
unordered-pair table as the scalar obstruction checker.
-/

@[expose] public section

namespace LinePackings.Census

structure RotationCode where
  key : String
  order : ℕ
  edges : ℕ
  faces : List ℕ

def RotationCode.edgeList (N edges : ℕ) : List SignedEdge :=
  (List.finRange N).flatMap fun j => (List.finRange N).filterMap fun i =>
    if i < j then (PackedGram.pattern edges i j).map fun s => ⟨i.val,j.val,s⟩ else none

def RotationCode.readLabels (N : ℕ) : ℕ → ℕ → Option (List (Fin (2*N)))
  | 0, w => if w = 0 then some [] else none
  | n+1, w => do
    let v ← PackedGram.label? (2*N) (w % 32)
    return v :: (← readLabels N n (w >>> 5))

def RotationCode.read (N : ℕ) (r : RotationCode) : Option (CatalogueRotation N) := do
  if r.order > N then none else
    let faces ← r.faces.mapM fun w => readLabels N (w % 16) (w >>> 4)
    return ⟨r.key,r.order,edgeList N r.edges,faces⟩

def RotationCode.entry (N : ℕ) (r : RotationCode) : CatalogueRotation N :=
  ⟨r.key,r.order,edgeList N r.edges,r.faces.map fun w => (readLabels N (w % 16) (w >>> 4)).getD []⟩

end LinePackings.Census
