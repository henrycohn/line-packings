module

public import LinePackings.Certificates.Map.Kernel
public import LinePackings.Certificates.Geometry.SphericalStressMask

/-! # The finite tests for rotation rigidity on a positive stress support -/

@[expose] public section
namespace LinePackings.Certificates.StressBranchCheck

def adjacent (mask i j : ℕ) : Bool :=
  mask.testBit (24*i+2*j) || mask.testBit (24*i+2*j+1)

def neighbors {n : ℕ} (mask : ℕ) (v : Fin n) (vertices : List (Fin n)) : List (Fin n) :=
  vertices.filter fun j => adjacent mask v.val j.val

/-- A center of stress degree three, or two centers with three full-graph
neighbors in the set of positive vertices. Both signs of each dart are read. -/
noncomputable def check (t mask : ℕ) : Bool :=
  let all := List.finRange (LinePackings.Certificates.Map.nv t)
  let live := all.filter fun v => Schur.occupied mask v.val
  let full := LinePackings.Certificates.Map.dmask t
  live.any (fun v => (neighbors mask v all).length == 3) ||
    decide (2 ≤ (live.filter fun v => decide (3 ≤ (neighbors full v live).length)).length)

end LinePackings.Certificates.StressBranchCheck
