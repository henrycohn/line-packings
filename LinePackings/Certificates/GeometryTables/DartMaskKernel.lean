module

public import LinePackings.Certificates.Geometry.RotationDartCheck

/-! # Single-pass packed masks for signed catalogue edges -/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables.DartMask
open Census LinePackings.Certificates.Map

def dart (a b : ℕ) (s : Bool) := 24*a + 2*b + s.toNat

def pair (a b : ℕ) (s : Bool) : ℕ := (1 <<< dart a b s) ||| (1 <<< dart b a s)

def write (e : SignedEdge) (m : ℕ) : ℕ :=
  let keep := m ^^^ (m &&& (pair e.first e.second false ||| pair e.first e.second true))
  keep ||| pair e.first e.second e.negative

def ofEdges : List SignedEdge → ℕ
  | [] => 0
  | e :: es => write e (ofEdges es)


noncomputable def check (N t : ℕ) (e : CatalogueRotation N) : Bool :=
  decide (N ≤ 12 ∧ nv t = e.order ∧ e.order ≤ N) &&
    (e.edges.all (fun b => decide (b.first < e.order ∧ b.second < e.order))) &&
    (ofEdges e.edges == dmask t)

end LinePackings.Certificates.GeometryTables.DartMask
