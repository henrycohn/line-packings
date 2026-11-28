module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part277.Row30205Box277.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part277.Row30205Box277.Bounds

/-! # Gram and frame checks on coherence interval 277
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box277_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box277_gram75_left.bind (run signs 3 0xb296b26565b3))).map Grid.toRows)
private def box277_gram76_run0 : Option (Grid 12) := box277_gram76_run0Rows.map Grid.ofRows
private theorem box277_gram76_run0_eq : (box277_gram75_left.bind (run signs 3 0xb296b26565b3)) = box277_gram76_run0 := by decide +kernel

private theorem box277_gram76_run : box277_gram75_left.bind (run signs 3 0xb296b26565b3) = box277_gram76_run0 :=
  box277_gram76_run0_eq

def box277_gram76 : Tree 12 := .close 3 0xb296b26565b3
theorem box277_gram76_checked : box277_gram76.checkToFrom signs ((TwelveFrame.finish placements) bounds277) box277_gram75_left = true :=
  Tree.checkToFrom_close_eq box277_gram76_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
