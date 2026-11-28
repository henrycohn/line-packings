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

private def box277_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box277_gram10_left.bind (run signs 11 0x20b7b296b09672b560b3b0937083905293b1b2703120))).map Grid.toRows)
private def box277_gram11_run0 : Option (Grid 12) := box277_gram11_run0Rows.map Grid.ofRows
private theorem box277_gram11_run0_eq : (box277_gram10_left.bind (run signs 11 0x20b7b296b09672b560b3b0937083905293b1b2703120)) = box277_gram11_run0 := by decide +kernel

private theorem box277_gram11_run : box277_gram10_left.bind (run signs 11 0x20b7b296b09672b560b3b0937083905293b1b2703120) = box277_gram11_run0 :=
  box277_gram11_run0_eq

def box277_gram11 : Tree 12 := .close 11 0x20b7b296b09672b560b3b0937083905293b1b2703120
theorem box277_gram11_checked : box277_gram11.checkToFrom signs ((TwelveFrame.finish placements) bounds277) box277_gram10_left = true :=
  Tree.checkToFrom_close_eq box277_gram11_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
