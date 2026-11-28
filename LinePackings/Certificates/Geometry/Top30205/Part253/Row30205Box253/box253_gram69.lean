module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

/-! # Gram and frame checks on coherence interval 253
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box253_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram68_left.bind (run signs 13 0x3154549395625431312021b993b692b632b6b296b265926565b3))).map Grid.toRows)
private def box253_gram69_run0 : Option (Grid 12) := box253_gram69_run0Rows.map Grid.ofRows
private theorem box253_gram69_run0_eq : (box253_gram68_left.bind (run signs 13 0x3154549395625431312021b993b692b632b6b296b265926565b3)) = box253_gram69_run0 := by decide +kernel

private theorem box253_gram69_run : box253_gram68_left.bind (run signs 13 0x3154549395625431312021b993b692b632b6b296b265926565b3) = box253_gram69_run0 :=
  box253_gram69_run0_eq

def box253_gram69 : Tree 12 := .close 13 0x3154549395625431312021b993b692b632b6b296b265926565b3
theorem box253_gram69_checked : box253_gram69.checkToFrom signs ((TwelveFrame.finish placements) bounds253) box253_gram68_left = true :=
  Tree.checkToFrom_close_eq box253_gram69_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
