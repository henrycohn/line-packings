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

private def box253_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram44_right.bind (run signs 14 0x521021b992b6b286b265b165918465b361b386538153615365828230))).map Grid.toRows)
private def box253_gram52_run0 : Option (Grid 12) := box253_gram52_run0Rows.map Grid.ofRows
private theorem box253_gram52_run0_eq : (box253_gram44_right.bind (run signs 14 0x521021b992b6b286b265b165918465b361b386538153615365828230)) = box253_gram52_run0 := by decide +kernel

private theorem box253_gram52_run : box253_gram44_right.bind (run signs 14 0x521021b992b6b286b265b165918465b361b386538153615365828230) = box253_gram52_run0 :=
  box253_gram52_run0_eq

def box253_gram52 : Tree 12 := .close 14 0x521021b992b6b286b265b165918465b361b386538153615365828230
theorem box253_gram52_checked : box253_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds253) box253_gram44_right = true :=
  Tree.checkToFrom_close_eq box253_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
