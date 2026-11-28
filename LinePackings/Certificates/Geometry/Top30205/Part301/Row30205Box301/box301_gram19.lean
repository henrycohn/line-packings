module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

/-! # Gram and frame checks on coherence interval 301
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box301_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box301_gram18_left.bind (run signs 26 0x10525032325121b0312021b992b632b621b6b296b196b096b286b175918432548673765381537153658290525431319082303120))).map Grid.toRows)
private def box301_gram19_run0 : Option (Grid 12) := box301_gram19_run0Rows.map Grid.ofRows
private theorem box301_gram19_run0_eq : (box301_gram18_left.bind (run signs 26 0x10525032325121b0312021b992b632b621b6b296b196b096b286b175918432548673765381537153658290525431319082303120)) = box301_gram19_run0 := by decide +kernel

private theorem box301_gram19_run : box301_gram18_left.bind (run signs 26 0x10525032325121b0312021b992b632b621b6b296b196b096b286b175918432548673765381537153658290525431319082303120) = box301_gram19_run0 :=
  box301_gram19_run0_eq

def box301_gram19 : Tree 12 := .close 26 0x10525032325121b0312021b992b632b621b6b296b196b096b286b175918432548673765381537153658290525431319082303120
theorem box301_gram19_checked : box301_gram19.checkToFrom signs ((TwelveFrame.finish placements) bounds301) box301_gram18_left = true :=
  Tree.checkToFrom_close_eq box301_gram19_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
