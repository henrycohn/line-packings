module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part266.Row30205Box266.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part266.Row30205Box266.Bounds

/-! # Gram and frame checks on coherence interval 266
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box266_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box266_gram36_left.bind (run signs 32 0x206565b3506360b250b26582b65260b1823061ba85b682b632b6b296a196ba86b175b26592653265b165a894918465b361b3867376537153954365825431ba70a970983031208210))).map Grid.toRows)
private def box266_gram37_run0 : Option (Grid 12) := box266_gram37_run0Rows.map Grid.ofRows
private theorem box266_gram37_run0_eq : (box266_gram36_left.bind (run signs 32 0x206565b3506360b250b26582b65260b1823061ba85b682b632b6b296a196ba86b175b26592653265b165a894918465b361b3867376537153954365825431ba70a970983031208210)) = box266_gram37_run0 := by decide +kernel

private def box266_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box266_gram37_run0.bind (run signs 4 0x206565b3506360b2))).map Grid.toRows)
private def box266_gram37_run32 : Option (Grid 12) := box266_gram37_run32Rows.map Grid.ofRows
private theorem box266_gram37_run32_eq : (box266_gram37_run0.bind (run signs 4 0x206565b3506360b2)) = box266_gram37_run32 := by decide +kernel

private theorem box266_gram37_run : box266_gram36_left.bind (run signs 36 0x206565b3506360b250b26582b65260b1823061ba85b682b632b6b296a196ba86b175b26592653265b165a894918465b361b3867376537153954365825431ba70a970983031208210) = box266_gram37_run32 :=
  run_from_eq signs 32 4 0x206565b3506360b250b26582b65260b1823061ba85b682b632b6b296a196ba86b175b26592653265b165a894918465b361b3867376537153954365825431ba70a970983031208210 box266_gram37_run0_eq (box266_gram37_run32_eq)

def box266_gram37 : Tree 12 := .close 36 0x206565b3506360b250b26582b65260b1823061ba85b682b632b6b296a196ba86b175b26592653265b165a894918465b361b3867376537153954365825431ba70a970983031208210
theorem box266_gram37_checked : box266_gram37.checkToFrom signs ((TwelveFrame.finish placements) bounds266) box266_gram36_left = true :=
  Tree.checkToFrom_close_eq box266_gram37_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
