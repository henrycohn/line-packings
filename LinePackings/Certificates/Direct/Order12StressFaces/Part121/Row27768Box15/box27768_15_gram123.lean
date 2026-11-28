module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds

/-! # Gram checks for row 27768 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram75_right.bind (run row27768Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27768_15_gram123_run0 : Option (Grid 12) := box27768_15_gram123_run0Rows.map Grid.ofRows
private theorem box27768_15_gram123_run0_eq : (box27768_15_gram75_right.bind (run row27768Orientation.signs 2 0x43904051)) = box27768_15_gram123_run0 := by decide +kernel

private theorem box27768_15_gram123_run : box27768_15_gram75_right.bind (run row27768Orientation.signs 2 0x43904051) = box27768_15_gram123_run0 :=
  box27768_15_gram123_run0_eq

private def box27768_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram123_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
private def box27768_15_gram123_left : Option (Grid 12) := box27768_15_gram123_leftRows.map Grid.ofRows
private theorem box27768_15_gram123_left_eq : splitChild? row27768Orientation.signs box27768_15_gram123_run0 0 0 1 2 (61567976695786) false = box27768_15_gram123_left := by decide +kernel

private def box27768_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram123_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
private def box27768_15_gram123_right : Option (Grid 12) := box27768_15_gram123_rightRows.map Grid.ofRows
private theorem box27768_15_gram123_right_eq : splitChild? row27768Orientation.signs box27768_15_gram123_run0 0 0 1 2 (61567976695786) true = box27768_15_gram123_right := by decide +kernel

private theorem box27768_15_gram124_run : box27768_15_gram123_left.bind (run row27768Orientation.signs 0 0x0) = box27768_15_gram123_left :=
  run_from_zero row27768Orientation.signs 0 box27768_15_gram123_left

private def box27768_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram123_left 0 0 0 5 (187705735890370) false).map Grid.toRows)
private def box27768_15_gram124_left : Option (Grid 12) := box27768_15_gram124_leftRows.map Grid.ofRows
private theorem box27768_15_gram124_left_eq : splitChild? row27768Orientation.signs box27768_15_gram123_left 0 0 0 5 (187705735890370) false = box27768_15_gram124_left := by decide +kernel

private def box27768_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram123_left 0 0 0 5 (187705735890370) true).map Grid.toRows)
private def box27768_15_gram124_right : Option (Grid 12) := box27768_15_gram124_rightRows.map Grid.ofRows
private theorem box27768_15_gram124_right_eq : splitChild? row27768Orientation.signs box27768_15_gram123_left 0 0 0 5 (187705735890370) true = box27768_15_gram124_right := by decide +kernel

private def box27768_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram124_left.bind (run row27768Orientation.signs 4 0x3041403143505310))).map Grid.toRows)
private def box27768_15_gram125_run0 : Option (Grid 12) := box27768_15_gram125_run0Rows.map Grid.ofRows
private theorem box27768_15_gram125_run0_eq : (box27768_15_gram124_left.bind (run row27768Orientation.signs 4 0x3041403143505310)) = box27768_15_gram125_run0 := by decide +kernel

private theorem box27768_15_gram125_run : box27768_15_gram124_left.bind (run row27768Orientation.signs 4 0x3041403143505310) = box27768_15_gram125_run0 :=
  box27768_15_gram125_run0_eq

def box27768_15_gram125 : Tree 12 := .close 4 0x3041403143505310
private theorem box27768_15_gram125_checked : box27768_15_gram125.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram124_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram125_run (by decide +kernel)

private def box27768_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram124_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_15_gram126_run0 : Option (Grid 12) := box27768_15_gram126_run0Rows.map Grid.ofRows
private theorem box27768_15_gram126_run0_eq : (box27768_15_gram124_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_15_gram126_run0 := by decide +kernel

private theorem box27768_15_gram126_run : box27768_15_gram124_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_15_gram126_run0 :=
  box27768_15_gram126_run0_eq

def box27768_15_gram126 : Tree 12 := .close 3 0x543143505310
private theorem box27768_15_gram126_checked : box27768_15_gram126.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram124_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram126_run (by decide +kernel)

def box27768_15_gram124 : Tree 12 := .split 0 0x0 0 5 (187705735890370) box27768_15_gram125 box27768_15_gram126
private theorem box27768_15_gram124_checked : box27768_15_gram124.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram124_run box27768_15_gram124_left_eq box27768_15_gram124_right_eq box27768_15_gram125_checked box27768_15_gram126_checked

private def box27768_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram123_right.bind (run row27768Orientation.signs 2 0x21a55210))).map Grid.toRows)
private def box27768_15_gram127_run0 : Option (Grid 12) := box27768_15_gram127_run0Rows.map Grid.ofRows
private theorem box27768_15_gram127_run0_eq : (box27768_15_gram123_right.bind (run row27768Orientation.signs 2 0x21a55210)) = box27768_15_gram127_run0 := by decide +kernel

private theorem box27768_15_gram127_run : box27768_15_gram123_right.bind (run row27768Orientation.signs 2 0x21a55210) = box27768_15_gram127_run0 :=
  box27768_15_gram127_run0_eq

def box27768_15_gram127 : Tree 12 := .close 2 0x21a55210
private theorem box27768_15_gram127_checked : box27768_15_gram127.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram127_run (by decide +kernel)

def box27768_15_gram123 : Tree 12 := .split 2 0x43904051 1 2 (61567976695786) box27768_15_gram124 box27768_15_gram127
theorem box27768_15_gram123_checked : box27768_15_gram123.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram123_run box27768_15_gram123_left_eq box27768_15_gram123_right_eq box27768_15_gram124_checked box27768_15_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
