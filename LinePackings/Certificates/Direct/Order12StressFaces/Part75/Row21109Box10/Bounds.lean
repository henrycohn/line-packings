module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21109_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box21109_10_start : Option (Grid 12) := box21109_10_startRows.map Grid.ofRows
theorem box21109_10_start_eq : (some (angleStart row21109Pattern row21109Cuts (208590549928640, 208959985835573))) = box21109_10_start := by decide +kernel

def box21109_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_start.bind (run row21109Orientation.signs 21 0x804384535481845354105432502121303210215321303210748573859875847542532153904363103210))).map Grid.toRows)
def box21109_10_gram0_run0 : Option (Grid 12) := box21109_10_gram0_run0Rows.map Grid.ofRows
theorem box21109_10_gram0_run0_eq : (box21109_10_start.bind (run row21109Orientation.signs 21 0x804384535481845354105432502121303210215321303210748573859875847542532153904363103210)) = box21109_10_gram0_run0 := by decide +kernel

theorem box21109_10_gram0_run : box21109_10_start.bind (run row21109Orientation.signs 21 0x804384535481845354105432502121303210215321303210748573859875847542532153904363103210) = box21109_10_gram0_run0 :=
  box21109_10_gram0_run0_eq

def box21109_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram0_run0 0 0 0 7 (142971572065329) false).map Grid.toRows)
def box21109_10_gram0_left : Option (Grid 12) := box21109_10_gram0_leftRows.map Grid.ofRows
theorem box21109_10_gram0_left_eq : splitChild? row21109Orientation.signs box21109_10_gram0_run0 0 0 0 7 (142971572065329) false = box21109_10_gram0_left := by decide +kernel

def box21109_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram0_run0 0 0 0 7 (142971572065329) true).map Grid.toRows)
def box21109_10_gram0_right : Option (Grid 12) := box21109_10_gram0_rightRows.map Grid.ofRows
theorem box21109_10_gram0_right_eq : splitChild? row21109Orientation.signs box21109_10_gram0_run0 0 0 0 7 (142971572065329) true = box21109_10_gram0_right := by decide +kernel

theorem box21109_10_gram4_run : box21109_10_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_10_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_10_gram0_right

def box21109_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram0_right 0 0 1 2 (86627610970558) false).map Grid.toRows)
def box21109_10_gram4_left : Option (Grid 12) := box21109_10_gram4_leftRows.map Grid.ofRows
theorem box21109_10_gram4_left_eq : splitChild? row21109Orientation.signs box21109_10_gram0_right 0 0 1 2 (86627610970558) false = box21109_10_gram4_left := by decide +kernel

def box21109_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram0_right 0 0 1 2 (86627610970558) true).map Grid.toRows)
def box21109_10_gram4_right : Option (Grid 12) := box21109_10_gram4_rightRows.map Grid.ofRows
theorem box21109_10_gram4_right_eq : splitChild? row21109Orientation.signs box21109_10_gram0_right 0 0 1 2 (86627610970558) true = box21109_10_gram4_right := by decide +kernel

def box21109_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram4_right.bind (run row21109Orientation.signs 15 0x213032107642423121304210321021303210213032102130321021303210))).map Grid.toRows)
def box21109_10_gram34_run0 : Option (Grid 12) := box21109_10_gram34_run0Rows.map Grid.ofRows
theorem box21109_10_gram34_run0_eq : (box21109_10_gram4_right.bind (run row21109Orientation.signs 15 0x213032107642423121304210321021303210213032102130321021303210)) = box21109_10_gram34_run0 := by decide +kernel

theorem box21109_10_gram34_run : box21109_10_gram4_right.bind (run row21109Orientation.signs 15 0x213032107642423121304210321021303210213032102130321021303210) = box21109_10_gram34_run0 :=
  box21109_10_gram34_run0_eq

def box21109_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram34_run0 0 0 0 7 (175965778950451) false).map Grid.toRows)
def box21109_10_gram34_left : Option (Grid 12) := box21109_10_gram34_leftRows.map Grid.ofRows
theorem box21109_10_gram34_left_eq : splitChild? row21109Orientation.signs box21109_10_gram34_run0 0 0 0 7 (175965778950451) false = box21109_10_gram34_left := by decide +kernel

def box21109_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram34_run0 0 0 0 7 (175965778950451) true).map Grid.toRows)
def box21109_10_gram34_right : Option (Grid 12) := box21109_10_gram34_rightRows.map Grid.ofRows
theorem box21109_10_gram34_right_eq : splitChild? row21109Orientation.signs box21109_10_gram34_run0 0 0 0 7 (175965778950451) true = box21109_10_gram34_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
