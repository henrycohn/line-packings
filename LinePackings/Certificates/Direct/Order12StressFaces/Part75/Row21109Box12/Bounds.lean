module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21109_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21109_12_start : Option (Grid 12) := box21109_12_startRows.map Grid.ofRows
theorem box21109_12_start_eq : (some (angleStart row21109Pattern row21109Cuts (209329421742506, 209698857649439))) = box21109_12_start := by decide +kernel

def box21109_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_start.bind (run row21109Orientation.signs 22 0x54818041845354815410543250212130321021533210748573857185847592a3425321539043214063103210))).map Grid.toRows)
def box21109_12_gram0_run0 : Option (Grid 12) := box21109_12_gram0_run0Rows.map Grid.ofRows
theorem box21109_12_gram0_run0_eq : (box21109_12_start.bind (run row21109Orientation.signs 22 0x54818041845354815410543250212130321021533210748573857185847592a3425321539043214063103210)) = box21109_12_gram0_run0 := by decide +kernel

theorem box21109_12_gram0_run : box21109_12_start.bind (run row21109Orientation.signs 22 0x54818041845354815410543250212130321021533210748573857185847592a3425321539043214063103210) = box21109_12_gram0_run0 :=
  box21109_12_gram0_run0_eq

def box21109_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram0_run0 0 0 0 7 (142800161232749) false).map Grid.toRows)
def box21109_12_gram0_left : Option (Grid 12) := box21109_12_gram0_leftRows.map Grid.ofRows
theorem box21109_12_gram0_left_eq : splitChild? row21109Orientation.signs box21109_12_gram0_run0 0 0 0 7 (142800161232749) false = box21109_12_gram0_left := by decide +kernel

def box21109_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram0_run0 0 0 0 7 (142800161232749) true).map Grid.toRows)
def box21109_12_gram0_right : Option (Grid 12) := box21109_12_gram0_rightRows.map Grid.ofRows
theorem box21109_12_gram0_right_eq : splitChild? row21109Orientation.signs box21109_12_gram0_run0 0 0 0 7 (142800161232749) true = box21109_12_gram0_right := by decide +kernel

theorem box21109_12_gram4_run : box21109_12_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_12_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_12_gram0_right

def box21109_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram0_right 0 0 1 2 (88202709898219) false).map Grid.toRows)
def box21109_12_gram4_left : Option (Grid 12) := box21109_12_gram4_leftRows.map Grid.ofRows
theorem box21109_12_gram4_left_eq : splitChild? row21109Orientation.signs box21109_12_gram0_right 0 0 1 2 (88202709898219) false = box21109_12_gram4_left := by decide +kernel

def box21109_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram0_right 0 0 1 2 (88202709898219) true).map Grid.toRows)
def box21109_12_gram4_right : Option (Grid 12) := box21109_12_gram4_rightRows.map Grid.ofRows
theorem box21109_12_gram4_right_eq : splitChild? row21109Orientation.signs box21109_12_gram0_right 0 0 1 2 (88202709898219) true = box21109_12_gram4_right := by decide +kernel

def box21109_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram4_left.bind (run row21109Orientation.signs 10 0x8043532184532153541032107385215353215021))).map Grid.toRows)
def box21109_12_gram5_run0 : Option (Grid 12) := box21109_12_gram5_run0Rows.map Grid.ofRows
theorem box21109_12_gram5_run0_eq : (box21109_12_gram4_left.bind (run row21109Orientation.signs 10 0x8043532184532153541032107385215353215021)) = box21109_12_gram5_run0 := by decide +kernel

theorem box21109_12_gram5_run : box21109_12_gram4_left.bind (run row21109Orientation.signs 10 0x8043532184532153541032107385215353215021) = box21109_12_gram5_run0 :=
  box21109_12_gram5_run0_eq

def box21109_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram5_run0 0 0 0 7 (176249509441094) false).map Grid.toRows)
def box21109_12_gram5_left : Option (Grid 12) := box21109_12_gram5_leftRows.map Grid.ofRows
theorem box21109_12_gram5_left_eq : splitChild? row21109Orientation.signs box21109_12_gram5_run0 0 0 0 7 (176249509441094) false = box21109_12_gram5_left := by decide +kernel

def box21109_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram5_run0 0 0 0 7 (176249509441094) true).map Grid.toRows)
def box21109_12_gram5_right : Option (Grid 12) := box21109_12_gram5_rightRows.map Grid.ofRows
theorem box21109_12_gram5_right_eq : splitChild? row21109Orientation.signs box21109_12_gram5_run0 0 0 0 7 (176249509441094) true = box21109_12_gram5_right := by decide +kernel

def box21109_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_12_gram4_right.bind (run row21109Orientation.signs 10 0x5410421032105021213032102130321021303210))).map Grid.toRows)
def box21109_12_gram38_run0 : Option (Grid 12) := box21109_12_gram38_run0Rows.map Grid.ofRows
theorem box21109_12_gram38_run0_eq : (box21109_12_gram4_right.bind (run row21109Orientation.signs 10 0x5410421032105021213032102130321021303210)) = box21109_12_gram38_run0 := by decide +kernel

theorem box21109_12_gram38_run : box21109_12_gram4_right.bind (run row21109Orientation.signs 10 0x5410421032105021213032102130321021303210) = box21109_12_gram38_run0 :=
  box21109_12_gram38_run0_eq

def box21109_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram38_run0 0 0 0 7 (176249509441094) false).map Grid.toRows)
def box21109_12_gram38_left : Option (Grid 12) := box21109_12_gram38_leftRows.map Grid.ofRows
theorem box21109_12_gram38_left_eq : splitChild? row21109Orientation.signs box21109_12_gram38_run0 0 0 0 7 (176249509441094) false = box21109_12_gram38_left := by decide +kernel

def box21109_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram38_run0 0 0 0 7 (176249509441094) true).map Grid.toRows)
def box21109_12_gram38_right : Option (Grid 12) := box21109_12_gram38_rightRows.map Grid.ofRows
theorem box21109_12_gram38_right_eq : splitChild? row21109Orientation.signs box21109_12_gram38_run0 0 0 0 7 (176249509441094) true = box21109_12_gram38_right := by decide +kernel

theorem box21109_12_gram44_run : box21109_12_gram38_right.bind (run row21109Orientation.signs 0 0x0) = box21109_12_gram38_right :=
  run_from_zero row21109Orientation.signs 0 box21109_12_gram38_right

def box21109_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram38_right 0 0 0 7 (192974183545266) false).map Grid.toRows)
def box21109_12_gram44_left : Option (Grid 12) := box21109_12_gram44_leftRows.map Grid.ofRows
theorem box21109_12_gram44_left_eq : splitChild? row21109Orientation.signs box21109_12_gram38_right 0 0 0 7 (192974183545266) false = box21109_12_gram44_left := by decide +kernel

def box21109_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_12_gram38_right 0 0 0 7 (192974183545266) true).map Grid.toRows)
def box21109_12_gram44_right : Option (Grid 12) := box21109_12_gram44_rightRows.map Grid.ofRows
theorem box21109_12_gram44_right_eq : splitChild? row21109Orientation.signs box21109_12_gram38_right 0 0 0 7 (192974183545266) true = box21109_12_gram44_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
