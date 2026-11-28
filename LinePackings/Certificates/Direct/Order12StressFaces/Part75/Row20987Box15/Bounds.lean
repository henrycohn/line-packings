module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box20987_15_start : Option (Grid 12) := box20987_15_startRows.map Grid.ofRows
theorem box20987_15_start_eq : (some (angleStart row20987Pattern row20987Cuts (209329421742506, 209698857649439))) = box20987_15_start := by decide +kernel

def box20987_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_start.bind (run row20987Orientation.signs 7 0xb475b27342538531634054206310))).map Grid.toRows)
def box20987_15_gram0_run0 : Option (Grid 12) := box20987_15_gram0_run0Rows.map Grid.ofRows
theorem box20987_15_gram0_run0_eq : (box20987_15_start.bind (run row20987Orientation.signs 7 0xb475b27342538531634054206310)) = box20987_15_gram0_run0 := by decide +kernel

theorem box20987_15_gram0_run : box20987_15_start.bind (run row20987Orientation.signs 7 0xb475b27342538531634054206310) = box20987_15_gram0_run0 :=
  box20987_15_gram0_run0_eq

def box20987_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram0_run0 0 0 0 11 (78039066397521) false).map Grid.toRows)
def box20987_15_gram0_left : Option (Grid 12) := box20987_15_gram0_leftRows.map Grid.ofRows
theorem box20987_15_gram0_left_eq : splitChild? row20987Orientation.signs box20987_15_gram0_run0 0 0 0 11 (78039066397521) false = box20987_15_gram0_left := by decide +kernel

def box20987_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram0_run0 0 0 0 11 (78039066397521) true).map Grid.toRows)
def box20987_15_gram0_right : Option (Grid 12) := box20987_15_gram0_rightRows.map Grid.ofRows
theorem box20987_15_gram0_right_eq : splitChild? row20987Orientation.signs box20987_15_gram0_run0 0 0 0 11 (78039066397521) true = box20987_15_gram0_right := by decide +kernel

def box20987_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram0_left.bind (run row20987Orientation.signs 23 0x5410502121303210b073215370322130321021532130321073642153213032102153764221303210215321303210))).map Grid.toRows)
def box20987_15_gram1_run0 : Option (Grid 12) := box20987_15_gram1_run0Rows.map Grid.ofRows
theorem box20987_15_gram1_run0_eq : (box20987_15_gram0_left.bind (run row20987Orientation.signs 23 0x5410502121303210b073215370322130321021532130321073642153213032102153764221303210215321303210)) = box20987_15_gram1_run0 := by decide +kernel

theorem box20987_15_gram1_run : box20987_15_gram0_left.bind (run row20987Orientation.signs 23 0x5410502121303210b073215370322130321021532130321073642153213032102153764221303210215321303210) = box20987_15_gram1_run0 :=
  box20987_15_gram1_run0_eq

def box20987_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram1_run0 0 0 0 11 (12209199023968) false).map Grid.toRows)
def box20987_15_gram1_left : Option (Grid 12) := box20987_15_gram1_leftRows.map Grid.ofRows
theorem box20987_15_gram1_left_eq : splitChild? row20987Orientation.signs box20987_15_gram1_run0 0 0 0 11 (12209199023968) false = box20987_15_gram1_left := by decide +kernel

def box20987_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram1_run0 0 0 0 11 (12209199023968) true).map Grid.toRows)
def box20987_15_gram1_right : Option (Grid 12) := box20987_15_gram1_rightRows.map Grid.ofRows
theorem box20987_15_gram1_right_eq : splitChild? row20987Orientation.signs box20987_15_gram1_run0 0 0 0 11 (12209199023968) true = box20987_15_gram1_right := by decide +kernel

def box20987_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram0_right.bind (run row20987Orientation.signs 2 0x73647642))).map Grid.toRows)
def box20987_15_gram18_run0 : Option (Grid 12) := box20987_15_gram18_run0Rows.map Grid.ofRows
theorem box20987_15_gram18_run0_eq : (box20987_15_gram0_right.bind (run row20987Orientation.signs 2 0x73647642)) = box20987_15_gram18_run0 := by decide +kernel

theorem box20987_15_gram18_run : box20987_15_gram0_right.bind (run row20987Orientation.signs 2 0x73647642) = box20987_15_gram18_run0 :=
  box20987_15_gram18_run0_eq

def box20987_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram18_run0 0 0 0 11 (143868962023480) false).map Grid.toRows)
def box20987_15_gram18_left : Option (Grid 12) := box20987_15_gram18_leftRows.map Grid.ofRows
theorem box20987_15_gram18_left_eq : splitChild? row20987Orientation.signs box20987_15_gram18_run0 0 0 0 11 (143868962023480) false = box20987_15_gram18_left := by decide +kernel

def box20987_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram18_run0 0 0 0 11 (143868962023480) true).map Grid.toRows)
def box20987_15_gram18_right : Option (Grid 12) := box20987_15_gram18_rightRows.map Grid.ofRows
theorem box20987_15_gram18_right_eq : splitChild? row20987Orientation.signs box20987_15_gram18_run0 0 0 0 11 (143868962023480) true = box20987_15_gram18_right := by decide +kernel

theorem box20987_15_gram19_run : box20987_15_gram18_left.bind (run row20987Orientation.signs 0 0x0) = box20987_15_gram18_left :=
  run_from_zero row20987Orientation.signs 0 box20987_15_gram18_left

def box20987_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram18_left 0 0 0 7 (81092104722880) false).map Grid.toRows)
def box20987_15_gram19_left : Option (Grid 12) := box20987_15_gram19_leftRows.map Grid.ofRows
theorem box20987_15_gram19_left_eq : splitChild? row20987Orientation.signs box20987_15_gram18_left 0 0 0 7 (81092104722880) false = box20987_15_gram19_left := by decide +kernel

def box20987_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram18_left 0 0 0 7 (81092104722880) true).map Grid.toRows)
def box20987_15_gram19_right : Option (Grid 12) := box20987_15_gram19_rightRows.map Grid.ofRows
theorem box20987_15_gram19_right_eq : splitChild? row20987Orientation.signs box20987_15_gram18_left 0 0 0 7 (81092104722880) true = box20987_15_gram19_right := by decide +kernel

def box20987_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram19_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
def box20987_15_gram21_run0 : Option (Grid 12) := box20987_15_gram21_run0Rows.map Grid.ofRows
theorem box20987_15_gram21_run0_eq : (box20987_15_gram19_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_15_gram21_run0 := by decide +kernel

theorem box20987_15_gram21_run : box20987_15_gram19_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_15_gram21_run0 :=
  box20987_15_gram21_run0_eq

def box20987_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram21_run0 0 0 0 11 (110954014210500) false).map Grid.toRows)
def box20987_15_gram21_left : Option (Grid 12) := box20987_15_gram21_leftRows.map Grid.ofRows
theorem box20987_15_gram21_left_eq : splitChild? row20987Orientation.signs box20987_15_gram21_run0 0 0 0 11 (110954014210500) false = box20987_15_gram21_left := by decide +kernel

def box20987_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram21_run0 0 0 0 11 (110954014210500) true).map Grid.toRows)
def box20987_15_gram21_right : Option (Grid 12) := box20987_15_gram21_rightRows.map Grid.ofRows
theorem box20987_15_gram21_right_eq : splitChild? row20987Orientation.signs box20987_15_gram21_run0 0 0 0 11 (110954014210500) true = box20987_15_gram21_right := by decide +kernel

def box20987_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram21_right.bind (run row20987Orientation.signs 1 0xb672))).map Grid.toRows)
def box20987_15_gram35_run0 : Option (Grid 12) := box20987_15_gram35_run0Rows.map Grid.ofRows
theorem box20987_15_gram35_run0_eq : (box20987_15_gram21_right.bind (run row20987Orientation.signs 1 0xb672)) = box20987_15_gram35_run0 := by decide +kernel

theorem box20987_15_gram35_run : box20987_15_gram21_right.bind (run row20987Orientation.signs 1 0xb672) = box20987_15_gram35_run0 :=
  box20987_15_gram35_run0_eq

def box20987_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram35_run0 0 0 0 7 (104761215295874) false).map Grid.toRows)
def box20987_15_gram35_left : Option (Grid 12) := box20987_15_gram35_leftRows.map Grid.ofRows
theorem box20987_15_gram35_left_eq : splitChild? row20987Orientation.signs box20987_15_gram35_run0 0 0 0 7 (104761215295874) false = box20987_15_gram35_left := by decide +kernel

def box20987_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram35_run0 0 0 0 7 (104761215295874) true).map Grid.toRows)
def box20987_15_gram35_right : Option (Grid 12) := box20987_15_gram35_rightRows.map Grid.ofRows
theorem box20987_15_gram35_right_eq : splitChild? row20987Orientation.signs box20987_15_gram35_run0 0 0 0 7 (104761215295874) true = box20987_15_gram35_right := by decide +kernel

def box20987_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram18_right.bind (run row20987Orientation.signs 1 0xb640))).map Grid.toRows)
def box20987_15_gram54_run0 : Option (Grid 12) := box20987_15_gram54_run0Rows.map Grid.ofRows
theorem box20987_15_gram54_run0_eq : (box20987_15_gram18_right.bind (run row20987Orientation.signs 1 0xb640)) = box20987_15_gram54_run0 := by decide +kernel

theorem box20987_15_gram54_run : box20987_15_gram18_right.bind (run row20987Orientation.signs 1 0xb640) = box20987_15_gram54_run0 :=
  box20987_15_gram54_run0_eq

def box20987_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram54_run0 0 0 0 7 (81092104722880) false).map Grid.toRows)
def box20987_15_gram54_left : Option (Grid 12) := box20987_15_gram54_leftRows.map Grid.ofRows
theorem box20987_15_gram54_left_eq : splitChild? row20987Orientation.signs box20987_15_gram54_run0 0 0 0 7 (81092104722880) false = box20987_15_gram54_left := by decide +kernel

def box20987_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram54_run0 0 0 0 7 (81092104722880) true).map Grid.toRows)
def box20987_15_gram54_right : Option (Grid 12) := box20987_15_gram54_rightRows.map Grid.ofRows
theorem box20987_15_gram54_right_eq : splitChild? row20987Orientation.signs box20987_15_gram54_run0 0 0 0 7 (81092104722880) true = box20987_15_gram54_right := by decide +kernel

def box20987_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram54_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
def box20987_15_gram56_run0 : Option (Grid 12) := box20987_15_gram56_run0Rows.map Grid.ofRows
theorem box20987_15_gram56_run0_eq : (box20987_15_gram54_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_15_gram56_run0 := by decide +kernel

theorem box20987_15_gram56_run : box20987_15_gram54_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_15_gram56_run0 :=
  box20987_15_gram56_run0_eq

def box20987_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram56_run0 0 0 0 11 (176783909836459) false).map Grid.toRows)
def box20987_15_gram56_left : Option (Grid 12) := box20987_15_gram56_leftRows.map Grid.ofRows
theorem box20987_15_gram56_left_eq : splitChild? row20987Orientation.signs box20987_15_gram56_run0 0 0 0 11 (176783909836459) false = box20987_15_gram56_left := by decide +kernel

def box20987_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram56_run0 0 0 0 11 (176783909836459) true).map Grid.toRows)
def box20987_15_gram56_right : Option (Grid 12) := box20987_15_gram56_rightRows.map Grid.ofRows
theorem box20987_15_gram56_right_eq : splitChild? row20987Orientation.signs box20987_15_gram56_run0 0 0 0 11 (176783909836459) true = box20987_15_gram56_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
