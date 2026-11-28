module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22007_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box22007_13_start : Option (Grid 12) := box22007_13_startRows.map Grid.ofRows
theorem box22007_13_start_eq : (some (angleStart row22007Pattern row22007Cuts (208590549928640, 208959985835573))) = box22007_13_start := by decide +kernel

def box22007_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_start.bind (run row22007Orientation.signs 15 0x213032102153321021532130321021532130321021538531946021303210))).map Grid.toRows)
def box22007_13_gram0_run0 : Option (Grid 12) := box22007_13_gram0_run0Rows.map Grid.ofRows
theorem box22007_13_gram0_run0_eq : (box22007_13_start.bind (run row22007Orientation.signs 15 0x213032102153321021532130321021532130321021538531946021303210)) = box22007_13_gram0_run0 := by decide +kernel

theorem box22007_13_gram0_run : box22007_13_start.bind (run row22007Orientation.signs 15 0x213032102153321021532130321021532130321021538531946021303210) = box22007_13_gram0_run0 :=
  box22007_13_gram0_run0_eq

def box22007_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram0_run0 0 0 0 7 (129370942648173) false).map Grid.toRows)
def box22007_13_gram0_left : Option (Grid 12) := box22007_13_gram0_leftRows.map Grid.ofRows
theorem box22007_13_gram0_left_eq : splitChild? row22007Orientation.signs box22007_13_gram0_run0 0 0 0 7 (129370942648173) false = box22007_13_gram0_left := by decide +kernel

def box22007_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram0_run0 0 0 0 7 (129370942648173) true).map Grid.toRows)
def box22007_13_gram0_right : Option (Grid 12) := box22007_13_gram0_rightRows.map Grid.ofRows
theorem box22007_13_gram0_right_eq : splitChild? row22007Orientation.signs box22007_13_gram0_run0 0 0 0 7 (129370942648173) true = box22007_13_gram0_right := by decide +kernel

theorem box22007_13_gram2_run : box22007_13_gram0_right.bind (run row22007Orientation.signs 0 0x0) = box22007_13_gram0_right :=
  run_from_zero row22007Orientation.signs 0 box22007_13_gram0_right

def box22007_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram0_right 0 0 0 7 (169165464241873) false).map Grid.toRows)
def box22007_13_gram2_left : Option (Grid 12) := box22007_13_gram2_leftRows.map Grid.ofRows
theorem box22007_13_gram2_left_eq : splitChild? row22007Orientation.signs box22007_13_gram0_right 0 0 0 7 (169165464241873) false = box22007_13_gram2_left := by decide +kernel

def box22007_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram0_right 0 0 0 7 (169165464241873) true).map Grid.toRows)
def box22007_13_gram2_right : Option (Grid 12) := box22007_13_gram2_rightRows.map Grid.ofRows
theorem box22007_13_gram2_right_eq : splitChild? row22007Orientation.signs box22007_13_gram0_right 0 0 0 7 (169165464241873) true = box22007_13_gram2_right := by decide +kernel

def box22007_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram2_left.bind (run row22007Orientation.signs 2 0x60727420))).map Grid.toRows)
def box22007_13_gram3_run0 : Option (Grid 12) := box22007_13_gram3_run0Rows.map Grid.ofRows
theorem box22007_13_gram3_run0_eq : (box22007_13_gram2_left.bind (run row22007Orientation.signs 2 0x60727420)) = box22007_13_gram3_run0 := by decide +kernel

theorem box22007_13_gram3_run : box22007_13_gram2_left.bind (run row22007Orientation.signs 2 0x60727420) = box22007_13_gram3_run0 :=
  box22007_13_gram3_run0_eq

def box22007_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram3_run0 0 0 1 2 (86627611000738) false).map Grid.toRows)
def box22007_13_gram3_left : Option (Grid 12) := box22007_13_gram3_leftRows.map Grid.ofRows
theorem box22007_13_gram3_left_eq : splitChild? row22007Orientation.signs box22007_13_gram3_run0 0 0 1 2 (86627611000738) false = box22007_13_gram3_left := by decide +kernel

def box22007_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram3_run0 0 0 1 2 (86627611000738) true).map Grid.toRows)
def box22007_13_gram3_right : Option (Grid 12) := box22007_13_gram3_rightRows.map Grid.ofRows
theorem box22007_13_gram3_right_eq : splitChild? row22007Orientation.signs box22007_13_gram3_run0 0 0 1 2 (86627611000738) true = box22007_13_gram3_right := by decide +kernel

theorem box22007_13_gram26_run : box22007_13_gram2_right.bind (run row22007Orientation.signs 0 0x0) = box22007_13_gram2_right :=
  run_from_zero row22007Orientation.signs 0 box22007_13_gram2_right

def box22007_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram2_right 0 0 1 2 (86627611000738) false).map Grid.toRows)
def box22007_13_gram26_left : Option (Grid 12) := box22007_13_gram26_leftRows.map Grid.ofRows
theorem box22007_13_gram26_left_eq : splitChild? row22007Orientation.signs box22007_13_gram2_right 0 0 1 2 (86627611000738) false = box22007_13_gram26_left := by decide +kernel

def box22007_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram2_right 0 0 1 2 (86627611000738) true).map Grid.toRows)
def box22007_13_gram26_right : Option (Grid 12) := box22007_13_gram26_rightRows.map Grid.ofRows
theorem box22007_13_gram26_right_eq : splitChild? row22007Orientation.signs box22007_13_gram2_right 0 0 1 2 (86627611000738) true = box22007_13_gram26_right := by decide +kernel

def box22007_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram26_left.bind (run row22007Orientation.signs 4 0x6542543243213210))).map Grid.toRows)
def box22007_13_gram27_run0 : Option (Grid 12) := box22007_13_gram27_run0Rows.map Grid.ofRows
theorem box22007_13_gram27_run0_eq : (box22007_13_gram26_left.bind (run row22007Orientation.signs 4 0x6542543243213210)) = box22007_13_gram27_run0 := by decide +kernel

theorem box22007_13_gram27_run : box22007_13_gram26_left.bind (run row22007Orientation.signs 4 0x6542543243213210) = box22007_13_gram27_run0 :=
  box22007_13_gram27_run0_eq

def box22007_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram27_run0 0 0 0 7 (189062725038723) false).map Grid.toRows)
def box22007_13_gram27_left : Option (Grid 12) := box22007_13_gram27_leftRows.map Grid.ofRows
theorem box22007_13_gram27_left_eq : splitChild? row22007Orientation.signs box22007_13_gram27_run0 0 0 0 7 (189062725038723) false = box22007_13_gram27_left := by decide +kernel

def box22007_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram27_run0 0 0 0 7 (189062725038723) true).map Grid.toRows)
def box22007_13_gram27_right : Option (Grid 12) := box22007_13_gram27_rightRows.map Grid.ofRows
theorem box22007_13_gram27_right_eq : splitChild? row22007Orientation.signs box22007_13_gram27_run0 0 0 0 7 (189062725038723) true = box22007_13_gram27_right := by decide +kernel

def box22007_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram27_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
def box22007_13_gram41_run0 : Option (Grid 12) := box22007_13_gram41_run0Rows.map Grid.ofRows
theorem box22007_13_gram41_run0_eq : (box22007_13_gram27_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_13_gram41_run0 := by decide +kernel

theorem box22007_13_gram41_run : box22007_13_gram27_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_13_gram41_run0 :=
  box22007_13_gram41_run0_eq

def box22007_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram41_run0 0 0 1 2 (71632725084858) false).map Grid.toRows)
def box22007_13_gram41_left : Option (Grid 12) := box22007_13_gram41_leftRows.map Grid.ofRows
theorem box22007_13_gram41_left_eq : splitChild? row22007Orientation.signs box22007_13_gram41_run0 0 0 1 2 (71632725084858) false = box22007_13_gram41_left := by decide +kernel

def box22007_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram41_run0 0 0 1 2 (71632725084858) true).map Grid.toRows)
def box22007_13_gram41_right : Option (Grid 12) := box22007_13_gram41_rightRows.map Grid.ofRows
theorem box22007_13_gram41_right_eq : splitChild? row22007Orientation.signs box22007_13_gram41_run0 0 0 1 2 (71632725084858) true = box22007_13_gram41_right := by decide +kernel

def box22007_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram41_right.bind (run row22007Orientation.signs 7 0x7532745154217321532150213210))).map Grid.toRows)
def box22007_13_gram43_run0 : Option (Grid 12) := box22007_13_gram43_run0Rows.map Grid.ofRows
theorem box22007_13_gram43_run0_eq : (box22007_13_gram41_right.bind (run row22007Orientation.signs 7 0x7532745154217321532150213210)) = box22007_13_gram43_run0 := by decide +kernel

theorem box22007_13_gram43_run : box22007_13_gram41_right.bind (run row22007Orientation.signs 7 0x7532745154217321532150213210) = box22007_13_gram43_run0 :=
  box22007_13_gram43_run0_eq

def box22007_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram43_run0 0 0 0 7 (199011355437148) false).map Grid.toRows)
def box22007_13_gram43_left : Option (Grid 12) := box22007_13_gram43_leftRows.map Grid.ofRows
theorem box22007_13_gram43_left_eq : splitChild? row22007Orientation.signs box22007_13_gram43_run0 0 0 0 7 (199011355437148) false = box22007_13_gram43_left := by decide +kernel

def box22007_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram43_run0 0 0 0 7 (199011355437148) true).map Grid.toRows)
def box22007_13_gram43_right : Option (Grid 12) := box22007_13_gram43_rightRows.map Grid.ofRows
theorem box22007_13_gram43_right_eq : splitChild? row22007Orientation.signs box22007_13_gram43_run0 0 0 0 7 (199011355437148) true = box22007_13_gram43_right := by decide +kernel

def box22007_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram26_right.bind (run row22007Orientation.signs 5 0x65425432432121303210))).map Grid.toRows)
def box22007_13_gram56_run0 : Option (Grid 12) := box22007_13_gram56_run0Rows.map Grid.ofRows
theorem box22007_13_gram56_run0_eq : (box22007_13_gram26_right.bind (run row22007Orientation.signs 5 0x65425432432121303210)) = box22007_13_gram56_run0 := by decide +kernel

theorem box22007_13_gram56_run : box22007_13_gram26_right.bind (run row22007Orientation.signs 5 0x65425432432121303210) = box22007_13_gram56_run0 :=
  box22007_13_gram56_run0_eq

def box22007_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram56_run0 0 0 0 7 (189062725038723) false).map Grid.toRows)
def box22007_13_gram56_left : Option (Grid 12) := box22007_13_gram56_leftRows.map Grid.ofRows
theorem box22007_13_gram56_left_eq : splitChild? row22007Orientation.signs box22007_13_gram56_run0 0 0 0 7 (189062725038723) false = box22007_13_gram56_left := by decide +kernel

def box22007_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram56_run0 0 0 0 7 (189062725038723) true).map Grid.toRows)
def box22007_13_gram56_right : Option (Grid 12) := box22007_13_gram56_rightRows.map Grid.ofRows
theorem box22007_13_gram56_right_eq : splitChild? row22007Orientation.signs box22007_13_gram56_run0 0 0 0 7 (189062725038723) true = box22007_13_gram56_right := by decide +kernel

def box22007_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram56_right.bind (run row22007Orientation.signs 5 0x60728632827173207120))).map Grid.toRows)
def box22007_13_gram70_run0 : Option (Grid 12) := box22007_13_gram70_run0Rows.map Grid.ofRows
theorem box22007_13_gram70_run0_eq : (box22007_13_gram56_right.bind (run row22007Orientation.signs 5 0x60728632827173207120)) = box22007_13_gram70_run0 := by decide +kernel

theorem box22007_13_gram70_run : box22007_13_gram56_right.bind (run row22007Orientation.signs 5 0x60728632827173207120) = box22007_13_gram70_run0 :=
  box22007_13_gram70_run0_eq

def box22007_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram70_run0 0 0 1 2 (96637891150620) false).map Grid.toRows)
def box22007_13_gram70_left : Option (Grid 12) := box22007_13_gram70_leftRows.map Grid.ofRows
theorem box22007_13_gram70_left_eq : splitChild? row22007Orientation.signs box22007_13_gram70_run0 0 0 1 2 (96637891150620) false = box22007_13_gram70_left := by decide +kernel

def box22007_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_13_gram70_run0 0 0 1 2 (96637891150620) true).map Grid.toRows)
def box22007_13_gram70_right : Option (Grid 12) := box22007_13_gram70_rightRows.map Grid.ofRows
theorem box22007_13_gram70_right_eq : splitChild? row22007Orientation.signs box22007_13_gram70_run0 0 0 1 2 (96637891150620) true = box22007_13_gram70_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
