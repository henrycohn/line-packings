module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11104_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box11104_13_start : Option (Grid 12) := box11104_13_startRows.map Grid.ofRows
theorem box11104_13_start_eq : (some (angleStart row11104Pattern row11104Cuts (208590549928640, 208959985835573))) = box11104_13_start := by decide +kernel

def box11104_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_start.bind (run row11104Orientation.signs 3 0xa7b95142a042))).map Grid.toRows)
def box11104_13_gram0_run0 : Option (Grid 12) := box11104_13_gram0_run0Rows.map Grid.ofRows
theorem box11104_13_gram0_run0_eq : (box11104_13_start.bind (run row11104Orientation.signs 3 0xa7b95142a042)) = box11104_13_gram0_run0 := by decide +kernel

theorem box11104_13_gram0_run : box11104_13_start.bind (run row11104Orientation.signs 3 0xa7b95142a042) = box11104_13_gram0_run0 :=
  box11104_13_gram0_run0_eq

def box11104_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram0_run0 0 0 3 6 (111448605487233) false).map Grid.toRows)
def box11104_13_gram0_left : Option (Grid 12) := box11104_13_gram0_leftRows.map Grid.ofRows
theorem box11104_13_gram0_left_eq : splitChild? row11104Orientation.signs box11104_13_gram0_run0 0 0 3 6 (111448605487233) false = box11104_13_gram0_left := by decide +kernel

def box11104_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram0_run0 0 0 3 6 (111448605487233) true).map Grid.toRows)
def box11104_13_gram0_right : Option (Grid 12) := box11104_13_gram0_rightRows.map Grid.ofRows
theorem box11104_13_gram0_right_eq : splitChild? row11104Orientation.signs box11104_13_gram0_run0 0 0 3 6 (111448605487233) true = box11104_13_gram0_right := by decide +kernel

theorem box11104_13_gram1_run : box11104_13_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram0_left

def box11104_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram0_left 0 0 3 4 (105097415515507) false).map Grid.toRows)
def box11104_13_gram1_left : Option (Grid 12) := box11104_13_gram1_leftRows.map Grid.ofRows
theorem box11104_13_gram1_left_eq : splitChild? row11104Orientation.signs box11104_13_gram0_left 0 0 3 4 (105097415515507) false = box11104_13_gram1_left := by decide +kernel

def box11104_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram0_left 0 0 3 4 (105097415515507) true).map Grid.toRows)
def box11104_13_gram1_right : Option (Grid 12) := box11104_13_gram1_rightRows.map Grid.ofRows
theorem box11104_13_gram1_right_eq : splitChild? row11104Orientation.signs box11104_13_gram0_left 0 0 3 4 (105097415515507) true = box11104_13_gram1_right := by decide +kernel

def box11104_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram1_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
def box11104_13_gram2_run0 : Option (Grid 12) := box11104_13_gram2_run0Rows.map Grid.ofRows
theorem box11104_13_gram2_run0_eq : (box11104_13_gram1_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_13_gram2_run0 := by decide +kernel

theorem box11104_13_gram2_run : box11104_13_gram1_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_13_gram2_run0 :=
  box11104_13_gram2_run0_eq

def box11104_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram2_run0 0 0 3 6 (69565448794780) false).map Grid.toRows)
def box11104_13_gram2_left : Option (Grid 12) := box11104_13_gram2_leftRows.map Grid.ofRows
theorem box11104_13_gram2_left_eq : splitChild? row11104Orientation.signs box11104_13_gram2_run0 0 0 3 6 (69565448794780) false = box11104_13_gram2_left := by decide +kernel

def box11104_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram2_run0 0 0 3 6 (69565448794780) true).map Grid.toRows)
def box11104_13_gram2_right : Option (Grid 12) := box11104_13_gram2_rightRows.map Grid.ofRows
theorem box11104_13_gram2_right_eq : splitChild? row11104Orientation.signs box11104_13_gram2_run0 0 0 3 6 (69565448794780) true = box11104_13_gram2_right := by decide +kernel

theorem box11104_13_gram3_run : box11104_13_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram2_left

def box11104_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram2_left 0 0 3 4 (66389853808917) false).map Grid.toRows)
def box11104_13_gram3_left : Option (Grid 12) := box11104_13_gram3_leftRows.map Grid.ofRows
theorem box11104_13_gram3_left_eq : splitChild? row11104Orientation.signs box11104_13_gram2_left 0 0 3 4 (66389853808917) false = box11104_13_gram3_left := by decide +kernel

def box11104_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram2_left 0 0 3 4 (66389853808917) true).map Grid.toRows)
def box11104_13_gram3_right : Option (Grid 12) := box11104_13_gram3_rightRows.map Grid.ofRows
theorem box11104_13_gram3_right_eq : splitChild? row11104Orientation.signs box11104_13_gram2_left 0 0 3 4 (66389853808917) true = box11104_13_gram3_right := by decide +kernel

def box11104_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_13_gram3_right.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
def box11104_13_gram27_run0 : Option (Grid 12) := box11104_13_gram27_run0Rows.map Grid.ofRows
theorem box11104_13_gram27_run0_eq : (box11104_13_gram3_right.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_13_gram27_run0 := by decide +kernel

theorem box11104_13_gram27_run : box11104_13_gram3_right.bind (run row11104Orientation.signs 2 0x32404031) = box11104_13_gram27_run0 :=
  box11104_13_gram27_run0_eq

def box11104_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram27_run0 0 0 3 6 (48623870448554) false).map Grid.toRows)
def box11104_13_gram27_left : Option (Grid 12) := box11104_13_gram27_leftRows.map Grid.ofRows
theorem box11104_13_gram27_left_eq : splitChild? row11104Orientation.signs box11104_13_gram27_run0 0 0 3 6 (48623870448554) false = box11104_13_gram27_left := by decide +kernel

def box11104_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram27_run0 0 0 3 6 (48623870448554) true).map Grid.toRows)
def box11104_13_gram27_right : Option (Grid 12) := box11104_13_gram27_rightRows.map Grid.ofRows
theorem box11104_13_gram27_right_eq : splitChild? row11104Orientation.signs box11104_13_gram27_run0 0 0 3 6 (48623870448554) true = box11104_13_gram27_right := by decide +kernel

theorem box11104_13_gram50_run : box11104_13_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram2_right

def box11104_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram2_right 0 0 3 4 (66389853808917) false).map Grid.toRows)
def box11104_13_gram50_left : Option (Grid 12) := box11104_13_gram50_leftRows.map Grid.ofRows
theorem box11104_13_gram50_left_eq : splitChild? row11104Orientation.signs box11104_13_gram2_right 0 0 3 4 (66389853808917) false = box11104_13_gram50_left := by decide +kernel

def box11104_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram2_right 0 0 3 4 (66389853808917) true).map Grid.toRows)
def box11104_13_gram50_right : Option (Grid 12) := box11104_13_gram50_rightRows.map Grid.ofRows
theorem box11104_13_gram50_right_eq : splitChild? row11104Orientation.signs box11104_13_gram2_right 0 0 3 4 (66389853808917) true = box11104_13_gram50_right := by decide +kernel

theorem box11104_13_gram51_run : box11104_13_gram50_left.bind (run row11104Orientation.signs 0 0x0) = box11104_13_gram50_left :=
  run_from_zero row11104Orientation.signs 0 box11104_13_gram50_left

def box11104_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram50_left 0 0 3 6 (90507027141006) false).map Grid.toRows)
def box11104_13_gram51_left : Option (Grid 12) := box11104_13_gram51_leftRows.map Grid.ofRows
theorem box11104_13_gram51_left_eq : splitChild? row11104Orientation.signs box11104_13_gram50_left 0 0 3 6 (90507027141006) false = box11104_13_gram51_left := by decide +kernel

def box11104_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_13_gram50_left 0 0 3 6 (90507027141006) true).map Grid.toRows)
def box11104_13_gram51_right : Option (Grid 12) := box11104_13_gram51_rightRows.map Grid.ofRows
theorem box11104_13_gram51_right_eq : splitChild? row11104Orientation.signs box11104_13_gram50_left 0 0 3 6 (90507027141006) true = box11104_13_gram51_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
