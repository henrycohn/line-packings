module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23973 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23973_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23973Pattern row23973Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box23973_12_start : Option (Grid 12) := box23973_12_startRows.map Grid.ofRows
theorem box23973_12_start_eq : (some (angleStart row23973Pattern row23973Cuts (208221114021707, 208590549928640))) = box23973_12_start := by decide +kernel

def box23973_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_12_start.bind (run row23973Orientation.signs 16 0x324042534051432150212130324042534321213032104251b041214021303210))).map Grid.toRows)
def box23973_12_gram0_run0 : Option (Grid 12) := box23973_12_gram0_run0Rows.map Grid.ofRows
theorem box23973_12_gram0_run0_eq : (box23973_12_start.bind (run row23973Orientation.signs 16 0x324042534051432150212130324042534321213032104251b041214021303210)) = box23973_12_gram0_run0 := by decide +kernel

theorem box23973_12_gram0_run : box23973_12_start.bind (run row23973Orientation.signs 16 0x324042534051432150212130324042534321213032104251b041214021303210) = box23973_12_gram0_run0 :=
  box23973_12_gram0_run0_eq

def box23973_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram0_run0 0 0 0 7 (158500580682796) false).map Grid.toRows)
def box23973_12_gram0_left : Option (Grid 12) := box23973_12_gram0_leftRows.map Grid.ofRows
theorem box23973_12_gram0_left_eq : splitChild? row23973Orientation.signs box23973_12_gram0_run0 0 0 0 7 (158500580682796) false = box23973_12_gram0_left := by decide +kernel

def box23973_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram0_run0 0 0 0 7 (158500580682796) true).map Grid.toRows)
def box23973_12_gram0_right : Option (Grid 12) := box23973_12_gram0_rightRows.map Grid.ofRows
theorem box23973_12_gram0_right_eq : splitChild? row23973Orientation.signs box23973_12_gram0_run0 0 0 0 7 (158500580682796) true = box23973_12_gram0_right := by decide +kernel

theorem box23973_12_gram8_run : box23973_12_gram0_right.bind (run row23973Orientation.signs 0 0x0) = box23973_12_gram0_right :=
  run_from_zero row23973Orientation.signs 0 box23973_12_gram0_right

def box23973_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram0_right 0 0 0 7 (183545565305718) false).map Grid.toRows)
def box23973_12_gram8_left : Option (Grid 12) := box23973_12_gram8_leftRows.map Grid.ofRows
theorem box23973_12_gram8_left_eq : splitChild? row23973Orientation.signs box23973_12_gram0_right 0 0 0 7 (183545565305718) false = box23973_12_gram8_left := by decide +kernel

def box23973_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram0_right 0 0 0 7 (183545565305718) true).map Grid.toRows)
def box23973_12_gram8_right : Option (Grid 12) := box23973_12_gram8_rightRows.map Grid.ofRows
theorem box23973_12_gram8_right_eq : splitChild? row23973Orientation.signs box23973_12_gram0_right 0 0 0 7 (183545565305718) true = box23973_12_gram8_right := by decide +kernel

theorem box23973_12_gram9_run : box23973_12_gram8_left.bind (run row23973Orientation.signs 0 0x0) = box23973_12_gram8_left :=
  run_from_zero row23973Orientation.signs 0 box23973_12_gram8_left

def box23973_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram8_left 0 0 1 2 (82049989736769) false).map Grid.toRows)
def box23973_12_gram9_left : Option (Grid 12) := box23973_12_gram9_leftRows.map Grid.ofRows
theorem box23973_12_gram9_left_eq : splitChild? row23973Orientation.signs box23973_12_gram8_left 0 0 1 2 (82049989736769) false = box23973_12_gram9_left := by decide +kernel

def box23973_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram8_left 0 0 1 2 (82049989736769) true).map Grid.toRows)
def box23973_12_gram9_right : Option (Grid 12) := box23973_12_gram9_rightRows.map Grid.ofRows
theorem box23973_12_gram9_right_eq : splitChild? row23973Orientation.signs box23973_12_gram8_left 0 0 1 2 (82049989736769) true = box23973_12_gram9_right := by decide +kernel

theorem box23973_12_gram22_run : box23973_12_gram8_right.bind (run row23973Orientation.signs 0 0x0) = box23973_12_gram8_right :=
  run_from_zero row23973Orientation.signs 0 box23973_12_gram8_right

def box23973_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram8_right 0 0 1 2 (82049989736769) false).map Grid.toRows)
def box23973_12_gram22_left : Option (Grid 12) := box23973_12_gram22_leftRows.map Grid.ofRows
theorem box23973_12_gram22_left_eq : splitChild? row23973Orientation.signs box23973_12_gram8_right 0 0 1 2 (82049989736769) false = box23973_12_gram22_left := by decide +kernel

def box23973_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram8_right 0 0 1 2 (82049989736769) true).map Grid.toRows)
def box23973_12_gram22_right : Option (Grid 12) := box23973_12_gram22_rightRows.map Grid.ofRows
theorem box23973_12_gram22_right_eq : splitChild? row23973Orientation.signs box23973_12_gram8_right 0 0 1 2 (82049989736769) true = box23973_12_gram22_right := by decide +kernel

def box23973_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_12_gram22_right.bind (run row23973Orientation.signs 10 0xb781324071204253405143215021213032404253))).map Grid.toRows)
def box23973_12_gram28_run0 : Option (Grid 12) := box23973_12_gram28_run0Rows.map Grid.ofRows
theorem box23973_12_gram28_run0_eq : (box23973_12_gram22_right.bind (run row23973Orientation.signs 10 0xb781324071204253405143215021213032404253)) = box23973_12_gram28_run0 := by decide +kernel

theorem box23973_12_gram28_run : box23973_12_gram22_right.bind (run row23973Orientation.signs 10 0xb781324071204253405143215021213032404253) = box23973_12_gram28_run0 :=
  box23973_12_gram28_run0_eq

def box23973_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram28_run0 0 0 0 7 (196068057617179) false).map Grid.toRows)
def box23973_12_gram28_left : Option (Grid 12) := box23973_12_gram28_leftRows.map Grid.ofRows
theorem box23973_12_gram28_left_eq : splitChild? row23973Orientation.signs box23973_12_gram28_run0 0 0 0 7 (196068057617179) false = box23973_12_gram28_left := by decide +kernel

def box23973_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_12_gram28_run0 0 0 0 7 (196068057617179) true).map Grid.toRows)
def box23973_12_gram28_right : Option (Grid 12) := box23973_12_gram28_rightRows.map Grid.ofRows
theorem box23973_12_gram28_right_eq : splitChild? row23973Orientation.signs box23973_12_gram28_run0 0 0 0 7 (196068057617179) true = box23973_12_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
