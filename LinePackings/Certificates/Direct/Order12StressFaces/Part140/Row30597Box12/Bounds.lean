module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30597 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30597_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30597Pattern row30597Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30597_12_start : Option (Grid 12) := box30597_12_startRows.map Grid.ofRows
theorem box30597_12_start_eq : (some (angleStart row30597Pattern row30597Cuts (208221114021707, 208590549928640))) = box30597_12_start := by decide +kernel

def box30597_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b7a2b062))).map Grid.toRows)
def box30597_12_gram0_run0 : Option (Grid 12) := box30597_12_gram0_run0Rows.map Grid.ofRows
theorem box30597_12_gram0_run0_eq : (box30597_12_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b7a2b062)) = box30597_12_gram0_run0 := by decide +kernel

theorem box30597_12_gram0_run : box30597_12_start.bind (run row30597Orientation.signs 6 0xa675a1752175a7b2b7a2b062) = box30597_12_gram0_run0 :=
  box30597_12_gram0_run0_eq

def box30597_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram0_run0 0 0 1 10 (142085459440406) false).map Grid.toRows)
def box30597_12_gram0_left : Option (Grid 12) := box30597_12_gram0_leftRows.map Grid.ofRows
theorem box30597_12_gram0_left_eq : splitChild? row30597Orientation.signs box30597_12_gram0_run0 0 0 1 10 (142085459440406) false = box30597_12_gram0_left := by decide +kernel

def box30597_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram0_run0 0 0 1 10 (142085459440406) true).map Grid.toRows)
def box30597_12_gram0_right : Option (Grid 12) := box30597_12_gram0_rightRows.map Grid.ofRows
theorem box30597_12_gram0_right_eq : splitChild? row30597Orientation.signs box30597_12_gram0_run0 0 0 1 10 (142085459440406) true = box30597_12_gram0_right := by decide +kernel

def box30597_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram0_left.bind (run row30597Orientation.signs 3 0xb1a571a521a5))).map Grid.toRows)
def box30597_12_gram1_run0 : Option (Grid 12) := box30597_12_gram1_run0Rows.map Grid.ofRows
theorem box30597_12_gram1_run0_eq : (box30597_12_gram0_left.bind (run row30597Orientation.signs 3 0xb1a571a521a5)) = box30597_12_gram1_run0 := by decide +kernel

theorem box30597_12_gram1_run : box30597_12_gram0_left.bind (run row30597Orientation.signs 3 0xb1a571a521a5) = box30597_12_gram1_run0 :=
  box30597_12_gram1_run0_eq

def box30597_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram1_run0 0 0 1 2 (116258088482641) false).map Grid.toRows)
def box30597_12_gram1_left : Option (Grid 12) := box30597_12_gram1_leftRows.map Grid.ofRows
theorem box30597_12_gram1_left_eq : splitChild? row30597Orientation.signs box30597_12_gram1_run0 0 0 1 2 (116258088482641) false = box30597_12_gram1_left := by decide +kernel

def box30597_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram1_run0 0 0 1 2 (116258088482641) true).map Grid.toRows)
def box30597_12_gram1_right : Option (Grid 12) := box30597_12_gram1_rightRows.map Grid.ofRows
theorem box30597_12_gram1_right_eq : splitChild? row30597Orientation.signs box30597_12_gram1_run0 0 0 1 2 (116258088482641) true = box30597_12_gram1_right := by decide +kernel

def box30597_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram1_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_12_gram3_run0 : Option (Grid 12) := box30597_12_gram3_run0Rows.map Grid.ofRows
theorem box30597_12_gram3_run0_eq : (box30597_12_gram1_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_12_gram3_run0 := by decide +kernel

theorem box30597_12_gram3_run : box30597_12_gram1_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_12_gram3_run0 :=
  box30597_12_gram3_run0_eq

def box30597_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram3_run0 0 0 1 10 (108832914196289) false).map Grid.toRows)
def box30597_12_gram3_left : Option (Grid 12) := box30597_12_gram3_leftRows.map Grid.ofRows
theorem box30597_12_gram3_left_eq : splitChild? row30597Orientation.signs box30597_12_gram3_run0 0 0 1 10 (108832914196289) false = box30597_12_gram3_left := by decide +kernel

def box30597_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram3_run0 0 0 1 10 (108832914196289) true).map Grid.toRows)
def box30597_12_gram3_right : Option (Grid 12) := box30597_12_gram3_rightRows.map Grid.ofRows
theorem box30597_12_gram3_right_eq : splitChild? row30597Orientation.signs box30597_12_gram3_run0 0 0 1 10 (108832914196289) true = box30597_12_gram3_right := by decide +kernel

def box30597_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram0_right.bind (run row30597Orientation.signs 1 0x81a5))).map Grid.toRows)
def box30597_12_gram38_run0 : Option (Grid 12) := box30597_12_gram38_run0Rows.map Grid.ofRows
theorem box30597_12_gram38_run0_eq : (box30597_12_gram0_right.bind (run row30597Orientation.signs 1 0x81a5)) = box30597_12_gram38_run0 := by decide +kernel

theorem box30597_12_gram38_run : box30597_12_gram0_right.bind (run row30597Orientation.signs 1 0x81a5) = box30597_12_gram38_run0 :=
  box30597_12_gram38_run0_eq

def box30597_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram38_run0 0 0 1 2 (112531539799783) false).map Grid.toRows)
def box30597_12_gram38_left : Option (Grid 12) := box30597_12_gram38_leftRows.map Grid.ofRows
theorem box30597_12_gram38_left_eq : splitChild? row30597Orientation.signs box30597_12_gram38_run0 0 0 1 2 (112531539799783) false = box30597_12_gram38_left := by decide +kernel

def box30597_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram38_run0 0 0 1 2 (112531539799783) true).map Grid.toRows)
def box30597_12_gram38_right : Option (Grid 12) := box30597_12_gram38_rightRows.map Grid.ofRows
theorem box30597_12_gram38_right_eq : splitChild? row30597Orientation.signs box30597_12_gram38_run0 0 0 1 2 (112531539799783) true = box30597_12_gram38_right := by decide +kernel

def box30597_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram38_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_12_gram46_run0 : Option (Grid 12) := box30597_12_gram46_run0Rows.map Grid.ofRows
theorem box30597_12_gram46_run0_eq : (box30597_12_gram38_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_12_gram46_run0 := by decide +kernel

theorem box30597_12_gram46_run : box30597_12_gram38_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_12_gram46_run0 :=
  box30597_12_gram46_run0_eq

def box30597_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram46_run0 0 0 1 10 (175338004684523) false).map Grid.toRows)
def box30597_12_gram46_left : Option (Grid 12) := box30597_12_gram46_leftRows.map Grid.ofRows
theorem box30597_12_gram46_left_eq : splitChild? row30597Orientation.signs box30597_12_gram46_run0 0 0 1 10 (175338004684523) false = box30597_12_gram46_left := by decide +kernel

def box30597_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram46_run0 0 0 1 10 (175338004684523) true).map Grid.toRows)
def box30597_12_gram46_right : Option (Grid 12) := box30597_12_gram46_rightRows.map Grid.ofRows
theorem box30597_12_gram46_right_eq : splitChild? row30597Orientation.signs box30597_12_gram46_run0 0 0 1 10 (175338004684523) true = box30597_12_gram46_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
