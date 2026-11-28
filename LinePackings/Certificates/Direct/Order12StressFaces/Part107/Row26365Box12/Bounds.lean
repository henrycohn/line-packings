module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26365_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box26365_12_start : Option (Grid 12) := box26365_12_startRows.map Grid.ofRows
theorem box26365_12_start_eq : (some (angleStart row26365Pattern row26365Cuts (208221114021707, 208590549928640))) = box26365_12_start := by decide +kernel

def box26365_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_start.bind (run row26365Orientation.signs 10 0xa1656543a39454939043b3826081526180618531))).map Grid.toRows)
def box26365_12_gram0_run0 : Option (Grid 12) := box26365_12_gram0_run0Rows.map Grid.ofRows
theorem box26365_12_gram0_run0_eq : (box26365_12_start.bind (run row26365Orientation.signs 10 0xa1656543a39454939043b3826081526180618531)) = box26365_12_gram0_run0 := by decide +kernel

theorem box26365_12_gram0_run : box26365_12_start.bind (run row26365Orientation.signs 10 0xa1656543a39454939043b3826081526180618531) = box26365_12_gram0_run0 :=
  box26365_12_gram0_run0_eq

def box26365_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram0_run0 0 0 2 9 (-117589355706549) false).map Grid.toRows)
def box26365_12_gram0_left : Option (Grid 12) := box26365_12_gram0_leftRows.map Grid.ofRows
theorem box26365_12_gram0_left_eq : splitChild? row26365Orientation.signs box26365_12_gram0_run0 0 0 2 9 (-117589355706549) false = box26365_12_gram0_left := by decide +kernel

def box26365_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram0_run0 0 0 2 9 (-117589355706549) true).map Grid.toRows)
def box26365_12_gram0_right : Option (Grid 12) := box26365_12_gram0_rightRows.map Grid.ofRows
theorem box26365_12_gram0_right_eq : splitChild? row26365Orientation.signs box26365_12_gram0_run0 0 0 2 9 (-117589355706549) true = box26365_12_gram0_right := by decide +kernel

theorem box26365_12_gram1_run : box26365_12_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram0_left

def box26365_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram0_left 0 0 2 4 (-107426094821647) false).map Grid.toRows)
def box26365_12_gram1_left : Option (Grid 12) := box26365_12_gram1_leftRows.map Grid.ofRows
theorem box26365_12_gram1_left_eq : splitChild? row26365Orientation.signs box26365_12_gram0_left 0 0 2 4 (-107426094821647) false = box26365_12_gram1_left := by decide +kernel

def box26365_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram0_left 0 0 2 4 (-107426094821647) true).map Grid.toRows)
def box26365_12_gram1_right : Option (Grid 12) := box26365_12_gram1_rightRows.map Grid.ofRows
theorem box26365_12_gram1_right_eq : splitChild? row26365Orientation.signs box26365_12_gram0_left 0 0 2 4 (-107426094821647) true = box26365_12_gram1_right := by decide +kernel

def box26365_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram1_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26365_12_gram2_run0 : Option (Grid 12) := box26365_12_gram2_run0Rows.map Grid.ofRows
theorem box26365_12_gram2_run0_eq : (box26365_12_gram1_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_12_gram2_run0 := by decide +kernel

theorem box26365_12_gram2_run : box26365_12_gram1_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_12_gram2_run0 :=
  box26365_12_gram2_run0_eq

def box26365_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram2_run0 0 0 2 9 (-163089952817595) false).map Grid.toRows)
def box26365_12_gram2_left : Option (Grid 12) := box26365_12_gram2_leftRows.map Grid.ofRows
theorem box26365_12_gram2_left_eq : splitChild? row26365Orientation.signs box26365_12_gram2_run0 0 0 2 9 (-163089952817595) false = box26365_12_gram2_left := by decide +kernel

def box26365_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram2_run0 0 0 2 9 (-163089952817595) true).map Grid.toRows)
def box26365_12_gram2_right : Option (Grid 12) := box26365_12_gram2_rightRows.map Grid.ofRows
theorem box26365_12_gram2_right_eq : splitChild? row26365Orientation.signs box26365_12_gram2_run0 0 0 2 9 (-163089952817595) true = box26365_12_gram2_right := by decide +kernel

theorem box26365_12_gram3_run : box26365_12_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram2_left

def box26365_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram2_left 0 0 2 4 (-138878619312544) false).map Grid.toRows)
def box26365_12_gram3_left : Option (Grid 12) := box26365_12_gram3_leftRows.map Grid.ofRows
theorem box26365_12_gram3_left_eq : splitChild? row26365Orientation.signs box26365_12_gram2_left 0 0 2 4 (-138878619312544) false = box26365_12_gram3_left := by decide +kernel

def box26365_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram2_left 0 0 2 4 (-138878619312544) true).map Grid.toRows)
def box26365_12_gram3_right : Option (Grid 12) := box26365_12_gram3_rightRows.map Grid.ofRows
theorem box26365_12_gram3_right_eq : splitChild? row26365Orientation.signs box26365_12_gram2_left 0 0 2 4 (-138878619312544) true = box26365_12_gram3_right := by decide +kernel

theorem box26365_12_gram5_run : box26365_12_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram3_right

def box26365_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram3_right 0 0 2 9 (-185840251373118) false).map Grid.toRows)
def box26365_12_gram5_left : Option (Grid 12) := box26365_12_gram5_leftRows.map Grid.ofRows
theorem box26365_12_gram5_left_eq : splitChild? row26365Orientation.signs box26365_12_gram3_right 0 0 2 9 (-185840251373118) false = box26365_12_gram5_left := by decide +kernel

def box26365_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram3_right 0 0 2 9 (-185840251373118) true).map Grid.toRows)
def box26365_12_gram5_right : Option (Grid 12) := box26365_12_gram5_rightRows.map Grid.ofRows
theorem box26365_12_gram5_right_eq : splitChild? row26365Orientation.signs box26365_12_gram3_right 0 0 2 9 (-185840251373118) true = box26365_12_gram5_right := by decide +kernel

theorem box26365_12_gram23_run : box26365_12_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram5_right

def box26365_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram5_right 0 0 2 4 (-123152357067096) false).map Grid.toRows)
def box26365_12_gram23_left : Option (Grid 12) := box26365_12_gram23_leftRows.map Grid.ofRows
theorem box26365_12_gram23_left_eq : splitChild? row26365Orientation.signs box26365_12_gram5_right 0 0 2 4 (-123152357067096) false = box26365_12_gram23_left := by decide +kernel

def box26365_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram5_right 0 0 2 4 (-123152357067096) true).map Grid.toRows)
def box26365_12_gram23_right : Option (Grid 12) := box26365_12_gram23_rightRows.map Grid.ofRows
theorem box26365_12_gram23_right_eq : splitChild? row26365Orientation.signs box26365_12_gram5_right 0 0 2 4 (-123152357067096) true = box26365_12_gram23_right := by decide +kernel

theorem box26365_12_gram52_run : box26365_12_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram2_right

def box26365_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram2_right 0 0 2 4 (-138878619312544) false).map Grid.toRows)
def box26365_12_gram52_left : Option (Grid 12) := box26365_12_gram52_leftRows.map Grid.ofRows
theorem box26365_12_gram52_left_eq : splitChild? row26365Orientation.signs box26365_12_gram2_right 0 0 2 4 (-138878619312544) false = box26365_12_gram52_left := by decide +kernel

def box26365_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram2_right 0 0 2 4 (-138878619312544) true).map Grid.toRows)
def box26365_12_gram52_right : Option (Grid 12) := box26365_12_gram52_rightRows.map Grid.ofRows
theorem box26365_12_gram52_right_eq : splitChild? row26365Orientation.signs box26365_12_gram2_right 0 0 2 4 (-138878619312544) true = box26365_12_gram52_right := by decide +kernel

theorem box26365_12_gram54_run : box26365_12_gram52_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram52_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram52_right

def box26365_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram52_right 0 0 2 9 (-140339654262072) false).map Grid.toRows)
def box26365_12_gram54_left : Option (Grid 12) := box26365_12_gram54_leftRows.map Grid.ofRows
theorem box26365_12_gram54_left_eq : splitChild? row26365Orientation.signs box26365_12_gram52_right 0 0 2 9 (-140339654262072) false = box26365_12_gram54_left := by decide +kernel

def box26365_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram52_right 0 0 2 9 (-140339654262072) true).map Grid.toRows)
def box26365_12_gram54_right : Option (Grid 12) := box26365_12_gram54_rightRows.map Grid.ofRows
theorem box26365_12_gram54_right_eq : splitChild? row26365Orientation.signs box26365_12_gram52_right 0 0 2 9 (-140339654262072) true = box26365_12_gram54_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
