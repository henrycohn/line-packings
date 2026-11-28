module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box29424_12_start : Option (Grid 12) := box29424_12_startRows.map Grid.ofRows
theorem box29424_12_start_eq : (some (angleStart row29424Pattern row29424Cuts (208221114021707, 208590549928640))) = box29424_12_start := by decide +kernel

def box29424_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_start.bind (run row29424Orientation.signs 2 0x71407130))).map Grid.toRows)
def box29424_12_gram0_run0 : Option (Grid 12) := box29424_12_gram0_run0Rows.map Grid.ofRows
theorem box29424_12_gram0_run0_eq : (box29424_12_start.bind (run row29424Orientation.signs 2 0x71407130)) = box29424_12_gram0_run0 := by decide +kernel

theorem box29424_12_gram0_run : box29424_12_start.bind (run row29424Orientation.signs 2 0x71407130) = box29424_12_gram0_run0 :=
  box29424_12_gram0_run0_eq

def box29424_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram0_run0 0 0 0 8 (128825242766977) false).map Grid.toRows)
def box29424_12_gram0_left : Option (Grid 12) := box29424_12_gram0_leftRows.map Grid.ofRows
theorem box29424_12_gram0_left_eq : splitChild? row29424Orientation.signs box29424_12_gram0_run0 0 0 0 8 (128825242766977) false = box29424_12_gram0_left := by decide +kernel

def box29424_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram0_run0 0 0 0 8 (128825242766977) true).map Grid.toRows)
def box29424_12_gram0_right : Option (Grid 12) := box29424_12_gram0_rightRows.map Grid.ofRows
theorem box29424_12_gram0_right_eq : splitChild? row29424Orientation.signs box29424_12_gram0_run0 0 0 0 8 (128825242766977) true = box29424_12_gram0_right := by decide +kernel

theorem box29424_12_gram16_run : box29424_12_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_12_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_12_gram0_right

def box29424_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram0_right 0 0 2 4 (-102775634401216) false).map Grid.toRows)
def box29424_12_gram16_left : Option (Grid 12) := box29424_12_gram16_leftRows.map Grid.ofRows
theorem box29424_12_gram16_left_eq : splitChild? row29424Orientation.signs box29424_12_gram0_right 0 0 2 4 (-102775634401216) false = box29424_12_gram16_left := by decide +kernel

def box29424_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram0_right 0 0 2 4 (-102775634401216) true).map Grid.toRows)
def box29424_12_gram16_right : Option (Grid 12) := box29424_12_gram16_rightRows.map Grid.ofRows
theorem box29424_12_gram16_right_eq : splitChild? row29424Orientation.signs box29424_12_gram0_right 0 0 2 4 (-102775634401216) true = box29424_12_gram16_right := by decide +kernel

def box29424_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram16_left.bind (run row29424Orientation.signs 1 0x3240))).map Grid.toRows)
def box29424_12_gram17_run0 : Option (Grid 12) := box29424_12_gram17_run0Rows.map Grid.ofRows
theorem box29424_12_gram17_run0_eq : (box29424_12_gram16_left.bind (run row29424Orientation.signs 1 0x3240)) = box29424_12_gram17_run0 := by decide +kernel

theorem box29424_12_gram17_run : box29424_12_gram16_left.bind (run row29424Orientation.signs 1 0x3240) = box29424_12_gram17_run0 :=
  box29424_12_gram17_run0_eq

def box29424_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram17_run0 0 0 0 8 (168707896347808) false).map Grid.toRows)
def box29424_12_gram17_left : Option (Grid 12) := box29424_12_gram17_leftRows.map Grid.ofRows
theorem box29424_12_gram17_left_eq : splitChild? row29424Orientation.signs box29424_12_gram17_run0 0 0 0 8 (168707896347808) false = box29424_12_gram17_left := by decide +kernel

def box29424_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram17_run0 0 0 0 8 (168707896347808) true).map Grid.toRows)
def box29424_12_gram17_right : Option (Grid 12) := box29424_12_gram17_rightRows.map Grid.ofRows
theorem box29424_12_gram17_right_eq : splitChild? row29424Orientation.signs box29424_12_gram17_run0 0 0 0 8 (168707896347808) true = box29424_12_gram17_right := by decide +kernel

theorem box29424_12_gram39_run : box29424_12_gram17_right.bind (run row29424Orientation.signs 0 0x0) = box29424_12_gram17_right :=
  run_from_zero row29424Orientation.signs 0 box29424_12_gram17_right

def box29424_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram17_right 0 0 2 4 (-135956630743118) false).map Grid.toRows)
def box29424_12_gram39_left : Option (Grid 12) := box29424_12_gram39_leftRows.map Grid.ofRows
theorem box29424_12_gram39_left_eq : splitChild? row29424Orientation.signs box29424_12_gram17_right 0 0 2 4 (-135956630743118) false = box29424_12_gram39_left := by decide +kernel

def box29424_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram17_right 0 0 2 4 (-135956630743118) true).map Grid.toRows)
def box29424_12_gram39_right : Option (Grid 12) := box29424_12_gram39_rightRows.map Grid.ofRows
theorem box29424_12_gram39_right_eq : splitChild? row29424Orientation.signs box29424_12_gram17_right 0 0 2 4 (-135956630743118) true = box29424_12_gram39_right := by decide +kernel

def box29424_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram39_right.bind (run row29424Orientation.signs 2 0x76426042))).map Grid.toRows)
def box29424_12_gram41_run0 : Option (Grid 12) := box29424_12_gram41_run0Rows.map Grid.ofRows
theorem box29424_12_gram41_run0_eq : (box29424_12_gram39_right.bind (run row29424Orientation.signs 2 0x76426042)) = box29424_12_gram41_run0 := by decide +kernel

theorem box29424_12_gram41_run : box29424_12_gram39_right.bind (run row29424Orientation.signs 2 0x76426042) = box29424_12_gram41_run0 :=
  box29424_12_gram41_run0_eq

def box29424_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram41_run0 0 0 0 8 (188649223138224) false).map Grid.toRows)
def box29424_12_gram41_left : Option (Grid 12) := box29424_12_gram41_leftRows.map Grid.ofRows
theorem box29424_12_gram41_left_eq : splitChild? row29424Orientation.signs box29424_12_gram41_run0 0 0 0 8 (188649223138224) false = box29424_12_gram41_left := by decide +kernel

def box29424_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram41_run0 0 0 0 8 (188649223138224) true).map Grid.toRows)
def box29424_12_gram41_right : Option (Grid 12) := box29424_12_gram41_rightRows.map Grid.ofRows
theorem box29424_12_gram41_right_eq : splitChild? row29424Orientation.signs box29424_12_gram41_run0 0 0 0 8 (188649223138224) true = box29424_12_gram41_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
