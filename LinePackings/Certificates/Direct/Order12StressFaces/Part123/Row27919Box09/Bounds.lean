module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27919_9_start : Option (Grid 12) := box27919_9_startRows.map Grid.ofRows
theorem box27919_9_start_eq : (some (angleStart row27919Pattern row27919Cuts (207112806300908, 207482242207841))) = box27919_9_start := by decide +kernel

def box27919_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_start.bind (run row27919Orientation.signs 2 0x92b5b152))).map Grid.toRows)
def box27919_9_gram0_run0 : Option (Grid 12) := box27919_9_gram0_run0Rows.map Grid.ofRows
theorem box27919_9_gram0_run0_eq : (box27919_9_start.bind (run row27919Orientation.signs 2 0x92b5b152)) = box27919_9_gram0_run0 := by decide +kernel

theorem box27919_9_gram0_run : box27919_9_start.bind (run row27919Orientation.signs 2 0x92b5b152) = box27919_9_gram0_run0 :=
  box27919_9_gram0_run0_eq

def box27919_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram0_run0 0 0 3 7 (115399824534877) false).map Grid.toRows)
def box27919_9_gram0_left : Option (Grid 12) := box27919_9_gram0_leftRows.map Grid.ofRows
theorem box27919_9_gram0_left_eq : splitChild? row27919Orientation.signs box27919_9_gram0_run0 0 0 3 7 (115399824534877) false = box27919_9_gram0_left := by decide +kernel

def box27919_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram0_run0 0 0 3 7 (115399824534877) true).map Grid.toRows)
def box27919_9_gram0_right : Option (Grid 12) := box27919_9_gram0_rightRows.map Grid.ofRows
theorem box27919_9_gram0_right_eq : splitChild? row27919Orientation.signs box27919_9_gram0_run0 0 0 3 7 (115399824534877) true = box27919_9_gram0_right := by decide +kernel

theorem box27919_9_gram1_run : box27919_9_gram0_left.bind (run row27919Orientation.signs 0 0x0) = box27919_9_gram0_left :=
  run_from_zero row27919Orientation.signs 0 box27919_9_gram0_left

def box27919_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram0_left 0 0 1 7 (-114872357371954) false).map Grid.toRows)
def box27919_9_gram1_left : Option (Grid 12) := box27919_9_gram1_leftRows.map Grid.ofRows
theorem box27919_9_gram1_left_eq : splitChild? row27919Orientation.signs box27919_9_gram0_left 0 0 1 7 (-114872357371954) false = box27919_9_gram1_left := by decide +kernel

def box27919_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram0_left 0 0 1 7 (-114872357371954) true).map Grid.toRows)
def box27919_9_gram1_right : Option (Grid 12) := box27919_9_gram1_rightRows.map Grid.ofRows
theorem box27919_9_gram1_right_eq : splitChild? row27919Orientation.signs box27919_9_gram0_left 0 0 1 7 (-114872357371954) true = box27919_9_gram1_right := by decide +kernel

theorem box27919_9_gram19_run : box27919_9_gram1_right.bind (run row27919Orientation.signs 0 0x0) = box27919_9_gram1_right :=
  run_from_zero row27919Orientation.signs 0 box27919_9_gram1_right

def box27919_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram1_right 0 0 3 7 (69358615698395) false).map Grid.toRows)
def box27919_9_gram19_left : Option (Grid 12) := box27919_9_gram19_leftRows.map Grid.ofRows
theorem box27919_9_gram19_left_eq : splitChild? row27919Orientation.signs box27919_9_gram1_right 0 0 3 7 (69358615698395) false = box27919_9_gram19_left := by decide +kernel

def box27919_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram1_right 0 0 3 7 (69358615698395) true).map Grid.toRows)
def box27919_9_gram19_right : Option (Grid 12) := box27919_9_gram19_rightRows.map Grid.ofRows
theorem box27919_9_gram19_right_eq : splitChild? row27919Orientation.signs box27919_9_gram1_right 0 0 3 7 (69358615698395) true = box27919_9_gram19_right := by decide +kernel

theorem box27919_9_gram20_run : box27919_9_gram19_left.bind (run row27919Orientation.signs 0 0x0) = box27919_9_gram19_left :=
  run_from_zero row27919Orientation.signs 0 box27919_9_gram19_left

def box27919_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram19_left 0 0 1 7 (-69094882116934) false).map Grid.toRows)
def box27919_9_gram20_left : Option (Grid 12) := box27919_9_gram20_leftRows.map Grid.ofRows
theorem box27919_9_gram20_left_eq : splitChild? row27919Orientation.signs box27919_9_gram19_left 0 0 1 7 (-69094882116934) false = box27919_9_gram20_left := by decide +kernel

def box27919_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram19_left 0 0 1 7 (-69094882116934) true).map Grid.toRows)
def box27919_9_gram20_right : Option (Grid 12) := box27919_9_gram20_rightRows.map Grid.ofRows
theorem box27919_9_gram20_right_eq : splitChild? row27919Orientation.signs box27919_9_gram19_left 0 0 1 7 (-69094882116934) true = box27919_9_gram20_right := by decide +kernel

def box27919_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram20_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
def box27919_9_gram21_run0 : Option (Grid 12) := box27919_9_gram21_run0Rows.map Grid.ofRows
theorem box27919_9_gram21_run0_eq : (box27919_9_gram20_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_9_gram21_run0 := by decide +kernel

theorem box27919_9_gram21_run : box27919_9_gram20_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_9_gram21_run0 :=
  box27919_9_gram21_run0_eq

def box27919_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram21_run0 0 0 3 7 (46338011280154) false).map Grid.toRows)
def box27919_9_gram21_left : Option (Grid 12) := box27919_9_gram21_leftRows.map Grid.ofRows
theorem box27919_9_gram21_left_eq : splitChild? row27919Orientation.signs box27919_9_gram21_run0 0 0 3 7 (46338011280154) false = box27919_9_gram21_left := by decide +kernel

def box27919_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram21_run0 0 0 3 7 (46338011280154) true).map Grid.toRows)
def box27919_9_gram21_right : Option (Grid 12) := box27919_9_gram21_rightRows.map Grid.ofRows
theorem box27919_9_gram21_right_eq : splitChild? row27919Orientation.signs box27919_9_gram21_run0 0 0 3 7 (46338011280154) true = box27919_9_gram21_right := by decide +kernel

def box27919_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram21_right.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_9_gram45_run0 : Option (Grid 12) := box27919_9_gram45_run0Rows.map Grid.ofRows
theorem box27919_9_gram45_run0_eq : (box27919_9_gram21_right.bind (run row27919Orientation.signs 1 0x9783)) = box27919_9_gram45_run0 := by decide +kernel

theorem box27919_9_gram45_run : box27919_9_gram21_right.bind (run row27919Orientation.signs 1 0x9783) = box27919_9_gram45_run0 :=
  box27919_9_gram45_run0_eq

def box27919_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram45_run0 0 0 1 7 (-91983619744444) false).map Grid.toRows)
def box27919_9_gram45_left : Option (Grid 12) := box27919_9_gram45_leftRows.map Grid.ofRows
theorem box27919_9_gram45_left_eq : splitChild? row27919Orientation.signs box27919_9_gram45_run0 0 0 1 7 (-91983619744444) false = box27919_9_gram45_left := by decide +kernel

def box27919_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram45_run0 0 0 1 7 (-91983619744444) true).map Grid.toRows)
def box27919_9_gram45_right : Option (Grid 12) := box27919_9_gram45_rightRows.map Grid.ofRows
theorem box27919_9_gram45_right_eq : splitChild? row27919Orientation.signs box27919_9_gram45_run0 0 0 1 7 (-91983619744444) true = box27919_9_gram45_right := by decide +kernel

theorem box27919_9_gram85_run : box27919_9_gram19_right.bind (run row27919Orientation.signs 0 0x0) = box27919_9_gram19_right :=
  run_from_zero row27919Orientation.signs 0 box27919_9_gram19_right

def box27919_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram19_right 0 0 1 7 (-69094882116934) false).map Grid.toRows)
def box27919_9_gram85_left : Option (Grid 12) := box27919_9_gram85_leftRows.map Grid.ofRows
theorem box27919_9_gram85_left_eq : splitChild? row27919Orientation.signs box27919_9_gram19_right 0 0 1 7 (-69094882116934) false = box27919_9_gram85_left := by decide +kernel

def box27919_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram19_right 0 0 1 7 (-69094882116934) true).map Grid.toRows)
def box27919_9_gram85_right : Option (Grid 12) := box27919_9_gram85_rightRows.map Grid.ofRows
theorem box27919_9_gram85_right_eq : splitChild? row27919Orientation.signs box27919_9_gram19_right 0 0 1 7 (-69094882116934) true = box27919_9_gram85_right := by decide +kernel

def box27919_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram85_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_9_gram86_run0 : Option (Grid 12) := box27919_9_gram86_run0Rows.map Grid.ofRows
theorem box27919_9_gram86_run0_eq : (box27919_9_gram85_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_9_gram86_run0 := by decide +kernel

theorem box27919_9_gram86_run : box27919_9_gram85_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_9_gram86_run0 :=
  box27919_9_gram86_run0_eq

def box27919_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram86_run0 0 0 3 7 (92379220116636) false).map Grid.toRows)
def box27919_9_gram86_left : Option (Grid 12) := box27919_9_gram86_leftRows.map Grid.ofRows
theorem box27919_9_gram86_left_eq : splitChild? row27919Orientation.signs box27919_9_gram86_run0 0 0 3 7 (92379220116636) false = box27919_9_gram86_left := by decide +kernel

def box27919_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram86_run0 0 0 3 7 (92379220116636) true).map Grid.toRows)
def box27919_9_gram86_right : Option (Grid 12) := box27919_9_gram86_rightRows.map Grid.ofRows
theorem box27919_9_gram86_right_eq : splitChild? row27919Orientation.signs box27919_9_gram86_run0 0 0 3 7 (92379220116636) true = box27919_9_gram86_right := by decide +kernel

def box27919_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram86_left.bind (run row27919Orientation.signs 1 0xb095))).map Grid.toRows)
def box27919_9_gram87_run0 : Option (Grid 12) := box27919_9_gram87_run0Rows.map Grid.ofRows
theorem box27919_9_gram87_run0_eq : (box27919_9_gram86_left.bind (run row27919Orientation.signs 1 0xb095)) = box27919_9_gram87_run0 := by decide +kernel

theorem box27919_9_gram87_run : box27919_9_gram86_left.bind (run row27919Orientation.signs 1 0xb095) = box27919_9_gram87_run0 :=
  box27919_9_gram87_run0_eq

def box27919_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram87_run0 0 0 1 7 (-91983619744444) false).map Grid.toRows)
def box27919_9_gram87_left : Option (Grid 12) := box27919_9_gram87_leftRows.map Grid.ofRows
theorem box27919_9_gram87_left_eq : splitChild? row27919Orientation.signs box27919_9_gram87_run0 0 0 1 7 (-91983619744444) false = box27919_9_gram87_left := by decide +kernel

def box27919_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram87_run0 0 0 1 7 (-91983619744444) true).map Grid.toRows)
def box27919_9_gram87_right : Option (Grid 12) := box27919_9_gram87_rightRows.map Grid.ofRows
theorem box27919_9_gram87_right_eq : splitChild? row27919Orientation.signs box27919_9_gram87_run0 0 0 1 7 (-91983619744444) true = box27919_9_gram87_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
