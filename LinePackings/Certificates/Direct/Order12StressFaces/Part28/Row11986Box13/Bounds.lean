module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11986_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box11986_13_start : Option (Grid 12) := box11986_13_startRows.map Grid.ofRows
theorem box11986_13_start_eq : (some (angleStart row11986Pattern row11986Cuts (208590549928640, 208959985835573))) = box11986_13_start := by decide +kernel

def box11986_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_start.bind (run row11986Orientation.signs 9 0x213032705187a385a08551737053b0724031))).map Grid.toRows)
def box11986_13_gram0_run0 : Option (Grid 12) := box11986_13_gram0_run0Rows.map Grid.ofRows
theorem box11986_13_gram0_run0_eq : (box11986_13_start.bind (run row11986Orientation.signs 9 0x213032705187a385a08551737053b0724031)) = box11986_13_gram0_run0 := by decide +kernel

theorem box11986_13_gram0_run : box11986_13_start.bind (run row11986Orientation.signs 9 0x213032705187a385a08551737053b0724031) = box11986_13_gram0_run0 :=
  box11986_13_gram0_run0_eq

def box11986_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram0_run0 0 0 0 10 (66184210180160) false).map Grid.toRows)
def box11986_13_gram0_left : Option (Grid 12) := box11986_13_gram0_leftRows.map Grid.ofRows
theorem box11986_13_gram0_left_eq : splitChild? row11986Orientation.signs box11986_13_gram0_run0 0 0 0 10 (66184210180160) false = box11986_13_gram0_left := by decide +kernel

def box11986_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram0_run0 0 0 0 10 (66184210180160) true).map Grid.toRows)
def box11986_13_gram0_right : Option (Grid 12) := box11986_13_gram0_rightRows.map Grid.ofRows
theorem box11986_13_gram0_right_eq : splitChild? row11986Orientation.signs box11986_13_gram0_run0 0 0 0 10 (66184210180160) true = box11986_13_gram0_right := by decide +kernel

theorem box11986_13_gram12_run : box11986_13_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_13_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_13_gram0_right

def box11986_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram0_right 0 0 0 5 (102846037786103) false).map Grid.toRows)
def box11986_13_gram12_left : Option (Grid 12) := box11986_13_gram12_leftRows.map Grid.ofRows
theorem box11986_13_gram12_left_eq : splitChild? row11986Orientation.signs box11986_13_gram0_right 0 0 0 5 (102846037786103) false = box11986_13_gram12_left := by decide +kernel

def box11986_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram0_right 0 0 0 5 (102846037786103) true).map Grid.toRows)
def box11986_13_gram12_right : Option (Grid 12) := box11986_13_gram12_rightRows.map Grid.ofRows
theorem box11986_13_gram12_right_eq : splitChild? row11986Orientation.signs box11986_13_gram0_right 0 0 0 5 (102846037786103) true = box11986_13_gram12_right := by decide +kernel

def box11986_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram12_right.bind (run row11986Orientation.signs 2 0x81707053))).map Grid.toRows)
def box11986_13_gram26_run0 : Option (Grid 12) := box11986_13_gram26_run0Rows.map Grid.ofRows
theorem box11986_13_gram26_run0_eq : (box11986_13_gram12_right.bind (run row11986Orientation.signs 2 0x81707053)) = box11986_13_gram26_run0 := by decide +kernel

theorem box11986_13_gram26_run : box11986_13_gram12_right.bind (run row11986Orientation.signs 2 0x81707053) = box11986_13_gram26_run0 :=
  box11986_13_gram26_run0_eq

def box11986_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram26_run0 0 0 0 10 (137572098007866) false).map Grid.toRows)
def box11986_13_gram26_left : Option (Grid 12) := box11986_13_gram26_leftRows.map Grid.ofRows
theorem box11986_13_gram26_left_eq : splitChild? row11986Orientation.signs box11986_13_gram26_run0 0 0 0 10 (137572098007866) false = box11986_13_gram26_left := by decide +kernel

def box11986_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram26_run0 0 0 0 10 (137572098007866) true).map Grid.toRows)
def box11986_13_gram26_right : Option (Grid 12) := box11986_13_gram26_rightRows.map Grid.ofRows
theorem box11986_13_gram26_right_eq : splitChild? row11986Orientation.signs box11986_13_gram26_run0 0 0 0 10 (137572098007866) true = box11986_13_gram26_right := by decide +kernel

theorem box11986_13_gram27_run : box11986_13_gram26_left.bind (run row11986Orientation.signs 0 0x0) = box11986_13_gram26_left :=
  run_from_zero row11986Orientation.signs 0 box11986_13_gram26_left

def box11986_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram26_left 0 0 0 10 (101878154094013) false).map Grid.toRows)
def box11986_13_gram27_left : Option (Grid 12) := box11986_13_gram27_leftRows.map Grid.ofRows
theorem box11986_13_gram27_left_eq : splitChild? row11986Orientation.signs box11986_13_gram26_left 0 0 0 10 (101878154094013) false = box11986_13_gram27_left := by decide +kernel

def box11986_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram26_left 0 0 0 10 (101878154094013) true).map Grid.toRows)
def box11986_13_gram27_right : Option (Grid 12) := box11986_13_gram27_rightRows.map Grid.ofRows
theorem box11986_13_gram27_right_eq : splitChild? row11986Orientation.signs box11986_13_gram26_left 0 0 0 10 (101878154094013) true = box11986_13_gram27_right := by decide +kernel

def box11986_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_13_gram27_right.bind (run row11986Orientation.signs 2 0xa130a310))).map Grid.toRows)
def box11986_13_gram37_run0 : Option (Grid 12) := box11986_13_gram37_run0Rows.map Grid.ofRows
theorem box11986_13_gram37_run0_eq : (box11986_13_gram27_right.bind (run row11986Orientation.signs 2 0xa130a310)) = box11986_13_gram37_run0 := by decide +kernel

theorem box11986_13_gram37_run : box11986_13_gram27_right.bind (run row11986Orientation.signs 2 0xa130a310) = box11986_13_gram37_run0 :=
  box11986_13_gram37_run0_eq

def box11986_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram37_run0 0 0 0 5 (134900270631387) false).map Grid.toRows)
def box11986_13_gram37_left : Option (Grid 12) := box11986_13_gram37_leftRows.map Grid.ofRows
theorem box11986_13_gram37_left_eq : splitChild? row11986Orientation.signs box11986_13_gram37_run0 0 0 0 5 (134900270631387) false = box11986_13_gram37_left := by decide +kernel

def box11986_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram37_run0 0 0 0 5 (134900270631387) true).map Grid.toRows)
def box11986_13_gram37_right : Option (Grid 12) := box11986_13_gram37_rightRows.map Grid.ofRows
theorem box11986_13_gram37_right_eq : splitChild? row11986Orientation.signs box11986_13_gram37_run0 0 0 0 5 (134900270631387) true = box11986_13_gram37_right := by decide +kernel

theorem box11986_13_gram38_run : box11986_13_gram37_left.bind (run row11986Orientation.signs 0 0x0) = box11986_13_gram37_left :=
  run_from_zero row11986Orientation.signs 0 box11986_13_gram37_left

def box11986_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram37_left 0 0 0 10 (119725126050939) false).map Grid.toRows)
def box11986_13_gram38_left : Option (Grid 12) := box11986_13_gram38_leftRows.map Grid.ofRows
theorem box11986_13_gram38_left_eq : splitChild? row11986Orientation.signs box11986_13_gram37_left 0 0 0 10 (119725126050939) false = box11986_13_gram38_left := by decide +kernel

def box11986_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_13_gram37_left 0 0 0 10 (119725126050939) true).map Grid.toRows)
def box11986_13_gram38_right : Option (Grid 12) := box11986_13_gram38_rightRows.map Grid.ofRows
theorem box11986_13_gram38_right_eq : splitChild? row11986Orientation.signs box11986_13_gram37_left 0 0 0 10 (119725126050939) true = box11986_13_gram38_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
