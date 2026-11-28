module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box30493_3_start : Option (Grid 12) := box30493_3_startRows.map Grid.ofRows
theorem box30493_3_start_eq : (some (angleStart row30493Pattern row30493Cuts (204896190859312, 205265626766245))) = box30493_3_start := by decide +kernel

def box30493_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_3_gram0_run0 : Option (Grid 12) := box30493_3_gram0_run0Rows.map Grid.ofRows
theorem box30493_3_gram0_run0_eq : (box30493_3_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_3_gram0_run0 := by decide +kernel

theorem box30493_3_gram0_run : box30493_3_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_3_gram0_run0 :=
  box30493_3_gram0_run0_eq

def box30493_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram0_run0 0 0 2 3 (111046945961443) false).map Grid.toRows)
def box30493_3_gram0_left : Option (Grid 12) := box30493_3_gram0_leftRows.map Grid.ofRows
theorem box30493_3_gram0_left_eq : splitChild? row30493Orientation.signs box30493_3_gram0_run0 0 0 2 3 (111046945961443) false = box30493_3_gram0_left := by decide +kernel

def box30493_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram0_run0 0 0 2 3 (111046945961443) true).map Grid.toRows)
def box30493_3_gram0_right : Option (Grid 12) := box30493_3_gram0_rightRows.map Grid.ofRows
theorem box30493_3_gram0_right_eq : splitChild? row30493Orientation.signs box30493_3_gram0_run0 0 0 2 3 (111046945961443) true = box30493_3_gram0_right := by decide +kernel

theorem box30493_3_gram1_run : box30493_3_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram0_left

def box30493_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram0_left 0 0 3 5 (-111046945961444) false).map Grid.toRows)
def box30493_3_gram1_left : Option (Grid 12) := box30493_3_gram1_leftRows.map Grid.ofRows
theorem box30493_3_gram1_left_eq : splitChild? row30493Orientation.signs box30493_3_gram0_left 0 0 3 5 (-111046945961444) false = box30493_3_gram1_left := by decide +kernel

def box30493_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram0_left 0 0 3 5 (-111046945961444) true).map Grid.toRows)
def box30493_3_gram1_right : Option (Grid 12) := box30493_3_gram1_rightRows.map Grid.ofRows
theorem box30493_3_gram1_right_eq : splitChild? row30493Orientation.signs box30493_3_gram0_left 0 0 3 5 (-111046945961444) true = box30493_3_gram1_right := by decide +kernel

theorem box30493_3_gram29_run : box30493_3_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram1_right

def box30493_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram1_right 0 0 3 5 (-63937605559043) false).map Grid.toRows)
def box30493_3_gram29_left : Option (Grid 12) := box30493_3_gram29_leftRows.map Grid.ofRows
theorem box30493_3_gram29_left_eq : splitChild? row30493Orientation.signs box30493_3_gram1_right 0 0 3 5 (-63937605559043) false = box30493_3_gram29_left := by decide +kernel

def box30493_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram1_right 0 0 3 5 (-63937605559043) true).map Grid.toRows)
def box30493_3_gram29_right : Option (Grid 12) := box30493_3_gram29_rightRows.map Grid.ofRows
theorem box30493_3_gram29_right_eq : splitChild? row30493Orientation.signs box30493_3_gram1_right 0 0 3 5 (-63937605559043) true = box30493_3_gram29_right := by decide +kernel

theorem box30493_3_gram30_run : box30493_3_gram29_left.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram29_left :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram29_left

def box30493_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram29_left 0 0 2 3 (63937605559042) false).map Grid.toRows)
def box30493_3_gram30_left : Option (Grid 12) := box30493_3_gram30_leftRows.map Grid.ofRows
theorem box30493_3_gram30_left_eq : splitChild? row30493Orientation.signs box30493_3_gram29_left 0 0 2 3 (63937605559042) false = box30493_3_gram30_left := by decide +kernel

def box30493_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram29_left 0 0 2 3 (63937605559042) true).map Grid.toRows)
def box30493_3_gram30_right : Option (Grid 12) := box30493_3_gram30_rightRows.map Grid.ofRows
theorem box30493_3_gram30_right_eq : splitChild? row30493Orientation.signs box30493_3_gram29_left 0 0 2 3 (63937605559042) true = box30493_3_gram30_right := by decide +kernel

def box30493_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram30_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
def box30493_3_gram36_run0 : Option (Grid 12) := box30493_3_gram36_run0Rows.map Grid.ofRows
theorem box30493_3_gram36_run0_eq : (box30493_3_gram30_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_3_gram36_run0 := by decide +kernel

theorem box30493_3_gram36_run : box30493_3_gram30_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_3_gram36_run0 :=
  box30493_3_gram36_run0_eq

def box30493_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram36_run0 0 0 2 3 (87492275760242) false).map Grid.toRows)
def box30493_3_gram36_left : Option (Grid 12) := box30493_3_gram36_leftRows.map Grid.ofRows
theorem box30493_3_gram36_left_eq : splitChild? row30493Orientation.signs box30493_3_gram36_run0 0 0 2 3 (87492275760242) false = box30493_3_gram36_left := by decide +kernel

def box30493_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram36_run0 0 0 2 3 (87492275760242) true).map Grid.toRows)
def box30493_3_gram36_right : Option (Grid 12) := box30493_3_gram36_rightRows.map Grid.ofRows
theorem box30493_3_gram36_right_eq : splitChild? row30493Orientation.signs box30493_3_gram36_run0 0 0 2 3 (87492275760242) true = box30493_3_gram36_right := by decide +kernel

def box30493_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram29_right.bind (run row30493Orientation.signs 1 0xb375))).map Grid.toRows)
def box30493_3_gram85_run0 : Option (Grid 12) := box30493_3_gram85_run0Rows.map Grid.ofRows
theorem box30493_3_gram85_run0_eq : (box30493_3_gram29_right.bind (run row30493Orientation.signs 1 0xb375)) = box30493_3_gram85_run0 := by decide +kernel

theorem box30493_3_gram85_run : box30493_3_gram29_right.bind (run row30493Orientation.signs 1 0xb375) = box30493_3_gram85_run0 :=
  box30493_3_gram85_run0_eq

def box30493_3_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram85_run0 0 0 2 3 (63937605559042) false).map Grid.toRows)
def box30493_3_gram85_left : Option (Grid 12) := box30493_3_gram85_leftRows.map Grid.ofRows
theorem box30493_3_gram85_left_eq : splitChild? row30493Orientation.signs box30493_3_gram85_run0 0 0 2 3 (63937605559042) false = box30493_3_gram85_left := by decide +kernel

def box30493_3_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram85_run0 0 0 2 3 (63937605559042) true).map Grid.toRows)
def box30493_3_gram85_right : Option (Grid 12) := box30493_3_gram85_rightRows.map Grid.ofRows
theorem box30493_3_gram85_right_eq : splitChild? row30493Orientation.signs box30493_3_gram85_run0 0 0 2 3 (63937605559042) true = box30493_3_gram85_right := by decide +kernel

def box30493_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram85_right.bind (run row30493Orientation.signs 2 0x50737032))).map Grid.toRows)
def box30493_3_gram87_run0 : Option (Grid 12) := box30493_3_gram87_run0Rows.map Grid.ofRows
theorem box30493_3_gram87_run0_eq : (box30493_3_gram85_right.bind (run row30493Orientation.signs 2 0x50737032)) = box30493_3_gram87_run0 := by decide +kernel

theorem box30493_3_gram87_run : box30493_3_gram85_right.bind (run row30493Orientation.signs 2 0x50737032) = box30493_3_gram87_run0 :=
  box30493_3_gram87_run0_eq

def box30493_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram87_run0 0 0 2 3 (87492275760242) false).map Grid.toRows)
def box30493_3_gram87_left : Option (Grid 12) := box30493_3_gram87_leftRows.map Grid.ofRows
theorem box30493_3_gram87_left_eq : splitChild? row30493Orientation.signs box30493_3_gram87_run0 0 0 2 3 (87492275760242) false = box30493_3_gram87_left := by decide +kernel

def box30493_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram87_run0 0 0 2 3 (87492275760242) true).map Grid.toRows)
def box30493_3_gram87_right : Option (Grid 12) := box30493_3_gram87_rightRows.map Grid.ofRows
theorem box30493_3_gram87_right_eq : splitChild? row30493Orientation.signs box30493_3_gram87_run0 0 0 2 3 (87492275760242) true = box30493_3_gram87_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
