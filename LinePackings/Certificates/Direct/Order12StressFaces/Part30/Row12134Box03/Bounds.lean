module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box12134_3_start : Option (Grid 12) := box12134_3_startRows.map Grid.ofRows
theorem box12134_3_start_eq : (some (angleStart row12134Pattern row12134Cuts (204896190859312, 205265626766245))) = box12134_3_start := by decide +kernel

def box12134_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_start.bind (run row12134Orientation.signs 10 0x213032102130321095b896b586b5b76565b22130))).map Grid.toRows)
def box12134_3_gram0_run0 : Option (Grid 12) := box12134_3_gram0_run0Rows.map Grid.ofRows
theorem box12134_3_gram0_run0_eq : (box12134_3_start.bind (run row12134Orientation.signs 10 0x213032102130321095b896b586b5b76565b22130)) = box12134_3_gram0_run0 := by decide +kernel

theorem box12134_3_gram0_run : box12134_3_start.bind (run row12134Orientation.signs 10 0x213032102130321095b896b586b5b76565b22130) = box12134_3_gram0_run0 :=
  box12134_3_gram0_run0_eq

def box12134_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram0_run0 0 0 3 9 (111046945961443) false).map Grid.toRows)
def box12134_3_gram0_left : Option (Grid 12) := box12134_3_gram0_leftRows.map Grid.ofRows
theorem box12134_3_gram0_left_eq : splitChild? row12134Orientation.signs box12134_3_gram0_run0 0 0 3 9 (111046945961443) false = box12134_3_gram0_left := by decide +kernel

def box12134_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram0_run0 0 0 3 9 (111046945961443) true).map Grid.toRows)
def box12134_3_gram0_right : Option (Grid 12) := box12134_3_gram0_rightRows.map Grid.ofRows
theorem box12134_3_gram0_right_eq : splitChild? row12134Orientation.signs box12134_3_gram0_run0 0 0 3 9 (111046945961443) true = box12134_3_gram0_right := by decide +kernel

def box12134_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_3_gram0_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
def box12134_3_gram1_run0 : Option (Grid 12) := box12134_3_gram1_run0Rows.map Grid.ofRows
theorem box12134_3_gram1_run0_eq : (box12134_3_gram0_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_3_gram1_run0 := by decide +kernel

theorem box12134_3_gram1_run : box12134_3_gram0_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_3_gram1_run0 :=
  box12134_3_gram1_run0_eq

def box12134_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram1_run0 0 0 3 10 (-111046945961444) false).map Grid.toRows)
def box12134_3_gram1_left : Option (Grid 12) := box12134_3_gram1_leftRows.map Grid.ofRows
theorem box12134_3_gram1_left_eq : splitChild? row12134Orientation.signs box12134_3_gram1_run0 0 0 3 10 (-111046945961444) false = box12134_3_gram1_left := by decide +kernel

def box12134_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram1_run0 0 0 3 10 (-111046945961444) true).map Grid.toRows)
def box12134_3_gram1_right : Option (Grid 12) := box12134_3_gram1_rightRows.map Grid.ofRows
theorem box12134_3_gram1_right_eq : splitChild? row12134Orientation.signs box12134_3_gram1_run0 0 0 3 10 (-111046945961444) true = box12134_3_gram1_right := by decide +kernel

theorem box12134_3_gram92_run : box12134_3_gram0_right.bind (run row12134Orientation.signs 0 0x0) = box12134_3_gram0_right :=
  run_from_zero row12134Orientation.signs 0 box12134_3_gram0_right

def box12134_3_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram0_right 0 0 3 10 (-111046945961444) false).map Grid.toRows)
def box12134_3_gram92_left : Option (Grid 12) := box12134_3_gram92_leftRows.map Grid.ofRows
theorem box12134_3_gram92_left_eq : splitChild? row12134Orientation.signs box12134_3_gram0_right 0 0 3 10 (-111046945961444) false = box12134_3_gram92_left := by decide +kernel

def box12134_3_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_3_gram0_right 0 0 3 10 (-111046945961444) true).map Grid.toRows)
def box12134_3_gram92_right : Option (Grid 12) := box12134_3_gram92_rightRows.map Grid.ofRows
theorem box12134_3_gram92_right_eq : splitChild? row12134Orientation.signs box12134_3_gram0_right 0 0 3 10 (-111046945961444) true = box12134_3_gram92_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
