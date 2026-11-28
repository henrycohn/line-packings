module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box30300_3_start : Option (Grid 12) := box30300_3_startRows.map Grid.ofRows
theorem box30300_3_start_eq : (some (angleStart row30300Pattern row30300Cuts (204896190859312, 205265626766245))) = box30300_3_start := by decide +kernel

def box30300_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498))).map Grid.toRows)
def box30300_3_gram0_run0 : Option (Grid 12) := box30300_3_gram0_run0Rows.map Grid.ofRows
theorem box30300_3_gram0_run0_eq : (box30300_3_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498)) = box30300_3_gram0_run0 := by decide +kernel

theorem box30300_3_gram0_run : box30300_3_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498) = box30300_3_gram0_run0 :=
  box30300_3_gram0_run0_eq

def box30300_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram0_run0 0 0 4 5 (111046945961443) false).map Grid.toRows)
def box30300_3_gram0_left : Option (Grid 12) := box30300_3_gram0_leftRows.map Grid.ofRows
theorem box30300_3_gram0_left_eq : splitChild? row30300Orientation.signs box30300_3_gram0_run0 0 0 4 5 (111046945961443) false = box30300_3_gram0_left := by decide +kernel

def box30300_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram0_run0 0 0 4 5 (111046945961443) true).map Grid.toRows)
def box30300_3_gram0_right : Option (Grid 12) := box30300_3_gram0_rightRows.map Grid.ofRows
theorem box30300_3_gram0_right_eq : splitChild? row30300Orientation.signs box30300_3_gram0_run0 0 0 4 5 (111046945961443) true = box30300_3_gram0_right := by decide +kernel

def box30300_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram0_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
def box30300_3_gram1_run0 : Option (Grid 12) := box30300_3_gram1_run0Rows.map Grid.ofRows
theorem box30300_3_gram1_run0_eq : (box30300_3_gram0_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_3_gram1_run0 := by decide +kernel

theorem box30300_3_gram1_run : box30300_3_gram0_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_3_gram1_run0 :=
  box30300_3_gram1_run0_eq

def box30300_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram1_run0 0 0 5 6 (105245734053838) false).map Grid.toRows)
def box30300_3_gram1_left : Option (Grid 12) := box30300_3_gram1_leftRows.map Grid.ofRows
theorem box30300_3_gram1_left_eq : splitChild? row30300Orientation.signs box30300_3_gram1_run0 0 0 5 6 (105245734053838) false = box30300_3_gram1_left := by decide +kernel

def box30300_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram1_run0 0 0 5 6 (105245734053838) true).map Grid.toRows)
def box30300_3_gram1_right : Option (Grid 12) := box30300_3_gram1_rightRows.map Grid.ofRows
theorem box30300_3_gram1_right_eq : splitChild? row30300Orientation.signs box30300_3_gram1_run0 0 0 5 6 (105245734053838) true = box30300_3_gram1_right := by decide +kernel

theorem box30300_3_gram2_run : box30300_3_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram1_left

def box30300_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram1_left 0 0 4 5 (63937605559042) false).map Grid.toRows)
def box30300_3_gram2_left : Option (Grid 12) := box30300_3_gram2_leftRows.map Grid.ofRows
theorem box30300_3_gram2_left_eq : splitChild? row30300Orientation.signs box30300_3_gram1_left 0 0 4 5 (63937605559042) false = box30300_3_gram2_left := by decide +kernel

def box30300_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram1_left 0 0 4 5 (63937605559042) true).map Grid.toRows)
def box30300_3_gram2_right : Option (Grid 12) := box30300_3_gram2_rightRows.map Grid.ofRows
theorem box30300_3_gram2_right_eq : splitChild? row30300Orientation.signs box30300_3_gram1_left 0 0 4 5 (63937605559042) true = box30300_3_gram2_right := by decide +kernel

theorem box30300_3_gram6_run : box30300_3_gram2_right.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram2_right :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram2_right

def box30300_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram2_right 0 0 5 6 (61036999605240) false).map Grid.toRows)
def box30300_3_gram6_left : Option (Grid 12) := box30300_3_gram6_leftRows.map Grid.ofRows
theorem box30300_3_gram6_left_eq : splitChild? row30300Orientation.signs box30300_3_gram2_right 0 0 5 6 (61036999605240) false = box30300_3_gram6_left := by decide +kernel

def box30300_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram2_right 0 0 5 6 (61036999605240) true).map Grid.toRows)
def box30300_3_gram6_right : Option (Grid 12) := box30300_3_gram6_rightRows.map Grid.ofRows
theorem box30300_3_gram6_right_eq : splitChild? row30300Orientation.signs box30300_3_gram2_right 0 0 5 6 (61036999605240) true = box30300_3_gram6_right := by decide +kernel

def box30300_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram0_right.bind (run row30300Orientation.signs 4 0x5320a25450425041))).map Grid.toRows)
def box30300_3_gram78_run0 : Option (Grid 12) := box30300_3_gram78_run0Rows.map Grid.ofRows
theorem box30300_3_gram78_run0_eq : (box30300_3_gram0_right.bind (run row30300Orientation.signs 4 0x5320a25450425041)) = box30300_3_gram78_run0 := by decide +kernel

theorem box30300_3_gram78_run : box30300_3_gram0_right.bind (run row30300Orientation.signs 4 0x5320a25450425041) = box30300_3_gram78_run0 :=
  box30300_3_gram78_run0_eq

def box30300_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram78_run0 0 0 5 6 (77820545077853) false).map Grid.toRows)
def box30300_3_gram78_left : Option (Grid 12) := box30300_3_gram78_leftRows.map Grid.ofRows
theorem box30300_3_gram78_left_eq : splitChild? row30300Orientation.signs box30300_3_gram78_run0 0 0 5 6 (77820545077853) false = box30300_3_gram78_left := by decide +kernel

def box30300_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram78_run0 0 0 5 6 (77820545077853) true).map Grid.toRows)
def box30300_3_gram78_right : Option (Grid 12) := box30300_3_gram78_rightRows.map Grid.ofRows
theorem box30300_3_gram78_right_eq : splitChild? row30300Orientation.signs box30300_3_gram78_run0 0 0 5 6 (77820545077853) true = box30300_3_gram78_right := by decide +kernel

def box30300_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram78_left.bind (run row30300Orientation.signs 2 0x40515486))).map Grid.toRows)
def box30300_3_gram79_run0 : Option (Grid 12) := box30300_3_gram79_run0Rows.map Grid.ofRows
theorem box30300_3_gram79_run0_eq : (box30300_3_gram78_left.bind (run row30300Orientation.signs 2 0x40515486)) = box30300_3_gram79_run0 := by decide +kernel

theorem box30300_3_gram79_run : box30300_3_gram78_left.bind (run row30300Orientation.signs 2 0x40515486) = box30300_3_gram79_run0 :=
  box30300_3_gram79_run0_eq

def box30300_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram79_run0 0 0 4 5 (145795139040921) false).map Grid.toRows)
def box30300_3_gram79_left : Option (Grid 12) := box30300_3_gram79_leftRows.map Grid.ofRows
theorem box30300_3_gram79_left_eq : splitChild? row30300Orientation.signs box30300_3_gram79_run0 0 0 4 5 (145795139040921) false = box30300_3_gram79_left := by decide +kernel

def box30300_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram79_run0 0 0 4 5 (145795139040921) true).map Grid.toRows)
def box30300_3_gram79_right : Option (Grid 12) := box30300_3_gram79_rightRows.map Grid.ofRows
theorem box30300_3_gram79_right_eq : splitChild? row30300Orientation.signs box30300_3_gram79_run0 0 0 4 5 (145795139040921) true = box30300_3_gram79_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
