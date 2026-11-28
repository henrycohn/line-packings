module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (205080908812778, 205265626766245)))).map Grid.toRows)
def box27686_7_start : Option (Grid 12) := box27686_7_startRows.map Grid.ofRows
theorem box27686_7_start_eq : (some (angleStart row27686Pattern row27686Cuts (205080908812778, 205265626766245))) = box27686_7_start := by decide +kernel

def box27686_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140))).map Grid.toRows)
def box27686_7_gram0_run0 : Option (Grid 12) := box27686_7_gram0_run0Rows.map Grid.ofRows
theorem box27686_7_gram0_run0_eq : (box27686_7_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140)) = box27686_7_gram0_run0 := by decide +kernel

theorem box27686_7_gram0_run : box27686_7_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140) = box27686_7_gram0_run0 :=
  box27686_7_gram0_run0_eq

def box27686_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram0_run0 0 0 3 7 (12259436235898) false).map Grid.toRows)
def box27686_7_gram0_left : Option (Grid 12) := box27686_7_gram0_leftRows.map Grid.ofRows
theorem box27686_7_gram0_left_eq : splitChild? row27686Orientation.signs box27686_7_gram0_run0 0 0 3 7 (12259436235898) false = box27686_7_gram0_left := by decide +kernel

def box27686_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram0_run0 0 0 3 7 (12259436235898) true).map Grid.toRows)
def box27686_7_gram0_right : Option (Grid 12) := box27686_7_gram0_rightRows.map Grid.ofRows
theorem box27686_7_gram0_right_eq : splitChild? row27686Orientation.signs box27686_7_gram0_run0 0 0 3 7 (12259436235898) true = box27686_7_gram0_right := by decide +kernel

theorem box27686_7_gram1_run : box27686_7_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram0_left

def box27686_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram0_left 0 0 3 7 (-84243659029276) false).map Grid.toRows)
def box27686_7_gram1_left : Option (Grid 12) := box27686_7_gram1_leftRows.map Grid.ofRows
theorem box27686_7_gram1_left_eq : splitChild? row27686Orientation.signs box27686_7_gram0_left 0 0 3 7 (-84243659029276) false = box27686_7_gram1_left := by decide +kernel

def box27686_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram0_left 0 0 3 7 (-84243659029276) true).map Grid.toRows)
def box27686_7_gram1_right : Option (Grid 12) := box27686_7_gram1_rightRows.map Grid.ofRows
theorem box27686_7_gram1_right_eq : splitChild? row27686Orientation.signs box27686_7_gram0_left 0 0 3 7 (-84243659029276) true = box27686_7_gram1_right := by decide +kernel

theorem box27686_7_gram21_run : box27686_7_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram1_right

def box27686_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1_right 0 0 1 7 (-111315993433103) false).map Grid.toRows)
def box27686_7_gram21_left : Option (Grid 12) := box27686_7_gram21_leftRows.map Grid.ofRows
theorem box27686_7_gram21_left_eq : splitChild? row27686Orientation.signs box27686_7_gram1_right 0 0 1 7 (-111315993433103) false = box27686_7_gram21_left := by decide +kernel

def box27686_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram1_right 0 0 1 7 (-111315993433103) true).map Grid.toRows)
def box27686_7_gram21_right : Option (Grid 12) := box27686_7_gram21_rightRows.map Grid.ofRows
theorem box27686_7_gram21_right_eq : splitChild? row27686Orientation.signs box27686_7_gram1_right 0 0 1 7 (-111315993433103) true = box27686_7_gram21_right := by decide +kernel

def box27686_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_7_gram22_run0 : Option (Grid 12) := box27686_7_gram22_run0Rows.map Grid.ofRows
theorem box27686_7_gram22_run0_eq : (box27686_7_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_7_gram22_run0 := by decide +kernel

theorem box27686_7_gram22_run : box27686_7_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_7_gram22_run0 :=
  box27686_7_gram22_run0_eq

def box27686_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram22_run0 0 0 1 10 (111315993433102) false).map Grid.toRows)
def box27686_7_gram22_left : Option (Grid 12) := box27686_7_gram22_leftRows.map Grid.ofRows
theorem box27686_7_gram22_left_eq : splitChild? row27686Orientation.signs box27686_7_gram22_run0 0 0 1 10 (111315993433102) false = box27686_7_gram22_left := by decide +kernel

def box27686_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram22_run0 0 0 1 10 (111315993433102) true).map Grid.toRows)
def box27686_7_gram22_right : Option (Grid 12) := box27686_7_gram22_rightRows.map Grid.ofRows
theorem box27686_7_gram22_right_eq : splitChild? row27686Orientation.signs box27686_7_gram22_run0 0 0 1 10 (111315993433102) true = box27686_7_gram22_right := by decide +kernel

theorem box27686_7_gram82_run : box27686_7_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram22_right

def box27686_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram22_right 0 0 3 7 (-35992111396689) false).map Grid.toRows)
def box27686_7_gram82_left : Option (Grid 12) := box27686_7_gram82_leftRows.map Grid.ofRows
theorem box27686_7_gram82_left_eq : splitChild? row27686Orientation.signs box27686_7_gram22_right 0 0 3 7 (-35992111396689) false = box27686_7_gram82_left := by decide +kernel

def box27686_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram22_right 0 0 3 7 (-35992111396689) true).map Grid.toRows)
def box27686_7_gram82_right : Option (Grid 12) := box27686_7_gram82_rightRows.map Grid.ofRows
theorem box27686_7_gram82_right_eq : splitChild? row27686Orientation.signs box27686_7_gram22_right 0 0 3 7 (-35992111396689) true = box27686_7_gram82_right := by decide +kernel

theorem box27686_7_gram110_run : box27686_7_gram82_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram82_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram82_right

def box27686_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram82_right 0 0 1 10 (158290810099673) false).map Grid.toRows)
def box27686_7_gram110_left : Option (Grid 12) := box27686_7_gram110_leftRows.map Grid.ofRows
theorem box27686_7_gram110_left_eq : splitChild? row27686Orientation.signs box27686_7_gram82_right 0 0 1 10 (158290810099673) false = box27686_7_gram110_left := by decide +kernel

def box27686_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram82_right 0 0 1 10 (158290810099673) true).map Grid.toRows)
def box27686_7_gram110_right : Option (Grid 12) := box27686_7_gram110_rightRows.map Grid.ofRows
theorem box27686_7_gram110_right_eq : splitChild? row27686Orientation.signs box27686_7_gram82_right 0 0 1 10 (158290810099673) true = box27686_7_gram110_right := by decide +kernel

theorem box27686_7_gram111_run : box27686_7_gram110_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram110_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram110_left

def box27686_7_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram110_left 0 0 1 7 (-158290810099674) false).map Grid.toRows)
def box27686_7_gram111_left : Option (Grid 12) := box27686_7_gram111_leftRows.map Grid.ofRows
theorem box27686_7_gram111_left_eq : splitChild? row27686Orientation.signs box27686_7_gram110_left 0 0 1 7 (-158290810099674) false = box27686_7_gram111_left := by decide +kernel

def box27686_7_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram110_left 0 0 1 7 (-158290810099674) true).map Grid.toRows)
def box27686_7_gram111_right : Option (Grid 12) := box27686_7_gram111_rightRows.map Grid.ofRows
theorem box27686_7_gram111_right_eq : splitChild? row27686Orientation.signs box27686_7_gram110_left 0 0 1 7 (-158290810099674) true = box27686_7_gram111_right := by decide +kernel

theorem box27686_7_gram181_run : box27686_7_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram21_right

def box27686_7_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram21_right 0 0 1 10 (111315993433102) false).map Grid.toRows)
def box27686_7_gram181_left : Option (Grid 12) := box27686_7_gram181_leftRows.map Grid.ofRows
theorem box27686_7_gram181_left_eq : splitChild? row27686Orientation.signs box27686_7_gram21_right 0 0 1 10 (111315993433102) false = box27686_7_gram181_left := by decide +kernel

def box27686_7_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram21_right 0 0 1 10 (111315993433102) true).map Grid.toRows)
def box27686_7_gram181_right : Option (Grid 12) := box27686_7_gram181_rightRows.map Grid.ofRows
theorem box27686_7_gram181_right_eq : splitChild? row27686Orientation.signs box27686_7_gram21_right 0 0 1 10 (111315993433102) true = box27686_7_gram181_right := by decide +kernel

theorem box27686_7_gram229_run : box27686_7_gram181_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram181_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram181_right

def box27686_7_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram181_right 0 0 3 7 (-35992111396689) false).map Grid.toRows)
def box27686_7_gram229_left : Option (Grid 12) := box27686_7_gram229_leftRows.map Grid.ofRows
theorem box27686_7_gram229_left_eq : splitChild? row27686Orientation.signs box27686_7_gram181_right 0 0 3 7 (-35992111396689) false = box27686_7_gram229_left := by decide +kernel

def box27686_7_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram181_right 0 0 3 7 (-35992111396689) true).map Grid.toRows)
def box27686_7_gram229_right : Option (Grid 12) := box27686_7_gram229_rightRows.map Grid.ofRows
theorem box27686_7_gram229_right_eq : splitChild? row27686Orientation.signs box27686_7_gram181_right 0 0 3 7 (-35992111396689) true = box27686_7_gram229_right := by decide +kernel

def box27686_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram229_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_7_gram235_run0 : Option (Grid 12) := box27686_7_gram235_run0Rows.map Grid.ofRows
theorem box27686_7_gram235_run0_eq : (box27686_7_gram229_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_7_gram235_run0 := by decide +kernel

theorem box27686_7_gram235_run : box27686_7_gram229_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_7_gram235_run0 :=
  box27686_7_gram235_run0_eq

def box27686_7_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram235_run0 0 0 1 7 (-64341176766532) false).map Grid.toRows)
def box27686_7_gram235_left : Option (Grid 12) := box27686_7_gram235_leftRows.map Grid.ofRows
theorem box27686_7_gram235_left_eq : splitChild? row27686Orientation.signs box27686_7_gram235_run0 0 0 1 7 (-64341176766532) false = box27686_7_gram235_left := by decide +kernel

def box27686_7_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram235_run0 0 0 1 7 (-64341176766532) true).map Grid.toRows)
def box27686_7_gram235_right : Option (Grid 12) := box27686_7_gram235_rightRows.map Grid.ofRows
theorem box27686_7_gram235_right_eq : splitChild? row27686Orientation.signs box27686_7_gram235_run0 0 0 1 7 (-64341176766532) true = box27686_7_gram235_right := by decide +kernel

theorem box27686_7_gram236_run : box27686_7_gram235_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram235_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram235_left

def box27686_7_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram235_left 0 0 1 10 (158290810099673) false).map Grid.toRows)
def box27686_7_gram236_left : Option (Grid 12) := box27686_7_gram236_leftRows.map Grid.ofRows
theorem box27686_7_gram236_left_eq : splitChild? row27686Orientation.signs box27686_7_gram235_left 0 0 1 10 (158290810099673) false = box27686_7_gram236_left := by decide +kernel

def box27686_7_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram235_left 0 0 1 10 (158290810099673) true).map Grid.toRows)
def box27686_7_gram236_right : Option (Grid 12) := box27686_7_gram236_rightRows.map Grid.ofRows
theorem box27686_7_gram236_right_eq : splitChild? row27686Orientation.signs box27686_7_gram235_left 0 0 1 10 (158290810099673) true = box27686_7_gram236_right := by decide +kernel

def box27686_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram236_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_7_gram237_run0 : Option (Grid 12) := box27686_7_gram237_run0Rows.map Grid.ofRows
theorem box27686_7_gram237_run0_eq : (box27686_7_gram236_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_7_gram237_run0 := by decide +kernel

theorem box27686_7_gram237_run : box27686_7_gram236_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_7_gram237_run0 :=
  box27686_7_gram237_run0_eq

def box27686_7_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram237_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
def box27686_7_gram237_left : Option (Grid 12) := box27686_7_gram237_leftRows.map Grid.ofRows
theorem box27686_7_gram237_left_eq : splitChild? row27686Orientation.signs box27686_7_gram237_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram237_left := by decide +kernel

def box27686_7_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram237_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
def box27686_7_gram237_right : Option (Grid 12) := box27686_7_gram237_rightRows.map Grid.ofRows
theorem box27686_7_gram237_right_eq : splitChild? row27686Orientation.signs box27686_7_gram237_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram237_right := by decide +kernel

theorem box27686_7_gram271_run : box27686_7_gram237_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram237_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram237_right

def box27686_7_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram237_right 0 0 1 7 (-87828585099818) false).map Grid.toRows)
def box27686_7_gram271_left : Option (Grid 12) := box27686_7_gram271_leftRows.map Grid.ofRows
theorem box27686_7_gram271_left_eq : splitChild? row27686Orientation.signs box27686_7_gram237_right 0 0 1 7 (-87828585099818) false = box27686_7_gram271_left := by decide +kernel

def box27686_7_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram237_right 0 0 1 7 (-87828585099818) true).map Grid.toRows)
def box27686_7_gram271_right : Option (Grid 12) := box27686_7_gram271_rightRows.map Grid.ofRows
theorem box27686_7_gram271_right_eq : splitChild? row27686Orientation.signs box27686_7_gram237_right 0 0 1 7 (-87828585099818) true = box27686_7_gram271_right := by decide +kernel

theorem box27686_7_gram346_run : box27686_7_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram0_right

def box27686_7_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram0_right 0 0 3 7 (108762531501071) false).map Grid.toRows)
def box27686_7_gram346_left : Option (Grid 12) := box27686_7_gram346_leftRows.map Grid.ofRows
theorem box27686_7_gram346_left_eq : splitChild? row27686Orientation.signs box27686_7_gram0_right 0 0 3 7 (108762531501071) false = box27686_7_gram346_left := by decide +kernel

def box27686_7_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram0_right 0 0 3 7 (108762531501071) true).map Grid.toRows)
def box27686_7_gram346_right : Option (Grid 12) := box27686_7_gram346_rightRows.map Grid.ofRows
theorem box27686_7_gram346_right_eq : splitChild? row27686Orientation.signs box27686_7_gram0_right 0 0 3 7 (108762531501071) true = box27686_7_gram346_right := by decide +kernel

theorem box27686_7_gram347_run : box27686_7_gram346_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram346_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram346_left

def box27686_7_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram346_left 0 0 1 7 (-111315993433103) false).map Grid.toRows)
def box27686_7_gram347_left : Option (Grid 12) := box27686_7_gram347_leftRows.map Grid.ofRows
theorem box27686_7_gram347_left_eq : splitChild? row27686Orientation.signs box27686_7_gram346_left 0 0 1 7 (-111315993433103) false = box27686_7_gram347_left := by decide +kernel

def box27686_7_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram346_left 0 0 1 7 (-111315993433103) true).map Grid.toRows)
def box27686_7_gram347_right : Option (Grid 12) := box27686_7_gram347_rightRows.map Grid.ofRows
theorem box27686_7_gram347_right_eq : splitChild? row27686Orientation.signs box27686_7_gram346_left 0 0 1 7 (-111315993433103) true = box27686_7_gram347_right := by decide +kernel

def box27686_7_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram347_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_7_gram348_run0 : Option (Grid 12) := box27686_7_gram348_run0Rows.map Grid.ofRows
theorem box27686_7_gram348_run0_eq : (box27686_7_gram347_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_7_gram348_run0 := by decide +kernel

theorem box27686_7_gram348_run : box27686_7_gram347_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_7_gram348_run0 :=
  box27686_7_gram348_run0_eq

def box27686_7_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram348_run0 0 0 1 10 (111315993433102) false).map Grid.toRows)
def box27686_7_gram348_left : Option (Grid 12) := box27686_7_gram348_leftRows.map Grid.ofRows
theorem box27686_7_gram348_left_eq : splitChild? row27686Orientation.signs box27686_7_gram348_run0 0 0 1 10 (111315993433102) false = box27686_7_gram348_left := by decide +kernel

def box27686_7_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram348_run0 0 0 1 10 (111315993433102) true).map Grid.toRows)
def box27686_7_gram348_right : Option (Grid 12) := box27686_7_gram348_rightRows.map Grid.ofRows
theorem box27686_7_gram348_right_eq : splitChild? row27686Orientation.signs box27686_7_gram348_run0 0 0 1 10 (111315993433102) true = box27686_7_gram348_right := by decide +kernel

theorem box27686_7_gram435_run : box27686_7_gram347_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram347_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram347_right

def box27686_7_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram347_right 0 0 1 10 (111315993433102) false).map Grid.toRows)
def box27686_7_gram435_left : Option (Grid 12) := box27686_7_gram435_leftRows.map Grid.ofRows
theorem box27686_7_gram435_left_eq : splitChild? row27686Orientation.signs box27686_7_gram347_right 0 0 1 10 (111315993433102) false = box27686_7_gram435_left := by decide +kernel

def box27686_7_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram347_right 0 0 1 10 (111315993433102) true).map Grid.toRows)
def box27686_7_gram435_right : Option (Grid 12) := box27686_7_gram435_rightRows.map Grid.ofRows
theorem box27686_7_gram435_right_eq : splitChild? row27686Orientation.signs box27686_7_gram347_right 0 0 1 10 (111315993433102) true = box27686_7_gram435_right := by decide +kernel

theorem box27686_7_gram436_run : box27686_7_gram435_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram435_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram435_left

def box27686_7_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram435_left 0 0 3 7 (60510983868484) false).map Grid.toRows)
def box27686_7_gram436_left : Option (Grid 12) := box27686_7_gram436_leftRows.map Grid.ofRows
theorem box27686_7_gram436_left_eq : splitChild? row27686Orientation.signs box27686_7_gram435_left 0 0 3 7 (60510983868484) false = box27686_7_gram436_left := by decide +kernel

def box27686_7_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram435_left 0 0 3 7 (60510983868484) true).map Grid.toRows)
def box27686_7_gram436_right : Option (Grid 12) := box27686_7_gram436_rightRows.map Grid.ofRows
theorem box27686_7_gram436_right_eq : splitChild? row27686Orientation.signs box27686_7_gram435_left 0 0 3 7 (60510983868484) true = box27686_7_gram436_right := by decide +kernel

theorem box27686_7_gram437_run : box27686_7_gram436_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram436_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram436_left

def box27686_7_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram436_left 0 0 1 7 (-64341176766532) false).map Grid.toRows)
def box27686_7_gram437_left : Option (Grid 12) := box27686_7_gram437_leftRows.map Grid.ofRows
theorem box27686_7_gram437_left_eq : splitChild? row27686Orientation.signs box27686_7_gram436_left 0 0 1 7 (-64341176766532) false = box27686_7_gram437_left := by decide +kernel

def box27686_7_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram436_left 0 0 1 7 (-64341176766532) true).map Grid.toRows)
def box27686_7_gram437_right : Option (Grid 12) := box27686_7_gram437_rightRows.map Grid.ofRows
theorem box27686_7_gram437_right_eq : splitChild? row27686Orientation.signs box27686_7_gram436_left 0 0 1 7 (-64341176766532) true = box27686_7_gram437_right := by decide +kernel

def box27686_7_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram437_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_7_gram467_run0 : Option (Grid 12) := box27686_7_gram467_run0Rows.map Grid.ofRows
theorem box27686_7_gram467_run0_eq : (box27686_7_gram437_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_7_gram467_run0 := by decide +kernel

theorem box27686_7_gram467_run : box27686_7_gram437_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_7_gram467_run0 :=
  box27686_7_gram467_run0_eq

def box27686_7_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram467_run0 0 0 1 10 (64341176766531) false).map Grid.toRows)
def box27686_7_gram467_left : Option (Grid 12) := box27686_7_gram467_leftRows.map Grid.ofRows
theorem box27686_7_gram467_left_eq : splitChild? row27686Orientation.signs box27686_7_gram467_run0 0 0 1 10 (64341176766531) false = box27686_7_gram467_left := by decide +kernel

def box27686_7_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram467_run0 0 0 1 10 (64341176766531) true).map Grid.toRows)
def box27686_7_gram467_right : Option (Grid 12) := box27686_7_gram467_rightRows.map Grid.ofRows
theorem box27686_7_gram467_right_eq : splitChild? row27686Orientation.signs box27686_7_gram467_run0 0 0 1 10 (64341176766531) true = box27686_7_gram467_right := by decide +kernel

theorem box27686_7_gram498_run : box27686_7_gram436_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram436_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram436_right

def box27686_7_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram436_right 0 0 1 7 (-64341176766532) false).map Grid.toRows)
def box27686_7_gram498_left : Option (Grid 12) := box27686_7_gram498_leftRows.map Grid.ofRows
theorem box27686_7_gram498_left_eq : splitChild? row27686Orientation.signs box27686_7_gram436_right 0 0 1 7 (-64341176766532) false = box27686_7_gram498_left := by decide +kernel

def box27686_7_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram436_right 0 0 1 7 (-64341176766532) true).map Grid.toRows)
def box27686_7_gram498_right : Option (Grid 12) := box27686_7_gram498_rightRows.map Grid.ofRows
theorem box27686_7_gram498_right_eq : splitChild? row27686Orientation.signs box27686_7_gram436_right 0 0 1 7 (-64341176766532) true = box27686_7_gram498_right := by decide +kernel

theorem box27686_7_gram534_run : box27686_7_gram498_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram498_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram498_right

def box27686_7_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram498_right 0 0 1 10 (64341176766531) false).map Grid.toRows)
def box27686_7_gram534_left : Option (Grid 12) := box27686_7_gram534_leftRows.map Grid.ofRows
theorem box27686_7_gram534_left_eq : splitChild? row27686Orientation.signs box27686_7_gram498_right 0 0 1 10 (64341176766531) false = box27686_7_gram534_left := by decide +kernel

def box27686_7_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram498_right 0 0 1 10 (64341176766531) true).map Grid.toRows)
def box27686_7_gram534_right : Option (Grid 12) := box27686_7_gram534_rightRows.map Grid.ofRows
theorem box27686_7_gram534_right_eq : splitChild? row27686Orientation.signs box27686_7_gram498_right 0 0 1 10 (64341176766531) true = box27686_7_gram534_right := by decide +kernel

def box27686_7_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram534_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_7_gram535_run0 : Option (Grid 12) := box27686_7_gram535_run0Rows.map Grid.ofRows
theorem box27686_7_gram535_run0_eq : (box27686_7_gram534_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_7_gram535_run0 := by decide +kernel

theorem box27686_7_gram535_run : box27686_7_gram534_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_7_gram535_run0 :=
  box27686_7_gram535_run0_eq

def box27686_7_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram535_run0 0 0 3 7 (84636757684777) false).map Grid.toRows)
def box27686_7_gram535_left : Option (Grid 12) := box27686_7_gram535_leftRows.map Grid.ofRows
theorem box27686_7_gram535_left_eq : splitChild? row27686Orientation.signs box27686_7_gram535_run0 0 0 3 7 (84636757684777) false = box27686_7_gram535_left := by decide +kernel

def box27686_7_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram535_run0 0 0 3 7 (84636757684777) true).map Grid.toRows)
def box27686_7_gram535_right : Option (Grid 12) := box27686_7_gram535_rightRows.map Grid.ofRows
theorem box27686_7_gram535_right_eq : splitChild? row27686Orientation.signs box27686_7_gram535_run0 0 0 3 7 (84636757684777) true = box27686_7_gram535_right := by decide +kernel

theorem box27686_7_gram572_run : box27686_7_gram534_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram534_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram534_right

def box27686_7_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram534_right 0 0 3 7 (84636757684777) false).map Grid.toRows)
def box27686_7_gram572_left : Option (Grid 12) := box27686_7_gram572_leftRows.map Grid.ofRows
theorem box27686_7_gram572_left_eq : splitChild? row27686Orientation.signs box27686_7_gram534_right 0 0 3 7 (84636757684777) false = box27686_7_gram572_left := by decide +kernel

def box27686_7_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram534_right 0 0 3 7 (84636757684777) true).map Grid.toRows)
def box27686_7_gram572_right : Option (Grid 12) := box27686_7_gram572_rightRows.map Grid.ofRows
theorem box27686_7_gram572_right_eq : splitChild? row27686Orientation.signs box27686_7_gram534_right 0 0 3 7 (84636757684777) true = box27686_7_gram572_right := by decide +kernel

theorem box27686_7_gram573_run : box27686_7_gram572_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram572_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram572_left

def box27686_7_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram572_left 0 0 1 7 (-40853768433246) false).map Grid.toRows)
def box27686_7_gram573_left : Option (Grid 12) := box27686_7_gram573_leftRows.map Grid.ofRows
theorem box27686_7_gram573_left_eq : splitChild? row27686Orientation.signs box27686_7_gram572_left 0 0 1 7 (-40853768433246) false = box27686_7_gram573_left := by decide +kernel

def box27686_7_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram572_left 0 0 1 7 (-40853768433246) true).map Grid.toRows)
def box27686_7_gram573_right : Option (Grid 12) := box27686_7_gram573_rightRows.map Grid.ofRows
theorem box27686_7_gram573_right_eq : splitChild? row27686Orientation.signs box27686_7_gram572_left 0 0 1 7 (-40853768433246) true = box27686_7_gram573_right := by decide +kernel

theorem box27686_7_gram598_run : box27686_7_gram572_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram572_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram572_right

def box27686_7_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram572_right 0 0 1 7 (-40853768433246) false).map Grid.toRows)
def box27686_7_gram598_left : Option (Grid 12) := box27686_7_gram598_leftRows.map Grid.ofRows
theorem box27686_7_gram598_left_eq : splitChild? row27686Orientation.signs box27686_7_gram572_right 0 0 1 7 (-40853768433246) false = box27686_7_gram598_left := by decide +kernel

def box27686_7_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram572_right 0 0 1 7 (-40853768433246) true).map Grid.toRows)
def box27686_7_gram598_right : Option (Grid 12) := box27686_7_gram598_rightRows.map Grid.ofRows
theorem box27686_7_gram598_right_eq : splitChild? row27686Orientation.signs box27686_7_gram572_right 0 0 1 7 (-40853768433246) true = box27686_7_gram598_right := by decide +kernel

theorem box27686_7_gram604_run : box27686_7_gram598_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram598_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram598_right

def box27686_7_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram598_right 0 0 1 10 (87828585099816) false).map Grid.toRows)
def box27686_7_gram604_left : Option (Grid 12) := box27686_7_gram604_leftRows.map Grid.ofRows
theorem box27686_7_gram604_left_eq : splitChild? row27686Orientation.signs box27686_7_gram598_right 0 0 1 10 (87828585099816) false = box27686_7_gram604_left := by decide +kernel

def box27686_7_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram598_right 0 0 1 10 (87828585099816) true).map Grid.toRows)
def box27686_7_gram604_right : Option (Grid 12) := box27686_7_gram604_rightRows.map Grid.ofRows
theorem box27686_7_gram604_right_eq : splitChild? row27686Orientation.signs box27686_7_gram598_right 0 0 1 10 (87828585099816) true = box27686_7_gram604_right := by decide +kernel

theorem box27686_7_gram624_run : box27686_7_gram604_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram604_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram604_right

def box27686_7_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram604_right 0 0 3 7 (96699644592924) false).map Grid.toRows)
def box27686_7_gram624_left : Option (Grid 12) := box27686_7_gram624_leftRows.map Grid.ofRows
theorem box27686_7_gram624_left_eq : splitChild? row27686Orientation.signs box27686_7_gram604_right 0 0 3 7 (96699644592924) false = box27686_7_gram624_left := by decide +kernel

def box27686_7_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram604_right 0 0 3 7 (96699644592924) true).map Grid.toRows)
def box27686_7_gram624_right : Option (Grid 12) := box27686_7_gram624_rightRows.map Grid.ofRows
theorem box27686_7_gram624_right_eq : splitChild? row27686Orientation.signs box27686_7_gram604_right 0 0 3 7 (96699644592924) true = box27686_7_gram624_right := by decide +kernel

def box27686_7_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram435_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
def box27686_7_gram645_run0 : Option (Grid 12) := box27686_7_gram645_run0Rows.map Grid.ofRows
theorem box27686_7_gram645_run0_eq : (box27686_7_gram435_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_7_gram645_run0 := by decide +kernel

theorem box27686_7_gram645_run : box27686_7_gram435_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_7_gram645_run0 :=
  box27686_7_gram645_run0_eq

def box27686_7_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram645_run0 0 0 3 7 (60510983868484) false).map Grid.toRows)
def box27686_7_gram645_left : Option (Grid 12) := box27686_7_gram645_leftRows.map Grid.ofRows
theorem box27686_7_gram645_left_eq : splitChild? row27686Orientation.signs box27686_7_gram645_run0 0 0 3 7 (60510983868484) false = box27686_7_gram645_left := by decide +kernel

def box27686_7_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram645_run0 0 0 3 7 (60510983868484) true).map Grid.toRows)
def box27686_7_gram645_right : Option (Grid 12) := box27686_7_gram645_rightRows.map Grid.ofRows
theorem box27686_7_gram645_right_eq : splitChild? row27686Orientation.signs box27686_7_gram645_run0 0 0 3 7 (60510983868484) true = box27686_7_gram645_right := by decide +kernel

theorem box27686_7_gram646_run : box27686_7_gram645_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram645_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram645_left

def box27686_7_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram645_left 0 0 1 7 (-64341176766532) false).map Grid.toRows)
def box27686_7_gram646_left : Option (Grid 12) := box27686_7_gram646_leftRows.map Grid.ofRows
theorem box27686_7_gram646_left_eq : splitChild? row27686Orientation.signs box27686_7_gram645_left 0 0 1 7 (-64341176766532) false = box27686_7_gram646_left := by decide +kernel

def box27686_7_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram645_left 0 0 1 7 (-64341176766532) true).map Grid.toRows)
def box27686_7_gram646_right : Option (Grid 12) := box27686_7_gram646_rightRows.map Grid.ofRows
theorem box27686_7_gram646_right_eq : splitChild? row27686Orientation.signs box27686_7_gram645_left 0 0 1 7 (-64341176766532) true = box27686_7_gram646_right := by decide +kernel

theorem box27686_7_gram647_run : box27686_7_gram646_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram646_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram646_left

def box27686_7_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram646_left 0 0 1 10 (158290810099673) false).map Grid.toRows)
def box27686_7_gram647_left : Option (Grid 12) := box27686_7_gram647_leftRows.map Grid.ofRows
theorem box27686_7_gram647_left_eq : splitChild? row27686Orientation.signs box27686_7_gram646_left 0 0 1 10 (158290810099673) false = box27686_7_gram647_left := by decide +kernel

def box27686_7_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram646_left 0 0 1 10 (158290810099673) true).map Grid.toRows)
def box27686_7_gram647_right : Option (Grid 12) := box27686_7_gram647_rightRows.map Grid.ofRows
theorem box27686_7_gram647_right_eq : splitChild? row27686Orientation.signs box27686_7_gram646_left 0 0 1 10 (158290810099673) true = box27686_7_gram647_right := by decide +kernel

def box27686_7_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram647_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_7_gram648_run0 : Option (Grid 12) := box27686_7_gram648_run0Rows.map Grid.ofRows
theorem box27686_7_gram648_run0_eq : (box27686_7_gram647_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram648_run0 := by decide +kernel

theorem box27686_7_gram648_run : box27686_7_gram647_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram648_run0 :=
  box27686_7_gram648_run0_eq

def box27686_7_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram648_run0 0 0 3 7 (36385210052191) false).map Grid.toRows)
def box27686_7_gram648_left : Option (Grid 12) := box27686_7_gram648_leftRows.map Grid.ofRows
theorem box27686_7_gram648_left_eq : splitChild? row27686Orientation.signs box27686_7_gram648_run0 0 0 3 7 (36385210052191) false = box27686_7_gram648_left := by decide +kernel

def box27686_7_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram648_run0 0 0 3 7 (36385210052191) true).map Grid.toRows)
def box27686_7_gram648_right : Option (Grid 12) := box27686_7_gram648_rightRows.map Grid.ofRows
theorem box27686_7_gram648_right_eq : splitChild? row27686Orientation.signs box27686_7_gram648_run0 0 0 3 7 (36385210052191) true = box27686_7_gram648_right := by decide +kernel

theorem box27686_7_gram649_run : box27686_7_gram648_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram648_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram648_left

def box27686_7_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram648_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
def box27686_7_gram649_left : Option (Grid 12) := box27686_7_gram649_leftRows.map Grid.ofRows
theorem box27686_7_gram649_left_eq : splitChild? row27686Orientation.signs box27686_7_gram648_left 0 0 1 7 (-87828585099818) false = box27686_7_gram649_left := by decide +kernel

def box27686_7_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram648_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
def box27686_7_gram649_right : Option (Grid 12) := box27686_7_gram649_rightRows.map Grid.ofRows
theorem box27686_7_gram649_right_eq : splitChild? row27686Orientation.signs box27686_7_gram648_left 0 0 1 7 (-87828585099818) true = box27686_7_gram649_right := by decide +kernel

def box27686_7_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram649_right.bind (run row27686Orientation.signs 5 0x92309541437575a15471))).map Grid.toRows)
def box27686_7_gram671_run0 : Option (Grid 12) := box27686_7_gram671_run0Rows.map Grid.ofRows
theorem box27686_7_gram671_run0_eq : (box27686_7_gram649_right.bind (run row27686Orientation.signs 5 0x92309541437575a15471)) = box27686_7_gram671_run0 := by decide +kernel

theorem box27686_7_gram671_run : box27686_7_gram649_right.bind (run row27686Orientation.signs 5 0x92309541437575a15471) = box27686_7_gram671_run0 :=
  box27686_7_gram671_run0_eq

def box27686_7_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram671_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
def box27686_7_gram671_left : Option (Grid 12) := box27686_7_gram671_leftRows.map Grid.ofRows
theorem box27686_7_gram671_left_eq : splitChild? row27686Orientation.signs box27686_7_gram671_run0 0 0 1 10 (134803401766387) false = box27686_7_gram671_left := by decide +kernel

def box27686_7_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram671_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
def box27686_7_gram671_right : Option (Grid 12) := box27686_7_gram671_rightRows.map Grid.ofRows
theorem box27686_7_gram671_right_eq : splitChild? row27686Orientation.signs box27686_7_gram671_run0 0 0 1 10 (134803401766387) true = box27686_7_gram671_right := by decide +kernel

def box27686_7_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram647_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_7_gram723_run0 : Option (Grid 12) := box27686_7_gram723_run0Rows.map Grid.ofRows
theorem box27686_7_gram723_run0_eq : (box27686_7_gram647_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_7_gram723_run0 := by decide +kernel

theorem box27686_7_gram723_run : box27686_7_gram647_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_7_gram723_run0 :=
  box27686_7_gram723_run0_eq

def box27686_7_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram723_run0 0 0 3 7 (36385210052191) false).map Grid.toRows)
def box27686_7_gram723_left : Option (Grid 12) := box27686_7_gram723_leftRows.map Grid.ofRows
theorem box27686_7_gram723_left_eq : splitChild? row27686Orientation.signs box27686_7_gram723_run0 0 0 3 7 (36385210052191) false = box27686_7_gram723_left := by decide +kernel

def box27686_7_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram723_run0 0 0 3 7 (36385210052191) true).map Grid.toRows)
def box27686_7_gram723_right : Option (Grid 12) := box27686_7_gram723_rightRows.map Grid.ofRows
theorem box27686_7_gram723_right_eq : splitChild? row27686Orientation.signs box27686_7_gram723_run0 0 0 3 7 (36385210052191) true = box27686_7_gram723_right := by decide +kernel

theorem box27686_7_gram756_run : box27686_7_gram646_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram646_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram646_right

def box27686_7_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram646_right 0 0 1 10 (158290810099673) false).map Grid.toRows)
def box27686_7_gram756_left : Option (Grid 12) := box27686_7_gram756_leftRows.map Grid.ofRows
theorem box27686_7_gram756_left_eq : splitChild? row27686Orientation.signs box27686_7_gram646_right 0 0 1 10 (158290810099673) false = box27686_7_gram756_left := by decide +kernel

def box27686_7_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram646_right 0 0 1 10 (158290810099673) true).map Grid.toRows)
def box27686_7_gram756_right : Option (Grid 12) := box27686_7_gram756_rightRows.map Grid.ofRows
theorem box27686_7_gram756_right_eq : splitChild? row27686Orientation.signs box27686_7_gram646_right 0 0 1 10 (158290810099673) true = box27686_7_gram756_right := by decide +kernel

theorem box27686_7_gram757_run : box27686_7_gram756_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram756_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram756_left

def box27686_7_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram756_left 0 0 3 7 (36385210052191) false).map Grid.toRows)
def box27686_7_gram757_left : Option (Grid 12) := box27686_7_gram757_leftRows.map Grid.ofRows
theorem box27686_7_gram757_left_eq : splitChild? row27686Orientation.signs box27686_7_gram756_left 0 0 3 7 (36385210052191) false = box27686_7_gram757_left := by decide +kernel

def box27686_7_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram756_left 0 0 3 7 (36385210052191) true).map Grid.toRows)
def box27686_7_gram757_right : Option (Grid 12) := box27686_7_gram757_rightRows.map Grid.ofRows
theorem box27686_7_gram757_right_eq : splitChild? row27686Orientation.signs box27686_7_gram756_left 0 0 3 7 (36385210052191) true = box27686_7_gram757_right := by decide +kernel

def box27686_7_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram757_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_7_gram775_run0 : Option (Grid 12) := box27686_7_gram775_run0Rows.map Grid.ofRows
theorem box27686_7_gram775_run0_eq : (box27686_7_gram757_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_7_gram775_run0 := by decide +kernel

theorem box27686_7_gram775_run : box27686_7_gram757_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_7_gram775_run0 :=
  box27686_7_gram775_run0_eq

def box27686_7_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram775_run0 0 0 1 7 (-40853768433246) false).map Grid.toRows)
def box27686_7_gram775_left : Option (Grid 12) := box27686_7_gram775_leftRows.map Grid.ofRows
theorem box27686_7_gram775_left_eq : splitChild? row27686Orientation.signs box27686_7_gram775_run0 0 0 1 7 (-40853768433246) false = box27686_7_gram775_left := by decide +kernel

def box27686_7_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram775_run0 0 0 1 7 (-40853768433246) true).map Grid.toRows)
def box27686_7_gram775_right : Option (Grid 12) := box27686_7_gram775_rightRows.map Grid.ofRows
theorem box27686_7_gram775_right_eq : splitChild? row27686Orientation.signs box27686_7_gram775_run0 0 0 1 7 (-40853768433246) true = box27686_7_gram775_right := by decide +kernel

theorem box27686_7_gram819_run : box27686_7_gram645_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram645_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram645_right

def box27686_7_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram645_right 0 0 1 7 (-64341176766532) false).map Grid.toRows)
def box27686_7_gram819_left : Option (Grid 12) := box27686_7_gram819_leftRows.map Grid.ofRows
theorem box27686_7_gram819_left_eq : splitChild? row27686Orientation.signs box27686_7_gram645_right 0 0 1 7 (-64341176766532) false = box27686_7_gram819_left := by decide +kernel

def box27686_7_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram645_right 0 0 1 7 (-64341176766532) true).map Grid.toRows)
def box27686_7_gram819_right : Option (Grid 12) := box27686_7_gram819_rightRows.map Grid.ofRows
theorem box27686_7_gram819_right_eq : splitChild? row27686Orientation.signs box27686_7_gram645_right 0 0 1 7 (-64341176766532) true = box27686_7_gram819_right := by decide +kernel

theorem box27686_7_gram820_run : box27686_7_gram819_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram819_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram819_left

def box27686_7_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram819_left 0 0 1 10 (158290810099673) false).map Grid.toRows)
def box27686_7_gram820_left : Option (Grid 12) := box27686_7_gram820_leftRows.map Grid.ofRows
theorem box27686_7_gram820_left_eq : splitChild? row27686Orientation.signs box27686_7_gram819_left 0 0 1 10 (158290810099673) false = box27686_7_gram820_left := by decide +kernel

def box27686_7_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram819_left 0 0 1 10 (158290810099673) true).map Grid.toRows)
def box27686_7_gram820_right : Option (Grid 12) := box27686_7_gram820_rightRows.map Grid.ofRows
theorem box27686_7_gram820_right_eq : splitChild? row27686Orientation.signs box27686_7_gram819_left 0 0 1 10 (158290810099673) true = box27686_7_gram820_right := by decide +kernel

def box27686_7_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram820_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_7_gram821_run0 : Option (Grid 12) := box27686_7_gram821_run0Rows.map Grid.ofRows
theorem box27686_7_gram821_run0_eq : (box27686_7_gram820_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram821_run0 := by decide +kernel

theorem box27686_7_gram821_run : box27686_7_gram820_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram821_run0 :=
  box27686_7_gram821_run0_eq

def box27686_7_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram821_run0 0 0 3 7 (84636757684777) false).map Grid.toRows)
def box27686_7_gram821_left : Option (Grid 12) := box27686_7_gram821_leftRows.map Grid.ofRows
theorem box27686_7_gram821_left_eq : splitChild? row27686Orientation.signs box27686_7_gram821_run0 0 0 3 7 (84636757684777) false = box27686_7_gram821_left := by decide +kernel

def box27686_7_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram821_run0 0 0 3 7 (84636757684777) true).map Grid.toRows)
def box27686_7_gram821_right : Option (Grid 12) := box27686_7_gram821_rightRows.map Grid.ofRows
theorem box27686_7_gram821_right_eq : splitChild? row27686Orientation.signs box27686_7_gram821_run0 0 0 3 7 (84636757684777) true = box27686_7_gram821_right := by decide +kernel

theorem box27686_7_gram877_run : box27686_7_gram819_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram819_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram819_right

def box27686_7_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram819_right 0 0 1 10 (158290810099673) false).map Grid.toRows)
def box27686_7_gram877_left : Option (Grid 12) := box27686_7_gram877_leftRows.map Grid.ofRows
theorem box27686_7_gram877_left_eq : splitChild? row27686Orientation.signs box27686_7_gram819_right 0 0 1 10 (158290810099673) false = box27686_7_gram877_left := by decide +kernel

def box27686_7_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram819_right 0 0 1 10 (158290810099673) true).map Grid.toRows)
def box27686_7_gram877_right : Option (Grid 12) := box27686_7_gram877_rightRows.map Grid.ofRows
theorem box27686_7_gram877_right_eq : splitChild? row27686Orientation.signs box27686_7_gram819_right 0 0 1 10 (158290810099673) true = box27686_7_gram877_right := by decide +kernel

theorem box27686_7_gram878_run : box27686_7_gram877_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram877_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram877_left

def box27686_7_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram877_left 0 0 3 7 (84636757684777) false).map Grid.toRows)
def box27686_7_gram878_left : Option (Grid 12) := box27686_7_gram878_leftRows.map Grid.ofRows
theorem box27686_7_gram878_left_eq : splitChild? row27686Orientation.signs box27686_7_gram877_left 0 0 3 7 (84636757684777) false = box27686_7_gram878_left := by decide +kernel

def box27686_7_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram877_left 0 0 3 7 (84636757684777) true).map Grid.toRows)
def box27686_7_gram878_right : Option (Grid 12) := box27686_7_gram878_rightRows.map Grid.ofRows
theorem box27686_7_gram878_right_eq : splitChild? row27686Orientation.signs box27686_7_gram877_left 0 0 3 7 (84636757684777) true = box27686_7_gram878_right := by decide +kernel

theorem box27686_7_gram879_run : box27686_7_gram878_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram878_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram878_left

def box27686_7_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram878_left 0 0 1 7 (-40853768433246) false).map Grid.toRows)
def box27686_7_gram879_left : Option (Grid 12) := box27686_7_gram879_leftRows.map Grid.ofRows
theorem box27686_7_gram879_left_eq : splitChild? row27686Orientation.signs box27686_7_gram878_left 0 0 1 7 (-40853768433246) false = box27686_7_gram879_left := by decide +kernel

def box27686_7_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram878_left 0 0 1 7 (-40853768433246) true).map Grid.toRows)
def box27686_7_gram879_right : Option (Grid 12) := box27686_7_gram879_rightRows.map Grid.ofRows
theorem box27686_7_gram879_right_eq : splitChild? row27686Orientation.signs box27686_7_gram878_left 0 0 1 7 (-40853768433246) true = box27686_7_gram879_right := by decide +kernel

def box27686_7_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram879_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_7_gram880_run0 : Option (Grid 12) := box27686_7_gram880_run0Rows.map Grid.ofRows
theorem box27686_7_gram880_run0_eq : (box27686_7_gram879_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_7_gram880_run0 := by decide +kernel

theorem box27686_7_gram880_run : box27686_7_gram879_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_7_gram880_run0 :=
  box27686_7_gram880_run0_eq

def box27686_7_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram880_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
def box27686_7_gram880_left : Option (Grid 12) := box27686_7_gram880_leftRows.map Grid.ofRows
theorem box27686_7_gram880_left_eq : splitChild? row27686Orientation.signs box27686_7_gram880_run0 0 0 1 10 (134803401766387) false = box27686_7_gram880_left := by decide +kernel

def box27686_7_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram880_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
def box27686_7_gram880_right : Option (Grid 12) := box27686_7_gram880_rightRows.map Grid.ofRows
theorem box27686_7_gram880_right_eq : splitChild? row27686Orientation.signs box27686_7_gram880_run0 0 0 1 10 (134803401766387) true = box27686_7_gram880_right := by decide +kernel

theorem box27686_7_gram916_run : box27686_7_gram878_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram878_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram878_right

def box27686_7_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram878_right 0 0 1 7 (-40853768433246) false).map Grid.toRows)
def box27686_7_gram916_left : Option (Grid 12) := box27686_7_gram916_leftRows.map Grid.ofRows
theorem box27686_7_gram916_left_eq : splitChild? row27686Orientation.signs box27686_7_gram878_right 0 0 1 7 (-40853768433246) false = box27686_7_gram916_left := by decide +kernel

def box27686_7_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram878_right 0 0 1 7 (-40853768433246) true).map Grid.toRows)
def box27686_7_gram916_right : Option (Grid 12) := box27686_7_gram916_rightRows.map Grid.ofRows
theorem box27686_7_gram916_right_eq : splitChild? row27686Orientation.signs box27686_7_gram878_right 0 0 1 7 (-40853768433246) true = box27686_7_gram916_right := by decide +kernel

theorem box27686_7_gram958_run : box27686_7_gram346_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram346_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram346_right

def box27686_7_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram346_right 0 0 1 10 (111315993433102) false).map Grid.toRows)
def box27686_7_gram958_left : Option (Grid 12) := box27686_7_gram958_leftRows.map Grid.ofRows
theorem box27686_7_gram958_left_eq : splitChild? row27686Orientation.signs box27686_7_gram346_right 0 0 1 10 (111315993433102) false = box27686_7_gram958_left := by decide +kernel

def box27686_7_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram346_right 0 0 1 10 (111315993433102) true).map Grid.toRows)
def box27686_7_gram958_right : Option (Grid 12) := box27686_7_gram958_rightRows.map Grid.ofRows
theorem box27686_7_gram958_right_eq : splitChild? row27686Orientation.signs box27686_7_gram346_right 0 0 1 10 (111315993433102) true = box27686_7_gram958_right := by decide +kernel

theorem box27686_7_gram959_run : box27686_7_gram958_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram958_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram958_left

def box27686_7_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram958_left 0 0 1 7 (-88587517800908) false).map Grid.toRows)
def box27686_7_gram959_left : Option (Grid 12) := box27686_7_gram959_leftRows.map Grid.ofRows
theorem box27686_7_gram959_left_eq : splitChild? row27686Orientation.signs box27686_7_gram958_left 0 0 1 7 (-88587517800908) false = box27686_7_gram959_left := by decide +kernel

def box27686_7_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram958_left 0 0 1 7 (-88587517800908) true).map Grid.toRows)
def box27686_7_gram959_right : Option (Grid 12) := box27686_7_gram959_rightRows.map Grid.ofRows
theorem box27686_7_gram959_right_eq : splitChild? row27686Orientation.signs box27686_7_gram958_left 0 0 1 7 (-88587517800908) true = box27686_7_gram959_right := by decide +kernel

theorem box27686_7_gram961_run : box27686_7_gram959_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram959_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram959_right

def box27686_7_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram959_right 0 0 3 7 (157014079133658) false).map Grid.toRows)
def box27686_7_gram961_left : Option (Grid 12) := box27686_7_gram961_leftRows.map Grid.ofRows
theorem box27686_7_gram961_left_eq : splitChild? row27686Orientation.signs box27686_7_gram959_right 0 0 3 7 (157014079133658) false = box27686_7_gram961_left := by decide +kernel

def box27686_7_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram959_right 0 0 3 7 (157014079133658) true).map Grid.toRows)
def box27686_7_gram961_right : Option (Grid 12) := box27686_7_gram961_rightRows.map Grid.ofRows
theorem box27686_7_gram961_right_eq : splitChild? row27686Orientation.signs box27686_7_gram959_right 0 0 3 7 (157014079133658) true = box27686_7_gram961_right := by decide +kernel

theorem box27686_7_gram962_run : box27686_7_gram961_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram961_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram961_left

def box27686_7_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram961_left 0 0 1 10 (64341176766531) false).map Grid.toRows)
def box27686_7_gram962_left : Option (Grid 12) := box27686_7_gram962_leftRows.map Grid.ofRows
theorem box27686_7_gram962_left_eq : splitChild? row27686Orientation.signs box27686_7_gram961_left 0 0 1 10 (64341176766531) false = box27686_7_gram962_left := by decide +kernel

def box27686_7_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram961_left 0 0 1 10 (64341176766531) true).map Grid.toRows)
def box27686_7_gram962_right : Option (Grid 12) := box27686_7_gram962_rightRows.map Grid.ofRows
theorem box27686_7_gram962_right_eq : splitChild? row27686Orientation.signs box27686_7_gram961_left 0 0 1 10 (64341176766531) true = box27686_7_gram962_right := by decide +kernel

def box27686_7_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram962_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_7_gram974_run0 : Option (Grid 12) := box27686_7_gram974_run0Rows.map Grid.ofRows
theorem box27686_7_gram974_run0_eq : (box27686_7_gram962_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_7_gram974_run0 := by decide +kernel

theorem box27686_7_gram974_run : box27686_7_gram962_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_7_gram974_run0 :=
  box27686_7_gram974_run0_eq

def box27686_7_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram974_run0 0 0 1 7 (-52976938950434) false).map Grid.toRows)
def box27686_7_gram974_left : Option (Grid 12) := box27686_7_gram974_leftRows.map Grid.ofRows
theorem box27686_7_gram974_left_eq : splitChild? row27686Orientation.signs box27686_7_gram974_run0 0 0 1 7 (-52976938950434) false = box27686_7_gram974_left := by decide +kernel

def box27686_7_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram974_run0 0 0 1 7 (-52976938950434) true).map Grid.toRows)
def box27686_7_gram974_right : Option (Grid 12) := box27686_7_gram974_rightRows.map Grid.ofRows
theorem box27686_7_gram974_right_eq : splitChild? row27686Orientation.signs box27686_7_gram974_run0 0 0 1 7 (-52976938950434) true = box27686_7_gram974_right := by decide +kernel

def box27686_7_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram974_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_7_gram980_run0 : Option (Grid 12) := box27686_7_gram980_run0Rows.map Grid.ofRows
theorem box27686_7_gram980_run0_eq : (box27686_7_gram974_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_7_gram980_run0 := by decide +kernel

theorem box27686_7_gram980_run : box27686_7_gram974_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_7_gram980_run0 :=
  box27686_7_gram980_run0_eq

def box27686_7_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram980_run0 0 0 3 7 (132888305317364) false).map Grid.toRows)
def box27686_7_gram980_left : Option (Grid 12) := box27686_7_gram980_leftRows.map Grid.ofRows
theorem box27686_7_gram980_left_eq : splitChild? row27686Orientation.signs box27686_7_gram980_run0 0 0 3 7 (132888305317364) false = box27686_7_gram980_left := by decide +kernel

def box27686_7_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram980_run0 0 0 3 7 (132888305317364) true).map Grid.toRows)
def box27686_7_gram980_right : Option (Grid 12) := box27686_7_gram980_rightRows.map Grid.ofRows
theorem box27686_7_gram980_right_eq : splitChild? row27686Orientation.signs box27686_7_gram980_run0 0 0 3 7 (132888305317364) true = box27686_7_gram980_right := by decide +kernel

theorem box27686_7_gram981_run : box27686_7_gram980_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram980_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram980_left

def box27686_7_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram980_left 0 0 1 10 (87828585099816) false).map Grid.toRows)
def box27686_7_gram981_left : Option (Grid 12) := box27686_7_gram981_leftRows.map Grid.ofRows
theorem box27686_7_gram981_left_eq : splitChild? row27686Orientation.signs box27686_7_gram980_left 0 0 1 10 (87828585099816) false = box27686_7_gram981_left := by decide +kernel

def box27686_7_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram980_left 0 0 1 10 (87828585099816) true).map Grid.toRows)
def box27686_7_gram981_right : Option (Grid 12) := box27686_7_gram981_rightRows.map Grid.ofRows
theorem box27686_7_gram981_right_eq : splitChild? row27686Orientation.signs box27686_7_gram980_left 0 0 1 10 (87828585099816) true = box27686_7_gram981_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
