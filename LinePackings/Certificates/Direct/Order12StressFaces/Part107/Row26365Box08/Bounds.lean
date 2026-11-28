module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26365_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box26365_8_start : Option (Grid 12) := box26365_8_startRows.map Grid.ofRows
theorem box26365_8_start_eq : (some (angleStart row26365Pattern row26365Cuts (206743370393976, 207112806300908))) = box26365_8_start := by decide +kernel

def box26365_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_start.bind (run row26365Orientation.signs 9 0x2160a3949043b382b0826081526180618531))).map Grid.toRows)
def box26365_8_gram0_run0 : Option (Grid 12) := box26365_8_gram0_run0Rows.map Grid.ofRows
theorem box26365_8_gram0_run0_eq : (box26365_8_start.bind (run row26365Orientation.signs 9 0x2160a3949043b382b0826081526180618531)) = box26365_8_gram0_run0 := by decide +kernel

theorem box26365_8_gram0_run : box26365_8_start.bind (run row26365Orientation.signs 9 0x2160a3949043b382b0826081526180618531) = box26365_8_gram0_run0 :=
  box26365_8_gram0_run0_eq

def box26365_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram0_run0 0 0 2 9 (-114671920349500) false).map Grid.toRows)
def box26365_8_gram0_left : Option (Grid 12) := box26365_8_gram0_leftRows.map Grid.ofRows
theorem box26365_8_gram0_left_eq : splitChild? row26365Orientation.signs box26365_8_gram0_run0 0 0 2 9 (-114671920349500) false = box26365_8_gram0_left := by decide +kernel

def box26365_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram0_run0 0 0 2 9 (-114671920349500) true).map Grid.toRows)
def box26365_8_gram0_right : Option (Grid 12) := box26365_8_gram0_rightRows.map Grid.ofRows
theorem box26365_8_gram0_right_eq : splitChild? row26365Orientation.signs box26365_8_gram0_run0 0 0 2 9 (-114671920349500) true = box26365_8_gram0_right := by decide +kernel

theorem box26365_8_gram1_run : box26365_8_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram0_left

def box26365_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram0_left 0 0 2 4 (-108905586880380) false).map Grid.toRows)
def box26365_8_gram1_left : Option (Grid 12) := box26365_8_gram1_leftRows.map Grid.ofRows
theorem box26365_8_gram1_left_eq : splitChild? row26365Orientation.signs box26365_8_gram0_left 0 0 2 4 (-108905586880380) false = box26365_8_gram1_left := by decide +kernel

def box26365_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram0_left 0 0 2 4 (-108905586880380) true).map Grid.toRows)
def box26365_8_gram1_right : Option (Grid 12) := box26365_8_gram1_rightRows.map Grid.ofRows
theorem box26365_8_gram1_right_eq : splitChild? row26365Orientation.signs box26365_8_gram0_left 0 0 2 4 (-108905586880380) true = box26365_8_gram1_right := by decide +kernel

def box26365_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_8_gram1_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26365_8_gram2_run0 : Option (Grid 12) := box26365_8_gram2_run0Rows.map Grid.ofRows
theorem box26365_8_gram2_run0_eq : (box26365_8_gram1_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_8_gram2_run0 := by decide +kernel

theorem box26365_8_gram2_run : box26365_8_gram1_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_8_gram2_run0 :=
  box26365_8_gram2_run0_eq

def box26365_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram2_run0 0 0 2 9 (-160892363325204) false).map Grid.toRows)
def box26365_8_gram2_left : Option (Grid 12) := box26365_8_gram2_leftRows.map Grid.ofRows
theorem box26365_8_gram2_left_eq : splitChild? row26365Orientation.signs box26365_8_gram2_run0 0 0 2 9 (-160892363325204) false = box26365_8_gram2_left := by decide +kernel

def box26365_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram2_run0 0 0 2 9 (-160892363325204) true).map Grid.toRows)
def box26365_8_gram2_right : Option (Grid 12) := box26365_8_gram2_rightRows.map Grid.ofRows
theorem box26365_8_gram2_right_eq : splitChild? row26365Orientation.signs box26365_8_gram2_run0 0 0 2 9 (-160892363325204) true = box26365_8_gram2_right := by decide +kernel

theorem box26365_8_gram3_run : box26365_8_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram2_left

def box26365_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram2_left 0 0 2 4 (-143245745537621) false).map Grid.toRows)
def box26365_8_gram3_left : Option (Grid 12) := box26365_8_gram3_leftRows.map Grid.ofRows
theorem box26365_8_gram3_left_eq : splitChild? row26365Orientation.signs box26365_8_gram2_left 0 0 2 4 (-143245745537621) false = box26365_8_gram3_left := by decide +kernel

def box26365_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram2_left 0 0 2 4 (-143245745537621) true).map Grid.toRows)
def box26365_8_gram3_right : Option (Grid 12) := box26365_8_gram3_rightRows.map Grid.ofRows
theorem box26365_8_gram3_right_eq : splitChild? row26365Orientation.signs box26365_8_gram2_left 0 0 2 4 (-143245745537621) true = box26365_8_gram3_right := by decide +kernel

theorem box26365_8_gram5_run : box26365_8_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_8_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_8_gram3_right

def box26365_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram3_right 0 0 2 9 (-184002584813056) false).map Grid.toRows)
def box26365_8_gram5_left : Option (Grid 12) := box26365_8_gram5_leftRows.map Grid.ofRows
theorem box26365_8_gram5_left_eq : splitChild? row26365Orientation.signs box26365_8_gram3_right 0 0 2 9 (-184002584813056) false = box26365_8_gram5_left := by decide +kernel

def box26365_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_8_gram3_right 0 0 2 9 (-184002584813056) true).map Grid.toRows)
def box26365_8_gram5_right : Option (Grid 12) := box26365_8_gram5_rightRows.map Grid.ofRows
theorem box26365_8_gram5_right_eq : splitChild? row26365Orientation.signs box26365_8_gram3_right 0 0 2 9 (-184002584813056) true = box26365_8_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
