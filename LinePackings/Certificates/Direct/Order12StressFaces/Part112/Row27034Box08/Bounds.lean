module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27034_8_start : Option (Grid 12) := box27034_8_startRows.map Grid.ofRows
theorem box27034_8_start_eq : (some (angleStart row27034Pattern row27034Cuts (206743370393976, 207112806300908))) = box27034_8_start := by decide +kernel

def box27034_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_start.bind (run row27034Orientation.signs 7 0x321042302130321021303210b051))).map Grid.toRows)
def box27034_8_gram0_run0 : Option (Grid 12) := box27034_8_gram0_run0Rows.map Grid.ofRows
theorem box27034_8_gram0_run0_eq : (box27034_8_start.bind (run row27034Orientation.signs 7 0x321042302130321021303210b051)) = box27034_8_gram0_run0 := by decide +kernel

theorem box27034_8_gram0_run : box27034_8_start.bind (run row27034Orientation.signs 7 0x321042302130321021303210b051) = box27034_8_gram0_run0 :=
  box27034_8_gram0_run0_eq

def box27034_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram0_run0 0 0 0 11 (18720785216549) false).map Grid.toRows)
def box27034_8_gram0_left : Option (Grid 12) := box27034_8_gram0_leftRows.map Grid.ofRows
theorem box27034_8_gram0_left_eq : splitChild? row27034Orientation.signs box27034_8_gram0_run0 0 0 0 11 (18720785216549) false = box27034_8_gram0_left := by decide +kernel

def box27034_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram0_run0 0 0 0 11 (18720785216549) true).map Grid.toRows)
def box27034_8_gram0_right : Option (Grid 12) := box27034_8_gram0_rightRows.map Grid.ofRows
theorem box27034_8_gram0_right_eq : splitChild? row27034Orientation.signs box27034_8_gram0_run0 0 0 0 11 (18720785216549) true = box27034_8_gram0_right := by decide +kernel

theorem box27034_8_gram1_run : box27034_8_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram0_left

def box27034_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram0_left 0 0 0 11 (-75475225325630) false).map Grid.toRows)
def box27034_8_gram1_left : Option (Grid 12) := box27034_8_gram1_leftRows.map Grid.ofRows
theorem box27034_8_gram1_left_eq : splitChild? row27034Orientation.signs box27034_8_gram0_left 0 0 0 11 (-75475225325630) false = box27034_8_gram1_left := by decide +kernel

def box27034_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram0_left 0 0 0 11 (-75475225325630) true).map Grid.toRows)
def box27034_8_gram1_right : Option (Grid 12) := box27034_8_gram1_rightRows.map Grid.ofRows
theorem box27034_8_gram1_right_eq : splitChild? row27034Orientation.signs box27034_8_gram0_left 0 0 0 11 (-75475225325630) true = box27034_8_gram1_right := by decide +kernel

theorem box27034_8_gram3_run : box27034_8_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram1_right

def box27034_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram1_right 0 0 4 6 (-114671920349500) false).map Grid.toRows)
def box27034_8_gram3_left : Option (Grid 12) := box27034_8_gram3_leftRows.map Grid.ofRows
theorem box27034_8_gram3_left_eq : splitChild? row27034Orientation.signs box27034_8_gram1_right 0 0 4 6 (-114671920349500) false = box27034_8_gram3_left := by decide +kernel

def box27034_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram1_right 0 0 4 6 (-114671920349500) true).map Grid.toRows)
def box27034_8_gram3_right : Option (Grid 12) := box27034_8_gram3_rightRows.map Grid.ofRows
theorem box27034_8_gram3_right_eq : splitChild? row27034Orientation.signs box27034_8_gram1_right 0 0 4 6 (-114671920349500) true = box27034_8_gram3_right := by decide +kernel

theorem box27034_8_gram118_run : box27034_8_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram0_right

def box27034_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram0_right 0 0 0 11 (112916795758728) false).map Grid.toRows)
def box27034_8_gram118_left : Option (Grid 12) := box27034_8_gram118_leftRows.map Grid.ofRows
theorem box27034_8_gram118_left_eq : splitChild? row27034Orientation.signs box27034_8_gram0_right 0 0 0 11 (112916795758728) false = box27034_8_gram118_left := by decide +kernel

def box27034_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram0_right 0 0 0 11 (112916795758728) true).map Grid.toRows)
def box27034_8_gram118_right : Option (Grid 12) := box27034_8_gram118_rightRows.map Grid.ofRows
theorem box27034_8_gram118_right_eq : splitChild? row27034Orientation.signs box27034_8_gram0_right 0 0 0 11 (112916795758728) true = box27034_8_gram118_right := by decide +kernel

theorem box27034_8_gram119_run : box27034_8_gram118_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram118_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram118_left

def box27034_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram118_left 0 0 0 6 (114671920349500) false).map Grid.toRows)
def box27034_8_gram119_left : Option (Grid 12) := box27034_8_gram119_leftRows.map Grid.ofRows
theorem box27034_8_gram119_left_eq : splitChild? row27034Orientation.signs box27034_8_gram118_left 0 0 0 6 (114671920349500) false = box27034_8_gram119_left := by decide +kernel

def box27034_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram118_left 0 0 0 6 (114671920349500) true).map Grid.toRows)
def box27034_8_gram119_right : Option (Grid 12) := box27034_8_gram119_rightRows.map Grid.ofRows
theorem box27034_8_gram119_right_eq : splitChild? row27034Orientation.signs box27034_8_gram118_left 0 0 0 6 (114671920349500) true = box27034_8_gram119_right := by decide +kernel

def box27034_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram119_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_8_gram209_run0 : Option (Grid 12) := box27034_8_gram209_run0Rows.map Grid.ofRows
theorem box27034_8_gram209_run0_eq : (box27034_8_gram119_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_8_gram209_run0 := by decide +kernel

theorem box27034_8_gram209_run : box27034_8_gram119_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_8_gram209_run0 :=
  box27034_8_gram209_run0_eq

def box27034_8_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram209_run0 0 0 4 6 (-114671920349500) false).map Grid.toRows)
def box27034_8_gram209_left : Option (Grid 12) := box27034_8_gram209_leftRows.map Grid.ofRows
theorem box27034_8_gram209_left_eq : splitChild? row27034Orientation.signs box27034_8_gram209_run0 0 0 4 6 (-114671920349500) false = box27034_8_gram209_left := by decide +kernel

def box27034_8_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram209_run0 0 0 4 6 (-114671920349500) true).map Grid.toRows)
def box27034_8_gram209_right : Option (Grid 12) := box27034_8_gram209_rightRows.map Grid.ofRows
theorem box27034_8_gram209_right_eq : splitChild? row27034Orientation.signs box27034_8_gram209_run0 0 0 4 6 (-114671920349500) true = box27034_8_gram209_right := by decide +kernel

theorem box27034_8_gram352_run : box27034_8_gram118_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram118_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram118_right

def box27034_8_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram118_right 0 0 0 6 (114671920349500) false).map Grid.toRows)
def box27034_8_gram352_left : Option (Grid 12) := box27034_8_gram352_leftRows.map Grid.ofRows
theorem box27034_8_gram352_left_eq : splitChild? row27034Orientation.signs box27034_8_gram118_right 0 0 0 6 (114671920349500) false = box27034_8_gram352_left := by decide +kernel

def box27034_8_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram118_right 0 0 0 6 (114671920349500) true).map Grid.toRows)
def box27034_8_gram352_right : Option (Grid 12) := box27034_8_gram352_rightRows.map Grid.ofRows
theorem box27034_8_gram352_right_eq : splitChild? row27034Orientation.signs box27034_8_gram118_right 0 0 0 6 (114671920349500) true = box27034_8_gram352_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
