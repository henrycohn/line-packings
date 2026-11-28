module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22007_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box22007_8_start : Option (Grid 12) := box22007_8_startRows.map Grid.ofRows
theorem box22007_8_start_eq : (some (angleStart row22007Pattern row22007Cuts (206743370393976, 207112806300908))) = box22007_8_start := by decide +kernel

def box22007_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_start.bind (run row22007Orientation.signs 4 0x7490709485319460))).map Grid.toRows)
def box22007_8_gram0_run0 : Option (Grid 12) := box22007_8_gram0_run0Rows.map Grid.ofRows
theorem box22007_8_gram0_run0_eq : (box22007_8_start.bind (run row22007Orientation.signs 4 0x7490709485319460)) = box22007_8_gram0_run0 := by decide +kernel

theorem box22007_8_gram0_run : box22007_8_start.bind (run row22007Orientation.signs 4 0x7490709485319460) = box22007_8_gram0_run0 :=
  box22007_8_gram0_run0_eq

def box22007_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram0_run0 0 0 0 7 (143338101032177) false).map Grid.toRows)
def box22007_8_gram0_left : Option (Grid 12) := box22007_8_gram0_leftRows.map Grid.ofRows
theorem box22007_8_gram0_left_eq : splitChild? row22007Orientation.signs box22007_8_gram0_run0 0 0 0 7 (143338101032177) false = box22007_8_gram0_left := by decide +kernel

def box22007_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram0_run0 0 0 0 7 (143338101032177) true).map Grid.toRows)
def box22007_8_gram0_right : Option (Grid 12) := box22007_8_gram0_rightRows.map Grid.ofRows
theorem box22007_8_gram0_right_eq : splitChild? row22007Orientation.signs box22007_8_gram0_run0 0 0 0 7 (143338101032177) true = box22007_8_gram0_right := by decide +kernel

def box22007_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram0_right.bind (run row22007Orientation.signs 3 0x213032102153))).map Grid.toRows)
def box22007_8_gram4_run0 : Option (Grid 12) := box22007_8_gram4_run0Rows.map Grid.ofRows
theorem box22007_8_gram4_run0_eq : (box22007_8_gram0_right.bind (run row22007Orientation.signs 3 0x213032102153)) = box22007_8_gram4_run0 := by decide +kernel

theorem box22007_8_gram4_run : box22007_8_gram0_right.bind (run row22007Orientation.signs 3 0x213032102153) = box22007_8_gram4_run0 :=
  box22007_8_gram4_run0_eq

def box22007_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram4_run0 0 0 1 2 (82735117265462) false).map Grid.toRows)
def box22007_8_gram4_left : Option (Grid 12) := box22007_8_gram4_leftRows.map Grid.ofRows
theorem box22007_8_gram4_left_eq : splitChild? row22007Orientation.signs box22007_8_gram4_run0 0 0 1 2 (82735117265462) false = box22007_8_gram4_left := by decide +kernel

def box22007_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram4_run0 0 0 1 2 (82735117265462) true).map Grid.toRows)
def box22007_8_gram4_right : Option (Grid 12) := box22007_8_gram4_rightRows.map Grid.ofRows
theorem box22007_8_gram4_right_eq : splitChild? row22007Orientation.signs box22007_8_gram4_run0 0 0 1 2 (82735117265462) true = box22007_8_gram4_right := by decide +kernel

def box22007_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram4_left.bind (run row22007Orientation.signs 10 0x3210215354325321502121535321432132102153))).map Grid.toRows)
def box22007_8_gram5_run0 : Option (Grid 12) := box22007_8_gram5_run0Rows.map Grid.ofRows
theorem box22007_8_gram5_run0_eq : (box22007_8_gram4_left.bind (run row22007Orientation.signs 10 0x3210215354325321502121535321432132102153)) = box22007_8_gram5_run0 := by decide +kernel

theorem box22007_8_gram5_run : box22007_8_gram4_left.bind (run row22007Orientation.signs 10 0x3210215354325321502121535321432132102153) = box22007_8_gram5_run0 :=
  box22007_8_gram5_run0_eq

def box22007_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram5_run0 0 0 0 7 (175225453666542) false).map Grid.toRows)
def box22007_8_gram5_left : Option (Grid 12) := box22007_8_gram5_leftRows.map Grid.ofRows
theorem box22007_8_gram5_left_eq : splitChild? row22007Orientation.signs box22007_8_gram5_run0 0 0 0 7 (175225453666542) false = box22007_8_gram5_left := by decide +kernel

def box22007_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram5_run0 0 0 0 7 (175225453666542) true).map Grid.toRows)
def box22007_8_gram5_right : Option (Grid 12) := box22007_8_gram5_rightRows.map Grid.ofRows
theorem box22007_8_gram5_right_eq : splitChild? row22007Orientation.signs box22007_8_gram5_run0 0 0 0 7 (175225453666542) true = box22007_8_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
