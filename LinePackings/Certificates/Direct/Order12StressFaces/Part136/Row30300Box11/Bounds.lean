module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30300_11_start : Option (Grid 12) := box30300_11_startRows.map Grid.ofRows
theorem box30300_11_start_eq : (some (angleStart row30300Pattern row30300Cuts (207851678114774, 208221114021707))) = box30300_11_start := by decide +kernel

def box30300_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_start.bind (run row30300Orientation.signs 6 0x532060323260603296b87263))).map Grid.toRows)
def box30300_11_gram0_run0 : Option (Grid 12) := box30300_11_gram0_run0Rows.map Grid.ofRows
theorem box30300_11_gram0_run0_eq : (box30300_11_start.bind (run row30300Orientation.signs 6 0x532060323260603296b87263)) = box30300_11_gram0_run0 := by decide +kernel

theorem box30300_11_gram0_run : box30300_11_start.bind (run row30300Orientation.signs 6 0x532060323260603296b87263) = box30300_11_gram0_run0 :=
  box30300_11_gram0_run0_eq

def box30300_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram0_run0 0 0 4 5 (113797495716557) false).map Grid.toRows)
def box30300_11_gram0_left : Option (Grid 12) := box30300_11_gram0_leftRows.map Grid.ofRows
theorem box30300_11_gram0_left_eq : splitChild? row30300Orientation.signs box30300_11_gram0_run0 0 0 4 5 (113797495716557) false = box30300_11_gram0_left := by decide +kernel

def box30300_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram0_run0 0 0 4 5 (113797495716557) true).map Grid.toRows)
def box30300_11_gram0_right : Option (Grid 12) := box30300_11_gram0_rightRows.map Grid.ofRows
theorem box30300_11_gram0_right_eq : splitChild? row30300Orientation.signs box30300_11_gram0_run0 0 0 4 5 (113797495716557) true = box30300_11_gram0_right := by decide +kernel

theorem box30300_11_gram1_run : box30300_11_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_11_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_11_gram0_left

def box30300_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram0_left 0 0 5 6 (106607909574686) false).map Grid.toRows)
def box30300_11_gram1_left : Option (Grid 12) := box30300_11_gram1_leftRows.map Grid.ofRows
theorem box30300_11_gram1_left_eq : splitChild? row30300Orientation.signs box30300_11_gram0_left 0 0 5 6 (106607909574686) false = box30300_11_gram1_left := by decide +kernel

def box30300_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram0_left 0 0 5 6 (106607909574686) true).map Grid.toRows)
def box30300_11_gram1_right : Option (Grid 12) := box30300_11_gram1_rightRows.map Grid.ofRows
theorem box30300_11_gram1_right_eq : splitChild? row30300Orientation.signs box30300_11_gram0_left 0 0 5 6 (106607909574686) true = box30300_11_gram1_right := by decide +kernel

theorem box30300_11_gram2_run : box30300_11_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_11_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_11_gram1_left

def box30300_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram1_left 0 0 4 5 (69646733060827) false).map Grid.toRows)
def box30300_11_gram2_left : Option (Grid 12) := box30300_11_gram2_leftRows.map Grid.ofRows
theorem box30300_11_gram2_left_eq : splitChild? row30300Orientation.signs box30300_11_gram1_left 0 0 4 5 (69646733060827) false = box30300_11_gram2_left := by decide +kernel

def box30300_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram1_left 0 0 4 5 (69646733060827) true).map Grid.toRows)
def box30300_11_gram2_right : Option (Grid 12) := box30300_11_gram2_rightRows.map Grid.ofRows
theorem box30300_11_gram2_right_eq : splitChild? row30300Orientation.signs box30300_11_gram1_left 0 0 4 5 (69646733060827) true = box30300_11_gram2_right := by decide +kernel

def box30300_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_11_gram4_run0 : Option (Grid 12) := box30300_11_gram4_run0Rows.map Grid.ofRows
theorem box30300_11_gram4_run0_eq : (box30300_11_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_11_gram4_run0 := by decide +kernel

theorem box30300_11_gram4_run : box30300_11_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_11_gram4_run0 :=
  box30300_11_gram4_run0_eq

def box30300_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram4_run0 0 0 5 6 (66051939989892) false).map Grid.toRows)
def box30300_11_gram4_left : Option (Grid 12) := box30300_11_gram4_leftRows.map Grid.ofRows
theorem box30300_11_gram4_left_eq : splitChild? row30300Orientation.signs box30300_11_gram4_run0 0 0 5 6 (66051939989892) false = box30300_11_gram4_left := by decide +kernel

def box30300_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram4_run0 0 0 5 6 (66051939989892) true).map Grid.toRows)
def box30300_11_gram4_right : Option (Grid 12) := box30300_11_gram4_rightRows.map Grid.ofRows
theorem box30300_11_gram4_right_eq : splitChild? row30300Orientation.signs box30300_11_gram4_run0 0 0 5 6 (66051939989892) true = box30300_11_gram4_right := by decide +kernel

def box30300_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram4_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_11_gram5_run0 : Option (Grid 12) := box30300_11_gram5_run0Rows.map Grid.ofRows
theorem box30300_11_gram5_run0_eq : (box30300_11_gram4_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_11_gram5_run0 := by decide +kernel

theorem box30300_11_gram5_run : box30300_11_gram4_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_11_gram5_run0 :=
  box30300_11_gram5_run0_eq

def box30300_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram5_run0 0 0 4 5 (91722114388692) false).map Grid.toRows)
def box30300_11_gram5_left : Option (Grid 12) := box30300_11_gram5_leftRows.map Grid.ofRows
theorem box30300_11_gram5_left_eq : splitChild? row30300Orientation.signs box30300_11_gram5_run0 0 0 4 5 (91722114388692) false = box30300_11_gram5_left := by decide +kernel

def box30300_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram5_run0 0 0 4 5 (91722114388692) true).map Grid.toRows)
def box30300_11_gram5_right : Option (Grid 12) := box30300_11_gram5_rightRows.map Grid.ofRows
theorem box30300_11_gram5_right_eq : splitChild? row30300Orientation.signs box30300_11_gram5_run0 0 0 4 5 (91722114388692) true = box30300_11_gram5_right := by decide +kernel

theorem box30300_11_gram28_run : box30300_11_gram4_right.bind (run row30300Orientation.signs 0 0x0) = box30300_11_gram4_right :=
  run_from_zero row30300Orientation.signs 0 box30300_11_gram4_right

def box30300_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram4_right 0 0 4 5 (91722114388692) false).map Grid.toRows)
def box30300_11_gram28_left : Option (Grid 12) := box30300_11_gram28_leftRows.map Grid.ofRows
theorem box30300_11_gram28_left_eq : splitChild? row30300Orientation.signs box30300_11_gram4_right 0 0 4 5 (91722114388692) false = box30300_11_gram28_left := by decide +kernel

def box30300_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram4_right 0 0 4 5 (91722114388692) true).map Grid.toRows)
def box30300_11_gram28_right : Option (Grid 12) := box30300_11_gram28_rightRows.map Grid.ofRows
theorem box30300_11_gram28_right_eq : splitChild? row30300Orientation.signs box30300_11_gram4_right 0 0 4 5 (91722114388692) true = box30300_11_gram28_right := by decide +kernel

def box30300_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram28_right.bind (run row30300Orientation.signs 1 0xa254))).map Grid.toRows)
def box30300_11_gram54_run0 : Option (Grid 12) := box30300_11_gram54_run0Rows.map Grid.ofRows
theorem box30300_11_gram54_run0_eq : (box30300_11_gram28_right.bind (run row30300Orientation.signs 1 0xa254)) = box30300_11_gram54_run0 := by decide +kernel

theorem box30300_11_gram54_run : box30300_11_gram28_right.bind (run row30300Orientation.signs 1 0xa254) = box30300_11_gram54_run0 :=
  box30300_11_gram54_run0_eq

def box30300_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram54_run0 0 0 5 6 (86329924782289) false).map Grid.toRows)
def box30300_11_gram54_left : Option (Grid 12) := box30300_11_gram54_leftRows.map Grid.ofRows
theorem box30300_11_gram54_left_eq : splitChild? row30300Orientation.signs box30300_11_gram54_run0 0 0 5 6 (86329924782289) false = box30300_11_gram54_left := by decide +kernel

def box30300_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram54_run0 0 0 5 6 (86329924782289) true).map Grid.toRows)
def box30300_11_gram54_right : Option (Grid 12) := box30300_11_gram54_rightRows.map Grid.ofRows
theorem box30300_11_gram54_right_eq : splitChild? row30300Orientation.signs box30300_11_gram54_run0 0 0 5 6 (86329924782289) true = box30300_11_gram54_right := by decide +kernel

def box30300_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram54_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
def box30300_11_gram70_run0 : Option (Grid 12) := box30300_11_gram70_run0Rows.map Grid.ofRows
theorem box30300_11_gram70_run0_eq : (box30300_11_gram54_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_11_gram70_run0 := by decide +kernel

theorem box30300_11_gram70_run : box30300_11_gram54_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_11_gram70_run0 :=
  box30300_11_gram70_run0_eq

def box30300_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram70_run0 0 0 4 5 (102759805052624) false).map Grid.toRows)
def box30300_11_gram70_left : Option (Grid 12) := box30300_11_gram70_leftRows.map Grid.ofRows
theorem box30300_11_gram70_left_eq : splitChild? row30300Orientation.signs box30300_11_gram70_run0 0 0 4 5 (102759805052624) false = box30300_11_gram70_left := by decide +kernel

def box30300_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram70_run0 0 0 4 5 (102759805052624) true).map Grid.toRows)
def box30300_11_gram70_right : Option (Grid 12) := box30300_11_gram70_rightRows.map Grid.ofRows
theorem box30300_11_gram70_right_eq : splitChild? row30300Orientation.signs box30300_11_gram70_run0 0 0 4 5 (102759805052624) true = box30300_11_gram70_right := by decide +kernel

def box30300_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram0_right.bind (run row30300Orientation.signs 8 0x314040515486b465a254504265415041))).map Grid.toRows)
def box30300_11_gram104_run0 : Option (Grid 12) := box30300_11_gram104_run0Rows.map Grid.ofRows
theorem box30300_11_gram104_run0_eq : (box30300_11_gram0_right.bind (run row30300Orientation.signs 8 0x314040515486b465a254504265415041)) = box30300_11_gram104_run0 := by decide +kernel

theorem box30300_11_gram104_run : box30300_11_gram0_right.bind (run row30300Orientation.signs 8 0x314040515486b465a254504265415041) = box30300_11_gram104_run0 :=
  box30300_11_gram104_run0_eq

def box30300_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram104_run0 0 0 5 6 (79570892434186) false).map Grid.toRows)
def box30300_11_gram104_left : Option (Grid 12) := box30300_11_gram104_leftRows.map Grid.ofRows
theorem box30300_11_gram104_left_eq : splitChild? row30300Orientation.signs box30300_11_gram104_run0 0 0 5 6 (79570892434186) false = box30300_11_gram104_left := by decide +kernel

def box30300_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram104_run0 0 0 5 6 (79570892434186) true).map Grid.toRows)
def box30300_11_gram104_right : Option (Grid 12) := box30300_11_gram104_rightRows.map Grid.ofRows
theorem box30300_11_gram104_right_eq : splitChild? row30300Orientation.signs box30300_11_gram104_run0 0 0 5 6 (79570892434186) true = box30300_11_gram104_right := by decide +kernel

theorem box30300_11_gram105_run : box30300_11_gram104_left.bind (run row30300Orientation.signs 0 0x0) = box30300_11_gram104_left :=
  run_from_zero row30300Orientation.signs 0 box30300_11_gram104_left

def box30300_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram104_left 0 0 5 6 (52533431419642) false).map Grid.toRows)
def box30300_11_gram105_left : Option (Grid 12) := box30300_11_gram105_leftRows.map Grid.ofRows
theorem box30300_11_gram105_left_eq : splitChild? row30300Orientation.signs box30300_11_gram104_left 0 0 5 6 (52533431419642) false = box30300_11_gram105_left := by decide +kernel

def box30300_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram104_left 0 0 5 6 (52533431419642) true).map Grid.toRows)
def box30300_11_gram105_right : Option (Grid 12) := box30300_11_gram105_rightRows.map Grid.ofRows
theorem box30300_11_gram105_right_eq : splitChild? row30300Orientation.signs box30300_11_gram104_left 0 0 5 6 (52533431419642) true = box30300_11_gram105_right := by decide +kernel

def box30300_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram105_left.bind (run row30300Orientation.signs 10 0x6032326553613165b59453105486316553625062))).map Grid.toRows)
def box30300_11_gram106_run0 : Option (Grid 12) := box30300_11_gram106_run0Rows.map Grid.ofRows
theorem box30300_11_gram106_run0_eq : (box30300_11_gram105_left.bind (run row30300Orientation.signs 10 0x6032326553613165b59453105486316553625062)) = box30300_11_gram106_run0 := by decide +kernel

theorem box30300_11_gram106_run : box30300_11_gram105_left.bind (run row30300Orientation.signs 10 0x6032326553613165b59453105486316553625062) = box30300_11_gram106_run0 :=
  box30300_11_gram106_run0_eq

def box30300_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram106_run0 0 0 4 5 (136472877954034) false).map Grid.toRows)
def box30300_11_gram106_left : Option (Grid 12) := box30300_11_gram106_leftRows.map Grid.ofRows
theorem box30300_11_gram106_left_eq : splitChild? row30300Orientation.signs box30300_11_gram106_run0 0 0 4 5 (136472877954034) false = box30300_11_gram106_left := by decide +kernel

def box30300_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram106_run0 0 0 4 5 (136472877954034) true).map Grid.toRows)
def box30300_11_gram106_right : Option (Grid 12) := box30300_11_gram106_rightRows.map Grid.ofRows
theorem box30300_11_gram106_right_eq : splitChild? row30300Orientation.signs box30300_11_gram106_run0 0 0 4 5 (136472877954034) true = box30300_11_gram106_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
