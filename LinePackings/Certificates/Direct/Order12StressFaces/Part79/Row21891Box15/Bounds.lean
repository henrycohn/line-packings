module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21891 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21891_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21891Pattern row21891Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21891_15_start : Option (Grid 12) := box21891_15_startRows.map Grid.ofRows
theorem box21891_15_start_eq : (some (angleStart row21891Pattern row21891Cuts (209329421742506, 209698857649439))) = box21891_15_start := by decide +kernel

def box21891_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_start.bind (run row21891Orientation.signs 4 0x9562537143718531))).map Grid.toRows)
def box21891_15_gram0_run0 : Option (Grid 12) := box21891_15_gram0_run0Rows.map Grid.ofRows
theorem box21891_15_gram0_run0_eq : (box21891_15_start.bind (run row21891Orientation.signs 4 0x9562537143718531)) = box21891_15_gram0_run0 := by decide +kernel

theorem box21891_15_gram0_run : box21891_15_start.bind (run row21891Orientation.signs 4 0x9562537143718531) = box21891_15_gram0_run0 :=
  box21891_15_gram0_run0_eq

def box21891_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram0_run0 0 0 2 4 (-105797080221784) false).map Grid.toRows)
def box21891_15_gram0_left : Option (Grid 12) := box21891_15_gram0_leftRows.map Grid.ofRows
theorem box21891_15_gram0_left_eq : splitChild? row21891Orientation.signs box21891_15_gram0_run0 0 0 2 4 (-105797080221784) false = box21891_15_gram0_left := by decide +kernel

def box21891_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram0_run0 0 0 2 4 (-105797080221784) true).map Grid.toRows)
def box21891_15_gram0_right : Option (Grid 12) := box21891_15_gram0_rightRows.map Grid.ofRows
theorem box21891_15_gram0_right_eq : splitChild? row21891Orientation.signs box21891_15_gram0_run0 0 0 2 4 (-105797080221784) true = box21891_15_gram0_right := by decide +kernel

theorem box21891_15_gram10_run : box21891_15_gram0_right.bind (run row21891Orientation.signs 0 0x0) = box21891_15_gram0_right :=
  run_from_zero row21891Orientation.signs 0 box21891_15_gram0_right

def box21891_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram0_right 0 0 2 4 (-67836726087693) false).map Grid.toRows)
def box21891_15_gram10_left : Option (Grid 12) := box21891_15_gram10_leftRows.map Grid.ofRows
theorem box21891_15_gram10_left_eq : splitChild? row21891Orientation.signs box21891_15_gram0_right 0 0 2 4 (-67836726087693) false = box21891_15_gram10_left := by decide +kernel

def box21891_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram0_right 0 0 2 4 (-67836726087693) true).map Grid.toRows)
def box21891_15_gram10_right : Option (Grid 12) := box21891_15_gram10_rightRows.map Grid.ofRows
theorem box21891_15_gram10_right_eq : splitChild? row21891Orientation.signs box21891_15_gram0_right 0 0 2 4 (-67836726087693) true = box21891_15_gram10_right := by decide +kernel

theorem box21891_15_gram11_run : box21891_15_gram10_left.bind (run row21891Orientation.signs 0 0x0) = box21891_15_gram10_left :=
  run_from_zero row21891Orientation.signs 0 box21891_15_gram10_left

def box21891_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram10_left 0 0 1 2 (88626795755490) false).map Grid.toRows)
def box21891_15_gram11_left : Option (Grid 12) := box21891_15_gram11_leftRows.map Grid.ofRows
theorem box21891_15_gram11_left_eq : splitChild? row21891Orientation.signs box21891_15_gram10_left 0 0 1 2 (88626795755490) false = box21891_15_gram11_left := by decide +kernel

def box21891_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram10_left 0 0 1 2 (88626795755490) true).map Grid.toRows)
def box21891_15_gram11_right : Option (Grid 12) := box21891_15_gram11_rightRows.map Grid.ofRows
theorem box21891_15_gram11_right_eq : splitChild? row21891Orientation.signs box21891_15_gram10_left 0 0 1 2 (88626795755490) true = box21891_15_gram11_right := by decide +kernel

def box21891_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram11_left.bind (run row21891Orientation.signs 5 0x7032a341502143723251))).map Grid.toRows)
def box21891_15_gram12_run0 : Option (Grid 12) := box21891_15_gram12_run0Rows.map Grid.ofRows
theorem box21891_15_gram12_run0_eq : (box21891_15_gram11_left.bind (run row21891Orientation.signs 5 0x7032a341502143723251)) = box21891_15_gram12_run0 := by decide +kernel

theorem box21891_15_gram12_run : box21891_15_gram11_left.bind (run row21891Orientation.signs 5 0x7032a341502143723251) = box21891_15_gram12_run0 :=
  box21891_15_gram12_run0_eq

def box21891_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram12_run0 0 0 2 4 (-86816903154739) false).map Grid.toRows)
def box21891_15_gram12_left : Option (Grid 12) := box21891_15_gram12_leftRows.map Grid.ofRows
theorem box21891_15_gram12_left_eq : splitChild? row21891Orientation.signs box21891_15_gram12_run0 0 0 2 4 (-86816903154739) false = box21891_15_gram12_left := by decide +kernel

def box21891_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram12_run0 0 0 2 4 (-86816903154739) true).map Grid.toRows)
def box21891_15_gram12_right : Option (Grid 12) := box21891_15_gram12_rightRows.map Grid.ofRows
theorem box21891_15_gram12_right_eq : splitChild? row21891Orientation.signs box21891_15_gram12_run0 0 0 2 4 (-86816903154739) true = box21891_15_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
