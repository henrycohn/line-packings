module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27029_10_start : Option (Grid 12) := box27029_10_startRows.map Grid.ofRows
theorem box27029_10_start_eq : (some (angleStart row27029Pattern row27029Cuts (207482242207841, 207851678114774))) = box27029_10_start := by decide +kernel

def box27029_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_start.bind (run row27029Orientation.signs 7 0x5410a3b5b3528271502121503210))).map Grid.toRows)
def box27029_10_gram0_run0 : Option (Grid 12) := box27029_10_gram0_run0Rows.map Grid.ofRows
theorem box27029_10_gram0_run0_eq : (box27029_10_start.bind (run row27029Orientation.signs 7 0x5410a3b5b3528271502121503210)) = box27029_10_gram0_run0 := by decide +kernel

theorem box27029_10_gram0_run : box27029_10_start.bind (run row27029Orientation.signs 7 0x5410a3b5b3528271502121503210) = box27029_10_gram0_run0 :=
  box27029_10_gram0_run0_eq

def box27029_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram0_run0 0 0 1 11 (122562726221776) false).map Grid.toRows)
def box27029_10_gram0_left : Option (Grid 12) := box27029_10_gram0_leftRows.map Grid.ofRows
theorem box27029_10_gram0_left_eq : splitChild? row27029Orientation.signs box27029_10_gram0_run0 0 0 1 11 (122562726221776) false = box27029_10_gram0_left := by decide +kernel

def box27029_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram0_run0 0 0 1 11 (122562726221776) true).map Grid.toRows)
def box27029_10_gram0_right : Option (Grid 12) := box27029_10_gram0_rightRows.map Grid.ofRows
theorem box27029_10_gram0_right_eq : splitChild? row27029Orientation.signs box27029_10_gram0_run0 0 0 1 11 (122562726221776) true = box27029_10_gram0_right := by decide +kernel

def box27029_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
def box27029_10_gram1_run0 : Option (Grid 12) := box27029_10_gram1_run0Rows.map Grid.ofRows
theorem box27029_10_gram1_run0_eq : (box27029_10_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_10_gram1_run0 := by decide +kernel

theorem box27029_10_gram1_run : box27029_10_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_10_gram1_run0 :=
  box27029_10_gram1_run0_eq

def box27029_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram1_run0 0 0 3 11 (-98148889505492) false).map Grid.toRows)
def box27029_10_gram1_left : Option (Grid 12) := box27029_10_gram1_leftRows.map Grid.ofRows
theorem box27029_10_gram1_left_eq : splitChild? row27029Orientation.signs box27029_10_gram1_run0 0 0 3 11 (-98148889505492) false = box27029_10_gram1_left := by decide +kernel

def box27029_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram1_run0 0 0 3 11 (-98148889505492) true).map Grid.toRows)
def box27029_10_gram1_right : Option (Grid 12) := box27029_10_gram1_rightRows.map Grid.ofRows
theorem box27029_10_gram1_right_eq : splitChild? row27029Orientation.signs box27029_10_gram1_run0 0 0 3 11 (-98148889505492) true = box27029_10_gram1_right := by decide +kernel

theorem box27029_10_gram11_run : box27029_10_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_10_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_10_gram1_right

def box27029_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram1_right 0 0 1 11 (79918250275277) false).map Grid.toRows)
def box27029_10_gram11_left : Option (Grid 12) := box27029_10_gram11_leftRows.map Grid.ofRows
theorem box27029_10_gram11_left_eq : splitChild? row27029Orientation.signs box27029_10_gram1_right 0 0 1 11 (79918250275277) false = box27029_10_gram11_left := by decide +kernel

def box27029_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram1_right 0 0 1 11 (79918250275277) true).map Grid.toRows)
def box27029_10_gram11_right : Option (Grid 12) := box27029_10_gram11_rightRows.map Grid.ofRows
theorem box27029_10_gram11_right_eq : splitChild? row27029Orientation.signs box27029_10_gram1_right 0 0 1 11 (79918250275277) true = box27029_10_gram11_right := by decide +kernel

def box27029_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram11_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
def box27029_10_gram15_run0 : Option (Grid 12) := box27029_10_gram15_run0Rows.map Grid.ofRows
theorem box27029_10_gram15_run0_eq : (box27029_10_gram11_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_10_gram15_run0 := by decide +kernel

theorem box27029_10_gram15_run : box27029_10_gram11_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_10_gram15_run0 :=
  box27029_10_gram15_run0_eq

def box27029_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram15_run0 0 0 3 11 (-61277304184871) false).map Grid.toRows)
def box27029_10_gram15_left : Option (Grid 12) := box27029_10_gram15_leftRows.map Grid.ofRows
theorem box27029_10_gram15_left_eq : splitChild? row27029Orientation.signs box27029_10_gram15_run0 0 0 3 11 (-61277304184871) false = box27029_10_gram15_left := by decide +kernel

def box27029_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram15_run0 0 0 3 11 (-61277304184871) true).map Grid.toRows)
def box27029_10_gram15_right : Option (Grid 12) := box27029_10_gram15_rightRows.map Grid.ofRows
theorem box27029_10_gram15_right_eq : splitChild? row27029Orientation.signs box27029_10_gram15_run0 0 0 3 11 (-61277304184871) true = box27029_10_gram15_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
