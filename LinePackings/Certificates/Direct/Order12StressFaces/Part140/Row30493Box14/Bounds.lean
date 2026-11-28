module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30493_14_start : Option (Grid 12) := box30493_14_startRows.map Grid.ofRows
theorem box30493_14_start_eq : (some (angleStart row30493Pattern row30493Cuts (208959985835573, 209329421742506))) = box30493_14_start := by decide +kernel

def box30493_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_14_gram0_run0 : Option (Grid 12) := box30493_14_gram0_run0Rows.map Grid.ofRows
theorem box30493_14_gram0_run0_eq : (box30493_14_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_14_gram0_run0 := by decide +kernel

theorem box30493_14_gram0_run : box30493_14_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_14_gram0_run0 :=
  box30493_14_gram0_run0_eq

def box30493_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram0_run0 0 0 3 5 (-119053892000608) false).map Grid.toRows)
def box30493_14_gram0_left : Option (Grid 12) := box30493_14_gram0_leftRows.map Grid.ofRows
theorem box30493_14_gram0_left_eq : splitChild? row30493Orientation.signs box30493_14_gram0_run0 0 0 3 5 (-119053892000608) false = box30493_14_gram0_left := by decide +kernel

def box30493_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram0_run0 0 0 3 5 (-119053892000608) true).map Grid.toRows)
def box30493_14_gram0_right : Option (Grid 12) := box30493_14_gram0_rightRows.map Grid.ofRows
theorem box30493_14_gram0_right_eq : splitChild? row30493Orientation.signs box30493_14_gram0_run0 0 0 3 5 (-119053892000608) true = box30493_14_gram0_right := by decide +kernel

theorem box30493_14_gram6_run : box30493_14_gram0_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram0_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram0_right

def box30493_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram0_right 0 0 2 3 (102001286662301) false).map Grid.toRows)
def box30493_14_gram6_left : Option (Grid 12) := box30493_14_gram6_leftRows.map Grid.ofRows
theorem box30493_14_gram6_left_eq : splitChild? row30493Orientation.signs box30493_14_gram0_right 0 0 2 3 (102001286662301) false = box30493_14_gram6_left := by decide +kernel

def box30493_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram0_right 0 0 2 3 (102001286662301) true).map Grid.toRows)
def box30493_14_gram6_right : Option (Grid 12) := box30493_14_gram6_rightRows.map Grid.ofRows
theorem box30493_14_gram6_right_eq : splitChild? row30493Orientation.signs box30493_14_gram0_right 0 0 2 3 (102001286662301) true = box30493_14_gram6_right := by decide +kernel

theorem box30493_14_gram7_run : box30493_14_gram6_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram6_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram6_left

def box30493_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram6_left 0 0 3 5 (-73916127129659) false).map Grid.toRows)
def box30493_14_gram7_left : Option (Grid 12) := box30493_14_gram7_leftRows.map Grid.ofRows
theorem box30493_14_gram7_left_eq : splitChild? row30493Orientation.signs box30493_14_gram6_left 0 0 3 5 (-73916127129659) false = box30493_14_gram7_left := by decide +kernel

def box30493_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram6_left 0 0 3 5 (-73916127129659) true).map Grid.toRows)
def box30493_14_gram7_right : Option (Grid 12) := box30493_14_gram7_rightRows.map Grid.ofRows
theorem box30493_14_gram7_right_eq : splitChild? row30493Orientation.signs box30493_14_gram6_left 0 0 3 5 (-73916127129659) true = box30493_14_gram7_right := by decide +kernel

theorem box30493_14_gram8_run : box30493_14_gram7_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram7_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram7_left

def box30493_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram7_left 0 0 2 3 (65389824460505) false).map Grid.toRows)
def box30493_14_gram8_left : Option (Grid 12) := box30493_14_gram8_leftRows.map Grid.ofRows
theorem box30493_14_gram8_left_eq : splitChild? row30493Orientation.signs box30493_14_gram7_left 0 0 2 3 (65389824460505) false = box30493_14_gram8_left := by decide +kernel

def box30493_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram7_left 0 0 2 3 (65389824460505) true).map Grid.toRows)
def box30493_14_gram8_right : Option (Grid 12) := box30493_14_gram8_rightRows.map Grid.ofRows
theorem box30493_14_gram8_right_eq : splitChild? row30493Orientation.signs box30493_14_gram7_left 0 0 2 3 (65389824460505) true = box30493_14_gram8_right := by decide +kernel

theorem box30493_14_gram10_run : box30493_14_gram8_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram8_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram8_right

def box30493_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram8_right 0 0 3 5 (-96485009565134) false).map Grid.toRows)
def box30493_14_gram10_left : Option (Grid 12) := box30493_14_gram10_leftRows.map Grid.ofRows
theorem box30493_14_gram10_left_eq : splitChild? row30493Orientation.signs box30493_14_gram8_right 0 0 3 5 (-96485009565134) false = box30493_14_gram10_left := by decide +kernel

def box30493_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram8_right 0 0 3 5 (-96485009565134) true).map Grid.toRows)
def box30493_14_gram10_right : Option (Grid 12) := box30493_14_gram10_rightRows.map Grid.ofRows
theorem box30493_14_gram10_right_eq : splitChild? row30493Orientation.signs box30493_14_gram8_right 0 0 3 5 (-96485009565134) true = box30493_14_gram10_right := by decide +kernel

theorem box30493_14_gram11_run : box30493_14_gram10_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram10_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram10_left

def box30493_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram10_left 0 0 2 3 (83695555561403) false).map Grid.toRows)
def box30493_14_gram11_left : Option (Grid 12) := box30493_14_gram11_leftRows.map Grid.ofRows
theorem box30493_14_gram11_left_eq : splitChild? row30493Orientation.signs box30493_14_gram10_left 0 0 2 3 (83695555561403) false = box30493_14_gram11_left := by decide +kernel

def box30493_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram10_left 0 0 2 3 (83695555561403) true).map Grid.toRows)
def box30493_14_gram11_right : Option (Grid 12) := box30493_14_gram11_rightRows.map Grid.ofRows
theorem box30493_14_gram11_right_eq : splitChild? row30493Orientation.signs box30493_14_gram10_left 0 0 2 3 (83695555561403) true = box30493_14_gram11_right := by decide +kernel

def box30493_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram11_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_14_gram12_run0 : Option (Grid 12) := box30493_14_gram12_run0Rows.map Grid.ofRows
theorem box30493_14_gram12_run0_eq : (box30493_14_gram11_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_14_gram12_run0 := by decide +kernel

theorem box30493_14_gram12_run : box30493_14_gram11_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_14_gram12_run0 :=
  box30493_14_gram12_run0_eq

def box30493_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram12_run0 0 0 3 5 (-107769450782871) false).map Grid.toRows)
def box30493_14_gram12_left : Option (Grid 12) := box30493_14_gram12_leftRows.map Grid.ofRows
theorem box30493_14_gram12_left_eq : splitChild? row30493Orientation.signs box30493_14_gram12_run0 0 0 3 5 (-107769450782871) false = box30493_14_gram12_left := by decide +kernel

def box30493_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram12_run0 0 0 3 5 (-107769450782871) true).map Grid.toRows)
def box30493_14_gram12_right : Option (Grid 12) := box30493_14_gram12_rightRows.map Grid.ofRows
theorem box30493_14_gram12_right_eq : splitChild? row30493Orientation.signs box30493_14_gram12_run0 0 0 3 5 (-107769450782871) true = box30493_14_gram12_right := by decide +kernel

def box30493_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram12_left.bind (run row30493Orientation.signs 4 0xb360b07521535032))).map Grid.toRows)
def box30493_14_gram13_run0 : Option (Grid 12) := box30493_14_gram13_run0Rows.map Grid.ofRows
theorem box30493_14_gram13_run0_eq : (box30493_14_gram12_left.bind (run row30493Orientation.signs 4 0xb360b07521535032)) = box30493_14_gram13_run0 := by decide +kernel

theorem box30493_14_gram13_run : box30493_14_gram12_left.bind (run row30493Orientation.signs 4 0xb360b07521535032) = box30493_14_gram13_run0 :=
  box30493_14_gram13_run0_eq

def box30493_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram13_run0 0 0 2 3 (74542690010954) false).map Grid.toRows)
def box30493_14_gram13_left : Option (Grid 12) := box30493_14_gram13_leftRows.map Grid.ofRows
theorem box30493_14_gram13_left_eq : splitChild? row30493Orientation.signs box30493_14_gram13_run0 0 0 2 3 (74542690010954) false = box30493_14_gram13_left := by decide +kernel

def box30493_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram13_run0 0 0 2 3 (74542690010954) true).map Grid.toRows)
def box30493_14_gram13_right : Option (Grid 12) := box30493_14_gram13_rightRows.map Grid.ofRows
theorem box30493_14_gram13_right_eq : splitChild? row30493Orientation.signs box30493_14_gram13_run0 0 0 2 3 (74542690010954) true = box30493_14_gram13_right := by decide +kernel

def box30493_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram13_right.bind (run row30493Orientation.signs 14 0x74304031439242319031431054937531872071203120215395327032))).map Grid.toRows)
def box30493_14_gram17_run0 : Option (Grid 12) := box30493_14_gram17_run0Rows.map Grid.ofRows
theorem box30493_14_gram17_run0_eq : (box30493_14_gram13_right.bind (run row30493Orientation.signs 14 0x74304031439242319031431054937531872071203120215395327032)) = box30493_14_gram17_run0 := by decide +kernel

theorem box30493_14_gram17_run : box30493_14_gram13_right.bind (run row30493Orientation.signs 14 0x74304031439242319031431054937531872071203120215395327032) = box30493_14_gram17_run0 :=
  box30493_14_gram17_run0_eq

def box30493_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram17_run0 0 0 3 5 (-113411671391740) false).map Grid.toRows)
def box30493_14_gram17_left : Option (Grid 12) := box30493_14_gram17_leftRows.map Grid.ofRows
theorem box30493_14_gram17_left_eq : splitChild? row30493Orientation.signs box30493_14_gram17_run0 0 0 3 5 (-113411671391740) false = box30493_14_gram17_left := by decide +kernel

def box30493_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram17_run0 0 0 3 5 (-113411671391740) true).map Grid.toRows)
def box30493_14_gram17_right : Option (Grid 12) := box30493_14_gram17_rightRows.map Grid.ofRows
theorem box30493_14_gram17_right_eq : splitChild? row30493Orientation.signs box30493_14_gram17_run0 0 0 3 5 (-113411671391740) true = box30493_14_gram17_right := by decide +kernel

def box30493_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram17_right.bind (run row30493Orientation.signs 5 0xb4505471745375325032))).map Grid.toRows)
def box30493_14_gram23_run0 : Option (Grid 12) := box30493_14_gram23_run0Rows.map Grid.ofRows
theorem box30493_14_gram23_run0_eq : (box30493_14_gram17_right.bind (run row30493Orientation.signs 5 0xb4505471745375325032)) = box30493_14_gram23_run0 := by decide +kernel

theorem box30493_14_gram23_run : box30493_14_gram17_right.bind (run row30493Orientation.signs 5 0xb4505471745375325032) = box30493_14_gram23_run0 :=
  box30493_14_gram23_run0_eq

def box30493_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram23_run0 0 0 2 3 (79119122786178) false).map Grid.toRows)
def box30493_14_gram23_left : Option (Grid 12) := box30493_14_gram23_leftRows.map Grid.ofRows
theorem box30493_14_gram23_left_eq : splitChild? row30493Orientation.signs box30493_14_gram23_run0 0 0 2 3 (79119122786178) false = box30493_14_gram23_left := by decide +kernel

def box30493_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram23_run0 0 0 2 3 (79119122786178) true).map Grid.toRows)
def box30493_14_gram23_right : Option (Grid 12) := box30493_14_gram23_rightRows.map Grid.ofRows
theorem box30493_14_gram23_right_eq : splitChild? row30493Orientation.signs box30493_14_gram23_run0 0 0 2 3 (79119122786178) true = box30493_14_gram23_right := by decide +kernel

def box30493_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram12_right.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
def box30493_14_gram32_run0 : Option (Grid 12) := box30493_14_gram32_run0Rows.map Grid.ofRows
theorem box30493_14_gram32_run0_eq : (box30493_14_gram12_right.bind (run row30493Orientation.signs 1 0x8720)) = box30493_14_gram32_run0 := by decide +kernel

theorem box30493_14_gram32_run : box30493_14_gram12_right.bind (run row30493Orientation.signs 1 0x8720) = box30493_14_gram32_run0 :=
  box30493_14_gram32_run0_eq

def box30493_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram32_run0 0 0 2 3 (74542690010954) false).map Grid.toRows)
def box30493_14_gram32_left : Option (Grid 12) := box30493_14_gram32_leftRows.map Grid.ofRows
theorem box30493_14_gram32_left_eq : splitChild? row30493Orientation.signs box30493_14_gram32_run0 0 0 2 3 (74542690010954) false = box30493_14_gram32_left := by decide +kernel

def box30493_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram32_run0 0 0 2 3 (74542690010954) true).map Grid.toRows)
def box30493_14_gram32_right : Option (Grid 12) := box30493_14_gram32_rightRows.map Grid.ofRows
theorem box30493_14_gram32_right_eq : splitChild? row30493Orientation.signs box30493_14_gram32_run0 0 0 2 3 (74542690010954) true = box30493_14_gram32_right := by decide +kernel

theorem box30493_14_gram36_run : box30493_14_gram32_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram32_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram32_right

def box30493_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram32_right 0 0 3 5 (-102127230174003) false).map Grid.toRows)
def box30493_14_gram36_left : Option (Grid 12) := box30493_14_gram36_leftRows.map Grid.ofRows
theorem box30493_14_gram36_left_eq : splitChild? row30493Orientation.signs box30493_14_gram32_right 0 0 3 5 (-102127230174003) false = box30493_14_gram36_left := by decide +kernel

def box30493_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram32_right 0 0 3 5 (-102127230174003) true).map Grid.toRows)
def box30493_14_gram36_right : Option (Grid 12) := box30493_14_gram36_rightRows.map Grid.ofRows
theorem box30493_14_gram36_right_eq : splitChild? row30493Orientation.signs box30493_14_gram32_right 0 0 3 5 (-102127230174003) true = box30493_14_gram36_right := by decide +kernel

def box30493_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram11_right.bind (run row30493Orientation.signs 3 0x215398329532))).map Grid.toRows)
def box30493_14_gram57_run0 : Option (Grid 12) := box30493_14_gram57_run0Rows.map Grid.ofRows
theorem box30493_14_gram57_run0_eq : (box30493_14_gram11_right.bind (run row30493Orientation.signs 3 0x215398329532)) = box30493_14_gram57_run0 := by decide +kernel

theorem box30493_14_gram57_run : box30493_14_gram11_right.bind (run row30493Orientation.signs 3 0x215398329532) = box30493_14_gram57_run0 :=
  box30493_14_gram57_run0_eq

def box30493_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram57_run0 0 0 3 5 (-107769450782871) false).map Grid.toRows)
def box30493_14_gram57_left : Option (Grid 12) := box30493_14_gram57_leftRows.map Grid.ofRows
theorem box30493_14_gram57_left_eq : splitChild? row30493Orientation.signs box30493_14_gram57_run0 0 0 3 5 (-107769450782871) false = box30493_14_gram57_left := by decide +kernel

def box30493_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram57_run0 0 0 3 5 (-107769450782871) true).map Grid.toRows)
def box30493_14_gram57_right : Option (Grid 12) := box30493_14_gram57_rightRows.map Grid.ofRows
theorem box30493_14_gram57_right_eq : splitChild? row30493Orientation.signs box30493_14_gram57_run0 0 0 3 5 (-107769450782871) true = box30493_14_gram57_right := by decide +kernel

theorem box30493_14_gram65_run : box30493_14_gram57_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram57_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram57_right

def box30493_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram57_right 0 0 2 3 (92848421111852) false).map Grid.toRows)
def box30493_14_gram65_left : Option (Grid 12) := box30493_14_gram65_leftRows.map Grid.ofRows
theorem box30493_14_gram65_left_eq : splitChild? row30493Orientation.signs box30493_14_gram57_right 0 0 2 3 (92848421111852) false = box30493_14_gram65_left := by decide +kernel

def box30493_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram57_right 0 0 2 3 (92848421111852) true).map Grid.toRows)
def box30493_14_gram65_right : Option (Grid 12) := box30493_14_gram65_rightRows.map Grid.ofRows
theorem box30493_14_gram65_right_eq : splitChild? row30493Orientation.signs box30493_14_gram57_right 0 0 2 3 (92848421111852) true = box30493_14_gram65_right := by decide +kernel

theorem box30493_14_gram82_run : box30493_14_gram10_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram10_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram10_right

def box30493_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram10_right 0 0 2 3 (83695555561403) false).map Grid.toRows)
def box30493_14_gram82_left : Option (Grid 12) := box30493_14_gram82_leftRows.map Grid.ofRows
theorem box30493_14_gram82_left_eq : splitChild? row30493Orientation.signs box30493_14_gram10_right 0 0 2 3 (83695555561403) false = box30493_14_gram82_left := by decide +kernel

def box30493_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram10_right 0 0 2 3 (83695555561403) true).map Grid.toRows)
def box30493_14_gram82_right : Option (Grid 12) := box30493_14_gram82_rightRows.map Grid.ofRows
theorem box30493_14_gram82_right_eq : splitChild? row30493Orientation.signs box30493_14_gram10_right 0 0 2 3 (83695555561403) true = box30493_14_gram82_right := by decide +kernel

def box30493_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram82_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
def box30493_14_gram83_run0 : Option (Grid 12) := box30493_14_gram83_run0Rows.map Grid.ofRows
theorem box30493_14_gram83_run0_eq : (box30493_14_gram82_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_14_gram83_run0 := by decide +kernel

theorem box30493_14_gram83_run : box30493_14_gram82_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_14_gram83_run0 :=
  box30493_14_gram83_run0_eq

def box30493_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram83_run0 0 0 3 5 (-85200568347397) false).map Grid.toRows)
def box30493_14_gram83_left : Option (Grid 12) := box30493_14_gram83_leftRows.map Grid.ofRows
theorem box30493_14_gram83_left_eq : splitChild? row30493Orientation.signs box30493_14_gram83_run0 0 0 3 5 (-85200568347397) false = box30493_14_gram83_left := by decide +kernel

def box30493_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram83_run0 0 0 3 5 (-85200568347397) true).map Grid.toRows)
def box30493_14_gram83_right : Option (Grid 12) := box30493_14_gram83_rightRows.map Grid.ofRows
theorem box30493_14_gram83_right_eq : splitChild? row30493Orientation.signs box30493_14_gram83_run0 0 0 3 5 (-85200568347397) true = box30493_14_gram83_right := by decide +kernel

theorem box30493_14_gram84_run : box30493_14_gram83_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram83_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram83_left

def box30493_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram83_left 0 0 2 3 (74542690010954) false).map Grid.toRows)
def box30493_14_gram84_left : Option (Grid 12) := box30493_14_gram84_leftRows.map Grid.ofRows
theorem box30493_14_gram84_left_eq : splitChild? row30493Orientation.signs box30493_14_gram83_left 0 0 2 3 (74542690010954) false = box30493_14_gram84_left := by decide +kernel

def box30493_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram83_left 0 0 2 3 (74542690010954) true).map Grid.toRows)
def box30493_14_gram84_right : Option (Grid 12) := box30493_14_gram84_rightRows.map Grid.ofRows
theorem box30493_14_gram84_right_eq : splitChild? row30493Orientation.signs box30493_14_gram83_left 0 0 2 3 (74542690010954) true = box30493_14_gram84_right := by decide +kernel

theorem box30493_14_gram103_run : box30493_14_gram83_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram83_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram83_right

def box30493_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram83_right 0 0 2 3 (74542690010954) false).map Grid.toRows)
def box30493_14_gram103_left : Option (Grid 12) := box30493_14_gram103_leftRows.map Grid.ofRows
theorem box30493_14_gram103_left_eq : splitChild? row30493Orientation.signs box30493_14_gram83_right 0 0 2 3 (74542690010954) false = box30493_14_gram103_left := by decide +kernel

def box30493_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram83_right 0 0 2 3 (74542690010954) true).map Grid.toRows)
def box30493_14_gram103_right : Option (Grid 12) := box30493_14_gram103_rightRows.map Grid.ofRows
theorem box30493_14_gram103_right_eq : splitChild? row30493Orientation.signs box30493_14_gram83_right 0 0 2 3 (74542690010954) true = box30493_14_gram103_right := by decide +kernel

def box30493_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram82_right.bind (run row30493Orientation.signs 2 0x95327032))).map Grid.toRows)
def box30493_14_gram118_run0 : Option (Grid 12) := box30493_14_gram118_run0Rows.map Grid.ofRows
theorem box30493_14_gram118_run0_eq : (box30493_14_gram82_right.bind (run row30493Orientation.signs 2 0x95327032)) = box30493_14_gram118_run0 := by decide +kernel

theorem box30493_14_gram118_run : box30493_14_gram82_right.bind (run row30493Orientation.signs 2 0x95327032) = box30493_14_gram118_run0 :=
  box30493_14_gram118_run0_eq

def box30493_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram118_run0 0 0 3 5 (-85200568347397) false).map Grid.toRows)
def box30493_14_gram118_left : Option (Grid 12) := box30493_14_gram118_leftRows.map Grid.ofRows
theorem box30493_14_gram118_left_eq : splitChild? row30493Orientation.signs box30493_14_gram118_run0 0 0 3 5 (-85200568347397) false = box30493_14_gram118_left := by decide +kernel

def box30493_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram118_run0 0 0 3 5 (-85200568347397) true).map Grid.toRows)
def box30493_14_gram118_right : Option (Grid 12) := box30493_14_gram118_rightRows.map Grid.ofRows
theorem box30493_14_gram118_right_eq : splitChild? row30493Orientation.signs box30493_14_gram118_run0 0 0 3 5 (-85200568347397) true = box30493_14_gram118_right := by decide +kernel

theorem box30493_14_gram119_run : box30493_14_gram118_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram118_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram118_left

def box30493_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram118_left 0 0 2 3 (92848421111852) false).map Grid.toRows)
def box30493_14_gram119_left : Option (Grid 12) := box30493_14_gram119_leftRows.map Grid.ofRows
theorem box30493_14_gram119_left_eq : splitChild? row30493Orientation.signs box30493_14_gram118_left 0 0 2 3 (92848421111852) false = box30493_14_gram119_left := by decide +kernel

def box30493_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram118_left 0 0 2 3 (92848421111852) true).map Grid.toRows)
def box30493_14_gram119_right : Option (Grid 12) := box30493_14_gram119_rightRows.map Grid.ofRows
theorem box30493_14_gram119_right_eq : splitChild? row30493Orientation.signs box30493_14_gram118_left 0 0 2 3 (92848421111852) true = box30493_14_gram119_right := by decide +kernel

def box30493_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram118_right.bind (run row30493Orientation.signs 2 0x87208253))).map Grid.toRows)
def box30493_14_gram144_run0 : Option (Grid 12) := box30493_14_gram144_run0Rows.map Grid.ofRows
theorem box30493_14_gram144_run0_eq : (box30493_14_gram118_right.bind (run row30493Orientation.signs 2 0x87208253)) = box30493_14_gram144_run0 := by decide +kernel

theorem box30493_14_gram144_run : box30493_14_gram118_right.bind (run row30493Orientation.signs 2 0x87208253) = box30493_14_gram144_run0 :=
  box30493_14_gram144_run0_eq

def box30493_14_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram144_run0 0 0 2 3 (92848421111852) false).map Grid.toRows)
def box30493_14_gram144_left : Option (Grid 12) := box30493_14_gram144_leftRows.map Grid.ofRows
theorem box30493_14_gram144_left_eq : splitChild? row30493Orientation.signs box30493_14_gram144_run0 0 0 2 3 (92848421111852) false = box30493_14_gram144_left := by decide +kernel

def box30493_14_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram144_run0 0 0 2 3 (92848421111852) true).map Grid.toRows)
def box30493_14_gram144_right : Option (Grid 12) := box30493_14_gram144_rightRows.map Grid.ofRows
theorem box30493_14_gram144_right_eq : splitChild? row30493Orientation.signs box30493_14_gram144_run0 0 0 2 3 (92848421111852) true = box30493_14_gram144_right := by decide +kernel

theorem box30493_14_gram171_run : box30493_14_gram7_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram7_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram7_right

def box30493_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram7_right 0 0 2 3 (65389824460505) false).map Grid.toRows)
def box30493_14_gram171_left : Option (Grid 12) := box30493_14_gram171_leftRows.map Grid.ofRows
theorem box30493_14_gram171_left_eq : splitChild? row30493Orientation.signs box30493_14_gram7_right 0 0 2 3 (65389824460505) false = box30493_14_gram171_left := by decide +kernel

def box30493_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram7_right 0 0 2 3 (65389824460505) true).map Grid.toRows)
def box30493_14_gram171_right : Option (Grid 12) := box30493_14_gram171_rightRows.map Grid.ofRows
theorem box30493_14_gram171_right_eq : splitChild? row30493Orientation.signs box30493_14_gram7_right 0 0 2 3 (65389824460505) true = box30493_14_gram171_right := by decide +kernel

def box30493_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram171_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_14_gram173_run0 : Option (Grid 12) := box30493_14_gram173_run0Rows.map Grid.ofRows
theorem box30493_14_gram173_run0_eq : (box30493_14_gram171_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_14_gram173_run0 := by decide +kernel

theorem box30493_14_gram173_run : box30493_14_gram171_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_14_gram173_run0 :=
  box30493_14_gram173_run0_eq

def box30493_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram173_run0 0 0 3 5 (-51347244694185) false).map Grid.toRows)
def box30493_14_gram173_left : Option (Grid 12) := box30493_14_gram173_leftRows.map Grid.ofRows
theorem box30493_14_gram173_left_eq : splitChild? row30493Orientation.signs box30493_14_gram173_run0 0 0 3 5 (-51347244694185) false = box30493_14_gram173_left := by decide +kernel

def box30493_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram173_run0 0 0 3 5 (-51347244694185) true).map Grid.toRows)
def box30493_14_gram173_right : Option (Grid 12) := box30493_14_gram173_rightRows.map Grid.ofRows
theorem box30493_14_gram173_right_eq : splitChild? row30493Orientation.signs box30493_14_gram173_run0 0 0 3 5 (-51347244694185) true = box30493_14_gram173_right := by decide +kernel

theorem box30493_14_gram174_run : box30493_14_gram173_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram173_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram173_left

def box30493_14_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram173_left 0 0 2 3 (83695555561403) false).map Grid.toRows)
def box30493_14_gram174_left : Option (Grid 12) := box30493_14_gram174_leftRows.map Grid.ofRows
theorem box30493_14_gram174_left_eq : splitChild? row30493Orientation.signs box30493_14_gram173_left 0 0 2 3 (83695555561403) false = box30493_14_gram174_left := by decide +kernel

def box30493_14_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram173_left 0 0 2 3 (83695555561403) true).map Grid.toRows)
def box30493_14_gram174_right : Option (Grid 12) := box30493_14_gram174_rightRows.map Grid.ofRows
theorem box30493_14_gram174_right_eq : splitChild? row30493Orientation.signs box30493_14_gram173_left 0 0 2 3 (83695555561403) true = box30493_14_gram174_right := by decide +kernel

def box30493_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram174_left.bind (run row30493Orientation.signs 2 0x50737032))).map Grid.toRows)
def box30493_14_gram175_run0 : Option (Grid 12) := box30493_14_gram175_run0Rows.map Grid.ofRows
theorem box30493_14_gram175_run0_eq : (box30493_14_gram174_left.bind (run row30493Orientation.signs 2 0x50737032)) = box30493_14_gram175_run0 := by decide +kernel

theorem box30493_14_gram175_run : box30493_14_gram174_left.bind (run row30493Orientation.signs 2 0x50737032) = box30493_14_gram175_run0 :=
  box30493_14_gram175_run0_eq

def box30493_14_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram175_run0 0 0 3 5 (-62631685911922) false).map Grid.toRows)
def box30493_14_gram175_left : Option (Grid 12) := box30493_14_gram175_leftRows.map Grid.ofRows
theorem box30493_14_gram175_left_eq : splitChild? row30493Orientation.signs box30493_14_gram175_run0 0 0 3 5 (-62631685911922) false = box30493_14_gram175_left := by decide +kernel

def box30493_14_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram175_run0 0 0 3 5 (-62631685911922) true).map Grid.toRows)
def box30493_14_gram175_right : Option (Grid 12) := box30493_14_gram175_rightRows.map Grid.ofRows
theorem box30493_14_gram175_right_eq : splitChild? row30493Orientation.signs box30493_14_gram175_run0 0 0 3 5 (-62631685911922) true = box30493_14_gram175_right := by decide +kernel

def box30493_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram175_left.bind (run row30493Orientation.signs 5 0x87658653765363527532))).map Grid.toRows)
def box30493_14_gram176_run0 : Option (Grid 12) := box30493_14_gram176_run0Rows.map Grid.ofRows
theorem box30493_14_gram176_run0_eq : (box30493_14_gram175_left.bind (run row30493Orientation.signs 5 0x87658653765363527532)) = box30493_14_gram176_run0 := by decide +kernel

theorem box30493_14_gram176_run : box30493_14_gram175_left.bind (run row30493Orientation.signs 5 0x87658653765363527532) = box30493_14_gram176_run0 :=
  box30493_14_gram176_run0_eq

def box30493_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram176_run0 0 0 2 3 (74542690010954) false).map Grid.toRows)
def box30493_14_gram176_left : Option (Grid 12) := box30493_14_gram176_leftRows.map Grid.ofRows
theorem box30493_14_gram176_left_eq : splitChild? row30493Orientation.signs box30493_14_gram176_run0 0 0 2 3 (74542690010954) false = box30493_14_gram176_left := by decide +kernel

def box30493_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram176_run0 0 0 2 3 (74542690010954) true).map Grid.toRows)
def box30493_14_gram176_right : Option (Grid 12) := box30493_14_gram176_rightRows.map Grid.ofRows
theorem box30493_14_gram176_right_eq : splitChild? row30493Orientation.signs box30493_14_gram176_run0 0 0 2 3 (74542690010954) true = box30493_14_gram176_right := by decide +kernel

theorem box30493_14_gram192_run : box30493_14_gram174_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram174_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram174_right

def box30493_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram174_right 0 0 3 5 (-62631685911922) false).map Grid.toRows)
def box30493_14_gram192_left : Option (Grid 12) := box30493_14_gram192_leftRows.map Grid.ofRows
theorem box30493_14_gram192_left_eq : splitChild? row30493Orientation.signs box30493_14_gram174_right 0 0 3 5 (-62631685911922) false = box30493_14_gram192_left := by decide +kernel

def box30493_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram174_right 0 0 3 5 (-62631685911922) true).map Grid.toRows)
def box30493_14_gram192_right : Option (Grid 12) := box30493_14_gram192_rightRows.map Grid.ofRows
theorem box30493_14_gram192_right_eq : splitChild? row30493Orientation.signs box30493_14_gram174_right 0 0 3 5 (-62631685911922) true = box30493_14_gram192_right := by decide +kernel

def box30493_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram192_left.bind (run row30493Orientation.signs 4 0x8032872082532153))).map Grid.toRows)
def box30493_14_gram193_run0 : Option (Grid 12) := box30493_14_gram193_run0Rows.map Grid.ofRows
theorem box30493_14_gram193_run0_eq : (box30493_14_gram192_left.bind (run row30493Orientation.signs 4 0x8032872082532153)) = box30493_14_gram193_run0 := by decide +kernel

theorem box30493_14_gram193_run : box30493_14_gram192_left.bind (run row30493Orientation.signs 4 0x8032872082532153) = box30493_14_gram193_run0 :=
  box30493_14_gram193_run0_eq

def box30493_14_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram193_run0 0 0 2 3 (92848421111852) false).map Grid.toRows)
def box30493_14_gram193_left : Option (Grid 12) := box30493_14_gram193_leftRows.map Grid.ofRows
theorem box30493_14_gram193_left_eq : splitChild? row30493Orientation.signs box30493_14_gram193_run0 0 0 2 3 (92848421111852) false = box30493_14_gram193_left := by decide +kernel

def box30493_14_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram193_run0 0 0 2 3 (92848421111852) true).map Grid.toRows)
def box30493_14_gram193_right : Option (Grid 12) := box30493_14_gram193_rightRows.map Grid.ofRows
theorem box30493_14_gram193_right_eq : splitChild? row30493Orientation.signs box30493_14_gram193_run0 0 0 2 3 (92848421111852) true = box30493_14_gram193_right := by decide +kernel

def box30493_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram173_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
def box30493_14_gram219_run0 : Option (Grid 12) := box30493_14_gram219_run0Rows.map Grid.ofRows
theorem box30493_14_gram219_run0_eq : (box30493_14_gram173_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_14_gram219_run0 := by decide +kernel

theorem box30493_14_gram219_run : box30493_14_gram173_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_14_gram219_run0 :=
  box30493_14_gram219_run0_eq

def box30493_14_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram219_run0 0 0 2 3 (83695555561403) false).map Grid.toRows)
def box30493_14_gram219_left : Option (Grid 12) := box30493_14_gram219_leftRows.map Grid.ofRows
theorem box30493_14_gram219_left_eq : splitChild? row30493Orientation.signs box30493_14_gram219_run0 0 0 2 3 (83695555561403) false = box30493_14_gram219_left := by decide +kernel

def box30493_14_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram219_run0 0 0 2 3 (83695555561403) true).map Grid.toRows)
def box30493_14_gram219_right : Option (Grid 12) := box30493_14_gram219_rightRows.map Grid.ofRows
theorem box30493_14_gram219_right_eq : splitChild? row30493Orientation.signs box30493_14_gram219_run0 0 0 2 3 (83695555561403) true = box30493_14_gram219_right := by decide +kernel

def box30493_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram6_right.bind (run row30493Orientation.signs 2 0xb2639832))).map Grid.toRows)
def box30493_14_gram232_run0 : Option (Grid 12) := box30493_14_gram232_run0Rows.map Grid.ofRows
theorem box30493_14_gram232_run0_eq : (box30493_14_gram6_right.bind (run row30493Orientation.signs 2 0xb2639832)) = box30493_14_gram232_run0 := by decide +kernel

theorem box30493_14_gram232_run : box30493_14_gram6_right.bind (run row30493Orientation.signs 2 0xb2639832) = box30493_14_gram232_run0 :=
  box30493_14_gram232_run0_eq

def box30493_14_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram232_run0 0 0 3 5 (-73916127129659) false).map Grid.toRows)
def box30493_14_gram232_left : Option (Grid 12) := box30493_14_gram232_leftRows.map Grid.ofRows
theorem box30493_14_gram232_left_eq : splitChild? row30493Orientation.signs box30493_14_gram232_run0 0 0 3 5 (-73916127129659) false = box30493_14_gram232_left := by decide +kernel

def box30493_14_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram232_run0 0 0 3 5 (-73916127129659) true).map Grid.toRows)
def box30493_14_gram232_right : Option (Grid 12) := box30493_14_gram232_rightRows.map Grid.ofRows
theorem box30493_14_gram232_right_eq : splitChild? row30493Orientation.signs box30493_14_gram232_run0 0 0 3 5 (-73916127129659) true = box30493_14_gram232_right := by decide +kernel

def box30493_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram232_left.bind (run row30493Orientation.signs 4 0xb361312032652153))).map Grid.toRows)
def box30493_14_gram233_run0 : Option (Grid 12) := box30493_14_gram233_run0Rows.map Grid.ofRows
theorem box30493_14_gram233_run0_eq : (box30493_14_gram232_left.bind (run row30493Orientation.signs 4 0xb361312032652153)) = box30493_14_gram233_run0 := by decide +kernel

theorem box30493_14_gram233_run : box30493_14_gram232_left.bind (run row30493Orientation.signs 4 0xb361312032652153) = box30493_14_gram233_run0 :=
  box30493_14_gram233_run0_eq

def box30493_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram233_run0 0 0 3 5 (-96485009565134) false).map Grid.toRows)
def box30493_14_gram233_left : Option (Grid 12) := box30493_14_gram233_leftRows.map Grid.ofRows
theorem box30493_14_gram233_left_eq : splitChild? row30493Orientation.signs box30493_14_gram233_run0 0 0 3 5 (-96485009565134) false = box30493_14_gram233_left := by decide +kernel

def box30493_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram233_run0 0 0 3 5 (-96485009565134) true).map Grid.toRows)
def box30493_14_gram233_right : Option (Grid 12) := box30493_14_gram233_rightRows.map Grid.ofRows
theorem box30493_14_gram233_right_eq : splitChild? row30493Orientation.signs box30493_14_gram233_run0 0 0 3 5 (-96485009565134) true = box30493_14_gram233_right := by decide +kernel

def box30493_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram233_right.bind (run row30493Orientation.signs 5 0x43924253439242533265))).map Grid.toRows)
def box30493_14_gram235_run0 : Option (Grid 12) := box30493_14_gram235_run0Rows.map Grid.ofRows
theorem box30493_14_gram235_run0_eq : (box30493_14_gram233_right.bind (run row30493Orientation.signs 5 0x43924253439242533265)) = box30493_14_gram235_run0 := by decide +kernel

theorem box30493_14_gram235_run : box30493_14_gram233_right.bind (run row30493Orientation.signs 5 0x43924253439242533265) = box30493_14_gram235_run0 :=
  box30493_14_gram235_run0_eq

def box30493_14_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram235_run0 0 0 2 3 (115678600381597) false).map Grid.toRows)
def box30493_14_gram235_left : Option (Grid 12) := box30493_14_gram235_leftRows.map Grid.ofRows
theorem box30493_14_gram235_left_eq : splitChild? row30493Orientation.signs box30493_14_gram235_run0 0 0 2 3 (115678600381597) false = box30493_14_gram235_left := by decide +kernel

def box30493_14_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram235_run0 0 0 2 3 (115678600381597) true).map Grid.toRows)
def box30493_14_gram235_right : Option (Grid 12) := box30493_14_gram235_rightRows.map Grid.ofRows
theorem box30493_14_gram235_right_eq : splitChild? row30493Orientation.signs box30493_14_gram235_run0 0 0 2 3 (115678600381597) true = box30493_14_gram235_right := by decide +kernel

def box30493_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram235_left.bind (run row30493Orientation.signs 2 0x71207032))).map Grid.toRows)
def box30493_14_gram236_run0 : Option (Grid 12) := box30493_14_gram236_run0Rows.map Grid.ofRows
theorem box30493_14_gram236_run0_eq : (box30493_14_gram235_left.bind (run row30493Orientation.signs 2 0x71207032)) = box30493_14_gram236_run0 := by decide +kernel

theorem box30493_14_gram236_run : box30493_14_gram235_left.bind (run row30493Orientation.signs 2 0x71207032) = box30493_14_gram236_run0 :=
  box30493_14_gram236_run0_eq

def box30493_14_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram236_run0 0 0 3 5 (-85200568347397) false).map Grid.toRows)
def box30493_14_gram236_left : Option (Grid 12) := box30493_14_gram236_leftRows.map Grid.ofRows
theorem box30493_14_gram236_left_eq : splitChild? row30493Orientation.signs box30493_14_gram236_run0 0 0 3 5 (-85200568347397) false = box30493_14_gram236_left := by decide +kernel

def box30493_14_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram236_run0 0 0 3 5 (-85200568347397) true).map Grid.toRows)
def box30493_14_gram236_right : Option (Grid 12) := box30493_14_gram236_rightRows.map Grid.ofRows
theorem box30493_14_gram236_right_eq : splitChild? row30493Orientation.signs box30493_14_gram236_run0 0 0 3 5 (-85200568347397) true = box30493_14_gram236_right := by decide +kernel

theorem box30493_14_gram254_run : box30493_14_gram232_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram232_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram232_right

def box30493_14_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram232_right 0 0 2 3 (131380994893917) false).map Grid.toRows)
def box30493_14_gram254_left : Option (Grid 12) := box30493_14_gram254_leftRows.map Grid.ofRows
theorem box30493_14_gram254_left_eq : splitChild? row30493Orientation.signs box30493_14_gram232_right 0 0 2 3 (131380994893917) false = box30493_14_gram254_left := by decide +kernel

def box30493_14_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram232_right 0 0 2 3 (131380994893917) true).map Grid.toRows)
def box30493_14_gram254_right : Option (Grid 12) := box30493_14_gram254_rightRows.map Grid.ofRows
theorem box30493_14_gram254_right_eq : splitChild? row30493Orientation.signs box30493_14_gram232_right 0 0 2 3 (131380994893917) true = box30493_14_gram254_right := by decide +kernel

def box30493_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram254_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_14_gram255_run0 : Option (Grid 12) := box30493_14_gram255_run0Rows.map Grid.ofRows
theorem box30493_14_gram255_run0_eq : (box30493_14_gram254_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_14_gram255_run0 := by decide +kernel

theorem box30493_14_gram255_run : box30493_14_gram254_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_14_gram255_run0 :=
  box30493_14_gram255_run0_eq

def box30493_14_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram255_run0 0 0 3 5 (-51347244694185) false).map Grid.toRows)
def box30493_14_gram255_left : Option (Grid 12) := box30493_14_gram255_leftRows.map Grid.ofRows
theorem box30493_14_gram255_left_eq : splitChild? row30493Orientation.signs box30493_14_gram255_run0 0 0 3 5 (-51347244694185) false = box30493_14_gram255_left := by decide +kernel

def box30493_14_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram255_run0 0 0 3 5 (-51347244694185) true).map Grid.toRows)
def box30493_14_gram255_right : Option (Grid 12) := box30493_14_gram255_rightRows.map Grid.ofRows
theorem box30493_14_gram255_right_eq : splitChild? row30493Orientation.signs box30493_14_gram255_run0 0 0 3 5 (-51347244694185) true = box30493_14_gram255_right := by decide +kernel

def box30493_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram255_left.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
def box30493_14_gram256_run0 : Option (Grid 12) := box30493_14_gram256_run0Rows.map Grid.ofRows
theorem box30493_14_gram256_run0_eq : (box30493_14_gram255_left.bind (run row30493Orientation.signs 1 0x9532)) = box30493_14_gram256_run0 := by decide +kernel

theorem box30493_14_gram256_run : box30493_14_gram255_left.bind (run row30493Orientation.signs 1 0x9532) = box30493_14_gram256_run0 :=
  box30493_14_gram256_run0_eq

def box30493_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram256_run0 0 0 2 3 (116691140778109) false).map Grid.toRows)
def box30493_14_gram256_left : Option (Grid 12) := box30493_14_gram256_leftRows.map Grid.ofRows
theorem box30493_14_gram256_left_eq : splitChild? row30493Orientation.signs box30493_14_gram256_run0 0 0 2 3 (116691140778109) false = box30493_14_gram256_left := by decide +kernel

def box30493_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram256_run0 0 0 2 3 (116691140778109) true).map Grid.toRows)
def box30493_14_gram256_right : Option (Grid 12) := box30493_14_gram256_rightRows.map Grid.ofRows
theorem box30493_14_gram256_right_eq : splitChild? row30493Orientation.signs box30493_14_gram256_run0 0 0 2 3 (116691140778109) true = box30493_14_gram256_right := by decide +kernel

def box30493_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram256_left.bind (run row30493Orientation.signs 2 0x50737032))).map Grid.toRows)
def box30493_14_gram257_run0 : Option (Grid 12) := box30493_14_gram257_run0Rows.map Grid.ofRows
theorem box30493_14_gram257_run0_eq : (box30493_14_gram256_left.bind (run row30493Orientation.signs 2 0x50737032)) = box30493_14_gram257_run0 := by decide +kernel

theorem box30493_14_gram257_run : box30493_14_gram256_left.bind (run row30493Orientation.signs 2 0x50737032) = box30493_14_gram257_run0 :=
  box30493_14_gram257_run0_eq

def box30493_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram257_run0 0 0 3 5 (-62631685911922) false).map Grid.toRows)
def box30493_14_gram257_left : Option (Grid 12) := box30493_14_gram257_leftRows.map Grid.ofRows
theorem box30493_14_gram257_left_eq : splitChild? row30493Orientation.signs box30493_14_gram257_run0 0 0 3 5 (-62631685911922) false = box30493_14_gram257_left := by decide +kernel

def box30493_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram257_run0 0 0 3 5 (-62631685911922) true).map Grid.toRows)
def box30493_14_gram257_right : Option (Grid 12) := box30493_14_gram257_rightRows.map Grid.ofRows
theorem box30493_14_gram257_right_eq : splitChild? row30493Orientation.signs box30493_14_gram257_run0 0 0 3 5 (-62631685911922) true = box30493_14_gram257_right := by decide +kernel

def box30493_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram257_left.bind (run row30493Orientation.signs 11 0x21533120215381603120865321536352605295325032))).map Grid.toRows)
def box30493_14_gram258_run0 : Option (Grid 12) := box30493_14_gram258_run0Rows.map Grid.ofRows
theorem box30493_14_gram258_run0_eq : (box30493_14_gram257_left.bind (run row30493Orientation.signs 11 0x21533120215381603120865321536352605295325032)) = box30493_14_gram258_run0 := by decide +kernel

theorem box30493_14_gram258_run : box30493_14_gram257_left.bind (run row30493Orientation.signs 11 0x21533120215381603120865321536352605295325032) = box30493_14_gram258_run0 :=
  box30493_14_gram258_run0_eq

def box30493_14_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram258_run0 0 0 2 3 (109346213720205) false).map Grid.toRows)
def box30493_14_gram258_left : Option (Grid 12) := box30493_14_gram258_leftRows.map Grid.ofRows
theorem box30493_14_gram258_left_eq : splitChild? row30493Orientation.signs box30493_14_gram258_run0 0 0 2 3 (109346213720205) false = box30493_14_gram258_left := by decide +kernel

def box30493_14_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram258_run0 0 0 2 3 (109346213720205) true).map Grid.toRows)
def box30493_14_gram258_right : Option (Grid 12) := box30493_14_gram258_rightRows.map Grid.ofRows
theorem box30493_14_gram258_right_eq : splitChild? row30493Orientation.signs box30493_14_gram258_run0 0 0 2 3 (109346213720205) true = box30493_14_gram258_right := by decide +kernel

def box30493_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram255_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
def box30493_14_gram285_run0 : Option (Grid 12) := box30493_14_gram285_run0Rows.map Grid.ofRows
theorem box30493_14_gram285_run0_eq : (box30493_14_gram255_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_14_gram285_run0 := by decide +kernel

theorem box30493_14_gram285_run : box30493_14_gram255_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_14_gram285_run0 :=
  box30493_14_gram285_run0_eq

def box30493_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram285_run0 0 0 2 3 (116691140778109) false).map Grid.toRows)
def box30493_14_gram285_left : Option (Grid 12) := box30493_14_gram285_leftRows.map Grid.ofRows
theorem box30493_14_gram285_left_eq : splitChild? row30493Orientation.signs box30493_14_gram285_run0 0 0 2 3 (116691140778109) false = box30493_14_gram285_left := by decide +kernel

def box30493_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram285_run0 0 0 2 3 (116691140778109) true).map Grid.toRows)
def box30493_14_gram285_right : Option (Grid 12) := box30493_14_gram285_rightRows.map Grid.ofRows
theorem box30493_14_gram285_right_eq : splitChild? row30493Orientation.signs box30493_14_gram285_run0 0 0 2 3 (116691140778109) true = box30493_14_gram285_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
