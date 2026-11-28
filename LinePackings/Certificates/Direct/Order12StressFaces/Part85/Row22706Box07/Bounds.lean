module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box22706_7_start : Option (Grid 12) := box22706_7_startRows.map Grid.ofRows
theorem box22706_7_start_eq : (some (angleStart row22706Pattern row22706Cuts (206373934487043, 206743370393976))) = box22706_7_start := by decide +kernel

def box22706_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_start.bind (run row22706Orientation.signs 5 0x85717351853164904390))).map Grid.toRows)
def box22706_7_gram0_run0 : Option (Grid 12) := box22706_7_gram0_run0Rows.map Grid.ofRows
theorem box22706_7_gram0_run0_eq : (box22706_7_start.bind (run row22706Orientation.signs 5 0x85717351853164904390)) = box22706_7_gram0_run0 := by decide +kernel

theorem box22706_7_gram0_run : box22706_7_start.bind (run row22706Orientation.signs 5 0x85717351853164904390) = box22706_7_gram0_run0 :=
  box22706_7_gram0_run0_eq

def box22706_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram0_run0 0 0 4 5 (116139792878994) false).map Grid.toRows)
def box22706_7_gram0_left : Option (Grid 12) := box22706_7_gram0_leftRows.map Grid.ofRows
theorem box22706_7_gram0_left_eq : splitChild? row22706Orientation.signs box22706_7_gram0_run0 0 0 4 5 (116139792878994) false = box22706_7_gram0_left := by decide +kernel

def box22706_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram0_run0 0 0 4 5 (116139792878994) true).map Grid.toRows)
def box22706_7_gram0_right : Option (Grid 12) := box22706_7_gram0_rightRows.map Grid.ofRows
theorem box22706_7_gram0_right_eq : splitChild? row22706Orientation.signs box22706_7_gram0_run0 0 0 4 5 (116139792878994) true = box22706_7_gram0_right := by decide +kernel

def box22706_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram0_left.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box22706_7_gram1_run0 : Option (Grid 12) := box22706_7_gram1_run0Rows.map Grid.ofRows
theorem box22706_7_gram1_run0_eq : (box22706_7_gram0_left.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box22706_7_gram1_run0 := by decide +kernel

theorem box22706_7_gram1_run : box22706_7_gram0_left.bind (run row22706Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box22706_7_gram1_run0 :=
  box22706_7_gram1_run0_eq

def box22706_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram1_run0 0 0 4 5 (70838004121503) false).map Grid.toRows)
def box22706_7_gram1_left : Option (Grid 12) := box22706_7_gram1_leftRows.map Grid.ofRows
theorem box22706_7_gram1_left_eq : splitChild? row22706Orientation.signs box22706_7_gram1_run0 0 0 4 5 (70838004121503) false = box22706_7_gram1_left := by decide +kernel

def box22706_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram1_run0 0 0 4 5 (70838004121503) true).map Grid.toRows)
def box22706_7_gram1_right : Option (Grid 12) := box22706_7_gram1_rightRows.map Grid.ofRows
theorem box22706_7_gram1_right_eq : splitChild? row22706Orientation.signs box22706_7_gram1_run0 0 0 4 5 (70838004121503) true = box22706_7_gram1_right := by decide +kernel

theorem box22706_7_gram3_run : box22706_7_gram1_right.bind (run row22706Orientation.signs 0 0x0) = box22706_7_gram1_right :=
  run_from_zero row22706Orientation.signs 0 box22706_7_gram1_right

def box22706_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram1_right 0 0 0 5 (163941665322826) false).map Grid.toRows)
def box22706_7_gram3_left : Option (Grid 12) := box22706_7_gram3_leftRows.map Grid.ofRows
theorem box22706_7_gram3_left_eq : splitChild? row22706Orientation.signs box22706_7_gram1_right 0 0 0 5 (163941665322826) false = box22706_7_gram3_left := by decide +kernel

def box22706_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram1_right 0 0 0 5 (163941665322826) true).map Grid.toRows)
def box22706_7_gram3_right : Option (Grid 12) := box22706_7_gram3_rightRows.map Grid.ofRows
theorem box22706_7_gram3_right_eq : splitChild? row22706Orientation.signs box22706_7_gram1_right 0 0 0 5 (163941665322826) true = box22706_7_gram3_right := by decide +kernel

theorem box22706_7_gram5_run : box22706_7_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_7_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_7_gram3_right

def box22706_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram3_right 0 0 4 5 (93488898500248) false).map Grid.toRows)
def box22706_7_gram5_left : Option (Grid 12) := box22706_7_gram5_leftRows.map Grid.ofRows
theorem box22706_7_gram5_left_eq : splitChild? row22706Orientation.signs box22706_7_gram3_right 0 0 4 5 (93488898500248) false = box22706_7_gram5_left := by decide +kernel

def box22706_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram3_right 0 0 4 5 (93488898500248) true).map Grid.toRows)
def box22706_7_gram5_right : Option (Grid 12) := box22706_7_gram5_rightRows.map Grid.ofRows
theorem box22706_7_gram5_right_eq : splitChild? row22706Orientation.signs box22706_7_gram3_right 0 0 4 5 (93488898500248) true = box22706_7_gram5_right := by decide +kernel

def box22706_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_7_gram0_right.bind (run row22706Orientation.signs 14 0x50212130321021532130321021532130321021532130321021532130))).map Grid.toRows)
def box22706_7_gram26_run0 : Option (Grid 12) := box22706_7_gram26_run0Rows.map Grid.ofRows
theorem box22706_7_gram26_run0_eq : (box22706_7_gram0_right.bind (run row22706Orientation.signs 14 0x50212130321021532130321021532130321021532130321021532130)) = box22706_7_gram26_run0 := by decide +kernel

theorem box22706_7_gram26_run : box22706_7_gram0_right.bind (run row22706Orientation.signs 14 0x50212130321021532130321021532130321021532130321021532130) = box22706_7_gram26_run0 :=
  box22706_7_gram26_run0_eq

def box22706_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram26_run0 0 0 4 5 (161441581636485) false).map Grid.toRows)
def box22706_7_gram26_left : Option (Grid 12) := box22706_7_gram26_leftRows.map Grid.ofRows
theorem box22706_7_gram26_left_eq : splitChild? row22706Orientation.signs box22706_7_gram26_run0 0 0 4 5 (161441581636485) false = box22706_7_gram26_left := by decide +kernel

def box22706_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_7_gram26_run0 0 0 4 5 (161441581636485) true).map Grid.toRows)
def box22706_7_gram26_right : Option (Grid 12) := box22706_7_gram26_rightRows.map Grid.ofRows
theorem box22706_7_gram26_right_eq : splitChild? row22706Orientation.signs box22706_7_gram26_run0 0 0 4 5 (161441581636485) true = box22706_7_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
