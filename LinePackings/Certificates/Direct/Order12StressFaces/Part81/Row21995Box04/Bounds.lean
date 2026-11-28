module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box21995_4_start : Option (Grid 12) := box21995_4_startRows.map Grid.ofRows
theorem box21995_4_start_eq : (some (angleStart row21995Pattern row21995Cuts (205265626766245, 205635062673177))) = box21995_4_start := by decide +kernel

def box21995_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_start.bind (run row21995Orientation.signs 9 0x718571838051502121303210738521539460))).map Grid.toRows)
def box21995_4_gram0_run0 : Option (Grid 12) := box21995_4_gram0_run0Rows.map Grid.ofRows
theorem box21995_4_gram0_run0_eq : (box21995_4_start.bind (run row21995Orientation.signs 9 0x718571838051502121303210738521539460)) = box21995_4_gram0_run0 := by decide +kernel

theorem box21995_4_gram0_run : box21995_4_start.bind (run row21995Orientation.signs 9 0x718571838051502121303210738521539460) = box21995_4_gram0_run0 :=
  box21995_4_gram0_run0_eq

def box21995_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram0_run0 0 0 1 11 (111770001300543) false).map Grid.toRows)
def box21995_4_gram0_left : Option (Grid 12) := box21995_4_gram0_leftRows.map Grid.ofRows
theorem box21995_4_gram0_left_eq : splitChild? row21995Orientation.signs box21995_4_gram0_run0 0 0 1 11 (111770001300543) false = box21995_4_gram0_left := by decide +kernel

def box21995_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram0_run0 0 0 1 11 (111770001300543) true).map Grid.toRows)
def box21995_4_gram0_right : Option (Grid 12) := box21995_4_gram0_rightRows.map Grid.ofRows
theorem box21995_4_gram0_right_eq : splitChild? row21995Orientation.signs box21995_4_gram0_run0 0 0 1 11 (111770001300543) true = box21995_4_gram0_right := by decide +kernel

def box21995_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram0_left.bind (run row21995Orientation.signs 14 0x50212130321021532130321021532130321021532130321021533210))).map Grid.toRows)
def box21995_4_gram1_run0 : Option (Grid 12) := box21995_4_gram1_run0Rows.map Grid.ofRows
theorem box21995_4_gram1_run0_eq : (box21995_4_gram0_left.bind (run row21995Orientation.signs 14 0x50212130321021532130321021532130321021532130321021533210)) = box21995_4_gram1_run0 := by decide +kernel

theorem box21995_4_gram1_run : box21995_4_gram0_left.bind (run row21995Orientation.signs 14 0x50212130321021532130321021532130321021532130321021533210) = box21995_4_gram1_run0 :=
  box21995_4_gram1_run0_eq

def box21995_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram1_run0 0 0 1 11 (64837470614226) false).map Grid.toRows)
def box21995_4_gram1_left : Option (Grid 12) := box21995_4_gram1_leftRows.map Grid.ofRows
theorem box21995_4_gram1_left_eq : splitChild? row21995Orientation.signs box21995_4_gram1_run0 0 0 1 11 (64837470614226) false = box21995_4_gram1_left := by decide +kernel

def box21995_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram1_run0 0 0 1 11 (64837470614226) true).map Grid.toRows)
def box21995_4_gram1_right : Option (Grid 12) := box21995_4_gram1_rightRows.map Grid.ofRows
theorem box21995_4_gram1_right_eq : splitChild? row21995Orientation.signs box21995_4_gram1_run0 0 0 1 11 (64837470614226) true = box21995_4_gram1_right := by decide +kernel

theorem box21995_4_gram11_run : box21995_4_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram1_right

def box21995_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram1_right 0 0 0 5 (162541575793228) false).map Grid.toRows)
def box21995_4_gram11_left : Option (Grid 12) := box21995_4_gram11_leftRows.map Grid.ofRows
theorem box21995_4_gram11_left_eq : splitChild? row21995Orientation.signs box21995_4_gram1_right 0 0 0 5 (162541575793228) false = box21995_4_gram11_left := by decide +kernel

def box21995_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram1_right 0 0 0 5 (162541575793228) true).map Grid.toRows)
def box21995_4_gram11_right : Option (Grid 12) := box21995_4_gram11_rightRows.map Grid.ofRows
theorem box21995_4_gram11_right_eq : splitChild? row21995Orientation.signs box21995_4_gram1_right 0 0 0 5 (162541575793228) true = box21995_4_gram11_right := by decide +kernel

theorem box21995_4_gram13_run : box21995_4_gram11_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram11_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram11_right

def box21995_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram11_right 0 0 1 11 (88303735957384) false).map Grid.toRows)
def box21995_4_gram13_left : Option (Grid 12) := box21995_4_gram13_leftRows.map Grid.ofRows
theorem box21995_4_gram13_left_eq : splitChild? row21995Orientation.signs box21995_4_gram11_right 0 0 1 11 (88303735957384) false = box21995_4_gram13_left := by decide +kernel

def box21995_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram11_right 0 0 1 11 (88303735957384) true).map Grid.toRows)
def box21995_4_gram13_right : Option (Grid 12) := box21995_4_gram13_rightRows.map Grid.ofRows
theorem box21995_4_gram13_right_eq : splitChild? row21995Orientation.signs box21995_4_gram11_right 0 0 1 11 (88303735957384) true = box21995_4_gram13_right := by decide +kernel

theorem box21995_4_gram39_run : box21995_4_gram13_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram13_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram13_right

def box21995_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram13_right 0 0 0 5 (184088319233202) false).map Grid.toRows)
def box21995_4_gram39_left : Option (Grid 12) := box21995_4_gram39_leftRows.map Grid.ofRows
theorem box21995_4_gram39_left_eq : splitChild? row21995Orientation.signs box21995_4_gram13_right 0 0 0 5 (184088319233202) false = box21995_4_gram39_left := by decide +kernel

def box21995_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram13_right 0 0 0 5 (184088319233202) true).map Grid.toRows)
def box21995_4_gram39_right : Option (Grid 12) := box21995_4_gram39_rightRows.map Grid.ofRows
theorem box21995_4_gram39_right_eq : splitChild? row21995Orientation.signs box21995_4_gram13_right 0 0 0 5 (184088319233202) true = box21995_4_gram39_right := by decide +kernel

theorem box21995_4_gram47_run : box21995_4_gram39_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram39_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram39_right

def box21995_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram39_right 0 0 1 11 (100036868628963) false).map Grid.toRows)
def box21995_4_gram47_left : Option (Grid 12) := box21995_4_gram47_leftRows.map Grid.ofRows
theorem box21995_4_gram47_left_eq : splitChild? row21995Orientation.signs box21995_4_gram39_right 0 0 1 11 (100036868628963) false = box21995_4_gram47_left := by decide +kernel

def box21995_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram39_right 0 0 1 11 (100036868628963) true).map Grid.toRows)
def box21995_4_gram47_right : Option (Grid 12) := box21995_4_gram47_rightRows.map Grid.ofRows
theorem box21995_4_gram47_right_eq : splitChild? row21995Orientation.signs box21995_4_gram39_right 0 0 1 11 (100036868628963) true = box21995_4_gram47_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
