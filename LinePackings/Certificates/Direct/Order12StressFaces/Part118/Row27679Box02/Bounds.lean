module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box27679_2_start : Option (Grid 12) := box27679_2_startRows.map Grid.ofRows
theorem box27679_2_start_eq : (some (angleStart row27679Pattern row27679Cuts (204526754952379, 204896190859312))) = box27679_2_start := by decide +kernel

def box27679_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_start.bind (run row27679Orientation.signs 9 0x321021303210a8b475637163853121303210))).map Grid.toRows)
def box27679_2_gram0_run0 : Option (Grid 12) := box27679_2_gram0_run0Rows.map Grid.ofRows
theorem box27679_2_gram0_run0_eq : (box27679_2_start.bind (run row27679Orientation.signs 9 0x321021303210a8b475637163853121303210)) = box27679_2_gram0_run0 := by decide +kernel

theorem box27679_2_gram0_run : box27679_2_start.bind (run row27679Orientation.signs 9 0x321021303210a8b475637163853121303210) = box27679_2_gram0_run0 :=
  box27679_2_gram0_run0_eq

def box27679_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram0_run0 0 0 1 7 (-101566519638333) false).map Grid.toRows)
def box27679_2_gram0_left : Option (Grid 12) := box27679_2_gram0_leftRows.map Grid.ofRows
theorem box27679_2_gram0_left_eq : splitChild? row27679Orientation.signs box27679_2_gram0_run0 0 0 1 7 (-101566519638333) false = box27679_2_gram0_left := by decide +kernel

def box27679_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram0_run0 0 0 1 7 (-101566519638333) true).map Grid.toRows)
def box27679_2_gram0_right : Option (Grid 12) := box27679_2_gram0_rightRows.map Grid.ofRows
theorem box27679_2_gram0_right_eq : splitChild? row27679Orientation.signs box27679_2_gram0_run0 0 0 1 7 (-101566519638333) true = box27679_2_gram0_right := by decide +kernel

def box27679_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram0_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_2_gram1_run0 : Option (Grid 12) := box27679_2_gram1_run0Rows.map Grid.ofRows
theorem box27679_2_gram1_run0_eq : (box27679_2_gram0_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_2_gram1_run0 := by decide +kernel

theorem box27679_2_gram1_run : box27679_2_gram0_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_2_gram1_run0 :=
  box27679_2_gram1_run0_eq

def box27679_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram1_run0 0 0 3 4 (123574500143394) false).map Grid.toRows)
def box27679_2_gram1_left : Option (Grid 12) := box27679_2_gram1_leftRows.map Grid.ofRows
theorem box27679_2_gram1_left_eq : splitChild? row27679Orientation.signs box27679_2_gram1_run0 0 0 3 4 (123574500143394) false = box27679_2_gram1_left := by decide +kernel

def box27679_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram1_run0 0 0 3 4 (123574500143394) true).map Grid.toRows)
def box27679_2_gram1_right : Option (Grid 12) := box27679_2_gram1_rightRows.map Grid.ofRows
theorem box27679_2_gram1_right_eq : splitChild? row27679Orientation.signs box27679_2_gram1_run0 0 0 3 4 (123574500143394) true = box27679_2_gram1_right := by decide +kernel

def box27679_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341))).map Grid.toRows)
def box27679_2_gram11_run0 : Option (Grid 12) := box27679_2_gram11_run0Rows.map Grid.ofRows
theorem box27679_2_gram11_run0_eq : (box27679_2_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341)) = box27679_2_gram11_run0 := by decide +kernel

theorem box27679_2_gram11_run : box27679_2_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341) = box27679_2_gram11_run0 :=
  box27679_2_gram11_run0_eq

def box27679_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram11_run0 0 0 1 7 (-144473014495557) false).map Grid.toRows)
def box27679_2_gram11_left : Option (Grid 12) := box27679_2_gram11_leftRows.map Grid.ofRows
theorem box27679_2_gram11_left_eq : splitChild? row27679Orientation.signs box27679_2_gram11_run0 0 0 1 7 (-144473014495557) false = box27679_2_gram11_left := by decide +kernel

def box27679_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram11_run0 0 0 1 7 (-144473014495557) true).map Grid.toRows)
def box27679_2_gram11_right : Option (Grid 12) := box27679_2_gram11_rightRows.map Grid.ofRows
theorem box27679_2_gram11_right_eq : splitChild? row27679Orientation.signs box27679_2_gram11_run0 0 0 1 7 (-144473014495557) true = box27679_2_gram11_right := by decide +kernel

theorem box27679_2_gram13_run : box27679_2_gram11_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram11_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram11_right

def box27679_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram11_right 0 0 3 4 (164235345501353) false).map Grid.toRows)
def box27679_2_gram13_left : Option (Grid 12) := box27679_2_gram13_leftRows.map Grid.ofRows
theorem box27679_2_gram13_left_eq : splitChild? row27679Orientation.signs box27679_2_gram11_right 0 0 3 4 (164235345501353) false = box27679_2_gram13_left := by decide +kernel

def box27679_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram11_right 0 0 3 4 (164235345501353) true).map Grid.toRows)
def box27679_2_gram13_right : Option (Grid 12) := box27679_2_gram13_rightRows.map Grid.ofRows
theorem box27679_2_gram13_right_eq : splitChild? row27679Orientation.signs box27679_2_gram11_right 0 0 3 4 (164235345501353) true = box27679_2_gram13_right := by decide +kernel

theorem box27679_2_gram50_run : box27679_2_gram0_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram0_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram0_right

def box27679_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram0_right 0 0 3 4 (123574500143394) false).map Grid.toRows)
def box27679_2_gram50_left : Option (Grid 12) := box27679_2_gram50_leftRows.map Grid.ofRows
theorem box27679_2_gram50_left_eq : splitChild? row27679Orientation.signs box27679_2_gram0_right 0 0 3 4 (123574500143394) false = box27679_2_gram50_left := by decide +kernel

def box27679_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram0_right 0 0 3 4 (123574500143394) true).map Grid.toRows)
def box27679_2_gram50_right : Option (Grid 12) := box27679_2_gram50_rightRows.map Grid.ofRows
theorem box27679_2_gram50_right_eq : splitChild? row27679Orientation.signs box27679_2_gram0_right 0 0 3 4 (123574500143394) true = box27679_2_gram50_right := by decide +kernel

def box27679_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram50_right.bind (run row27679Orientation.signs 2 0x9140b384))).map Grid.toRows)
def box27679_2_gram68_run0 : Option (Grid 12) := box27679_2_gram68_run0Rows.map Grid.ofRows
theorem box27679_2_gram68_run0_eq : (box27679_2_gram50_right.bind (run row27679Orientation.signs 2 0x9140b384)) = box27679_2_gram68_run0 := by decide +kernel

theorem box27679_2_gram68_run : box27679_2_gram50_right.bind (run row27679Orientation.signs 2 0x9140b384) = box27679_2_gram68_run0 :=
  box27679_2_gram68_run0_eq

def box27679_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram68_run0 0 0 1 7 (-58660024781110) false).map Grid.toRows)
def box27679_2_gram68_left : Option (Grid 12) := box27679_2_gram68_leftRows.map Grid.ofRows
theorem box27679_2_gram68_left_eq : splitChild? row27679Orientation.signs box27679_2_gram68_run0 0 0 1 7 (-58660024781110) false = box27679_2_gram68_left := by decide +kernel

def box27679_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram68_run0 0 0 1 7 (-58660024781110) true).map Grid.toRows)
def box27679_2_gram68_right : Option (Grid 12) := box27679_2_gram68_rightRows.map Grid.ofRows
theorem box27679_2_gram68_right_eq : splitChild? row27679Orientation.signs box27679_2_gram68_run0 0 0 1 7 (-58660024781110) true = box27679_2_gram68_right := by decide +kernel

def box27679_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram68_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_2_gram69_run0 : Option (Grid 12) := box27679_2_gram69_run0Rows.map Grid.ofRows
theorem box27679_2_gram69_run0_eq : (box27679_2_gram68_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_2_gram69_run0 := by decide +kernel

theorem box27679_2_gram69_run : box27679_2_gram68_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_2_gram69_run0 :=
  box27679_2_gram69_run0_eq

def box27679_2_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram69_run0 0 0 3 4 (164235345501353) false).map Grid.toRows)
def box27679_2_gram69_left : Option (Grid 12) := box27679_2_gram69_leftRows.map Grid.ofRows
theorem box27679_2_gram69_left_eq : splitChild? row27679Orientation.signs box27679_2_gram69_run0 0 0 3 4 (164235345501353) false = box27679_2_gram69_left := by decide +kernel

def box27679_2_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram69_run0 0 0 3 4 (164235345501353) true).map Grid.toRows)
def box27679_2_gram69_right : Option (Grid 12) := box27679_2_gram69_rightRows.map Grid.ofRows
theorem box27679_2_gram69_right_eq : splitChild? row27679Orientation.signs box27679_2_gram69_run0 0 0 3 4 (164235345501353) true = box27679_2_gram69_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
