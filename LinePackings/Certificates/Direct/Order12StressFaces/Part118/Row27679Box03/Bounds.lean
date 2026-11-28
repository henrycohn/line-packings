module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27679_3_start : Option (Grid 12) := box27679_3_startRows.map Grid.ofRows
theorem box27679_3_start_eq : (some (angleStart row27679Pattern row27679Cuts (204896190859312, 205265626766245))) = box27679_3_start := by decide +kernel

def box27679_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_start.bind (run row27679Orientation.signs 5 0x3210a8b4756371638531))).map Grid.toRows)
def box27679_3_gram0_run0 : Option (Grid 12) := box27679_3_gram0_run0Rows.map Grid.ofRows
theorem box27679_3_gram0_run0_eq : (box27679_3_start.bind (run row27679Orientation.signs 5 0x3210a8b4756371638531)) = box27679_3_gram0_run0 := by decide +kernel

theorem box27679_3_gram0_run : box27679_3_start.bind (run row27679Orientation.signs 5 0x3210a8b4756371638531) = box27679_3_gram0_run0 :=
  box27679_3_gram0_run0_eq

def box27679_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram0_run0 0 0 1 7 (-101299225974199) false).map Grid.toRows)
def box27679_3_gram0_left : Option (Grid 12) := box27679_3_gram0_leftRows.map Grid.ofRows
theorem box27679_3_gram0_left_eq : splitChild? row27679Orientation.signs box27679_3_gram0_run0 0 0 1 7 (-101299225974199) false = box27679_3_gram0_left := by decide +kernel

def box27679_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram0_run0 0 0 1 7 (-101299225974199) true).map Grid.toRows)
def box27679_3_gram0_right : Option (Grid 12) := box27679_3_gram0_rightRows.map Grid.ofRows
theorem box27679_3_gram0_right_eq : splitChild? row27679Orientation.signs box27679_3_gram0_run0 0 0 1 7 (-101299225974199) true = box27679_3_gram0_right := by decide +kernel

def box27679_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram0_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_3_gram1_run0 : Option (Grid 12) := box27679_3_gram1_run0Rows.map Grid.ofRows
theorem box27679_3_gram1_run0_eq : (box27679_3_gram0_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_3_gram1_run0 := by decide +kernel

theorem box27679_3_gram1_run : box27679_3_gram0_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_3_gram1_run0 :=
  box27679_3_gram1_run0_eq

def box27679_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram1_run0 0 0 3 4 (124132867808171) false).map Grid.toRows)
def box27679_3_gram1_left : Option (Grid 12) := box27679_3_gram1_leftRows.map Grid.ofRows
theorem box27679_3_gram1_left_eq : splitChild? row27679Orientation.signs box27679_3_gram1_run0 0 0 3 4 (124132867808171) false = box27679_3_gram1_left := by decide +kernel

def box27679_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram1_run0 0 0 3 4 (124132867808171) true).map Grid.toRows)
def box27679_3_gram1_right : Option (Grid 12) := box27679_3_gram1_rightRows.map Grid.ofRows
theorem box27679_3_gram1_right_eq : splitChild? row27679Orientation.signs box27679_3_gram1_run0 0 0 3 4 (124132867808171) true = box27679_3_gram1_right := by decide +kernel

def box27679_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341))).map Grid.toRows)
def box27679_3_gram11_run0 : Option (Grid 12) := box27679_3_gram11_run0Rows.map Grid.ofRows
theorem box27679_3_gram11_run0_eq : (box27679_3_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341)) = box27679_3_gram11_run0 := by decide +kernel

theorem box27679_3_gram11_run : box27679_3_gram1_right.bind (run row27679Orientation.signs 2 0xb3847341) = box27679_3_gram11_run0 :=
  box27679_3_gram11_run0_eq

def box27679_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram11_run0 0 0 1 7 (-143534706382978) false).map Grid.toRows)
def box27679_3_gram11_left : Option (Grid 12) := box27679_3_gram11_leftRows.map Grid.ofRows
theorem box27679_3_gram11_left_eq : splitChild? row27679Orientation.signs box27679_3_gram11_run0 0 0 1 7 (-143534706382978) false = box27679_3_gram11_left := by decide +kernel

def box27679_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram11_run0 0 0 1 7 (-143534706382978) true).map Grid.toRows)
def box27679_3_gram11_right : Option (Grid 12) := box27679_3_gram11_rightRows.map Grid.ofRows
theorem box27679_3_gram11_right_eq : splitChild? row27679Orientation.signs box27679_3_gram11_run0 0 0 1 7 (-143534706382978) true = box27679_3_gram11_right := by decide +kernel

theorem box27679_3_gram13_run : box27679_3_gram11_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram11_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram11_right

def box27679_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram11_right 0 0 3 4 (164699247287208) false).map Grid.toRows)
def box27679_3_gram13_left : Option (Grid 12) := box27679_3_gram13_leftRows.map Grid.ofRows
theorem box27679_3_gram13_left_eq : splitChild? row27679Orientation.signs box27679_3_gram11_right 0 0 3 4 (164699247287208) false = box27679_3_gram13_left := by decide +kernel

def box27679_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram11_right 0 0 3 4 (164699247287208) true).map Grid.toRows)
def box27679_3_gram13_right : Option (Grid 12) := box27679_3_gram13_rightRows.map Grid.ofRows
theorem box27679_3_gram13_right_eq : splitChild? row27679Orientation.signs box27679_3_gram11_right 0 0 3 4 (164699247287208) true = box27679_3_gram13_right := by decide +kernel

def box27679_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram13_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
def box27679_3_gram14_run0 : Option (Grid 12) := box27679_3_gram14_run0Rows.map Grid.ofRows
theorem box27679_3_gram14_run0_eq : (box27679_3_gram13_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_3_gram14_run0 := by decide +kernel

theorem box27679_3_gram14_run : box27679_3_gram13_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_3_gram14_run0 :=
  box27679_3_gram14_run0_eq

def box27679_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram14_run0 0 0 1 7 (-122416966178589) false).map Grid.toRows)
def box27679_3_gram14_left : Option (Grid 12) := box27679_3_gram14_leftRows.map Grid.ofRows
theorem box27679_3_gram14_left_eq : splitChild? row27679Orientation.signs box27679_3_gram14_run0 0 0 1 7 (-122416966178589) false = box27679_3_gram14_left := by decide +kernel

def box27679_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram14_run0 0 0 1 7 (-122416966178589) true).map Grid.toRows)
def box27679_3_gram14_right : Option (Grid 12) := box27679_3_gram14_rightRows.map Grid.ofRows
theorem box27679_3_gram14_right_eq : splitChild? row27679Orientation.signs box27679_3_gram14_run0 0 0 1 7 (-122416966178589) true = box27679_3_gram14_right := by decide +kernel

theorem box27679_3_gram52_run : box27679_3_gram0_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram0_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram0_right

def box27679_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram0_right 0 0 3 4 (124132867808171) false).map Grid.toRows)
def box27679_3_gram52_left : Option (Grid 12) := box27679_3_gram52_leftRows.map Grid.ofRows
theorem box27679_3_gram52_left_eq : splitChild? row27679Orientation.signs box27679_3_gram0_right 0 0 3 4 (124132867808171) false = box27679_3_gram52_left := by decide +kernel

def box27679_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram0_right 0 0 3 4 (124132867808171) true).map Grid.toRows)
def box27679_3_gram52_right : Option (Grid 12) := box27679_3_gram52_rightRows.map Grid.ofRows
theorem box27679_3_gram52_right_eq : splitChild? row27679Orientation.signs box27679_3_gram0_right 0 0 3 4 (124132867808171) true = box27679_3_gram52_right := by decide +kernel

def box27679_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram52_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_3_gram70_run0 : Option (Grid 12) := box27679_3_gram70_run0Rows.map Grid.ofRows
theorem box27679_3_gram70_run0_eq : (box27679_3_gram52_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_3_gram70_run0 := by decide +kernel

theorem box27679_3_gram70_run : box27679_3_gram52_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_3_gram70_run0 :=
  box27679_3_gram70_run0_eq

def box27679_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram70_run0 0 0 1 7 (-59063745565421) false).map Grid.toRows)
def box27679_3_gram70_left : Option (Grid 12) := box27679_3_gram70_leftRows.map Grid.ofRows
theorem box27679_3_gram70_left_eq : splitChild? row27679Orientation.signs box27679_3_gram70_run0 0 0 1 7 (-59063745565421) false = box27679_3_gram70_left := by decide +kernel

def box27679_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram70_run0 0 0 1 7 (-59063745565421) true).map Grid.toRows)
def box27679_3_gram70_right : Option (Grid 12) := box27679_3_gram70_rightRows.map Grid.ofRows
theorem box27679_3_gram70_right_eq : splitChild? row27679Orientation.signs box27679_3_gram70_run0 0 0 1 7 (-59063745565421) true = box27679_3_gram70_right := by decide +kernel

theorem box27679_3_gram71_run : box27679_3_gram70_left.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram70_left :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram70_left

def box27679_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram70_left 0 0 3 4 (164699247287208) false).map Grid.toRows)
def box27679_3_gram71_left : Option (Grid 12) := box27679_3_gram71_leftRows.map Grid.ofRows
theorem box27679_3_gram71_left_eq : splitChild? row27679Orientation.signs box27679_3_gram70_left 0 0 3 4 (164699247287208) false = box27679_3_gram71_left := by decide +kernel

def box27679_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram70_left 0 0 3 4 (164699247287208) true).map Grid.toRows)
def box27679_3_gram71_right : Option (Grid 12) := box27679_3_gram71_rightRows.map Grid.ofRows
theorem box27679_3_gram71_right_eq : splitChild? row27679Orientation.signs box27679_3_gram70_left 0 0 3 4 (164699247287208) true = box27679_3_gram71_right := by decide +kernel

def box27679_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram71_left.bind (run row27679Orientation.signs 1 0xb184))).map Grid.toRows)
def box27679_3_gram72_run0 : Option (Grid 12) := box27679_3_gram72_run0Rows.map Grid.ofRows
theorem box27679_3_gram72_run0_eq : (box27679_3_gram71_left.bind (run row27679Orientation.signs 1 0xb184)) = box27679_3_gram72_run0 := by decide +kernel

theorem box27679_3_gram72_run : box27679_3_gram71_left.bind (run row27679Orientation.signs 1 0xb184) = box27679_3_gram72_run0 :=
  box27679_3_gram72_run0_eq

def box27679_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram72_run0 0 0 1 7 (-80181485769810) false).map Grid.toRows)
def box27679_3_gram72_left : Option (Grid 12) := box27679_3_gram72_leftRows.map Grid.ofRows
theorem box27679_3_gram72_left_eq : splitChild? row27679Orientation.signs box27679_3_gram72_run0 0 0 1 7 (-80181485769810) false = box27679_3_gram72_left := by decide +kernel

def box27679_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram72_run0 0 0 1 7 (-80181485769810) true).map Grid.toRows)
def box27679_3_gram72_right : Option (Grid 12) := box27679_3_gram72_rightRows.map Grid.ofRows
theorem box27679_3_gram72_right_eq : splitChild? row27679Orientation.signs box27679_3_gram72_run0 0 0 1 7 (-80181485769810) true = box27679_3_gram72_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
