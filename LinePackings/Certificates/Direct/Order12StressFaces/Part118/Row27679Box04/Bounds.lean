module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27679_4_start : Option (Grid 12) := box27679_4_startRows.map Grid.ofRows
theorem box27679_4_start_eq : (some (angleStart row27679Pattern row27679Cuts (205265626766245, 205635062673177))) = box27679_4_start := by decide +kernel

def box27679_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_start.bind (run row27679Orientation.signs 8 0x321021303210a8b47563716385312130))).map Grid.toRows)
def box27679_4_gram0_run0 : Option (Grid 12) := box27679_4_gram0_run0Rows.map Grid.ofRows
theorem box27679_4_gram0_run0_eq : (box27679_4_start.bind (run row27679Orientation.signs 8 0x321021303210a8b47563716385312130)) = box27679_4_gram0_run0 := by decide +kernel

theorem box27679_4_gram0_run : box27679_4_start.bind (run row27679Orientation.signs 8 0x321021303210a8b47563716385312130) = box27679_4_gram0_run0 :=
  box27679_4_gram0_run0_eq

def box27679_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram0_run0 0 0 1 7 (-101004760933428) false).map Grid.toRows)
def box27679_4_gram0_left : Option (Grid 12) := box27679_4_gram0_leftRows.map Grid.ofRows
theorem box27679_4_gram0_left_eq : splitChild? row27679Orientation.signs box27679_4_gram0_run0 0 0 1 7 (-101004760933428) false = box27679_4_gram0_left := by decide +kernel

def box27679_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram0_run0 0 0 1 7 (-101004760933428) true).map Grid.toRows)
def box27679_4_gram0_right : Option (Grid 12) := box27679_4_gram0_rightRows.map Grid.ofRows
theorem box27679_4_gram0_right_eq : splitChild? row27679Orientation.signs box27679_4_gram0_run0 0 0 1 7 (-101004760933428) true = box27679_4_gram0_right := by decide +kernel

def box27679_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram0_left.bind (run row27679Orientation.signs 2 0x91748271))).map Grid.toRows)
def box27679_4_gram1_run0 : Option (Grid 12) := box27679_4_gram1_run0Rows.map Grid.ofRows
theorem box27679_4_gram1_run0_eq : (box27679_4_gram0_left.bind (run row27679Orientation.signs 2 0x91748271)) = box27679_4_gram1_run0 := by decide +kernel

theorem box27679_4_gram1_run : box27679_4_gram0_left.bind (run row27679Orientation.signs 2 0x91748271) = box27679_4_gram1_run0 :=
  box27679_4_gram1_run0_eq

def box27679_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram1_run0 0 0 3 4 (124692501956672) false).map Grid.toRows)
def box27679_4_gram1_left : Option (Grid 12) := box27679_4_gram1_leftRows.map Grid.ofRows
theorem box27679_4_gram1_left_eq : splitChild? row27679Orientation.signs box27679_4_gram1_run0 0 0 3 4 (124692501956672) false = box27679_4_gram1_left := by decide +kernel

def box27679_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram1_run0 0 0 3 4 (124692501956672) true).map Grid.toRows)
def box27679_4_gram1_right : Option (Grid 12) := box27679_4_gram1_rightRows.map Grid.ofRows
theorem box27679_4_gram1_right_eq : splitChild? row27679Orientation.signs box27679_4_gram1_run0 0 0 3 4 (124692501956672) true = box27679_4_gram1_right := by decide +kernel

def box27679_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram1_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_4_gram11_run0 : Option (Grid 12) := box27679_4_gram11_run0Rows.map Grid.ofRows
theorem box27679_4_gram11_run0_eq : (box27679_4_gram1_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_4_gram11_run0 := by decide +kernel

theorem box27679_4_gram11_run : box27679_4_gram1_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_4_gram11_run0 :=
  box27679_4_gram11_run0_eq

def box27679_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram11_run0 0 0 1 7 (-142554671436187) false).map Grid.toRows)
def box27679_4_gram11_left : Option (Grid 12) := box27679_4_gram11_leftRows.map Grid.ofRows
theorem box27679_4_gram11_left_eq : splitChild? row27679Orientation.signs box27679_4_gram11_run0 0 0 1 7 (-142554671436187) false = box27679_4_gram11_left := by decide +kernel

def box27679_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram11_run0 0 0 1 7 (-142554671436187) true).map Grid.toRows)
def box27679_4_gram11_right : Option (Grid 12) := box27679_4_gram11_rightRows.map Grid.ofRows
theorem box27679_4_gram11_right_eq : splitChild? row27679Orientation.signs box27679_4_gram11_run0 0 0 1 7 (-142554671436187) true = box27679_4_gram11_right := by decide +kernel

theorem box27679_4_gram13_run : box27679_4_gram11_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram11_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram11_right

def box27679_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram11_right 0 0 3 4 (165163782314924) false).map Grid.toRows)
def box27679_4_gram13_left : Option (Grid 12) := box27679_4_gram13_leftRows.map Grid.ofRows
theorem box27679_4_gram13_left_eq : splitChild? row27679Orientation.signs box27679_4_gram11_right 0 0 3 4 (165163782314924) false = box27679_4_gram13_left := by decide +kernel

def box27679_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram11_right 0 0 3 4 (165163782314924) true).map Grid.toRows)
def box27679_4_gram13_right : Option (Grid 12) := box27679_4_gram13_rightRows.map Grid.ofRows
theorem box27679_4_gram13_right_eq : splitChild? row27679Orientation.signs box27679_4_gram11_right 0 0 3 4 (165163782314924) true = box27679_4_gram13_right := by decide +kernel

def box27679_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram13_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
def box27679_4_gram14_run0 : Option (Grid 12) := box27679_4_gram14_run0Rows.map Grid.ofRows
theorem box27679_4_gram14_run0_eq : (box27679_4_gram13_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_4_gram14_run0 := by decide +kernel

theorem box27679_4_gram14_run : box27679_4_gram13_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_4_gram14_run0 :=
  box27679_4_gram14_run0_eq

def box27679_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram14_run0 0 0 1 7 (-121779716184808) false).map Grid.toRows)
def box27679_4_gram14_left : Option (Grid 12) := box27679_4_gram14_leftRows.map Grid.ofRows
theorem box27679_4_gram14_left_eq : splitChild? row27679Orientation.signs box27679_4_gram14_run0 0 0 1 7 (-121779716184808) false = box27679_4_gram14_left := by decide +kernel

def box27679_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram14_run0 0 0 1 7 (-121779716184808) true).map Grid.toRows)
def box27679_4_gram14_right : Option (Grid 12) := box27679_4_gram14_rightRows.map Grid.ofRows
theorem box27679_4_gram14_right_eq : splitChild? row27679Orientation.signs box27679_4_gram14_run0 0 0 1 7 (-121779716184808) true = box27679_4_gram14_right := by decide +kernel

theorem box27679_4_gram52_run : box27679_4_gram0_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram0_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram0_right

def box27679_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram0_right 0 0 3 4 (124692501956672) false).map Grid.toRows)
def box27679_4_gram52_left : Option (Grid 12) := box27679_4_gram52_leftRows.map Grid.ofRows
theorem box27679_4_gram52_left_eq : splitChild? row27679Orientation.signs box27679_4_gram0_right 0 0 3 4 (124692501956672) false = box27679_4_gram52_left := by decide +kernel

def box27679_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram0_right 0 0 3 4 (124692501956672) true).map Grid.toRows)
def box27679_4_gram52_right : Option (Grid 12) := box27679_4_gram52_rightRows.map Grid.ofRows
theorem box27679_4_gram52_right_eq : splitChild? row27679Orientation.signs box27679_4_gram0_right 0 0 3 4 (124692501956672) true = box27679_4_gram52_right := by decide +kernel

def box27679_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram52_right.bind (run row27679Orientation.signs 2 0x9140b384))).map Grid.toRows)
def box27679_4_gram70_run0 : Option (Grid 12) := box27679_4_gram70_run0Rows.map Grid.ofRows
theorem box27679_4_gram70_run0_eq : (box27679_4_gram52_right.bind (run row27679Orientation.signs 2 0x9140b384)) = box27679_4_gram70_run0 := by decide +kernel

theorem box27679_4_gram70_run : box27679_4_gram52_right.bind (run row27679Orientation.signs 2 0x9140b384) = box27679_4_gram70_run0 :=
  box27679_4_gram70_run0_eq

def box27679_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram70_run0 0 0 1 7 (-59454850430669) false).map Grid.toRows)
def box27679_4_gram70_left : Option (Grid 12) := box27679_4_gram70_leftRows.map Grid.ofRows
theorem box27679_4_gram70_left_eq : splitChild? row27679Orientation.signs box27679_4_gram70_run0 0 0 1 7 (-59454850430669) false = box27679_4_gram70_left := by decide +kernel

def box27679_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram70_run0 0 0 1 7 (-59454850430669) true).map Grid.toRows)
def box27679_4_gram70_right : Option (Grid 12) := box27679_4_gram70_rightRows.map Grid.ofRows
theorem box27679_4_gram70_right_eq : splitChild? row27679Orientation.signs box27679_4_gram70_run0 0 0 1 7 (-59454850430669) true = box27679_4_gram70_right := by decide +kernel

theorem box27679_4_gram71_run : box27679_4_gram70_left.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram70_left :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram70_left

def box27679_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram70_left 0 0 3 4 (165163782314924) false).map Grid.toRows)
def box27679_4_gram71_left : Option (Grid 12) := box27679_4_gram71_leftRows.map Grid.ofRows
theorem box27679_4_gram71_left_eq : splitChild? row27679Orientation.signs box27679_4_gram70_left 0 0 3 4 (165163782314924) false = box27679_4_gram71_left := by decide +kernel

def box27679_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram70_left 0 0 3 4 (165163782314924) true).map Grid.toRows)
def box27679_4_gram71_right : Option (Grid 12) := box27679_4_gram71_rightRows.map Grid.ofRows
theorem box27679_4_gram71_right_eq : splitChild? row27679Orientation.signs box27679_4_gram70_left 0 0 3 4 (165163782314924) true = box27679_4_gram71_right := by decide +kernel

def box27679_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram71_left.bind (run row27679Orientation.signs 1 0xb184))).map Grid.toRows)
def box27679_4_gram72_run0 : Option (Grid 12) := box27679_4_gram72_run0Rows.map Grid.ofRows
theorem box27679_4_gram72_run0_eq : (box27679_4_gram71_left.bind (run row27679Orientation.signs 1 0xb184)) = box27679_4_gram72_run0 := by decide +kernel

theorem box27679_4_gram72_run : box27679_4_gram71_left.bind (run row27679Orientation.signs 1 0xb184) = box27679_4_gram72_run0 :=
  box27679_4_gram72_run0_eq

def box27679_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram72_run0 0 0 1 7 (-80229805682049) false).map Grid.toRows)
def box27679_4_gram72_left : Option (Grid 12) := box27679_4_gram72_leftRows.map Grid.ofRows
theorem box27679_4_gram72_left_eq : splitChild? row27679Orientation.signs box27679_4_gram72_run0 0 0 1 7 (-80229805682049) false = box27679_4_gram72_left := by decide +kernel

def box27679_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram72_run0 0 0 1 7 (-80229805682049) true).map Grid.toRows)
def box27679_4_gram72_right : Option (Grid 12) := box27679_4_gram72_rightRows.map Grid.ofRows
theorem box27679_4_gram72_right_eq : splitChild? row27679Orientation.signs box27679_4_gram72_run0 0 0 1 7 (-80229805682049) true = box27679_4_gram72_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
