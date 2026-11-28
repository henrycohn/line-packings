module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27970_13_start : Option (Grid 12) := box27970_13_startRows.map Grid.ofRows
theorem box27970_13_start_eq : (some (angleStart row27970Pattern row27970Cuts (208590549928640, 208959985835573))) = box27970_13_start := by decide +kernel

def box27970_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_start.bind (run row27970Orientation.signs 10 0x3210213032102130321021303210213096a5a395))).map Grid.toRows)
def box27970_13_gram0_run0 : Option (Grid 12) := box27970_13_gram0_run0Rows.map Grid.ofRows
theorem box27970_13_gram0_run0_eq : (box27970_13_start.bind (run row27970Orientation.signs 10 0x3210213032102130321021303210213096a5a395)) = box27970_13_gram0_run0 := by decide +kernel

theorem box27970_13_gram0_run : box27970_13_start.bind (run row27970Orientation.signs 10 0x3210213032102130321021303210213096a5a395) = box27970_13_gram0_run0 :=
  box27970_13_gram0_run0_eq

def box27970_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram0_run0 0 0 3 11 (-118321138968951) false).map Grid.toRows)
def box27970_13_gram0_left : Option (Grid 12) := box27970_13_gram0_leftRows.map Grid.ofRows
theorem box27970_13_gram0_left_eq : splitChild? row27970Orientation.signs box27970_13_gram0_run0 0 0 3 11 (-118321138968951) false = box27970_13_gram0_left := by decide +kernel

def box27970_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram0_run0 0 0 3 11 (-118321138968951) true).map Grid.toRows)
def box27970_13_gram0_right : Option (Grid 12) := box27970_13_gram0_rightRows.map Grid.ofRows
theorem box27970_13_gram0_right_eq : splitChild? row27970Orientation.signs box27970_13_gram0_run0 0 0 3 11 (-118321138968951) true = box27970_13_gram0_right := by decide +kernel

def box27970_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram0_left.bind (run row27970Orientation.signs 1 0xb183))).map Grid.toRows)
def box27970_13_gram1_run0 : Option (Grid 12) := box27970_13_gram1_run0Rows.map Grid.ofRows
theorem box27970_13_gram1_run0_eq : (box27970_13_gram0_left.bind (run row27970Orientation.signs 1 0xb183)) = box27970_13_gram1_run0 := by decide +kernel

theorem box27970_13_gram1_run : box27970_13_gram0_left.bind (run row27970Orientation.signs 1 0xb183) = box27970_13_gram1_run0 :=
  box27970_13_gram1_run0_eq

def box27970_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram1_run0 0 0 1 11 (80658422805933) false).map Grid.toRows)
def box27970_13_gram1_left : Option (Grid 12) := box27970_13_gram1_leftRows.map Grid.ofRows
theorem box27970_13_gram1_left_eq : splitChild? row27970Orientation.signs box27970_13_gram1_run0 0 0 1 11 (80658422805933) false = box27970_13_gram1_left := by decide +kernel

def box27970_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram1_run0 0 0 1 11 (80658422805933) true).map Grid.toRows)
def box27970_13_gram1_right : Option (Grid 12) := box27970_13_gram1_rightRows.map Grid.ofRows
theorem box27970_13_gram1_right_eq : splitChild? row27970Orientation.signs box27970_13_gram1_run0 0 0 1 11 (80658422805933) true = box27970_13_gram1_right := by decide +kernel

theorem box27970_13_gram2_run : box27970_13_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram1_left

def box27970_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram1_left 0 0 3 11 (-163640562402262) false).map Grid.toRows)
def box27970_13_gram2_left : Option (Grid 12) := box27970_13_gram2_leftRows.map Grid.ofRows
theorem box27970_13_gram2_left_eq : splitChild? row27970Orientation.signs box27970_13_gram1_left 0 0 3 11 (-163640562402262) false = box27970_13_gram2_left := by decide +kernel

def box27970_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram1_left 0 0 3 11 (-163640562402262) true).map Grid.toRows)
def box27970_13_gram2_right : Option (Grid 12) := box27970_13_gram2_rightRows.map Grid.ofRows
theorem box27970_13_gram2_right_eq : splitChild? row27970Orientation.signs box27970_13_gram1_left 0 0 3 11 (-163640562402262) true = box27970_13_gram2_right := by decide +kernel

theorem box27970_13_gram10_run : box27970_13_gram2_right.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram2_right :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram2_right

def box27970_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram2_right 0 0 1 11 (54170357454130) false).map Grid.toRows)
def box27970_13_gram10_left : Option (Grid 12) := box27970_13_gram10_leftRows.map Grid.ofRows
theorem box27970_13_gram10_left_eq : splitChild? row27970Orientation.signs box27970_13_gram2_right 0 0 1 11 (54170357454130) false = box27970_13_gram10_left := by decide +kernel

def box27970_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram2_right 0 0 1 11 (54170357454130) true).map Grid.toRows)
def box27970_13_gram10_right : Option (Grid 12) := box27970_13_gram10_rightRows.map Grid.ofRows
theorem box27970_13_gram10_right_eq : splitChild? row27970Orientation.signs box27970_13_gram2_right 0 0 1 11 (54170357454130) true = box27970_13_gram10_right := by decide +kernel

theorem box27970_13_gram50_run : box27970_13_gram0_right.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram0_right :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram0_right

def box27970_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram0_right 0 0 1 11 (113807947509048) false).map Grid.toRows)
def box27970_13_gram50_left : Option (Grid 12) := box27970_13_gram50_leftRows.map Grid.ofRows
theorem box27970_13_gram50_left_eq : splitChild? row27970Orientation.signs box27970_13_gram0_right 0 0 1 11 (113807947509048) false = box27970_13_gram50_left := by decide +kernel

def box27970_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram0_right 0 0 1 11 (113807947509048) true).map Grid.toRows)
def box27970_13_gram50_right : Option (Grid 12) := box27970_13_gram50_rightRows.map Grid.ofRows
theorem box27970_13_gram50_right_eq : splitChild? row27970Orientation.signs box27970_13_gram0_right 0 0 1 11 (113807947509048) true = box27970_13_gram50_right := by decide +kernel

theorem box27970_13_gram51_run : box27970_13_gram50_left.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram50_left :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram50_left

def box27970_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram50_left 0 0 3 11 (-73001715535640) false).map Grid.toRows)
def box27970_13_gram51_left : Option (Grid 12) := box27970_13_gram51_leftRows.map Grid.ofRows
theorem box27970_13_gram51_left_eq : splitChild? row27970Orientation.signs box27970_13_gram50_left 0 0 3 11 (-73001715535640) false = box27970_13_gram51_left := by decide +kernel

def box27970_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram50_left 0 0 3 11 (-73001715535640) true).map Grid.toRows)
def box27970_13_gram51_right : Option (Grid 12) := box27970_13_gram51_rightRows.map Grid.ofRows
theorem box27970_13_gram51_right_eq : splitChild? row27970Orientation.signs box27970_13_gram50_left 0 0 3 11 (-73001715535640) true = box27970_13_gram51_right := by decide +kernel

theorem box27970_13_gram52_run : box27970_13_gram51_left.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram51_left :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram51_left

def box27970_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram51_left 0 0 1 11 (70745119805688) false).map Grid.toRows)
def box27970_13_gram52_left : Option (Grid 12) := box27970_13_gram52_leftRows.map Grid.ofRows
theorem box27970_13_gram52_left_eq : splitChild? row27970Orientation.signs box27970_13_gram51_left 0 0 1 11 (70745119805688) false = box27970_13_gram52_left := by decide +kernel

def box27970_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram51_left 0 0 1 11 (70745119805688) true).map Grid.toRows)
def box27970_13_gram52_right : Option (Grid 12) := box27970_13_gram52_rightRows.map Grid.ofRows
theorem box27970_13_gram52_right_eq : splitChild? row27970Orientation.signs box27970_13_gram51_left 0 0 1 11 (70745119805688) true = box27970_13_gram52_right := by decide +kernel

theorem box27970_13_gram53_run : box27970_13_gram52_left.bind (run row27970Orientation.signs 0 0x0) = box27970_13_gram52_left :=
  run_from_zero row27970Orientation.signs 0 box27970_13_gram52_left

def box27970_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram52_left 0 0 3 11 (-95661427252296) false).map Grid.toRows)
def box27970_13_gram53_left : Option (Grid 12) := box27970_13_gram53_leftRows.map Grid.ofRows
theorem box27970_13_gram53_left_eq : splitChild? row27970Orientation.signs box27970_13_gram52_left 0 0 3 11 (-95661427252296) false = box27970_13_gram53_left := by decide +kernel

def box27970_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram52_left 0 0 3 11 (-95661427252296) true).map Grid.toRows)
def box27970_13_gram53_right : Option (Grid 12) := box27970_13_gram53_rightRows.map Grid.ofRows
theorem box27970_13_gram53_right_eq : splitChild? row27970Orientation.signs box27970_13_gram52_left 0 0 3 11 (-95661427252296) true = box27970_13_gram53_right := by decide +kernel

def box27970_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram52_right.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
def box27970_13_gram84_run0 : Option (Grid 12) := box27970_13_gram84_run0Rows.map Grid.ofRows
theorem box27970_13_gram84_run0_eq : (box27970_13_gram52_right.bind (run row27970Orientation.signs 1 0xb451)) = box27970_13_gram84_run0 := by decide +kernel

theorem box27970_13_gram84_run : box27970_13_gram52_right.bind (run row27970Orientation.signs 1 0xb451) = box27970_13_gram84_run0 :=
  box27970_13_gram84_run0_eq

def box27970_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram84_run0 0 0 3 11 (-95661427252296) false).map Grid.toRows)
def box27970_13_gram84_left : Option (Grid 12) := box27970_13_gram84_leftRows.map Grid.ofRows
theorem box27970_13_gram84_left_eq : splitChild? row27970Orientation.signs box27970_13_gram84_run0 0 0 3 11 (-95661427252296) false = box27970_13_gram84_left := by decide +kernel

def box27970_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram84_run0 0 0 3 11 (-95661427252296) true).map Grid.toRows)
def box27970_13_gram84_right : Option (Grid 12) := box27970_13_gram84_rightRows.map Grid.ofRows
theorem box27970_13_gram84_right_eq : splitChild? row27970Orientation.signs box27970_13_gram84_run0 0 0 3 11 (-95661427252296) true = box27970_13_gram84_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
