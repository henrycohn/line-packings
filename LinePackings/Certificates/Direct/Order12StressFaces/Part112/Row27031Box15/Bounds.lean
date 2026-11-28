module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27031_15_start : Option (Grid 12) := box27031_15_startRows.map Grid.ofRows
theorem box27031_15_start_eq : (some (angleStart row27031Pattern row27031Cuts (209329421742506, 209698857649439))) = box27031_15_start := by decide +kernel

def box27031_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083))).map Grid.toRows)
def box27031_15_gram0_run0 : Option (Grid 12) := box27031_15_gram0_run0Rows.map Grid.ofRows
theorem box27031_15_gram0_run0_eq : (box27031_15_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083)) = box27031_15_gram0_run0 := by decide +kernel

theorem box27031_15_gram0_run : box27031_15_start.bind (run row27031Orientation.signs 8 0x4230213032102130321021303210a083) = box27031_15_gram0_run0 :=
  box27031_15_gram0_run0_eq

def box27031_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram0_run0 0 0 0 10 (-24297489449325) false).map Grid.toRows)
def box27031_15_gram0_left : Option (Grid 12) := box27031_15_gram0_leftRows.map Grid.ofRows
theorem box27031_15_gram0_left_eq : splitChild? row27031Orientation.signs box27031_15_gram0_run0 0 0 0 10 (-24297489449325) false = box27031_15_gram0_left := by decide +kernel

def box27031_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram0_run0 0 0 0 10 (-24297489449325) true).map Grid.toRows)
def box27031_15_gram0_right : Option (Grid 12) := box27031_15_gram0_rightRows.map Grid.ofRows
theorem box27031_15_gram0_right_eq : splitChild? row27031Orientation.signs box27031_15_gram0_run0 0 0 0 10 (-24297489449325) true = box27031_15_gram0_right := by decide +kernel

theorem box27031_15_gram1_run : box27031_15_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram0_left

def box27031_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram0_left 0 0 0 10 (-116998173549382) false).map Grid.toRows)
def box27031_15_gram1_left : Option (Grid 12) := box27031_15_gram1_leftRows.map Grid.ofRows
theorem box27031_15_gram1_left_eq : splitChild? row27031Orientation.signs box27031_15_gram0_left 0 0 0 10 (-116998173549382) false = box27031_15_gram1_left := by decide +kernel

def box27031_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram0_left 0 0 0 10 (-116998173549382) true).map Grid.toRows)
def box27031_15_gram1_right : Option (Grid 12) := box27031_15_gram1_rightRows.map Grid.ofRows
theorem box27031_15_gram1_right_eq : splitChild? row27031Orientation.signs box27031_15_gram0_left 0 0 0 10 (-116998173549382) true = box27031_15_gram1_right := by decide +kernel

theorem box27031_15_gram107_run : box27031_15_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram1_right

def box27031_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram1_right 0 0 0 7 (119787614801520) false).map Grid.toRows)
def box27031_15_gram107_left : Option (Grid 12) := box27031_15_gram107_leftRows.map Grid.ofRows
theorem box27031_15_gram107_left_eq : splitChild? row27031Orientation.signs box27031_15_gram1_right 0 0 0 7 (119787614801520) false = box27031_15_gram107_left := by decide +kernel

def box27031_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram1_right 0 0 0 7 (119787614801520) true).map Grid.toRows)
def box27031_15_gram107_right : Option (Grid 12) := box27031_15_gram107_rightRows.map Grid.ofRows
theorem box27031_15_gram107_right_eq : splitChild? row27031Orientation.signs box27031_15_gram1_right 0 0 0 7 (119787614801520) true = box27031_15_gram107_right := by decide +kernel

def box27031_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram107_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_15_gram209_run0 : Option (Grid 12) := box27031_15_gram209_run0Rows.map Grid.ofRows
theorem box27031_15_gram209_run0_eq : (box27031_15_gram107_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_15_gram209_run0 := by decide +kernel

theorem box27031_15_gram209_run : box27031_15_gram107_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_15_gram209_run0 :=
  box27031_15_gram209_run0_eq

def box27031_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram209_run0 0 0 4 7 (-119787614801521) false).map Grid.toRows)
def box27031_15_gram209_left : Option (Grid 12) := box27031_15_gram209_leftRows.map Grid.ofRows
theorem box27031_15_gram209_left_eq : splitChild? row27031Orientation.signs box27031_15_gram209_run0 0 0 4 7 (-119787614801521) false = box27031_15_gram209_left := by decide +kernel

def box27031_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram209_run0 0 0 4 7 (-119787614801521) true).map Grid.toRows)
def box27031_15_gram209_right : Option (Grid 12) := box27031_15_gram209_rightRows.map Grid.ofRows
theorem box27031_15_gram209_right_eq : splitChild? row27031Orientation.signs box27031_15_gram209_run0 0 0 4 7 (-119787614801521) true = box27031_15_gram209_right := by decide +kernel

theorem box27031_15_gram354_run : box27031_15_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram0_right

def box27031_15_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram0_right 0 0 0 10 (68403194650732) false).map Grid.toRows)
def box27031_15_gram354_left : Option (Grid 12) := box27031_15_gram354_leftRows.map Grid.ofRows
theorem box27031_15_gram354_left_eq : splitChild? row27031Orientation.signs box27031_15_gram0_right 0 0 0 10 (68403194650732) false = box27031_15_gram354_left := by decide +kernel

def box27031_15_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram0_right 0 0 0 10 (68403194650732) true).map Grid.toRows)
def box27031_15_gram354_right : Option (Grid 12) := box27031_15_gram354_rightRows.map Grid.ofRows
theorem box27031_15_gram354_right_eq : splitChild? row27031Orientation.signs box27031_15_gram0_right 0 0 0 10 (68403194650732) true = box27031_15_gram354_right := by decide +kernel

theorem box27031_15_gram355_run : box27031_15_gram354_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram354_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram354_left

def box27031_15_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram354_left 0 0 4 7 (-119787614801521) false).map Grid.toRows)
def box27031_15_gram355_left : Option (Grid 12) := box27031_15_gram355_leftRows.map Grid.ofRows
theorem box27031_15_gram355_left_eq : splitChild? row27031Orientation.signs box27031_15_gram354_left 0 0 4 7 (-119787614801521) false = box27031_15_gram355_left := by decide +kernel

def box27031_15_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram354_left 0 0 4 7 (-119787614801521) true).map Grid.toRows)
def box27031_15_gram355_right : Option (Grid 12) := box27031_15_gram355_rightRows.map Grid.ofRows
theorem box27031_15_gram355_right_eq : splitChild? row27031Orientation.signs box27031_15_gram354_left 0 0 4 7 (-119787614801521) true = box27031_15_gram355_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
