module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12134_15_start : Option (Grid 12) := box12134_15_startRows.map Grid.ofRows
theorem box12134_15_start_eq : (some (angleStart row12134Pattern row12134Cuts (209329421742506, 209698857649439))) = box12134_15_start := by decide +kernel

def box12134_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_start.bind (run row12134Orientation.signs 22 0x21303210b8952130321095b8b8952130321095b8b89595b8b8954031213095b8a8b596b586b592b5b7654371))).map Grid.toRows)
def box12134_15_gram0_run0 : Option (Grid 12) := box12134_15_gram0_run0Rows.map Grid.ofRows
theorem box12134_15_gram0_run0_eq : (box12134_15_start.bind (run row12134Orientation.signs 22 0x21303210b8952130321095b8b8952130321095b8b89595b8b8954031213095b8a8b596b586b592b5b7654371)) = box12134_15_gram0_run0 := by decide +kernel

theorem box12134_15_gram0_run : box12134_15_start.bind (run row12134Orientation.signs 22 0x21303210b8952130321095b8b8952130321095b8b89595b8b8954031213095b8a8b596b586b592b5b7654371) = box12134_15_gram0_run0 :=
  box12134_15_gram0_run0_eq

def box12134_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram0_run0 0 0 3 9 (119787614801520) false).map Grid.toRows)
def box12134_15_gram0_left : Option (Grid 12) := box12134_15_gram0_leftRows.map Grid.ofRows
theorem box12134_15_gram0_left_eq : splitChild? row12134Orientation.signs box12134_15_gram0_run0 0 0 3 9 (119787614801520) false = box12134_15_gram0_left := by decide +kernel

def box12134_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram0_run0 0 0 3 9 (119787614801520) true).map Grid.toRows)
def box12134_15_gram0_right : Option (Grid 12) := box12134_15_gram0_rightRows.map Grid.ofRows
theorem box12134_15_gram0_right_eq : splitChild? row12134Orientation.signs box12134_15_gram0_run0 0 0 3 9 (119787614801520) true = box12134_15_gram0_right := by decide +kernel

theorem box12134_15_gram1_run : box12134_15_gram0_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram0_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram0_left

def box12134_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram0_left 0 0 3 10 (-119787614801521) false).map Grid.toRows)
def box12134_15_gram1_left : Option (Grid 12) := box12134_15_gram1_leftRows.map Grid.ofRows
theorem box12134_15_gram1_left_eq : splitChild? row12134Orientation.signs box12134_15_gram0_left 0 0 3 10 (-119787614801521) false = box12134_15_gram1_left := by decide +kernel

def box12134_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram0_left 0 0 3 10 (-119787614801521) true).map Grid.toRows)
def box12134_15_gram1_right : Option (Grid 12) := box12134_15_gram1_rightRows.map Grid.ofRows
theorem box12134_15_gram1_right_eq : splitChild? row12134Orientation.signs box12134_15_gram0_left 0 0 3 10 (-119787614801521) true = box12134_15_gram1_right := by decide +kernel

theorem box12134_15_gram39_run : box12134_15_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram1_right

def box12134_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram1_right 0 0 9 10 (119787614801520) false).map Grid.toRows)
def box12134_15_gram39_left : Option (Grid 12) := box12134_15_gram39_leftRows.map Grid.ofRows
theorem box12134_15_gram39_left_eq : splitChild? row12134Orientation.signs box12134_15_gram1_right 0 0 9 10 (119787614801520) false = box12134_15_gram39_left := by decide +kernel

def box12134_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram1_right 0 0 9 10 (119787614801520) true).map Grid.toRows)
def box12134_15_gram39_right : Option (Grid 12) := box12134_15_gram39_rightRows.map Grid.ofRows
theorem box12134_15_gram39_right_eq : splitChild? row12134Orientation.signs box12134_15_gram1_right 0 0 9 10 (119787614801520) true = box12134_15_gram39_right := by decide +kernel

def box12134_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_15_gram39_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
def box12134_15_gram40_run0 : Option (Grid 12) := box12134_15_gram40_run0Rows.map Grid.ofRows
theorem box12134_15_gram40_run0_eq : (box12134_15_gram39_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_15_gram40_run0 := by decide +kernel

theorem box12134_15_gram40_run : box12134_15_gram39_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_15_gram40_run0 :=
  box12134_15_gram40_run0_eq

def box12134_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram40_run0 0 0 3 10 (-74831993377562) false).map Grid.toRows)
def box12134_15_gram40_left : Option (Grid 12) := box12134_15_gram40_leftRows.map Grid.ofRows
theorem box12134_15_gram40_left_eq : splitChild? row12134Orientation.signs box12134_15_gram40_run0 0 0 3 10 (-74831993377562) false = box12134_15_gram40_left := by decide +kernel

def box12134_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram40_run0 0 0 3 10 (-74831993377562) true).map Grid.toRows)
def box12134_15_gram40_right : Option (Grid 12) := box12134_15_gram40_rightRows.map Grid.ofRows
theorem box12134_15_gram40_right_eq : splitChild? row12134Orientation.signs box12134_15_gram40_run0 0 0 3 10 (-74831993377562) true = box12134_15_gram40_right := by decide +kernel

theorem box12134_15_gram60_run : box12134_15_gram40_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram40_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram40_right

def box12134_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram40_right 0 0 3 9 (74831993377561) false).map Grid.toRows)
def box12134_15_gram60_left : Option (Grid 12) := box12134_15_gram60_leftRows.map Grid.ofRows
theorem box12134_15_gram60_left_eq : splitChild? row12134Orientation.signs box12134_15_gram40_right 0 0 3 9 (74831993377561) false = box12134_15_gram60_left := by decide +kernel

def box12134_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram40_right 0 0 3 9 (74831993377561) true).map Grid.toRows)
def box12134_15_gram60_right : Option (Grid 12) := box12134_15_gram60_rightRows.map Grid.ofRows
theorem box12134_15_gram60_right_eq : splitChild? row12134Orientation.signs box12134_15_gram40_right 0 0 3 9 (74831993377561) true = box12134_15_gram60_right := by decide +kernel

theorem box12134_15_gram126_run : box12134_15_gram0_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram0_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram0_right

def box12134_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram0_right 0 0 3 10 (-119787614801521) false).map Grid.toRows)
def box12134_15_gram126_left : Option (Grid 12) := box12134_15_gram126_leftRows.map Grid.ofRows
theorem box12134_15_gram126_left_eq : splitChild? row12134Orientation.signs box12134_15_gram0_right 0 0 3 10 (-119787614801521) false = box12134_15_gram126_left := by decide +kernel

def box12134_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram0_right 0 0 3 10 (-119787614801521) true).map Grid.toRows)
def box12134_15_gram126_right : Option (Grid 12) := box12134_15_gram126_rightRows.map Grid.ofRows
theorem box12134_15_gram126_right_eq : splitChild? row12134Orientation.signs box12134_15_gram0_right 0 0 3 10 (-119787614801521) true = box12134_15_gram126_right := by decide +kernel

theorem box12134_15_gram156_run : box12134_15_gram126_right.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram126_right :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram126_right

def box12134_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram126_right 0 0 9 10 (119787614801520) false).map Grid.toRows)
def box12134_15_gram156_left : Option (Grid 12) := box12134_15_gram156_leftRows.map Grid.ofRows
theorem box12134_15_gram156_left_eq : splitChild? row12134Orientation.signs box12134_15_gram126_right 0 0 9 10 (119787614801520) false = box12134_15_gram156_left := by decide +kernel

def box12134_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram126_right 0 0 9 10 (119787614801520) true).map Grid.toRows)
def box12134_15_gram156_right : Option (Grid 12) := box12134_15_gram156_rightRows.map Grid.ofRows
theorem box12134_15_gram156_right_eq : splitChild? row12134Orientation.signs box12134_15_gram126_right 0 0 9 10 (119787614801520) true = box12134_15_gram156_right := by decide +kernel

theorem box12134_15_gram157_run : box12134_15_gram156_left.bind (run row12134Orientation.signs 0 0x0) = box12134_15_gram156_left :=
  run_from_zero row12134Orientation.signs 0 box12134_15_gram156_left

def box12134_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram156_left 0 0 3 9 (164743236225479) false).map Grid.toRows)
def box12134_15_gram157_left : Option (Grid 12) := box12134_15_gram157_leftRows.map Grid.ofRows
theorem box12134_15_gram157_left_eq : splitChild? row12134Orientation.signs box12134_15_gram156_left 0 0 3 9 (164743236225479) false = box12134_15_gram157_left := by decide +kernel

def box12134_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_15_gram156_left 0 0 3 9 (164743236225479) true).map Grid.toRows)
def box12134_15_gram157_right : Option (Grid 12) := box12134_15_gram157_rightRows.map Grid.ofRows
theorem box12134_15_gram157_right_eq : splitChild? row12134Orientation.signs box12134_15_gram156_left 0 0 3 9 (164743236225479) true = box12134_15_gram157_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
