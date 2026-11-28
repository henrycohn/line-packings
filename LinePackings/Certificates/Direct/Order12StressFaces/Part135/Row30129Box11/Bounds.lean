module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30129_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30129Pattern row30129Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30129_11_start : Option (Grid 12) := box30129_11_startRows.map Grid.ofRows
theorem box30129_11_start_eq : (some (angleStart row30129Pattern row30129Cuts (207851678114774, 208221114021707))) = box30129_11_start := by decide +kernel

def box30129_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_start.bind (run row30129Orientation.signs 4 0x85ba65b282b554a1))).map Grid.toRows)
def box30129_11_gram0_run0 : Option (Grid 12) := box30129_11_gram0_run0Rows.map Grid.ofRows
theorem box30129_11_gram0_run0_eq : (box30129_11_start.bind (run row30129Orientation.signs 4 0x85ba65b282b554a1)) = box30129_11_gram0_run0 := by decide +kernel

theorem box30129_11_gram0_run : box30129_11_start.bind (run row30129Orientation.signs 4 0x85ba65b282b554a1) = box30129_11_gram0_run0 :=
  box30129_11_gram0_run0_eq

def box30129_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram0_run0 0 0 2 8 (-66989040883791) false).map Grid.toRows)
def box30129_11_gram0_left : Option (Grid 12) := box30129_11_gram0_leftRows.map Grid.ofRows
theorem box30129_11_gram0_left_eq : splitChild? row30129Orientation.signs box30129_11_gram0_run0 0 0 2 8 (-66989040883791) false = box30129_11_gram0_left := by decide +kernel

def box30129_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram0_run0 0 0 2 8 (-66989040883791) true).map Grid.toRows)
def box30129_11_gram0_right : Option (Grid 12) := box30129_11_gram0_rightRows.map Grid.ofRows
theorem box30129_11_gram0_right_eq : splitChild? row30129Orientation.signs box30129_11_gram0_run0 0 0 2 8 (-66989040883791) true = box30129_11_gram0_right := by decide +kernel

theorem box30129_11_gram1_run : box30129_11_gram0_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram0_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram0_left

def box30129_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram0_left 0 0 4 5 (117116582792476) false).map Grid.toRows)
def box30129_11_gram1_left : Option (Grid 12) := box30129_11_gram1_leftRows.map Grid.ofRows
theorem box30129_11_gram1_left_eq : splitChild? row30129Orientation.signs box30129_11_gram0_left 0 0 4 5 (117116582792476) false = box30129_11_gram1_left := by decide +kernel

def box30129_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram0_left 0 0 4 5 (117116582792476) true).map Grid.toRows)
def box30129_11_gram1_right : Option (Grid 12) := box30129_11_gram1_rightRows.map Grid.ofRows
theorem box30129_11_gram1_right_eq : splitChild? row30129Orientation.signs box30129_11_gram0_left 0 0 4 5 (117116582792476) true = box30129_11_gram1_right := by decide +kernel

theorem box30129_11_gram2_run : box30129_11_gram1_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram1_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram1_left

def box30129_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram1_left 0 0 2 8 (-137605077452749) false).map Grid.toRows)
def box30129_11_gram2_left : Option (Grid 12) := box30129_11_gram2_leftRows.map Grid.ofRows
theorem box30129_11_gram2_left_eq : splitChild? row30129Orientation.signs box30129_11_gram1_left 0 0 2 8 (-137605077452749) false = box30129_11_gram2_left := by decide +kernel

def box30129_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram1_left 0 0 2 8 (-137605077452749) true).map Grid.toRows)
def box30129_11_gram2_right : Option (Grid 12) := box30129_11_gram2_rightRows.map Grid.ofRows
theorem box30129_11_gram2_right_eq : splitChild? row30129Orientation.signs box30129_11_gram1_left 0 0 2 8 (-137605077452749) true = box30129_11_gram2_right := by decide +kernel

theorem box30129_11_gram3_run : box30129_11_gram2_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram2_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram2_left

def box30129_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram2_left 0 0 5 8 (-85394599893381) false).map Grid.toRows)
def box30129_11_gram3_left : Option (Grid 12) := box30129_11_gram3_leftRows.map Grid.ofRows
theorem box30129_11_gram3_left_eq : splitChild? row30129Orientation.signs box30129_11_gram2_left 0 0 5 8 (-85394599893381) false = box30129_11_gram3_left := by decide +kernel

def box30129_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram2_left 0 0 5 8 (-85394599893381) true).map Grid.toRows)
def box30129_11_gram3_right : Option (Grid 12) := box30129_11_gram3_rightRows.map Grid.ofRows
theorem box30129_11_gram3_right_eq : splitChild? row30129Orientation.signs box30129_11_gram2_left 0 0 5 8 (-85394599893381) true = box30129_11_gram3_right := by decide +kernel

def box30129_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85))).map Grid.toRows)
def box30129_11_gram4_run0 : Option (Grid 12) := box30129_11_gram4_run0Rows.map Grid.ofRows
theorem box30129_11_gram4_run0_eq : (box30129_11_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85)) = box30129_11_gram4_run0 := by decide +kernel

theorem box30129_11_gram4_run : box30129_11_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85) = box30129_11_gram4_run0 :=
  box30129_11_gram4_run0_eq

def box30129_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram4_run0 0 0 4 5 (73370335857619) false).map Grid.toRows)
def box30129_11_gram4_left : Option (Grid 12) := box30129_11_gram4_leftRows.map Grid.ofRows
theorem box30129_11_gram4_left_eq : splitChild? row30129Orientation.signs box30129_11_gram4_run0 0 0 4 5 (73370335857619) false = box30129_11_gram4_left := by decide +kernel

def box30129_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram4_run0 0 0 4 5 (73370335857619) true).map Grid.toRows)
def box30129_11_gram4_right : Option (Grid 12) := box30129_11_gram4_rightRows.map Grid.ofRows
theorem box30129_11_gram4_right_eq : splitChild? row30129Orientation.signs box30129_11_gram4_run0 0 0 4 5 (73370335857619) true = box30129_11_gram4_right := by decide +kernel

def box30129_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
def box30129_11_gram18_run0 : Option (Grid 12) := box30129_11_gram18_run0Rows.map Grid.ofRows
theorem box30129_11_gram18_run0_eq : (box30129_11_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_11_gram18_run0 := by decide +kernel

theorem box30129_11_gram18_run : box30129_11_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_11_gram18_run0 :=
  box30129_11_gram18_run0_eq

def box30129_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram18_run0 0 0 2 8 (-172913095737228) false).map Grid.toRows)
def box30129_11_gram18_left : Option (Grid 12) := box30129_11_gram18_leftRows.map Grid.ofRows
theorem box30129_11_gram18_left_eq : splitChild? row30129Orientation.signs box30129_11_gram18_run0 0 0 2 8 (-172913095737228) false = box30129_11_gram18_left := by decide +kernel

def box30129_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram18_run0 0 0 2 8 (-172913095737228) true).map Grid.toRows)
def box30129_11_gram18_right : Option (Grid 12) := box30129_11_gram18_rightRows.map Grid.ofRows
theorem box30129_11_gram18_right_eq : splitChild? row30129Orientation.signs box30129_11_gram18_run0 0 0 2 8 (-172913095737228) true = box30129_11_gram18_right := by decide +kernel

theorem box30129_11_gram64_run : box30129_11_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram2_right

def box30129_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram2_right 0 0 5 8 (-85394599893381) false).map Grid.toRows)
def box30129_11_gram64_left : Option (Grid 12) := box30129_11_gram64_leftRows.map Grid.ofRows
theorem box30129_11_gram64_left_eq : splitChild? row30129Orientation.signs box30129_11_gram2_right 0 0 5 8 (-85394599893381) false = box30129_11_gram64_left := by decide +kernel

def box30129_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram2_right 0 0 5 8 (-85394599893381) true).map Grid.toRows)
def box30129_11_gram64_right : Option (Grid 12) := box30129_11_gram64_rightRows.map Grid.ofRows
theorem box30129_11_gram64_right_eq : splitChild? row30129Orientation.signs box30129_11_gram2_right 0 0 5 8 (-85394599893381) true = box30129_11_gram64_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
