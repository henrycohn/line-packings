module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (204157319045446, 204342036998912)))).map Grid.toRows)
def box27686_2_start : Option (Grid 12) := box27686_2_startRows.map Grid.ofRows
theorem box27686_2_start_eq : (some (angleStart row27686Pattern row27686Cuts (204157319045446, 204342036998912))) = box27686_2_start := by decide +kernel

def box27686_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_start.bind (run row27686Orientation.signs 5 0x32102130647243909140))).map Grid.toRows)
def box27686_2_gram0_run0 : Option (Grid 12) := box27686_2_gram0_run0Rows.map Grid.ofRows
theorem box27686_2_gram0_run0_eq : (box27686_2_start.bind (run row27686Orientation.signs 5 0x32102130647243909140)) = box27686_2_gram0_run0 := by decide +kernel

theorem box27686_2_gram0_run : box27686_2_start.bind (run row27686Orientation.signs 5 0x32102130647243909140) = box27686_2_gram0_run0 :=
  box27686_2_gram0_run0_eq

def box27686_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram0_run0 0 0 3 7 (10258084792570) false).map Grid.toRows)
def box27686_2_gram0_left : Option (Grid 12) := box27686_2_gram0_leftRows.map Grid.ofRows
theorem box27686_2_gram0_left_eq : splitChild? row27686Orientation.signs box27686_2_gram0_run0 0 0 3 7 (10258084792570) false = box27686_2_gram0_left := by decide +kernel

def box27686_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram0_run0 0 0 3 7 (10258084792570) true).map Grid.toRows)
def box27686_2_gram0_right : Option (Grid 12) := box27686_2_gram0_rightRows.map Grid.ofRows
theorem box27686_2_gram0_right_eq : splitChild? row27686Orientation.signs box27686_2_gram0_run0 0 0 3 7 (10258084792570) true = box27686_2_gram0_right := by decide +kernel

theorem box27686_2_gram1_run : box27686_2_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram0_left

def box27686_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram0_left 0 0 3 7 (-86783891310601) false).map Grid.toRows)
def box27686_2_gram1_left : Option (Grid 12) := box27686_2_gram1_leftRows.map Grid.ofRows
theorem box27686_2_gram1_left_eq : splitChild? row27686Orientation.signs box27686_2_gram0_left 0 0 3 7 (-86783891310601) false = box27686_2_gram1_left := by decide +kernel

def box27686_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram0_left 0 0 3 7 (-86783891310601) true).map Grid.toRows)
def box27686_2_gram1_right : Option (Grid 12) := box27686_2_gram1_rightRows.map Grid.ofRows
theorem box27686_2_gram1_right_eq : splitChild? row27686Orientation.signs box27686_2_gram0_left 0 0 3 7 (-86783891310601) true = box27686_2_gram1_right := by decide +kernel

theorem box27686_2_gram15_run : box27686_2_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram1_right

def box27686_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram1_right 0 0 1 7 (-109511385614276) false).map Grid.toRows)
def box27686_2_gram15_left : Option (Grid 12) := box27686_2_gram15_leftRows.map Grid.ofRows
theorem box27686_2_gram15_left_eq : splitChild? row27686Orientation.signs box27686_2_gram1_right 0 0 1 7 (-109511385614276) false = box27686_2_gram15_left := by decide +kernel

def box27686_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram1_right 0 0 1 7 (-109511385614276) true).map Grid.toRows)
def box27686_2_gram15_right : Option (Grid 12) := box27686_2_gram15_rightRows.map Grid.ofRows
theorem box27686_2_gram15_right_eq : splitChild? row27686Orientation.signs box27686_2_gram1_right 0 0 1 7 (-109511385614276) true = box27686_2_gram15_right := by decide +kernel

def box27686_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram15_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_2_gram16_run0 : Option (Grid 12) := box27686_2_gram16_run0Rows.map Grid.ofRows
theorem box27686_2_gram16_run0_eq : (box27686_2_gram15_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_2_gram16_run0 := by decide +kernel

theorem box27686_2_gram16_run : box27686_2_gram15_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_2_gram16_run0 :=
  box27686_2_gram16_run0_eq

def box27686_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram16_run0 0 0 1 10 (109511385614276) false).map Grid.toRows)
def box27686_2_gram16_left : Option (Grid 12) := box27686_2_gram16_leftRows.map Grid.ofRows
theorem box27686_2_gram16_left_eq : splitChild? row27686Orientation.signs box27686_2_gram16_run0 0 0 1 10 (109511385614276) false = box27686_2_gram16_left := by decide +kernel

def box27686_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram16_run0 0 0 1 10 (109511385614276) true).map Grid.toRows)
def box27686_2_gram16_right : Option (Grid 12) := box27686_2_gram16_rightRows.map Grid.ofRows
theorem box27686_2_gram16_right_eq : splitChild? row27686Orientation.signs box27686_2_gram16_run0 0 0 1 10 (109511385614276) true = box27686_2_gram16_right := by decide +kernel

theorem box27686_2_gram70_run : box27686_2_gram16_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram16_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram16_right

def box27686_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram16_right 0 0 3 7 (-38262903259016) false).map Grid.toRows)
def box27686_2_gram70_left : Option (Grid 12) := box27686_2_gram70_leftRows.map Grid.ofRows
theorem box27686_2_gram70_left_eq : splitChild? row27686Orientation.signs box27686_2_gram16_right 0 0 3 7 (-38262903259016) false = box27686_2_gram70_left := by decide +kernel

def box27686_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram16_right 0 0 3 7 (-38262903259016) true).map Grid.toRows)
def box27686_2_gram70_right : Option (Grid 12) := box27686_2_gram70_rightRows.map Grid.ofRows
theorem box27686_2_gram70_right_eq : splitChild? row27686Orientation.signs box27686_2_gram16_right 0 0 3 7 (-38262903259016) true = box27686_2_gram70_right := by decide +kernel

theorem box27686_2_gram84_run : box27686_2_gram70_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram70_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram70_right

def box27686_2_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram70_right 0 0 1 7 (-156926711306594) false).map Grid.toRows)
def box27686_2_gram84_left : Option (Grid 12) := box27686_2_gram84_leftRows.map Grid.ofRows
theorem box27686_2_gram84_left_eq : splitChild? row27686Orientation.signs box27686_2_gram70_right 0 0 1 7 (-156926711306594) false = box27686_2_gram84_left := by decide +kernel

def box27686_2_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram70_right 0 0 1 7 (-156926711306594) true).map Grid.toRows)
def box27686_2_gram84_right : Option (Grid 12) := box27686_2_gram84_rightRows.map Grid.ofRows
theorem box27686_2_gram84_right_eq : splitChild? row27686Orientation.signs box27686_2_gram70_right 0 0 1 7 (-156926711306594) true = box27686_2_gram84_right := by decide +kernel

theorem box27686_2_gram102_run : box27686_2_gram84_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram84_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram84_right

def box27686_2_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram84_right 0 0 1 10 (156926711306594) false).map Grid.toRows)
def box27686_2_gram102_left : Option (Grid 12) := box27686_2_gram102_leftRows.map Grid.ofRows
theorem box27686_2_gram102_left_eq : splitChild? row27686Orientation.signs box27686_2_gram84_right 0 0 1 10 (156926711306594) false = box27686_2_gram102_left := by decide +kernel

def box27686_2_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram84_right 0 0 1 10 (156926711306594) true).map Grid.toRows)
def box27686_2_gram102_right : Option (Grid 12) := box27686_2_gram102_rightRows.map Grid.ofRows
theorem box27686_2_gram102_right_eq : splitChild? row27686Orientation.signs box27686_2_gram84_right 0 0 1 10 (156926711306594) true = box27686_2_gram102_right := by decide +kernel

theorem box27686_2_gram143_run : box27686_2_gram15_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram15_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram15_right

def box27686_2_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram15_right 0 0 1 10 (109511385614276) false).map Grid.toRows)
def box27686_2_gram143_left : Option (Grid 12) := box27686_2_gram143_leftRows.map Grid.ofRows
theorem box27686_2_gram143_left_eq : splitChild? row27686Orientation.signs box27686_2_gram15_right 0 0 1 10 (109511385614276) false = box27686_2_gram143_left := by decide +kernel

def box27686_2_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram15_right 0 0 1 10 (109511385614276) true).map Grid.toRows)
def box27686_2_gram143_right : Option (Grid 12) := box27686_2_gram143_rightRows.map Grid.ofRows
theorem box27686_2_gram143_right_eq : splitChild? row27686Orientation.signs box27686_2_gram15_right 0 0 1 10 (109511385614276) true = box27686_2_gram143_right := by decide +kernel

theorem box27686_2_gram177_run : box27686_2_gram143_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram143_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram143_right

def box27686_2_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram143_right 0 0 3 7 (-38262903259016) false).map Grid.toRows)
def box27686_2_gram177_left : Option (Grid 12) := box27686_2_gram177_leftRows.map Grid.ofRows
theorem box27686_2_gram177_left_eq : splitChild? row27686Orientation.signs box27686_2_gram143_right 0 0 3 7 (-38262903259016) false = box27686_2_gram177_left := by decide +kernel

def box27686_2_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram143_right 0 0 3 7 (-38262903259016) true).map Grid.toRows)
def box27686_2_gram177_right : Option (Grid 12) := box27686_2_gram177_rightRows.map Grid.ofRows
theorem box27686_2_gram177_right_eq : splitChild? row27686Orientation.signs box27686_2_gram143_right 0 0 3 7 (-38262903259016) true = box27686_2_gram177_right := by decide +kernel

def box27686_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram177_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_2_gram183_run0 : Option (Grid 12) := box27686_2_gram183_run0Rows.map Grid.ofRows
theorem box27686_2_gram183_run0_eq : (box27686_2_gram177_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_2_gram183_run0 := by decide +kernel

theorem box27686_2_gram183_run : box27686_2_gram177_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_2_gram183_run0 :=
  box27686_2_gram183_run0_eq

def box27686_2_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram183_run0 0 0 1 7 (-62096059921958) false).map Grid.toRows)
def box27686_2_gram183_left : Option (Grid 12) := box27686_2_gram183_leftRows.map Grid.ofRows
theorem box27686_2_gram183_left_eq : splitChild? row27686Orientation.signs box27686_2_gram183_run0 0 0 1 7 (-62096059921958) false = box27686_2_gram183_left := by decide +kernel

def box27686_2_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram183_run0 0 0 1 7 (-62096059921958) true).map Grid.toRows)
def box27686_2_gram183_right : Option (Grid 12) := box27686_2_gram183_rightRows.map Grid.ofRows
theorem box27686_2_gram183_right_eq : splitChild? row27686Orientation.signs box27686_2_gram183_run0 0 0 1 7 (-62096059921958) true = box27686_2_gram183_right := by decide +kernel

theorem box27686_2_gram184_run : box27686_2_gram183_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram183_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram183_left

def box27686_2_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram183_left 0 0 1 10 (156926711306594) false).map Grid.toRows)
def box27686_2_gram184_left : Option (Grid 12) := box27686_2_gram184_leftRows.map Grid.ofRows
theorem box27686_2_gram184_left_eq : splitChild? row27686Orientation.signs box27686_2_gram183_left 0 0 1 10 (156926711306594) false = box27686_2_gram184_left := by decide +kernel

def box27686_2_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram183_left 0 0 1 10 (156926711306594) true).map Grid.toRows)
def box27686_2_gram184_right : Option (Grid 12) := box27686_2_gram184_rightRows.map Grid.ofRows
theorem box27686_2_gram184_right_eq : splitChild? row27686Orientation.signs box27686_2_gram183_left 0 0 1 10 (156926711306594) true = box27686_2_gram184_right := by decide +kernel

def box27686_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram184_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_2_gram185_run0 : Option (Grid 12) := box27686_2_gram185_run0Rows.map Grid.ofRows
theorem box27686_2_gram185_run0_eq : (box27686_2_gram184_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_2_gram185_run0 := by decide +kernel

theorem box27686_2_gram185_run : box27686_2_gram184_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_2_gram185_run0 :=
  box27686_2_gram185_run0_eq

def box27686_2_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram185_run0 0 0 3 7 (-14002409233223) false).map Grid.toRows)
def box27686_2_gram185_left : Option (Grid 12) := box27686_2_gram185_leftRows.map Grid.ofRows
theorem box27686_2_gram185_left_eq : splitChild? row27686Orientation.signs box27686_2_gram185_run0 0 0 3 7 (-14002409233223) false = box27686_2_gram185_left := by decide +kernel

def box27686_2_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram185_run0 0 0 3 7 (-14002409233223) true).map Grid.toRows)
def box27686_2_gram185_right : Option (Grid 12) := box27686_2_gram185_rightRows.map Grid.ofRows
theorem box27686_2_gram185_right_eq : splitChild? row27686Orientation.signs box27686_2_gram185_run0 0 0 3 7 (-14002409233223) true = box27686_2_gram185_right := by decide +kernel

def box27686_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram185_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_2_gram197_run0 : Option (Grid 12) := box27686_2_gram197_run0Rows.map Grid.ofRows
theorem box27686_2_gram197_run0_eq : (box27686_2_gram185_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_2_gram197_run0 := by decide +kernel

theorem box27686_2_gram197_run : box27686_2_gram185_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_2_gram197_run0 :=
  box27686_2_gram197_run0_eq

def box27686_2_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram197_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
def box27686_2_gram197_left : Option (Grid 12) := box27686_2_gram197_leftRows.map Grid.ofRows
theorem box27686_2_gram197_left_eq : splitChild? row27686Orientation.signs box27686_2_gram197_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram197_left := by decide +kernel

def box27686_2_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram197_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
def box27686_2_gram197_right : Option (Grid 12) := box27686_2_gram197_rightRows.map Grid.ofRows
theorem box27686_2_gram197_right_eq : splitChild? row27686Orientation.signs box27686_2_gram197_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram197_right := by decide +kernel

theorem box27686_2_gram248_run : box27686_2_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram0_right

def box27686_2_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram0_right 0 0 3 7 (107300060895741) false).map Grid.toRows)
def box27686_2_gram248_left : Option (Grid 12) := box27686_2_gram248_leftRows.map Grid.ofRows
theorem box27686_2_gram248_left_eq : splitChild? row27686Orientation.signs box27686_2_gram0_right 0 0 3 7 (107300060895741) false = box27686_2_gram248_left := by decide +kernel

def box27686_2_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram0_right 0 0 3 7 (107300060895741) true).map Grid.toRows)
def box27686_2_gram248_right : Option (Grid 12) := box27686_2_gram248_rightRows.map Grid.ofRows
theorem box27686_2_gram248_right_eq : splitChild? row27686Orientation.signs box27686_2_gram0_right 0 0 3 7 (107300060895741) true = box27686_2_gram248_right := by decide +kernel

theorem box27686_2_gram249_run : box27686_2_gram248_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram248_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram248_left

def box27686_2_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram248_left 0 0 1 7 (-109511385614276) false).map Grid.toRows)
def box27686_2_gram249_left : Option (Grid 12) := box27686_2_gram249_leftRows.map Grid.ofRows
theorem box27686_2_gram249_left_eq : splitChild? row27686Orientation.signs box27686_2_gram248_left 0 0 1 7 (-109511385614276) false = box27686_2_gram249_left := by decide +kernel

def box27686_2_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram248_left 0 0 1 7 (-109511385614276) true).map Grid.toRows)
def box27686_2_gram249_right : Option (Grid 12) := box27686_2_gram249_rightRows.map Grid.ofRows
theorem box27686_2_gram249_right_eq : splitChild? row27686Orientation.signs box27686_2_gram248_left 0 0 1 7 (-109511385614276) true = box27686_2_gram249_right := by decide +kernel

def box27686_2_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram249_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_2_gram250_run0 : Option (Grid 12) := box27686_2_gram250_run0Rows.map Grid.ofRows
theorem box27686_2_gram250_run0_eq : (box27686_2_gram249_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_2_gram250_run0 := by decide +kernel

theorem box27686_2_gram250_run : box27686_2_gram249_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_2_gram250_run0 :=
  box27686_2_gram250_run0_eq

def box27686_2_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram250_run0 0 0 1 10 (109511385614276) false).map Grid.toRows)
def box27686_2_gram250_left : Option (Grid 12) := box27686_2_gram250_leftRows.map Grid.ofRows
theorem box27686_2_gram250_left_eq : splitChild? row27686Orientation.signs box27686_2_gram250_run0 0 0 1 10 (109511385614276) false = box27686_2_gram250_left := by decide +kernel

def box27686_2_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram250_run0 0 0 1 10 (109511385614276) true).map Grid.toRows)
def box27686_2_gram250_right : Option (Grid 12) := box27686_2_gram250_rightRows.map Grid.ofRows
theorem box27686_2_gram250_right_eq : splitChild? row27686Orientation.signs box27686_2_gram250_run0 0 0 1 10 (109511385614276) true = box27686_2_gram250_right := by decide +kernel

theorem box27686_2_gram331_run : box27686_2_gram249_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram249_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram249_right

def box27686_2_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram249_right 0 0 1 10 (109511385614276) false).map Grid.toRows)
def box27686_2_gram331_left : Option (Grid 12) := box27686_2_gram331_leftRows.map Grid.ofRows
theorem box27686_2_gram331_left_eq : splitChild? row27686Orientation.signs box27686_2_gram249_right 0 0 1 10 (109511385614276) false = box27686_2_gram331_left := by decide +kernel

def box27686_2_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram249_right 0 0 1 10 (109511385614276) true).map Grid.toRows)
def box27686_2_gram331_right : Option (Grid 12) := box27686_2_gram331_rightRows.map Grid.ofRows
theorem box27686_2_gram331_right_eq : splitChild? row27686Orientation.signs box27686_2_gram249_right 0 0 1 10 (109511385614276) true = box27686_2_gram331_right := by decide +kernel

theorem box27686_2_gram332_run : box27686_2_gram331_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram331_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram331_left

def box27686_2_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram331_left 0 0 3 7 (58779072844155) false).map Grid.toRows)
def box27686_2_gram332_left : Option (Grid 12) := box27686_2_gram332_leftRows.map Grid.ofRows
theorem box27686_2_gram332_left_eq : splitChild? row27686Orientation.signs box27686_2_gram331_left 0 0 3 7 (58779072844155) false = box27686_2_gram332_left := by decide +kernel

def box27686_2_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram331_left 0 0 3 7 (58779072844155) true).map Grid.toRows)
def box27686_2_gram332_right : Option (Grid 12) := box27686_2_gram332_rightRows.map Grid.ofRows
theorem box27686_2_gram332_right_eq : splitChild? row27686Orientation.signs box27686_2_gram331_left 0 0 3 7 (58779072844155) true = box27686_2_gram332_right := by decide +kernel

def box27686_2_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram332_left.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_2_gram333_run0 : Option (Grid 12) := box27686_2_gram333_run0Rows.map Grid.ofRows
theorem box27686_2_gram333_run0_eq : (box27686_2_gram332_left.bind (run row27686Orientation.signs 1 0x7032)) = box27686_2_gram333_run0 := by decide +kernel

theorem box27686_2_gram333_run : box27686_2_gram332_left.bind (run row27686Orientation.signs 1 0x7032) = box27686_2_gram333_run0 :=
  box27686_2_gram333_run0_eq

def box27686_2_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram333_run0 0 0 1 7 (-62096059921958) false).map Grid.toRows)
def box27686_2_gram333_left : Option (Grid 12) := box27686_2_gram333_leftRows.map Grid.ofRows
theorem box27686_2_gram333_left_eq : splitChild? row27686Orientation.signs box27686_2_gram333_run0 0 0 1 7 (-62096059921958) false = box27686_2_gram333_left := by decide +kernel

def box27686_2_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram333_run0 0 0 1 7 (-62096059921958) true).map Grid.toRows)
def box27686_2_gram333_right : Option (Grid 12) := box27686_2_gram333_rightRows.map Grid.ofRows
theorem box27686_2_gram333_right_eq : splitChild? row27686Orientation.signs box27686_2_gram333_run0 0 0 1 7 (-62096059921958) true = box27686_2_gram333_right := by decide +kernel

theorem box27686_2_gram382_run : box27686_2_gram332_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram332_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram332_right

def box27686_2_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram332_right 0 0 1 7 (-62096059921958) false).map Grid.toRows)
def box27686_2_gram382_left : Option (Grid 12) := box27686_2_gram382_leftRows.map Grid.ofRows
theorem box27686_2_gram382_left_eq : splitChild? row27686Orientation.signs box27686_2_gram332_right 0 0 1 7 (-62096059921958) false = box27686_2_gram382_left := by decide +kernel

def box27686_2_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram332_right 0 0 1 7 (-62096059921958) true).map Grid.toRows)
def box27686_2_gram382_right : Option (Grid 12) := box27686_2_gram382_rightRows.map Grid.ofRows
theorem box27686_2_gram382_right_eq : splitChild? row27686Orientation.signs box27686_2_gram332_right 0 0 1 7 (-62096059921958) true = box27686_2_gram382_right := by decide +kernel

theorem box27686_2_gram412_run : box27686_2_gram382_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram382_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram382_right

def box27686_2_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram382_right 0 0 1 10 (62096059921958) false).map Grid.toRows)
def box27686_2_gram412_left : Option (Grid 12) := box27686_2_gram412_leftRows.map Grid.ofRows
theorem box27686_2_gram412_left_eq : splitChild? row27686Orientation.signs box27686_2_gram382_right 0 0 1 10 (62096059921958) false = box27686_2_gram412_left := by decide +kernel

def box27686_2_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram382_right 0 0 1 10 (62096059921958) true).map Grid.toRows)
def box27686_2_gram412_right : Option (Grid 12) := box27686_2_gram412_rightRows.map Grid.ofRows
theorem box27686_2_gram412_right_eq : splitChild? row27686Orientation.signs box27686_2_gram382_right 0 0 1 10 (62096059921958) true = box27686_2_gram412_right := by decide +kernel

theorem box27686_2_gram446_run : box27686_2_gram412_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram412_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram412_right

def box27686_2_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram412_right 0 0 3 7 (83039566869948) false).map Grid.toRows)
def box27686_2_gram446_left : Option (Grid 12) := box27686_2_gram446_leftRows.map Grid.ofRows
theorem box27686_2_gram446_left_eq : splitChild? row27686Orientation.signs box27686_2_gram412_right 0 0 3 7 (83039566869948) false = box27686_2_gram446_left := by decide +kernel

def box27686_2_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram412_right 0 0 3 7 (83039566869948) true).map Grid.toRows)
def box27686_2_gram446_right : Option (Grid 12) := box27686_2_gram446_rightRows.map Grid.ofRows
theorem box27686_2_gram446_right_eq : splitChild? row27686Orientation.signs box27686_2_gram412_right 0 0 3 7 (83039566869948) true = box27686_2_gram446_right := by decide +kernel

theorem box27686_2_gram464_run : box27686_2_gram446_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram446_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram446_right

def box27686_2_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram446_right 0 0 1 7 (-38388397075799) false).map Grid.toRows)
def box27686_2_gram464_left : Option (Grid 12) := box27686_2_gram464_leftRows.map Grid.ofRows
theorem box27686_2_gram464_left_eq : splitChild? row27686Orientation.signs box27686_2_gram446_right 0 0 1 7 (-38388397075799) false = box27686_2_gram464_left := by decide +kernel

def box27686_2_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram446_right 0 0 1 7 (-38388397075799) true).map Grid.toRows)
def box27686_2_gram464_right : Option (Grid 12) := box27686_2_gram464_rightRows.map Grid.ofRows
theorem box27686_2_gram464_right_eq : splitChild? row27686Orientation.signs box27686_2_gram446_right 0 0 1 7 (-38388397075799) true = box27686_2_gram464_right := by decide +kernel

def box27686_2_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram464_right.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_2_gram470_run0 : Option (Grid 12) := box27686_2_gram470_run0Rows.map Grid.ofRows
theorem box27686_2_gram470_run0_eq : (box27686_2_gram464_right.bind (run row27686Orientation.signs 1 0x2130)) = box27686_2_gram470_run0 := by decide +kernel

theorem box27686_2_gram470_run : box27686_2_gram464_right.bind (run row27686Orientation.signs 1 0x2130) = box27686_2_gram470_run0 :=
  box27686_2_gram470_run0_eq

def box27686_2_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram470_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
def box27686_2_gram470_left : Option (Grid 12) := box27686_2_gram470_leftRows.map Grid.ofRows
theorem box27686_2_gram470_left_eq : splitChild? row27686Orientation.signs box27686_2_gram470_run0 0 0 1 10 (85803722768117) false = box27686_2_gram470_left := by decide +kernel

def box27686_2_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram470_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
def box27686_2_gram470_right : Option (Grid 12) := box27686_2_gram470_rightRows.map Grid.ofRows
theorem box27686_2_gram470_right_eq : splitChild? row27686Orientation.signs box27686_2_gram470_run0 0 0 1 10 (85803722768117) true = box27686_2_gram470_right := by decide +kernel

theorem box27686_2_gram503_run : box27686_2_gram331_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram331_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram331_right

def box27686_2_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram331_right 0 0 3 7 (58779072844155) false).map Grid.toRows)
def box27686_2_gram503_left : Option (Grid 12) := box27686_2_gram503_leftRows.map Grid.ofRows
theorem box27686_2_gram503_left_eq : splitChild? row27686Orientation.signs box27686_2_gram331_right 0 0 3 7 (58779072844155) false = box27686_2_gram503_left := by decide +kernel

def box27686_2_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram331_right 0 0 3 7 (58779072844155) true).map Grid.toRows)
def box27686_2_gram503_right : Option (Grid 12) := box27686_2_gram503_rightRows.map Grid.ofRows
theorem box27686_2_gram503_right_eq : splitChild? row27686Orientation.signs box27686_2_gram331_right 0 0 3 7 (58779072844155) true = box27686_2_gram503_right := by decide +kernel

def box27686_2_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram503_left.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_2_gram504_run0 : Option (Grid 12) := box27686_2_gram504_run0Rows.map Grid.ofRows
theorem box27686_2_gram504_run0_eq : (box27686_2_gram503_left.bind (run row27686Orientation.signs 1 0x7032)) = box27686_2_gram504_run0 := by decide +kernel

theorem box27686_2_gram504_run : box27686_2_gram503_left.bind (run row27686Orientation.signs 1 0x7032) = box27686_2_gram504_run0 :=
  box27686_2_gram504_run0_eq

def box27686_2_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram504_run0 0 0 1 7 (-62096059921958) false).map Grid.toRows)
def box27686_2_gram504_left : Option (Grid 12) := box27686_2_gram504_leftRows.map Grid.ofRows
theorem box27686_2_gram504_left_eq : splitChild? row27686Orientation.signs box27686_2_gram504_run0 0 0 1 7 (-62096059921958) false = box27686_2_gram504_left := by decide +kernel

def box27686_2_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram504_run0 0 0 1 7 (-62096059921958) true).map Grid.toRows)
def box27686_2_gram504_right : Option (Grid 12) := box27686_2_gram504_rightRows.map Grid.ofRows
theorem box27686_2_gram504_right_eq : splitChild? row27686Orientation.signs box27686_2_gram504_run0 0 0 1 7 (-62096059921958) true = box27686_2_gram504_right := by decide +kernel

theorem box27686_2_gram505_run : box27686_2_gram504_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram504_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram504_left

def box27686_2_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram504_left 0 0 1 10 (156926711306594) false).map Grid.toRows)
def box27686_2_gram505_left : Option (Grid 12) := box27686_2_gram505_leftRows.map Grid.ofRows
theorem box27686_2_gram505_left_eq : splitChild? row27686Orientation.signs box27686_2_gram504_left 0 0 1 10 (156926711306594) false = box27686_2_gram505_left := by decide +kernel

def box27686_2_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram504_left 0 0 1 10 (156926711306594) true).map Grid.toRows)
def box27686_2_gram505_right : Option (Grid 12) := box27686_2_gram505_rightRows.map Grid.ofRows
theorem box27686_2_gram505_right_eq : splitChild? row27686Orientation.signs box27686_2_gram504_left 0 0 1 10 (156926711306594) true = box27686_2_gram505_right := by decide +kernel

def box27686_2_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram505_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_2_gram506_run0 : Option (Grid 12) := box27686_2_gram506_run0Rows.map Grid.ofRows
theorem box27686_2_gram506_run0_eq : (box27686_2_gram505_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_2_gram506_run0 := by decide +kernel

theorem box27686_2_gram506_run : box27686_2_gram505_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_2_gram506_run0 :=
  box27686_2_gram506_run0_eq

def box27686_2_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram506_run0 0 0 3 7 (34518578818362) false).map Grid.toRows)
def box27686_2_gram506_left : Option (Grid 12) := box27686_2_gram506_leftRows.map Grid.ofRows
theorem box27686_2_gram506_left_eq : splitChild? row27686Orientation.signs box27686_2_gram506_run0 0 0 3 7 (34518578818362) false = box27686_2_gram506_left := by decide +kernel

def box27686_2_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram506_run0 0 0 3 7 (34518578818362) true).map Grid.toRows)
def box27686_2_gram506_right : Option (Grid 12) := box27686_2_gram506_rightRows.map Grid.ofRows
theorem box27686_2_gram506_right_eq : splitChild? row27686Orientation.signs box27686_2_gram506_run0 0 0 3 7 (34518578818362) true = box27686_2_gram506_right := by decide +kernel

def box27686_2_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram506_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_2_gram507_run0 : Option (Grid 12) := box27686_2_gram507_run0Rows.map Grid.ofRows
theorem box27686_2_gram507_run0_eq : (box27686_2_gram506_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_2_gram507_run0 := by decide +kernel

theorem box27686_2_gram507_run : box27686_2_gram506_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_2_gram507_run0 :=
  box27686_2_gram507_run0_eq

def box27686_2_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram507_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
def box27686_2_gram507_left : Option (Grid 12) := box27686_2_gram507_leftRows.map Grid.ofRows
theorem box27686_2_gram507_left_eq : splitChild? row27686Orientation.signs box27686_2_gram507_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram507_left := by decide +kernel

def box27686_2_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram507_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
def box27686_2_gram507_right : Option (Grid 12) := box27686_2_gram507_rightRows.map Grid.ofRows
theorem box27686_2_gram507_right_eq : splitChild? row27686Orientation.signs box27686_2_gram507_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram507_right := by decide +kernel

def box27686_2_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram505_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351))).map Grid.toRows)
def box27686_2_gram565_run0 : Option (Grid 12) := box27686_2_gram565_run0Rows.map Grid.ofRows
theorem box27686_2_gram565_run0_eq : (box27686_2_gram505_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351)) = box27686_2_gram565_run0 := by decide +kernel

theorem box27686_2_gram565_run : box27686_2_gram505_right.bind (run row27686Orientation.signs 5 0x437575a354a1a471a351) = box27686_2_gram565_run0 :=
  box27686_2_gram565_run0_eq

def box27686_2_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram565_run0 0 0 3 7 (34518578818362) false).map Grid.toRows)
def box27686_2_gram565_left : Option (Grid 12) := box27686_2_gram565_leftRows.map Grid.ofRows
theorem box27686_2_gram565_left_eq : splitChild? row27686Orientation.signs box27686_2_gram565_run0 0 0 3 7 (34518578818362) false = box27686_2_gram565_left := by decide +kernel

def box27686_2_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram565_run0 0 0 3 7 (34518578818362) true).map Grid.toRows)
def box27686_2_gram565_right : Option (Grid 12) := box27686_2_gram565_rightRows.map Grid.ofRows
theorem box27686_2_gram565_right_eq : splitChild? row27686Orientation.signs box27686_2_gram565_run0 0 0 3 7 (34518578818362) true = box27686_2_gram565_right := by decide +kernel

def box27686_2_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram504_right.bind (run row27686Orientation.signs 4 0x3270703232707031))).map Grid.toRows)
def box27686_2_gram600_run0 : Option (Grid 12) := box27686_2_gram600_run0Rows.map Grid.ofRows
theorem box27686_2_gram600_run0_eq : (box27686_2_gram504_right.bind (run row27686Orientation.signs 4 0x3270703232707031)) = box27686_2_gram600_run0 := by decide +kernel

theorem box27686_2_gram600_run : box27686_2_gram504_right.bind (run row27686Orientation.signs 4 0x3270703232707031) = box27686_2_gram600_run0 :=
  box27686_2_gram600_run0_eq

def box27686_2_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram600_run0 0 0 1 10 (156926711306594) false).map Grid.toRows)
def box27686_2_gram600_left : Option (Grid 12) := box27686_2_gram600_leftRows.map Grid.ofRows
theorem box27686_2_gram600_left_eq : splitChild? row27686Orientation.signs box27686_2_gram600_run0 0 0 1 10 (156926711306594) false = box27686_2_gram600_left := by decide +kernel

def box27686_2_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram600_run0 0 0 1 10 (156926711306594) true).map Grid.toRows)
def box27686_2_gram600_right : Option (Grid 12) := box27686_2_gram600_rightRows.map Grid.ofRows
theorem box27686_2_gram600_right_eq : splitChild? row27686Orientation.signs box27686_2_gram600_run0 0 0 1 10 (156926711306594) true = box27686_2_gram600_right := by decide +kernel

theorem box27686_2_gram601_run : box27686_2_gram600_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram600_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram600_left

def box27686_2_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram600_left 0 0 3 7 (34518578818362) false).map Grid.toRows)
def box27686_2_gram601_left : Option (Grid 12) := box27686_2_gram601_leftRows.map Grid.ofRows
theorem box27686_2_gram601_left_eq : splitChild? row27686Orientation.signs box27686_2_gram600_left 0 0 3 7 (34518578818362) false = box27686_2_gram601_left := by decide +kernel

def box27686_2_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram600_left 0 0 3 7 (34518578818362) true).map Grid.toRows)
def box27686_2_gram601_right : Option (Grid 12) := box27686_2_gram601_rightRows.map Grid.ofRows
theorem box27686_2_gram601_right_eq : splitChild? row27686Orientation.signs box27686_2_gram600_left 0 0 3 7 (34518578818362) true = box27686_2_gram601_right := by decide +kernel

theorem box27686_2_gram641_run : box27686_2_gram503_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram503_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram503_right

def box27686_2_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram503_right 0 0 1 7 (-62096059921958) false).map Grid.toRows)
def box27686_2_gram641_left : Option (Grid 12) := box27686_2_gram641_leftRows.map Grid.ofRows
theorem box27686_2_gram641_left_eq : splitChild? row27686Orientation.signs box27686_2_gram503_right 0 0 1 7 (-62096059921958) false = box27686_2_gram641_left := by decide +kernel

def box27686_2_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram503_right 0 0 1 7 (-62096059921958) true).map Grid.toRows)
def box27686_2_gram641_right : Option (Grid 12) := box27686_2_gram641_rightRows.map Grid.ofRows
theorem box27686_2_gram641_right_eq : splitChild? row27686Orientation.signs box27686_2_gram503_right 0 0 1 7 (-62096059921958) true = box27686_2_gram641_right := by decide +kernel

theorem box27686_2_gram642_run : box27686_2_gram641_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram641_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram641_left

def box27686_2_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram641_left 0 0 1 10 (156926711306594) false).map Grid.toRows)
def box27686_2_gram642_left : Option (Grid 12) := box27686_2_gram642_leftRows.map Grid.ofRows
theorem box27686_2_gram642_left_eq : splitChild? row27686Orientation.signs box27686_2_gram641_left 0 0 1 10 (156926711306594) false = box27686_2_gram642_left := by decide +kernel

def box27686_2_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram641_left 0 0 1 10 (156926711306594) true).map Grid.toRows)
def box27686_2_gram642_right : Option (Grid 12) := box27686_2_gram642_rightRows.map Grid.ofRows
theorem box27686_2_gram642_right_eq : splitChild? row27686Orientation.signs box27686_2_gram641_left 0 0 1 10 (156926711306594) true = box27686_2_gram642_right := by decide +kernel

def box27686_2_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram642_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_2_gram643_run0 : Option (Grid 12) := box27686_2_gram643_run0Rows.map Grid.ofRows
theorem box27686_2_gram643_run0_eq : (box27686_2_gram642_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_2_gram643_run0 := by decide +kernel

theorem box27686_2_gram643_run : box27686_2_gram642_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_2_gram643_run0 :=
  box27686_2_gram643_run0_eq

def box27686_2_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram643_run0 0 0 3 7 (83039566869948) false).map Grid.toRows)
def box27686_2_gram643_left : Option (Grid 12) := box27686_2_gram643_leftRows.map Grid.ofRows
theorem box27686_2_gram643_left_eq : splitChild? row27686Orientation.signs box27686_2_gram643_run0 0 0 3 7 (83039566869948) false = box27686_2_gram643_left := by decide +kernel

def box27686_2_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram643_run0 0 0 3 7 (83039566869948) true).map Grid.toRows)
def box27686_2_gram643_right : Option (Grid 12) := box27686_2_gram643_rightRows.map Grid.ofRows
theorem box27686_2_gram643_right_eq : splitChild? row27686Orientation.signs box27686_2_gram643_run0 0 0 3 7 (83039566869948) true = box27686_2_gram643_right := by decide +kernel

theorem box27686_2_gram701_run : box27686_2_gram641_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram641_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram641_right

def box27686_2_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram641_right 0 0 1 10 (156926711306594) false).map Grid.toRows)
def box27686_2_gram701_left : Option (Grid 12) := box27686_2_gram701_leftRows.map Grid.ofRows
theorem box27686_2_gram701_left_eq : splitChild? row27686Orientation.signs box27686_2_gram641_right 0 0 1 10 (156926711306594) false = box27686_2_gram701_left := by decide +kernel

def box27686_2_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram641_right 0 0 1 10 (156926711306594) true).map Grid.toRows)
def box27686_2_gram701_right : Option (Grid 12) := box27686_2_gram701_rightRows.map Grid.ofRows
theorem box27686_2_gram701_right_eq : splitChild? row27686Orientation.signs box27686_2_gram641_right 0 0 1 10 (156926711306594) true = box27686_2_gram701_right := by decide +kernel

def box27686_2_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram701_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
def box27686_2_gram702_run0 : Option (Grid 12) := box27686_2_gram702_run0Rows.map Grid.ofRows
theorem box27686_2_gram702_run0_eq : (box27686_2_gram701_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_2_gram702_run0 := by decide +kernel

theorem box27686_2_gram702_run : box27686_2_gram701_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_2_gram702_run0 :=
  box27686_2_gram702_run0_eq

def box27686_2_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram702_run0 0 0 3 7 (83039566869948) false).map Grid.toRows)
def box27686_2_gram702_left : Option (Grid 12) := box27686_2_gram702_leftRows.map Grid.ofRows
theorem box27686_2_gram702_left_eq : splitChild? row27686Orientation.signs box27686_2_gram702_run0 0 0 3 7 (83039566869948) false = box27686_2_gram702_left := by decide +kernel

def box27686_2_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram702_run0 0 0 3 7 (83039566869948) true).map Grid.toRows)
def box27686_2_gram702_right : Option (Grid 12) := box27686_2_gram702_rightRows.map Grid.ofRows
theorem box27686_2_gram702_right_eq : splitChild? row27686Orientation.signs box27686_2_gram702_run0 0 0 3 7 (83039566869948) true = box27686_2_gram702_right := by decide +kernel

theorem box27686_2_gram703_run : box27686_2_gram702_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram702_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram702_left

def box27686_2_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram702_left 0 0 1 7 (-38388397075799) false).map Grid.toRows)
def box27686_2_gram703_left : Option (Grid 12) := box27686_2_gram703_leftRows.map Grid.ofRows
theorem box27686_2_gram703_left_eq : splitChild? row27686Orientation.signs box27686_2_gram702_left 0 0 1 7 (-38388397075799) false = box27686_2_gram703_left := by decide +kernel

def box27686_2_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram702_left 0 0 1 7 (-38388397075799) true).map Grid.toRows)
def box27686_2_gram703_right : Option (Grid 12) := box27686_2_gram703_rightRows.map Grid.ofRows
theorem box27686_2_gram703_right_eq : splitChild? row27686Orientation.signs box27686_2_gram702_left 0 0 1 7 (-38388397075799) true = box27686_2_gram703_right := by decide +kernel

theorem box27686_2_gram730_run : box27686_2_gram702_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram702_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram702_right

def box27686_2_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram702_right 0 0 1 7 (-38388397075799) false).map Grid.toRows)
def box27686_2_gram730_left : Option (Grid 12) := box27686_2_gram730_leftRows.map Grid.ofRows
theorem box27686_2_gram730_left_eq : splitChild? row27686Orientation.signs box27686_2_gram702_right 0 0 1 7 (-38388397075799) false = box27686_2_gram730_left := by decide +kernel

def box27686_2_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram702_right 0 0 1 7 (-38388397075799) true).map Grid.toRows)
def box27686_2_gram730_right : Option (Grid 12) := box27686_2_gram730_rightRows.map Grid.ofRows
theorem box27686_2_gram730_right_eq : splitChild? row27686Orientation.signs box27686_2_gram702_right 0 0 1 7 (-38388397075799) true = box27686_2_gram730_right := by decide +kernel

theorem box27686_2_gram766_run : box27686_2_gram248_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram248_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram248_right

def box27686_2_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram248_right 0 0 1 10 (109511385614276) false).map Grid.toRows)
def box27686_2_gram766_left : Option (Grid 12) := box27686_2_gram766_leftRows.map Grid.ofRows
theorem box27686_2_gram766_left_eq : splitChild? row27686Orientation.signs box27686_2_gram248_right 0 0 1 10 (109511385614276) false = box27686_2_gram766_left := by decide +kernel

def box27686_2_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram248_right 0 0 1 10 (109511385614276) true).map Grid.toRows)
def box27686_2_gram766_right : Option (Grid 12) := box27686_2_gram766_rightRows.map Grid.ofRows
theorem box27686_2_gram766_right_eq : splitChild? row27686Orientation.signs box27686_2_gram248_right 0 0 1 10 (109511385614276) true = box27686_2_gram766_right := by decide +kernel

theorem box27686_2_gram767_run : box27686_2_gram766_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram766_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram766_left

def box27686_2_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram766_left 0 0 1 7 (-90398740051079) false).map Grid.toRows)
def box27686_2_gram767_left : Option (Grid 12) := box27686_2_gram767_leftRows.map Grid.ofRows
theorem box27686_2_gram767_left_eq : splitChild? row27686Orientation.signs box27686_2_gram766_left 0 0 1 7 (-90398740051079) false = box27686_2_gram767_left := by decide +kernel

def box27686_2_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram766_left 0 0 1 7 (-90398740051079) true).map Grid.toRows)
def box27686_2_gram767_right : Option (Grid 12) := box27686_2_gram767_rightRows.map Grid.ofRows
theorem box27686_2_gram767_right_eq : splitChild? row27686Orientation.signs box27686_2_gram766_left 0 0 1 7 (-90398740051079) true = box27686_2_gram767_right := by decide +kernel

theorem box27686_2_gram769_run : box27686_2_gram767_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram767_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram767_right

def box27686_2_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram767_right 0 0 3 7 (155821048947326) false).map Grid.toRows)
def box27686_2_gram769_left : Option (Grid 12) := box27686_2_gram769_leftRows.map Grid.ofRows
theorem box27686_2_gram769_left_eq : splitChild? row27686Orientation.signs box27686_2_gram767_right 0 0 3 7 (155821048947326) false = box27686_2_gram769_left := by decide +kernel

def box27686_2_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram767_right 0 0 3 7 (155821048947326) true).map Grid.toRows)
def box27686_2_gram769_right : Option (Grid 12) := box27686_2_gram769_rightRows.map Grid.ofRows
theorem box27686_2_gram769_right_eq : splitChild? row27686Orientation.signs box27686_2_gram767_right 0 0 3 7 (155821048947326) true = box27686_2_gram769_right := by decide +kernel

theorem box27686_2_gram770_run : box27686_2_gram769_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram769_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram769_left

def box27686_2_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram769_left 0 0 1 10 (62096059921958) false).map Grid.toRows)
def box27686_2_gram770_left : Option (Grid 12) := box27686_2_gram770_leftRows.map Grid.ofRows
theorem box27686_2_gram770_left_eq : splitChild? row27686Orientation.signs box27686_2_gram769_left 0 0 1 10 (62096059921958) false = box27686_2_gram770_left := by decide +kernel

def box27686_2_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram769_left 0 0 1 10 (62096059921958) true).map Grid.toRows)
def box27686_2_gram770_right : Option (Grid 12) := box27686_2_gram770_rightRows.map Grid.ofRows
theorem box27686_2_gram770_right_eq : splitChild? row27686Orientation.signs box27686_2_gram769_left 0 0 1 10 (62096059921958) true = box27686_2_gram770_right := by decide +kernel

theorem box27686_2_gram780_run : box27686_2_gram770_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram770_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram770_right

def box27686_2_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram770_right 0 0 1 7 (-52539737140360) false).map Grid.toRows)
def box27686_2_gram780_left : Option (Grid 12) := box27686_2_gram780_leftRows.map Grid.ofRows
theorem box27686_2_gram780_left_eq : splitChild? row27686Orientation.signs box27686_2_gram770_right 0 0 1 7 (-52539737140360) false = box27686_2_gram780_left := by decide +kernel

def box27686_2_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram770_right 0 0 1 7 (-52539737140360) true).map Grid.toRows)
def box27686_2_gram780_right : Option (Grid 12) := box27686_2_gram780_rightRows.map Grid.ofRows
theorem box27686_2_gram780_right_eq : splitChild? row27686Orientation.signs box27686_2_gram770_right 0 0 1 7 (-52539737140360) true = box27686_2_gram780_right := by decide +kernel

def box27686_2_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram780_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_2_gram786_run0 : Option (Grid 12) := box27686_2_gram786_run0Rows.map Grid.ofRows
theorem box27686_2_gram786_run0_eq : (box27686_2_gram780_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_2_gram786_run0 := by decide +kernel

theorem box27686_2_gram786_run : box27686_2_gram780_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_2_gram786_run0 :=
  box27686_2_gram786_run0_eq

def box27686_2_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram786_run0 0 0 3 7 (131560554921533) false).map Grid.toRows)
def box27686_2_gram786_left : Option (Grid 12) := box27686_2_gram786_leftRows.map Grid.ofRows
theorem box27686_2_gram786_left_eq : splitChild? row27686Orientation.signs box27686_2_gram786_run0 0 0 3 7 (131560554921533) false = box27686_2_gram786_left := by decide +kernel

def box27686_2_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram786_run0 0 0 3 7 (131560554921533) true).map Grid.toRows)
def box27686_2_gram786_right : Option (Grid 12) := box27686_2_gram786_rightRows.map Grid.ofRows
theorem box27686_2_gram786_right_eq : splitChild? row27686Orientation.signs box27686_2_gram786_run0 0 0 3 7 (131560554921533) true = box27686_2_gram786_right := by decide +kernel

theorem box27686_2_gram787_run : box27686_2_gram786_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram786_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram786_left

def box27686_2_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram786_left 0 0 1 10 (85803722768117) false).map Grid.toRows)
def box27686_2_gram787_left : Option (Grid 12) := box27686_2_gram787_leftRows.map Grid.ofRows
theorem box27686_2_gram787_left_eq : splitChild? row27686Orientation.signs box27686_2_gram786_left 0 0 1 10 (85803722768117) false = box27686_2_gram787_left := by decide +kernel

def box27686_2_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram786_left 0 0 1 10 (85803722768117) true).map Grid.toRows)
def box27686_2_gram787_right : Option (Grid 12) := box27686_2_gram787_rightRows.map Grid.ofRows
theorem box27686_2_gram787_right_eq : splitChild? row27686Orientation.signs box27686_2_gram786_left 0 0 1 10 (85803722768117) true = box27686_2_gram787_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
