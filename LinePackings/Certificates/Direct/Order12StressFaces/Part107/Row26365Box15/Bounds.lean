module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26365_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box26365_15_start : Option (Grid 12) := box26365_15_startRows.map Grid.ofRows
theorem box26365_15_start_eq : (some (angleStart row26365Pattern row26365Cuts (209329421742506, 209698857649439))) = box26365_15_start := by decide +kernel

def box26365_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_start.bind (run row26365Orientation.signs 15 0x3280964096a4a39454939043b3827382b0826081a2615261806185318460))).map Grid.toRows)
def box26365_15_gram0_run0 : Option (Grid 12) := box26365_15_gram0_run0Rows.map Grid.ofRows
theorem box26365_15_gram0_run0_eq : (box26365_15_start.bind (run row26365Orientation.signs 15 0x3280964096a4a39454939043b3827382b0826081a2615261806185318460)) = box26365_15_gram0_run0 := by decide +kernel

theorem box26365_15_gram0_run : box26365_15_start.bind (run row26365Orientation.signs 15 0x3280964096a4a39454939043b3827382b0826081a2615261806185318460) = box26365_15_gram0_run0 :=
  box26365_15_gram0_run0_eq

def box26365_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram0_run0 0 0 2 9 (-119787614801521) false).map Grid.toRows)
def box26365_15_gram0_left : Option (Grid 12) := box26365_15_gram0_leftRows.map Grid.ofRows
theorem box26365_15_gram0_left_eq : splitChild? row26365Orientation.signs box26365_15_gram0_run0 0 0 2 9 (-119787614801521) false = box26365_15_gram0_left := by decide +kernel

def box26365_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram0_run0 0 0 2 9 (-119787614801521) true).map Grid.toRows)
def box26365_15_gram0_right : Option (Grid 12) := box26365_15_gram0_rightRows.map Grid.ofRows
theorem box26365_15_gram0_right_eq : splitChild? row26365Orientation.signs box26365_15_gram0_run0 0 0 2 9 (-119787614801521) true = box26365_15_gram0_right := by decide +kernel

theorem box26365_15_gram1_run : box26365_15_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram0_left

def box26365_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram0_left 0 0 2 4 (-106239557762503) false).map Grid.toRows)
def box26365_15_gram1_left : Option (Grid 12) := box26365_15_gram1_leftRows.map Grid.ofRows
theorem box26365_15_gram1_left_eq : splitChild? row26365Orientation.signs box26365_15_gram0_left 0 0 2 4 (-106239557762503) false = box26365_15_gram1_left := by decide +kernel

def box26365_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram0_left 0 0 2 4 (-106239557762503) true).map Grid.toRows)
def box26365_15_gram1_right : Option (Grid 12) := box26365_15_gram1_rightRows.map Grid.ofRows
theorem box26365_15_gram1_right_eq : splitChild? row26365Orientation.signs box26365_15_gram0_left 0 0 2 4 (-106239557762503) true = box26365_15_gram1_right := by decide +kernel

def box26365_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram1_left.bind (run row26365Orientation.signs 4 0x8043843232402140))).map Grid.toRows)
def box26365_15_gram2_run0 : Option (Grid 12) := box26365_15_gram2_run0Rows.map Grid.ofRows
theorem box26365_15_gram2_run0_eq : (box26365_15_gram1_left.bind (run row26365Orientation.signs 4 0x8043843232402140)) = box26365_15_gram2_run0 := by decide +kernel

theorem box26365_15_gram2_run : box26365_15_gram1_left.bind (run row26365Orientation.signs 4 0x8043843232402140) = box26365_15_gram2_run0 :=
  box26365_15_gram2_run0_eq

def box26365_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram2_run0 0 0 2 9 (-164743236225480) false).map Grid.toRows)
def box26365_15_gram2_left : Option (Grid 12) := box26365_15_gram2_leftRows.map Grid.ofRows
theorem box26365_15_gram2_left_eq : splitChild? row26365Orientation.signs box26365_15_gram2_run0 0 0 2 9 (-164743236225480) false = box26365_15_gram2_left := by decide +kernel

def box26365_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram2_run0 0 0 2 9 (-164743236225480) true).map Grid.toRows)
def box26365_15_gram2_right : Option (Grid 12) := box26365_15_gram2_rightRows.map Grid.ofRows
theorem box26365_15_gram2_right_eq : splitChild? row26365Orientation.signs box26365_15_gram2_run0 0 0 2 9 (-164743236225480) true = box26365_15_gram2_right := by decide +kernel

theorem box26365_15_gram3_run : box26365_15_gram2_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram2_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram2_left

def box26365_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram2_left 0 0 2 4 (-135491390134217) false).map Grid.toRows)
def box26365_15_gram3_left : Option (Grid 12) := box26365_15_gram3_leftRows.map Grid.ofRows
theorem box26365_15_gram3_left_eq : splitChild? row26365Orientation.signs box26365_15_gram2_left 0 0 2 4 (-135491390134217) false = box26365_15_gram3_left := by decide +kernel

def box26365_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram2_left 0 0 2 4 (-135491390134217) true).map Grid.toRows)
def box26365_15_gram3_right : Option (Grid 12) := box26365_15_gram3_rightRows.map Grid.ofRows
theorem box26365_15_gram3_right_eq : splitChild? row26365Orientation.signs box26365_15_gram2_left 0 0 2 4 (-135491390134217) true = box26365_15_gram3_right := by decide +kernel

theorem box26365_15_gram5_run : box26365_15_gram3_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram3_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram3_right

def box26365_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram3_right 0 0 2 9 (-187221046937460) false).map Grid.toRows)
def box26365_15_gram5_left : Option (Grid 12) := box26365_15_gram5_leftRows.map Grid.ofRows
theorem box26365_15_gram5_left_eq : splitChild? row26365Orientation.signs box26365_15_gram3_right 0 0 2 9 (-187221046937460) false = box26365_15_gram5_left := by decide +kernel

def box26365_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram3_right 0 0 2 9 (-187221046937460) true).map Grid.toRows)
def box26365_15_gram5_right : Option (Grid 12) := box26365_15_gram5_rightRows.map Grid.ofRows
theorem box26365_15_gram5_right_eq : splitChild? row26365Orientation.signs box26365_15_gram3_right 0 0 2 9 (-187221046937460) true = box26365_15_gram5_right := by decide +kernel

theorem box26365_15_gram23_run : box26365_15_gram5_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram5_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram5_right

def box26365_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram5_right 0 0 2 4 (-120865473948360) false).map Grid.toRows)
def box26365_15_gram23_left : Option (Grid 12) := box26365_15_gram23_leftRows.map Grid.ofRows
theorem box26365_15_gram23_left_eq : splitChild? row26365Orientation.signs box26365_15_gram5_right 0 0 2 4 (-120865473948360) false = box26365_15_gram23_left := by decide +kernel

def box26365_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram5_right 0 0 2 4 (-120865473948360) true).map Grid.toRows)
def box26365_15_gram23_right : Option (Grid 12) := box26365_15_gram23_rightRows.map Grid.ofRows
theorem box26365_15_gram23_right_eq : splitChild? row26365Orientation.signs box26365_15_gram5_right 0 0 2 4 (-120865473948360) true = box26365_15_gram23_right := by decide +kernel

theorem box26365_15_gram58_run : box26365_15_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram2_right

def box26365_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram2_right 0 0 2 4 (-135491390134217) false).map Grid.toRows)
def box26365_15_gram58_left : Option (Grid 12) := box26365_15_gram58_leftRows.map Grid.ofRows
theorem box26365_15_gram58_left_eq : splitChild? row26365Orientation.signs box26365_15_gram2_right 0 0 2 4 (-135491390134217) false = box26365_15_gram58_left := by decide +kernel

def box26365_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram2_right 0 0 2 4 (-135491390134217) true).map Grid.toRows)
def box26365_15_gram58_right : Option (Grid 12) := box26365_15_gram58_rightRows.map Grid.ofRows
theorem box26365_15_gram58_right_eq : splitChild? row26365Orientation.signs box26365_15_gram2_right 0 0 2 4 (-135491390134217) true = box26365_15_gram58_right := by decide +kernel

theorem box26365_15_gram60_run : box26365_15_gram58_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram58_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram58_right

def box26365_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram58_right 0 0 2 9 (-142265425513501) false).map Grid.toRows)
def box26365_15_gram60_left : Option (Grid 12) := box26365_15_gram60_leftRows.map Grid.ofRows
theorem box26365_15_gram60_left_eq : splitChild? row26365Orientation.signs box26365_15_gram58_right 0 0 2 9 (-142265425513501) false = box26365_15_gram60_left := by decide +kernel

def box26365_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram58_right 0 0 2 9 (-142265425513501) true).map Grid.toRows)
def box26365_15_gram60_right : Option (Grid 12) := box26365_15_gram60_rightRows.map Grid.ofRows
theorem box26365_15_gram60_right_eq : splitChild? row26365Orientation.signs box26365_15_gram58_right 0 0 2 9 (-142265425513501) true = box26365_15_gram60_right := by decide +kernel

def box26365_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram60_left.bind (run row26365Orientation.signs 1 0xa297))).map Grid.toRows)
def box26365_15_gram61_run0 : Option (Grid 12) := box26365_15_gram61_run0Rows.map Grid.ofRows
theorem box26365_15_gram61_run0_eq : (box26365_15_gram60_left.bind (run row26365Orientation.signs 1 0xa297)) = box26365_15_gram61_run0 := by decide +kernel

theorem box26365_15_gram61_run : box26365_15_gram60_left.bind (run row26365Orientation.signs 1 0xa297) = box26365_15_gram61_run0 :=
  box26365_15_gram61_run0_eq

def box26365_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram61_run0 0 0 2 4 (-120865473948360) false).map Grid.toRows)
def box26365_15_gram61_left : Option (Grid 12) := box26365_15_gram61_leftRows.map Grid.ofRows
theorem box26365_15_gram61_left_eq : splitChild? row26365Orientation.signs box26365_15_gram61_run0 0 0 2 4 (-120865473948360) false = box26365_15_gram61_left := by decide +kernel

def box26365_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram61_run0 0 0 2 4 (-120865473948360) true).map Grid.toRows)
def box26365_15_gram61_right : Option (Grid 12) := box26365_15_gram61_rightRows.map Grid.ofRows
theorem box26365_15_gram61_right_eq : splitChild? row26365Orientation.signs box26365_15_gram61_run0 0 0 2 4 (-120865473948360) true = box26365_15_gram61_right := by decide +kernel

theorem box26365_15_gram77_run : box26365_15_gram61_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram61_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram61_right

def box26365_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram61_right 0 0 2 9 (-153504330869491) false).map Grid.toRows)
def box26365_15_gram77_left : Option (Grid 12) := box26365_15_gram77_leftRows.map Grid.ofRows
theorem box26365_15_gram77_left_eq : splitChild? row26365Orientation.signs box26365_15_gram61_right 0 0 2 9 (-153504330869491) false = box26365_15_gram77_left := by decide +kernel

def box26365_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram61_right 0 0 2 9 (-153504330869491) true).map Grid.toRows)
def box26365_15_gram77_right : Option (Grid 12) := box26365_15_gram77_rightRows.map Grid.ofRows
theorem box26365_15_gram77_right_eq : splitChild? row26365Orientation.signs box26365_15_gram61_right 0 0 2 9 (-153504330869491) true = box26365_15_gram77_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
