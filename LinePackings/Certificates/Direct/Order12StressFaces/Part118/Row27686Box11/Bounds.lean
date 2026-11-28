module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (205819780626643, 206004498580110)))).map Grid.toRows)
def box27686_11_start : Option (Grid 12) := box27686_11_startRows.map Grid.ofRows
theorem box27686_11_start_eq : (some (angleStart row27686Pattern row27686Cuts (205819780626643, 206004498580110))) = box27686_11_start := by decide +kernel

def box27686_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_start.bind (run row27686Orientation.signs 5 0x32102130321043909140))).map Grid.toRows)
def box27686_11_gram0_run0 : Option (Grid 12) := box27686_11_gram0_run0Rows.map Grid.ofRows
theorem box27686_11_gram0_run0_eq : (box27686_11_start.bind (run row27686Orientation.signs 5 0x32102130321043909140)) = box27686_11_gram0_run0 := by decide +kernel

theorem box27686_11_gram0_run : box27686_11_start.bind (run row27686Orientation.signs 5 0x32102130321043909140) = box27686_11_gram0_run0 :=
  box27686_11_gram0_run0_eq

def box27686_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram0_run0 0 0 3 7 (13879577068540) false).map Grid.toRows)
def box27686_11_gram0_left : Option (Grid 12) := box27686_11_gram0_leftRows.map Grid.ofRows
theorem box27686_11_gram0_left_eq : splitChild? row27686Orientation.signs box27686_11_gram0_run0 0 0 3 7 (13879577068540) false = box27686_11_gram0_left := by decide +kernel

def box27686_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram0_run0 0 0 3 7 (13879577068540) true).map Grid.toRows)
def box27686_11_gram0_right : Option (Grid 12) := box27686_11_gram0_rightRows.map Grid.ofRows
theorem box27686_11_gram0_right_eq : splitChild? row27686Orientation.signs box27686_11_gram0_run0 0 0 3 7 (13879577068540) true = box27686_11_gram0_right := by decide +kernel

theorem box27686_11_gram1_run : box27686_11_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram0_left

def box27686_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram0_left 0 0 3 7 (-82182883687245) false).map Grid.toRows)
def box27686_11_gram1_left : Option (Grid 12) := box27686_11_gram1_leftRows.map Grid.ofRows
theorem box27686_11_gram1_left_eq : splitChild? row27686Orientation.signs box27686_11_gram0_left 0 0 3 7 (-82182883687245) false = box27686_11_gram1_left := by decide +kernel

def box27686_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram0_left 0 0 3 7 (-82182883687245) true).map Grid.toRows)
def box27686_11_gram1_right : Option (Grid 12) := box27686_11_gram1_rightRows.map Grid.ofRows
theorem box27686_11_gram1_right_eq : splitChild? row27686Orientation.signs box27686_11_gram0_left 0 0 3 7 (-82182883687245) true = box27686_11_gram1_right := by decide +kernel

theorem box27686_11_gram21_run : box27686_11_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1_right

def box27686_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1_right 0 0 1 7 (-112764043649813) false).map Grid.toRows)
def box27686_11_gram21_left : Option (Grid 12) := box27686_11_gram21_leftRows.map Grid.ofRows
theorem box27686_11_gram21_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1_right 0 0 1 7 (-112764043649813) false = box27686_11_gram21_left := by decide +kernel

def box27686_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1_right 0 0 1 7 (-112764043649813) true).map Grid.toRows)
def box27686_11_gram21_right : Option (Grid 12) := box27686_11_gram21_rightRows.map Grid.ofRows
theorem box27686_11_gram21_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1_right 0 0 1 7 (-112764043649813) true = box27686_11_gram21_right := by decide +kernel

def box27686_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_11_gram22_run0 : Option (Grid 12) := box27686_11_gram22_run0Rows.map Grid.ofRows
theorem box27686_11_gram22_run0_eq : (box27686_11_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_11_gram22_run0 := by decide +kernel

theorem box27686_11_gram22_run : box27686_11_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_11_gram22_run0 :=
  box27686_11_gram22_run0_eq

def box27686_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram22_run0 0 0 1 10 (112764043649813) false).map Grid.toRows)
def box27686_11_gram22_left : Option (Grid 12) := box27686_11_gram22_leftRows.map Grid.ofRows
theorem box27686_11_gram22_left_eq : splitChild? row27686Orientation.signs box27686_11_gram22_run0 0 0 1 10 (112764043649813) false = box27686_11_gram22_left := by decide +kernel

def box27686_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram22_run0 0 0 1 10 (112764043649813) true).map Grid.toRows)
def box27686_11_gram22_right : Option (Grid 12) := box27686_11_gram22_rightRows.map Grid.ofRows
theorem box27686_11_gram22_right_eq : splitChild? row27686Orientation.signs box27686_11_gram22_run0 0 0 1 10 (112764043649813) true = box27686_11_gram22_right := by decide +kernel

theorem box27686_11_gram90_run : box27686_11_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram22_right

def box27686_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram22_right 0 0 3 7 (-34151653309353) false).map Grid.toRows)
def box27686_11_gram90_left : Option (Grid 12) := box27686_11_gram90_leftRows.map Grid.ofRows
theorem box27686_11_gram90_left_eq : splitChild? row27686Orientation.signs box27686_11_gram22_right 0 0 3 7 (-34151653309353) false = box27686_11_gram90_left := by decide +kernel

def box27686_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram22_right 0 0 3 7 (-34151653309353) true).map Grid.toRows)
def box27686_11_gram90_right : Option (Grid 12) := box27686_11_gram90_rightRows.map Grid.ofRows
theorem box27686_11_gram90_right_eq : splitChild? row27686Orientation.signs box27686_11_gram22_right 0 0 3 7 (-34151653309353) true = box27686_11_gram90_right := by decide +kernel

theorem box27686_11_gram112_run : box27686_11_gram90_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram90_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram90_right

def box27686_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram90_right 0 0 1 7 (-159384271114962) false).map Grid.toRows)
def box27686_11_gram112_left : Option (Grid 12) := box27686_11_gram112_leftRows.map Grid.ofRows
theorem box27686_11_gram112_left_eq : splitChild? row27686Orientation.signs box27686_11_gram90_right 0 0 1 7 (-159384271114962) false = box27686_11_gram112_left := by decide +kernel

def box27686_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram90_right 0 0 1 7 (-159384271114962) true).map Grid.toRows)
def box27686_11_gram112_right : Option (Grid 12) := box27686_11_gram112_rightRows.map Grid.ofRows
theorem box27686_11_gram112_right_eq : splitChild? row27686Orientation.signs box27686_11_gram90_right 0 0 1 7 (-159384271114962) true = box27686_11_gram112_right := by decide +kernel

theorem box27686_11_gram128_run : box27686_11_gram112_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram112_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram112_right

def box27686_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram112_right 0 0 1 10 (159384271114961) false).map Grid.toRows)
def box27686_11_gram128_left : Option (Grid 12) := box27686_11_gram128_leftRows.map Grid.ofRows
theorem box27686_11_gram128_left_eq : splitChild? row27686Orientation.signs box27686_11_gram112_right 0 0 1 10 (159384271114961) false = box27686_11_gram128_left := by decide +kernel

def box27686_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram112_right 0 0 1 10 (159384271114961) true).map Grid.toRows)
def box27686_11_gram128_right : Option (Grid 12) := box27686_11_gram128_rightRows.map Grid.ofRows
theorem box27686_11_gram128_right_eq : splitChild? row27686Orientation.signs box27686_11_gram112_right 0 0 1 10 (159384271114961) true = box27686_11_gram128_right := by decide +kernel

def box27686_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram128_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_11_gram129_run0 : Option (Grid 12) := box27686_11_gram129_run0Rows.map Grid.ofRows
theorem box27686_11_gram129_run0_eq : (box27686_11_gram128_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_11_gram129_run0 := by decide +kernel

theorem box27686_11_gram129_run : box27686_11_gram128_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_11_gram129_run0 :=
  box27686_11_gram129_run0_eq

def box27686_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram129_run0 0 0 3 7 (-10136038120407) false).map Grid.toRows)
def box27686_11_gram129_left : Option (Grid 12) := box27686_11_gram129_leftRows.map Grid.ofRows
theorem box27686_11_gram129_left_eq : splitChild? row27686Orientation.signs box27686_11_gram129_run0 0 0 3 7 (-10136038120407) false = box27686_11_gram129_left := by decide +kernel

def box27686_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram129_run0 0 0 3 7 (-10136038120407) true).map Grid.toRows)
def box27686_11_gram129_right : Option (Grid 12) := box27686_11_gram129_rightRows.map Grid.ofRows
theorem box27686_11_gram129_right_eq : splitChild? row27686Orientation.signs box27686_11_gram129_run0 0 0 3 7 (-10136038120407) true = box27686_11_gram129_right := by decide +kernel

theorem box27686_11_gram197_run : box27686_11_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram21_right

def box27686_11_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram21_right 0 0 1 10 (112764043649813) false).map Grid.toRows)
def box27686_11_gram197_left : Option (Grid 12) := box27686_11_gram197_leftRows.map Grid.ofRows
theorem box27686_11_gram197_left_eq : splitChild? row27686Orientation.signs box27686_11_gram21_right 0 0 1 10 (112764043649813) false = box27686_11_gram197_left := by decide +kernel

def box27686_11_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram21_right 0 0 1 10 (112764043649813) true).map Grid.toRows)
def box27686_11_gram197_right : Option (Grid 12) := box27686_11_gram197_rightRows.map Grid.ofRows
theorem box27686_11_gram197_right_eq : splitChild? row27686Orientation.signs box27686_11_gram21_right 0 0 1 10 (112764043649813) true = box27686_11_gram197_right := by decide +kernel

theorem box27686_11_gram198_run : box27686_11_gram197_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram197_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram197_left

def box27686_11_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram197_left 0 0 3 7 (-34151653309353) false).map Grid.toRows)
def box27686_11_gram198_left : Option (Grid 12) := box27686_11_gram198_leftRows.map Grid.ofRows
theorem box27686_11_gram198_left_eq : splitChild? row27686Orientation.signs box27686_11_gram197_left 0 0 3 7 (-34151653309353) false = box27686_11_gram198_left := by decide +kernel

def box27686_11_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram197_left 0 0 3 7 (-34151653309353) true).map Grid.toRows)
def box27686_11_gram198_right : Option (Grid 12) := box27686_11_gram198_rightRows.map Grid.ofRows
theorem box27686_11_gram198_right_eq : splitChild? row27686Orientation.signs box27686_11_gram197_left 0 0 3 7 (-34151653309353) true = box27686_11_gram198_right := by decide +kernel

def box27686_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram198_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_11_gram224_run0 : Option (Grid 12) := box27686_11_gram224_run0Rows.map Grid.ofRows
theorem box27686_11_gram224_run0_eq : (box27686_11_gram198_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_11_gram224_run0 := by decide +kernel

theorem box27686_11_gram224_run : box27686_11_gram198_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_11_gram224_run0 :=
  box27686_11_gram224_run0_eq

def box27686_11_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram224_run0 0 0 1 7 (-66143816184665) false).map Grid.toRows)
def box27686_11_gram224_left : Option (Grid 12) := box27686_11_gram224_leftRows.map Grid.ofRows
theorem box27686_11_gram224_left_eq : splitChild? row27686Orientation.signs box27686_11_gram224_run0 0 0 1 7 (-66143816184665) false = box27686_11_gram224_left := by decide +kernel

def box27686_11_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram224_run0 0 0 1 7 (-66143816184665) true).map Grid.toRows)
def box27686_11_gram224_right : Option (Grid 12) := box27686_11_gram224_rightRows.map Grid.ofRows
theorem box27686_11_gram224_right_eq : splitChild? row27686Orientation.signs box27686_11_gram224_run0 0 0 1 7 (-66143816184665) true = box27686_11_gram224_right := by decide +kernel

theorem box27686_11_gram267_run : box27686_11_gram197_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram197_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram197_right

def box27686_11_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram197_right 0 0 3 7 (-34151653309353) false).map Grid.toRows)
def box27686_11_gram267_left : Option (Grid 12) := box27686_11_gram267_leftRows.map Grid.ofRows
theorem box27686_11_gram267_left_eq : splitChild? row27686Orientation.signs box27686_11_gram197_right 0 0 3 7 (-34151653309353) false = box27686_11_gram267_left := by decide +kernel

def box27686_11_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram197_right 0 0 3 7 (-34151653309353) true).map Grid.toRows)
def box27686_11_gram267_right : Option (Grid 12) := box27686_11_gram267_rightRows.map Grid.ofRows
theorem box27686_11_gram267_right_eq : splitChild? row27686Orientation.signs box27686_11_gram197_right 0 0 3 7 (-34151653309353) true = box27686_11_gram267_right := by decide +kernel

def box27686_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram267_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_11_gram281_run0 : Option (Grid 12) := box27686_11_gram281_run0Rows.map Grid.ofRows
theorem box27686_11_gram281_run0_eq : (box27686_11_gram267_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_11_gram281_run0 := by decide +kernel

theorem box27686_11_gram281_run : box27686_11_gram267_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_11_gram281_run0 :=
  box27686_11_gram281_run0_eq

def box27686_11_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram281_run0 0 0 1 7 (-66143816184665) false).map Grid.toRows)
def box27686_11_gram281_left : Option (Grid 12) := box27686_11_gram281_leftRows.map Grid.ofRows
theorem box27686_11_gram281_left_eq : splitChild? row27686Orientation.signs box27686_11_gram281_run0 0 0 1 7 (-66143816184665) false = box27686_11_gram281_left := by decide +kernel

def box27686_11_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram281_run0 0 0 1 7 (-66143816184665) true).map Grid.toRows)
def box27686_11_gram281_right : Option (Grid 12) := box27686_11_gram281_rightRows.map Grid.ofRows
theorem box27686_11_gram281_right_eq : splitChild? row27686Orientation.signs box27686_11_gram281_run0 0 0 1 7 (-66143816184665) true = box27686_11_gram281_right := by decide +kernel

theorem box27686_11_gram282_run : box27686_11_gram281_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram281_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram281_left

def box27686_11_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram281_left 0 0 1 10 (159384271114961) false).map Grid.toRows)
def box27686_11_gram282_left : Option (Grid 12) := box27686_11_gram282_leftRows.map Grid.ofRows
theorem box27686_11_gram282_left_eq : splitChild? row27686Orientation.signs box27686_11_gram281_left 0 0 1 10 (159384271114961) false = box27686_11_gram282_left := by decide +kernel

def box27686_11_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram281_left 0 0 1 10 (159384271114961) true).map Grid.toRows)
def box27686_11_gram282_right : Option (Grid 12) := box27686_11_gram282_rightRows.map Grid.ofRows
theorem box27686_11_gram282_right_eq : splitChild? row27686Orientation.signs box27686_11_gram281_left 0 0 1 10 (159384271114961) true = box27686_11_gram282_right := by decide +kernel

def box27686_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram282_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_11_gram283_run0 : Option (Grid 12) := box27686_11_gram283_run0Rows.map Grid.ofRows
theorem box27686_11_gram283_run0_eq : (box27686_11_gram282_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_11_gram283_run0 := by decide +kernel

theorem box27686_11_gram283_run : box27686_11_gram282_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_11_gram283_run0 :=
  box27686_11_gram283_run0_eq

def box27686_11_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram283_run0 0 0 3 7 (-10136038120407) false).map Grid.toRows)
def box27686_11_gram283_left : Option (Grid 12) := box27686_11_gram283_leftRows.map Grid.ofRows
theorem box27686_11_gram283_left_eq : splitChild? row27686Orientation.signs box27686_11_gram283_run0 0 0 3 7 (-10136038120407) false = box27686_11_gram283_left := by decide +kernel

def box27686_11_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram283_run0 0 0 3 7 (-10136038120407) true).map Grid.toRows)
def box27686_11_gram283_right : Option (Grid 12) := box27686_11_gram283_rightRows.map Grid.ofRows
theorem box27686_11_gram283_right_eq : splitChild? row27686Orientation.signs box27686_11_gram283_run0 0 0 3 7 (-10136038120407) true = box27686_11_gram283_right := by decide +kernel

def box27686_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram283_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_11_gram284_run0 : Option (Grid 12) := box27686_11_gram284_run0Rows.map Grid.ofRows
theorem box27686_11_gram284_run0_eq : (box27686_11_gram283_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_11_gram284_run0 := by decide +kernel

theorem box27686_11_gram284_run : box27686_11_gram283_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_11_gram284_run0 :=
  box27686_11_gram284_run0_eq

def box27686_11_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram284_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
def box27686_11_gram284_left : Option (Grid 12) := box27686_11_gram284_leftRows.map Grid.ofRows
theorem box27686_11_gram284_left_eq : splitChild? row27686Orientation.signs box27686_11_gram284_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram284_left := by decide +kernel

def box27686_11_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram284_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
def box27686_11_gram284_right : Option (Grid 12) := box27686_11_gram284_rightRows.map Grid.ofRows
theorem box27686_11_gram284_right_eq : splitChild? row27686Orientation.signs box27686_11_gram284_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram284_right := by decide +kernel

theorem box27686_11_gram315_run : box27686_11_gram283_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram283_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram283_right

def box27686_11_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram283_right 0 0 1 7 (-89453929917239) false).map Grid.toRows)
def box27686_11_gram315_left : Option (Grid 12) := box27686_11_gram315_leftRows.map Grid.ofRows
theorem box27686_11_gram315_left_eq : splitChild? row27686Orientation.signs box27686_11_gram283_right 0 0 1 7 (-89453929917239) false = box27686_11_gram315_left := by decide +kernel

def box27686_11_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram283_right 0 0 1 7 (-89453929917239) true).map Grid.toRows)
def box27686_11_gram315_right : Option (Grid 12) := box27686_11_gram315_rightRows.map Grid.ofRows
theorem box27686_11_gram315_right_eq : splitChild? row27686Orientation.signs box27686_11_gram283_right 0 0 1 7 (-89453929917239) true = box27686_11_gram315_right := by decide +kernel

def box27686_11_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram315_right.bind (run row27686Orientation.signs 5 0x95413270a47154717031))).map Grid.toRows)
def box27686_11_gram341_run0 : Option (Grid 12) := box27686_11_gram341_run0Rows.map Grid.ofRows
theorem box27686_11_gram341_run0_eq : (box27686_11_gram315_right.bind (run row27686Orientation.signs 5 0x95413270a47154717031)) = box27686_11_gram341_run0 := by decide +kernel

theorem box27686_11_gram341_run : box27686_11_gram315_right.bind (run row27686Orientation.signs 5 0x95413270a47154717031) = box27686_11_gram341_run0 :=
  box27686_11_gram341_run0_eq

def box27686_11_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram341_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
def box27686_11_gram341_left : Option (Grid 12) := box27686_11_gram341_leftRows.map Grid.ofRows
theorem box27686_11_gram341_left_eq : splitChild? row27686Orientation.signs box27686_11_gram341_run0 0 0 1 10 (136074157382387) false = box27686_11_gram341_left := by decide +kernel

def box27686_11_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram341_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
def box27686_11_gram341_right : Option (Grid 12) := box27686_11_gram341_rightRows.map Grid.ofRows
theorem box27686_11_gram341_right_eq : splitChild? row27686Orientation.signs box27686_11_gram341_run0 0 0 1 10 (136074157382387) true = box27686_11_gram341_right := by decide +kernel

def box27686_11_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram282_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_11_gram366_run0 : Option (Grid 12) := box27686_11_gram366_run0Rows.map Grid.ofRows
theorem box27686_11_gram366_run0_eq : (box27686_11_gram282_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_11_gram366_run0 := by decide +kernel

theorem box27686_11_gram366_run : box27686_11_gram282_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_11_gram366_run0 :=
  box27686_11_gram366_run0_eq

def box27686_11_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram366_run0 0 0 3 7 (-10136038120407) false).map Grid.toRows)
def box27686_11_gram366_left : Option (Grid 12) := box27686_11_gram366_leftRows.map Grid.ofRows
theorem box27686_11_gram366_left_eq : splitChild? row27686Orientation.signs box27686_11_gram366_run0 0 0 3 7 (-10136038120407) false = box27686_11_gram366_left := by decide +kernel

def box27686_11_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram366_run0 0 0 3 7 (-10136038120407) true).map Grid.toRows)
def box27686_11_gram366_right : Option (Grid 12) := box27686_11_gram366_rightRows.map Grid.ofRows
theorem box27686_11_gram366_right_eq : splitChild? row27686Orientation.signs box27686_11_gram366_run0 0 0 3 7 (-10136038120407) true = box27686_11_gram366_right := by decide +kernel

theorem box27686_11_gram410_run : box27686_11_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram0_right

def box27686_11_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram0_right 0 0 3 7 (109942037824325) false).map Grid.toRows)
def box27686_11_gram410_left : Option (Grid 12) := box27686_11_gram410_leftRows.map Grid.ofRows
theorem box27686_11_gram410_left_eq : splitChild? row27686Orientation.signs box27686_11_gram0_right 0 0 3 7 (109942037824325) false = box27686_11_gram410_left := by decide +kernel

def box27686_11_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram0_right 0 0 3 7 (109942037824325) true).map Grid.toRows)
def box27686_11_gram410_right : Option (Grid 12) := box27686_11_gram410_rightRows.map Grid.ofRows
theorem box27686_11_gram410_right_eq : splitChild? row27686Orientation.signs box27686_11_gram0_right 0 0 3 7 (109942037824325) true = box27686_11_gram410_right := by decide +kernel

theorem box27686_11_gram411_run : box27686_11_gram410_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram410_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram410_left

def box27686_11_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram410_left 0 0 1 7 (-112764043649813) false).map Grid.toRows)
def box27686_11_gram411_left : Option (Grid 12) := box27686_11_gram411_leftRows.map Grid.ofRows
theorem box27686_11_gram411_left_eq : splitChild? row27686Orientation.signs box27686_11_gram410_left 0 0 1 7 (-112764043649813) false = box27686_11_gram411_left := by decide +kernel

def box27686_11_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram410_left 0 0 1 7 (-112764043649813) true).map Grid.toRows)
def box27686_11_gram411_right : Option (Grid 12) := box27686_11_gram411_rightRows.map Grid.ofRows
theorem box27686_11_gram411_right_eq : splitChild? row27686Orientation.signs box27686_11_gram410_left 0 0 1 7 (-112764043649813) true = box27686_11_gram411_right := by decide +kernel

def box27686_11_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram411_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_11_gram412_run0 : Option (Grid 12) := box27686_11_gram412_run0Rows.map Grid.ofRows
theorem box27686_11_gram412_run0_eq : (box27686_11_gram411_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_11_gram412_run0 := by decide +kernel

theorem box27686_11_gram412_run : box27686_11_gram411_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_11_gram412_run0 :=
  box27686_11_gram412_run0_eq

def box27686_11_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram412_run0 0 0 1 10 (112764043649813) false).map Grid.toRows)
def box27686_11_gram412_left : Option (Grid 12) := box27686_11_gram412_leftRows.map Grid.ofRows
theorem box27686_11_gram412_left_eq : splitChild? row27686Orientation.signs box27686_11_gram412_run0 0 0 1 10 (112764043649813) false = box27686_11_gram412_left := by decide +kernel

def box27686_11_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram412_run0 0 0 1 10 (112764043649813) true).map Grid.toRows)
def box27686_11_gram412_right : Option (Grid 12) := box27686_11_gram412_rightRows.map Grid.ofRows
theorem box27686_11_gram412_right_eq : splitChild? row27686Orientation.signs box27686_11_gram412_run0 0 0 1 10 (112764043649813) true = box27686_11_gram412_right := by decide +kernel

theorem box27686_11_gram493_run : box27686_11_gram411_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram411_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram411_right

def box27686_11_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram411_right 0 0 1 10 (112764043649813) false).map Grid.toRows)
def box27686_11_gram493_left : Option (Grid 12) := box27686_11_gram493_leftRows.map Grid.ofRows
theorem box27686_11_gram493_left_eq : splitChild? row27686Orientation.signs box27686_11_gram411_right 0 0 1 10 (112764043649813) false = box27686_11_gram493_left := by decide +kernel

def box27686_11_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram411_right 0 0 1 10 (112764043649813) true).map Grid.toRows)
def box27686_11_gram493_right : Option (Grid 12) := box27686_11_gram493_rightRows.map Grid.ofRows
theorem box27686_11_gram493_right_eq : splitChild? row27686Orientation.signs box27686_11_gram411_right 0 0 1 10 (112764043649813) true = box27686_11_gram493_right := by decide +kernel

theorem box27686_11_gram494_run : box27686_11_gram493_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram493_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram493_left

def box27686_11_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram493_left 0 0 3 7 (61910807446432) false).map Grid.toRows)
def box27686_11_gram494_left : Option (Grid 12) := box27686_11_gram494_leftRows.map Grid.ofRows
theorem box27686_11_gram494_left_eq : splitChild? row27686Orientation.signs box27686_11_gram493_left 0 0 3 7 (61910807446432) false = box27686_11_gram494_left := by decide +kernel

def box27686_11_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram493_left 0 0 3 7 (61910807446432) true).map Grid.toRows)
def box27686_11_gram494_right : Option (Grid 12) := box27686_11_gram494_rightRows.map Grid.ofRows
theorem box27686_11_gram494_right_eq : splitChild? row27686Orientation.signs box27686_11_gram493_left 0 0 3 7 (61910807446432) true = box27686_11_gram494_right := by decide +kernel

theorem box27686_11_gram495_run : box27686_11_gram494_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram494_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram494_left

def box27686_11_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram494_left 0 0 1 7 (-66143816184665) false).map Grid.toRows)
def box27686_11_gram495_left : Option (Grid 12) := box27686_11_gram495_leftRows.map Grid.ofRows
theorem box27686_11_gram495_left_eq : splitChild? row27686Orientation.signs box27686_11_gram494_left 0 0 1 7 (-66143816184665) false = box27686_11_gram495_left := by decide +kernel

def box27686_11_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram494_left 0 0 1 7 (-66143816184665) true).map Grid.toRows)
def box27686_11_gram495_right : Option (Grid 12) := box27686_11_gram495_rightRows.map Grid.ofRows
theorem box27686_11_gram495_right_eq : splitChild? row27686Orientation.signs box27686_11_gram494_left 0 0 1 7 (-66143816184665) true = box27686_11_gram495_right := by decide +kernel

theorem box27686_11_gram533_run : box27686_11_gram495_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram495_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram495_right

def box27686_11_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram495_right 0 0 1 10 (66143816184664) false).map Grid.toRows)
def box27686_11_gram533_left : Option (Grid 12) := box27686_11_gram533_leftRows.map Grid.ofRows
theorem box27686_11_gram533_left_eq : splitChild? row27686Orientation.signs box27686_11_gram495_right 0 0 1 10 (66143816184664) false = box27686_11_gram533_left := by decide +kernel

def box27686_11_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram495_right 0 0 1 10 (66143816184664) true).map Grid.toRows)
def box27686_11_gram533_right : Option (Grid 12) := box27686_11_gram533_rightRows.map Grid.ofRows
theorem box27686_11_gram533_right_eq : splitChild? row27686Orientation.signs box27686_11_gram495_right 0 0 1 10 (66143816184664) true = box27686_11_gram533_right := by decide +kernel

theorem box27686_11_gram549_run : box27686_11_gram533_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram533_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram533_right

def box27686_11_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram533_right 0 0 3 7 (37895192257486) false).map Grid.toRows)
def box27686_11_gram549_left : Option (Grid 12) := box27686_11_gram549_leftRows.map Grid.ofRows
theorem box27686_11_gram549_left_eq : splitChild? row27686Orientation.signs box27686_11_gram533_right 0 0 3 7 (37895192257486) false = box27686_11_gram549_left := by decide +kernel

def box27686_11_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram533_right 0 0 3 7 (37895192257486) true).map Grid.toRows)
def box27686_11_gram549_right : Option (Grid 12) := box27686_11_gram549_rightRows.map Grid.ofRows
theorem box27686_11_gram549_right_eq : splitChild? row27686Orientation.signs box27686_11_gram533_right 0 0 3 7 (37895192257486) true = box27686_11_gram549_right := by decide +kernel

theorem box27686_11_gram584_run : box27686_11_gram494_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram494_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram494_right

def box27686_11_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram494_right 0 0 1 7 (-66143816184665) false).map Grid.toRows)
def box27686_11_gram584_left : Option (Grid 12) := box27686_11_gram584_leftRows.map Grid.ofRows
theorem box27686_11_gram584_left_eq : splitChild? row27686Orientation.signs box27686_11_gram494_right 0 0 1 7 (-66143816184665) false = box27686_11_gram584_left := by decide +kernel

def box27686_11_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram494_right 0 0 1 7 (-66143816184665) true).map Grid.toRows)
def box27686_11_gram584_right : Option (Grid 12) := box27686_11_gram584_rightRows.map Grid.ofRows
theorem box27686_11_gram584_right_eq : splitChild? row27686Orientation.signs box27686_11_gram494_right 0 0 1 7 (-66143816184665) true = box27686_11_gram584_right := by decide +kernel

theorem box27686_11_gram630_run : box27686_11_gram584_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram584_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram584_right

def box27686_11_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram584_right 0 0 1 10 (66143816184664) false).map Grid.toRows)
def box27686_11_gram630_left : Option (Grid 12) := box27686_11_gram630_leftRows.map Grid.ofRows
theorem box27686_11_gram630_left_eq : splitChild? row27686Orientation.signs box27686_11_gram584_right 0 0 1 10 (66143816184664) false = box27686_11_gram630_left := by decide +kernel

def box27686_11_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram584_right 0 0 1 10 (66143816184664) true).map Grid.toRows)
def box27686_11_gram630_right : Option (Grid 12) := box27686_11_gram630_rightRows.map Grid.ofRows
theorem box27686_11_gram630_right_eq : splitChild? row27686Orientation.signs box27686_11_gram584_right 0 0 1 10 (66143816184664) true = box27686_11_gram630_right := by decide +kernel

def box27686_11_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram630_left.bind (run row27686Orientation.signs 3 0x9830807387a1))).map Grid.toRows)
def box27686_11_gram631_run0 : Option (Grid 12) := box27686_11_gram631_run0Rows.map Grid.ofRows
theorem box27686_11_gram631_run0_eq : (box27686_11_gram630_left.bind (run row27686Orientation.signs 3 0x9830807387a1)) = box27686_11_gram631_run0 := by decide +kernel

theorem box27686_11_gram631_run : box27686_11_gram630_left.bind (run row27686Orientation.signs 3 0x9830807387a1) = box27686_11_gram631_run0 :=
  box27686_11_gram631_run0_eq

def box27686_11_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram631_run0 0 0 3 7 (85926422635378) false).map Grid.toRows)
def box27686_11_gram631_left : Option (Grid 12) := box27686_11_gram631_leftRows.map Grid.ofRows
theorem box27686_11_gram631_left_eq : splitChild? row27686Orientation.signs box27686_11_gram631_run0 0 0 3 7 (85926422635378) false = box27686_11_gram631_left := by decide +kernel

def box27686_11_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram631_run0 0 0 3 7 (85926422635378) true).map Grid.toRows)
def box27686_11_gram631_right : Option (Grid 12) := box27686_11_gram631_rightRows.map Grid.ofRows
theorem box27686_11_gram631_right_eq : splitChild? row27686Orientation.signs box27686_11_gram631_run0 0 0 3 7 (85926422635378) true = box27686_11_gram631_right := by decide +kernel

theorem box27686_11_gram676_run : box27686_11_gram630_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram630_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram630_right

def box27686_11_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram630_right 0 0 3 7 (85926422635378) false).map Grid.toRows)
def box27686_11_gram676_left : Option (Grid 12) := box27686_11_gram676_leftRows.map Grid.ofRows
theorem box27686_11_gram676_left_eq : splitChild? row27686Orientation.signs box27686_11_gram630_right 0 0 3 7 (85926422635378) false = box27686_11_gram676_left := by decide +kernel

def box27686_11_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram630_right 0 0 3 7 (85926422635378) true).map Grid.toRows)
def box27686_11_gram676_right : Option (Grid 12) := box27686_11_gram676_rightRows.map Grid.ofRows
theorem box27686_11_gram676_right_eq : splitChild? row27686Orientation.signs box27686_11_gram630_right 0 0 3 7 (85926422635378) true = box27686_11_gram676_right := by decide +kernel

theorem box27686_11_gram677_run : box27686_11_gram676_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram676_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram676_left

def box27686_11_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram676_left 0 0 1 7 (-42833702452091) false).map Grid.toRows)
def box27686_11_gram677_left : Option (Grid 12) := box27686_11_gram677_leftRows.map Grid.ofRows
theorem box27686_11_gram677_left_eq : splitChild? row27686Orientation.signs box27686_11_gram676_left 0 0 1 7 (-42833702452091) false = box27686_11_gram677_left := by decide +kernel

def box27686_11_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram676_left 0 0 1 7 (-42833702452091) true).map Grid.toRows)
def box27686_11_gram677_right : Option (Grid 12) := box27686_11_gram677_rightRows.map Grid.ofRows
theorem box27686_11_gram677_right_eq : splitChild? row27686Orientation.signs box27686_11_gram676_left 0 0 1 7 (-42833702452091) true = box27686_11_gram677_right := by decide +kernel

def box27686_11_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram677_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_11_gram685_run0 : Option (Grid 12) := box27686_11_gram685_run0Rows.map Grid.ofRows
theorem box27686_11_gram685_run0_eq : (box27686_11_gram677_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_11_gram685_run0 := by decide +kernel

theorem box27686_11_gram685_run : box27686_11_gram677_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_11_gram685_run0 :=
  box27686_11_gram685_run0_eq

def box27686_11_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram685_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
def box27686_11_gram685_left : Option (Grid 12) := box27686_11_gram685_leftRows.map Grid.ofRows
theorem box27686_11_gram685_left_eq : splitChild? row27686Orientation.signs box27686_11_gram685_run0 0 0 1 10 (89453929917238) false = box27686_11_gram685_left := by decide +kernel

def box27686_11_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram685_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
def box27686_11_gram685_right : Option (Grid 12) := box27686_11_gram685_rightRows.map Grid.ofRows
theorem box27686_11_gram685_right_eq : splitChild? row27686Orientation.signs box27686_11_gram685_run0 0 0 1 10 (89453929917238) true = box27686_11_gram685_right := by decide +kernel

theorem box27686_11_gram708_run : box27686_11_gram676_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram676_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram676_right

def box27686_11_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram676_right 0 0 1 7 (-42833702452091) false).map Grid.toRows)
def box27686_11_gram708_left : Option (Grid 12) := box27686_11_gram708_leftRows.map Grid.ofRows
theorem box27686_11_gram708_left_eq : splitChild? row27686Orientation.signs box27686_11_gram676_right 0 0 1 7 (-42833702452091) false = box27686_11_gram708_left := by decide +kernel

def box27686_11_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram676_right 0 0 1 7 (-42833702452091) true).map Grid.toRows)
def box27686_11_gram708_right : Option (Grid 12) := box27686_11_gram708_rightRows.map Grid.ofRows
theorem box27686_11_gram708_right_eq : splitChild? row27686Orientation.signs box27686_11_gram676_right 0 0 1 7 (-42833702452091) true = box27686_11_gram708_right := by decide +kernel

theorem box27686_11_gram716_run : box27686_11_gram708_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram708_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram708_right

def box27686_11_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram708_right 0 0 1 10 (89453929917238) false).map Grid.toRows)
def box27686_11_gram716_left : Option (Grid 12) := box27686_11_gram716_leftRows.map Grid.ofRows
theorem box27686_11_gram716_left_eq : splitChild? row27686Orientation.signs box27686_11_gram708_right 0 0 1 10 (89453929917238) false = box27686_11_gram716_left := by decide +kernel

def box27686_11_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram708_right 0 0 1 10 (89453929917238) true).map Grid.toRows)
def box27686_11_gram716_right : Option (Grid 12) := box27686_11_gram716_rightRows.map Grid.ofRows
theorem box27686_11_gram716_right_eq : splitChild? row27686Orientation.signs box27686_11_gram708_right 0 0 1 10 (89453929917238) true = box27686_11_gram716_right := by decide +kernel

theorem box27686_11_gram738_run : box27686_11_gram716_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram716_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram716_right

def box27686_11_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram716_right 0 0 3 7 (97934230229851) false).map Grid.toRows)
def box27686_11_gram738_left : Option (Grid 12) := box27686_11_gram738_leftRows.map Grid.ofRows
theorem box27686_11_gram738_left_eq : splitChild? row27686Orientation.signs box27686_11_gram716_right 0 0 3 7 (97934230229851) false = box27686_11_gram738_left := by decide +kernel

def box27686_11_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram716_right 0 0 3 7 (97934230229851) true).map Grid.toRows)
def box27686_11_gram738_right : Option (Grid 12) := box27686_11_gram738_rightRows.map Grid.ofRows
theorem box27686_11_gram738_right_eq : splitChild? row27686Orientation.signs box27686_11_gram716_right 0 0 3 7 (97934230229851) true = box27686_11_gram738_right := by decide +kernel

theorem box27686_11_gram763_run : box27686_11_gram493_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram493_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram493_right

def box27686_11_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram493_right 0 0 3 7 (61910807446432) false).map Grid.toRows)
def box27686_11_gram763_left : Option (Grid 12) := box27686_11_gram763_leftRows.map Grid.ofRows
theorem box27686_11_gram763_left_eq : splitChild? row27686Orientation.signs box27686_11_gram493_right 0 0 3 7 (61910807446432) false = box27686_11_gram763_left := by decide +kernel

def box27686_11_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram493_right 0 0 3 7 (61910807446432) true).map Grid.toRows)
def box27686_11_gram763_right : Option (Grid 12) := box27686_11_gram763_rightRows.map Grid.ofRows
theorem box27686_11_gram763_right_eq : splitChild? row27686Orientation.signs box27686_11_gram493_right 0 0 3 7 (61910807446432) true = box27686_11_gram763_right := by decide +kernel

theorem box27686_11_gram764_run : box27686_11_gram763_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram763_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram763_left

def box27686_11_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram763_left 0 0 1 7 (-66143816184665) false).map Grid.toRows)
def box27686_11_gram764_left : Option (Grid 12) := box27686_11_gram764_leftRows.map Grid.ofRows
theorem box27686_11_gram764_left_eq : splitChild? row27686Orientation.signs box27686_11_gram763_left 0 0 1 7 (-66143816184665) false = box27686_11_gram764_left := by decide +kernel

def box27686_11_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram763_left 0 0 1 7 (-66143816184665) true).map Grid.toRows)
def box27686_11_gram764_right : Option (Grid 12) := box27686_11_gram764_rightRows.map Grid.ofRows
theorem box27686_11_gram764_right_eq : splitChild? row27686Orientation.signs box27686_11_gram763_left 0 0 1 7 (-66143816184665) true = box27686_11_gram764_right := by decide +kernel

theorem box27686_11_gram765_run : box27686_11_gram764_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram764_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram764_left

def box27686_11_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram764_left 0 0 1 10 (159384271114961) false).map Grid.toRows)
def box27686_11_gram765_left : Option (Grid 12) := box27686_11_gram765_leftRows.map Grid.ofRows
theorem box27686_11_gram765_left_eq : splitChild? row27686Orientation.signs box27686_11_gram764_left 0 0 1 10 (159384271114961) false = box27686_11_gram765_left := by decide +kernel

def box27686_11_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram764_left 0 0 1 10 (159384271114961) true).map Grid.toRows)
def box27686_11_gram765_right : Option (Grid 12) := box27686_11_gram765_rightRows.map Grid.ofRows
theorem box27686_11_gram765_right_eq : splitChild? row27686Orientation.signs box27686_11_gram764_left 0 0 1 10 (159384271114961) true = box27686_11_gram765_right := by decide +kernel

def box27686_11_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram765_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_11_gram766_run0 : Option (Grid 12) := box27686_11_gram766_run0Rows.map Grid.ofRows
theorem box27686_11_gram766_run0_eq : (box27686_11_gram765_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_11_gram766_run0 := by decide +kernel

theorem box27686_11_gram766_run : box27686_11_gram765_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_11_gram766_run0 :=
  box27686_11_gram766_run0_eq

def box27686_11_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram766_run0 0 0 3 7 (37895192257486) false).map Grid.toRows)
def box27686_11_gram766_left : Option (Grid 12) := box27686_11_gram766_leftRows.map Grid.ofRows
theorem box27686_11_gram766_left_eq : splitChild? row27686Orientation.signs box27686_11_gram766_run0 0 0 3 7 (37895192257486) false = box27686_11_gram766_left := by decide +kernel

def box27686_11_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram766_run0 0 0 3 7 (37895192257486) true).map Grid.toRows)
def box27686_11_gram766_right : Option (Grid 12) := box27686_11_gram766_rightRows.map Grid.ofRows
theorem box27686_11_gram766_right_eq : splitChild? row27686Orientation.signs box27686_11_gram766_run0 0 0 3 7 (37895192257486) true = box27686_11_gram766_right := by decide +kernel

theorem box27686_11_gram767_run : box27686_11_gram766_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram766_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram766_left

def box27686_11_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram766_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
def box27686_11_gram767_left : Option (Grid 12) := box27686_11_gram767_leftRows.map Grid.ofRows
theorem box27686_11_gram767_left_eq : splitChild? row27686Orientation.signs box27686_11_gram766_left 0 0 1 7 (-89453929917239) false = box27686_11_gram767_left := by decide +kernel

def box27686_11_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram766_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
def box27686_11_gram767_right : Option (Grid 12) := box27686_11_gram767_rightRows.map Grid.ofRows
theorem box27686_11_gram767_right_eq : splitChild? row27686Orientation.signs box27686_11_gram766_left 0 0 1 7 (-89453929917239) true = box27686_11_gram767_right := by decide +kernel

def box27686_11_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram767_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371))).map Grid.toRows)
def box27686_11_gram789_run0 : Option (Grid 12) := box27686_11_gram789_run0Rows.map Grid.ofRows
theorem box27686_11_gram789_run0_eq : (box27686_11_gram767_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371)) = box27686_11_gram789_run0 := by decide +kernel

theorem box27686_11_gram789_run : box27686_11_gram767_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371) = box27686_11_gram789_run0 :=
  box27686_11_gram789_run0_eq

def box27686_11_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram789_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
def box27686_11_gram789_left : Option (Grid 12) := box27686_11_gram789_leftRows.map Grid.ofRows
theorem box27686_11_gram789_left_eq : splitChild? row27686Orientation.signs box27686_11_gram789_run0 0 0 1 10 (136074157382387) false = box27686_11_gram789_left := by decide +kernel

def box27686_11_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram789_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
def box27686_11_gram789_right : Option (Grid 12) := box27686_11_gram789_rightRows.map Grid.ofRows
theorem box27686_11_gram789_right_eq : splitChild? row27686Orientation.signs box27686_11_gram789_run0 0 0 1 10 (136074157382387) true = box27686_11_gram789_right := by decide +kernel

theorem box27686_11_gram814_run : box27686_11_gram766_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram766_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram766_right

def box27686_11_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram766_right 0 0 1 7 (-89453929917239) false).map Grid.toRows)
def box27686_11_gram814_left : Option (Grid 12) := box27686_11_gram814_leftRows.map Grid.ofRows
theorem box27686_11_gram814_left_eq : splitChild? row27686Orientation.signs box27686_11_gram766_right 0 0 1 7 (-89453929917239) false = box27686_11_gram814_left := by decide +kernel

def box27686_11_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram766_right 0 0 1 7 (-89453929917239) true).map Grid.toRows)
def box27686_11_gram814_right : Option (Grid 12) := box27686_11_gram814_rightRows.map Grid.ofRows
theorem box27686_11_gram814_right_eq : splitChild? row27686Orientation.signs box27686_11_gram766_right 0 0 1 7 (-89453929917239) true = box27686_11_gram814_right := by decide +kernel

def box27686_11_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram765_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_11_gram853_run0 : Option (Grid 12) := box27686_11_gram853_run0Rows.map Grid.ofRows
theorem box27686_11_gram853_run0_eq : (box27686_11_gram765_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_11_gram853_run0 := by decide +kernel

theorem box27686_11_gram853_run : box27686_11_gram765_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_11_gram853_run0 :=
  box27686_11_gram853_run0_eq

def box27686_11_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram853_run0 0 0 3 7 (37895192257486) false).map Grid.toRows)
def box27686_11_gram853_left : Option (Grid 12) := box27686_11_gram853_leftRows.map Grid.ofRows
theorem box27686_11_gram853_left_eq : splitChild? row27686Orientation.signs box27686_11_gram853_run0 0 0 3 7 (37895192257486) false = box27686_11_gram853_left := by decide +kernel

def box27686_11_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram853_run0 0 0 3 7 (37895192257486) true).map Grid.toRows)
def box27686_11_gram853_right : Option (Grid 12) := box27686_11_gram853_rightRows.map Grid.ofRows
theorem box27686_11_gram853_right_eq : splitChild? row27686Orientation.signs box27686_11_gram853_run0 0 0 3 7 (37895192257486) true = box27686_11_gram853_right := by decide +kernel

theorem box27686_11_gram888_run : box27686_11_gram764_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram764_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram764_right

def box27686_11_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram764_right 0 0 1 10 (159384271114961) false).map Grid.toRows)
def box27686_11_gram888_left : Option (Grid 12) := box27686_11_gram888_leftRows.map Grid.ofRows
theorem box27686_11_gram888_left_eq : splitChild? row27686Orientation.signs box27686_11_gram764_right 0 0 1 10 (159384271114961) false = box27686_11_gram888_left := by decide +kernel

def box27686_11_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram764_right 0 0 1 10 (159384271114961) true).map Grid.toRows)
def box27686_11_gram888_right : Option (Grid 12) := box27686_11_gram888_rightRows.map Grid.ofRows
theorem box27686_11_gram888_right_eq : splitChild? row27686Orientation.signs box27686_11_gram764_right 0 0 1 10 (159384271114961) true = box27686_11_gram888_right := by decide +kernel

theorem box27686_11_gram889_run : box27686_11_gram888_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram888_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram888_left

def box27686_11_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram888_left 0 0 3 7 (37895192257486) false).map Grid.toRows)
def box27686_11_gram889_left : Option (Grid 12) := box27686_11_gram889_leftRows.map Grid.ofRows
theorem box27686_11_gram889_left_eq : splitChild? row27686Orientation.signs box27686_11_gram888_left 0 0 3 7 (37895192257486) false = box27686_11_gram889_left := by decide +kernel

def box27686_11_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram888_left 0 0 3 7 (37895192257486) true).map Grid.toRows)
def box27686_11_gram889_right : Option (Grid 12) := box27686_11_gram889_rightRows.map Grid.ofRows
theorem box27686_11_gram889_right_eq : splitChild? row27686Orientation.signs box27686_11_gram888_left 0 0 3 7 (37895192257486) true = box27686_11_gram889_right := by decide +kernel

def box27686_11_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram889_left.bind (run row27686Orientation.signs 6 0x217332102173321092302130))).map Grid.toRows)
def box27686_11_gram890_run0 : Option (Grid 12) := box27686_11_gram890_run0Rows.map Grid.ofRows
theorem box27686_11_gram890_run0_eq : (box27686_11_gram889_left.bind (run row27686Orientation.signs 6 0x217332102173321092302130)) = box27686_11_gram890_run0 := by decide +kernel

theorem box27686_11_gram890_run : box27686_11_gram889_left.bind (run row27686Orientation.signs 6 0x217332102173321092302130) = box27686_11_gram890_run0 :=
  box27686_11_gram890_run0_eq

def box27686_11_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram890_run0 0 0 1 7 (-42833702452091) false).map Grid.toRows)
def box27686_11_gram890_left : Option (Grid 12) := box27686_11_gram890_leftRows.map Grid.ofRows
theorem box27686_11_gram890_left_eq : splitChild? row27686Orientation.signs box27686_11_gram890_run0 0 0 1 7 (-42833702452091) false = box27686_11_gram890_left := by decide +kernel

def box27686_11_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram890_run0 0 0 1 7 (-42833702452091) true).map Grid.toRows)
def box27686_11_gram890_right : Option (Grid 12) := box27686_11_gram890_rightRows.map Grid.ofRows
theorem box27686_11_gram890_right_eq : splitChild? row27686Orientation.signs box27686_11_gram890_run0 0 0 1 7 (-42833702452091) true = box27686_11_gram890_right := by decide +kernel

theorem box27686_11_gram913_run : box27686_11_gram889_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram889_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram889_right

def box27686_11_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram889_right 0 0 1 7 (-42833702452091) false).map Grid.toRows)
def box27686_11_gram913_left : Option (Grid 12) := box27686_11_gram913_leftRows.map Grid.ofRows
theorem box27686_11_gram913_left_eq : splitChild? row27686Orientation.signs box27686_11_gram889_right 0 0 1 7 (-42833702452091) false = box27686_11_gram913_left := by decide +kernel

def box27686_11_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram889_right 0 0 1 7 (-42833702452091) true).map Grid.toRows)
def box27686_11_gram913_right : Option (Grid 12) := box27686_11_gram913_rightRows.map Grid.ofRows
theorem box27686_11_gram913_right_eq : splitChild? row27686Orientation.signs box27686_11_gram889_right 0 0 1 7 (-42833702452091) true = box27686_11_gram913_right := by decide +kernel

def box27686_11_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram913_left.bind (run row27686Orientation.signs 2 0x92307031))).map Grid.toRows)
def box27686_11_gram914_run0 : Option (Grid 12) := box27686_11_gram914_run0Rows.map Grid.ofRows
theorem box27686_11_gram914_run0_eq : (box27686_11_gram913_left.bind (run row27686Orientation.signs 2 0x92307031)) = box27686_11_gram914_run0 := by decide +kernel

theorem box27686_11_gram914_run : box27686_11_gram913_left.bind (run row27686Orientation.signs 2 0x92307031) = box27686_11_gram914_run0 :=
  box27686_11_gram914_run0_eq

def box27686_11_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram914_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
def box27686_11_gram914_left : Option (Grid 12) := box27686_11_gram914_leftRows.map Grid.ofRows
theorem box27686_11_gram914_left_eq : splitChild? row27686Orientation.signs box27686_11_gram914_run0 0 0 1 10 (136074157382387) false = box27686_11_gram914_left := by decide +kernel

def box27686_11_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram914_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
def box27686_11_gram914_right : Option (Grid 12) := box27686_11_gram914_rightRows.map Grid.ofRows
theorem box27686_11_gram914_right_eq : splitChild? row27686Orientation.signs box27686_11_gram914_run0 0 0 1 10 (136074157382387) true = box27686_11_gram914_right := by decide +kernel

theorem box27686_11_gram971_run : box27686_11_gram763_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram763_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram763_right

def box27686_11_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram763_right 0 0 1 7 (-66143816184665) false).map Grid.toRows)
def box27686_11_gram971_left : Option (Grid 12) := box27686_11_gram971_leftRows.map Grid.ofRows
theorem box27686_11_gram971_left_eq : splitChild? row27686Orientation.signs box27686_11_gram763_right 0 0 1 7 (-66143816184665) false = box27686_11_gram971_left := by decide +kernel

def box27686_11_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram763_right 0 0 1 7 (-66143816184665) true).map Grid.toRows)
def box27686_11_gram971_right : Option (Grid 12) := box27686_11_gram971_rightRows.map Grid.ofRows
theorem box27686_11_gram971_right_eq : splitChild? row27686Orientation.signs box27686_11_gram763_right 0 0 1 7 (-66143816184665) true = box27686_11_gram971_right := by decide +kernel

theorem box27686_11_gram972_run : box27686_11_gram971_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram971_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram971_left

def box27686_11_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram971_left 0 0 1 10 (159384271114961) false).map Grid.toRows)
def box27686_11_gram972_left : Option (Grid 12) := box27686_11_gram972_leftRows.map Grid.ofRows
theorem box27686_11_gram972_left_eq : splitChild? row27686Orientation.signs box27686_11_gram971_left 0 0 1 10 (159384271114961) false = box27686_11_gram972_left := by decide +kernel

def box27686_11_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram971_left 0 0 1 10 (159384271114961) true).map Grid.toRows)
def box27686_11_gram972_right : Option (Grid 12) := box27686_11_gram972_rightRows.map Grid.ofRows
theorem box27686_11_gram972_right_eq : splitChild? row27686Orientation.signs box27686_11_gram971_left 0 0 1 10 (159384271114961) true = box27686_11_gram972_right := by decide +kernel

def box27686_11_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram972_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_11_gram973_run0 : Option (Grid 12) := box27686_11_gram973_run0Rows.map Grid.ofRows
theorem box27686_11_gram973_run0_eq : (box27686_11_gram972_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_11_gram973_run0 := by decide +kernel

theorem box27686_11_gram973_run : box27686_11_gram972_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_11_gram973_run0 :=
  box27686_11_gram973_run0_eq

def box27686_11_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram973_run0 0 0 3 7 (85926422635378) false).map Grid.toRows)
def box27686_11_gram973_left : Option (Grid 12) := box27686_11_gram973_leftRows.map Grid.ofRows
theorem box27686_11_gram973_left_eq : splitChild? row27686Orientation.signs box27686_11_gram973_run0 0 0 3 7 (85926422635378) false = box27686_11_gram973_left := by decide +kernel

def box27686_11_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram973_run0 0 0 3 7 (85926422635378) true).map Grid.toRows)
def box27686_11_gram973_right : Option (Grid 12) := box27686_11_gram973_rightRows.map Grid.ofRows
theorem box27686_11_gram973_right_eq : splitChild? row27686Orientation.signs box27686_11_gram973_run0 0 0 3 7 (85926422635378) true = box27686_11_gram973_right := by decide +kernel

theorem box27686_11_gram974_run : box27686_11_gram973_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram973_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram973_left

def box27686_11_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram973_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
def box27686_11_gram974_left : Option (Grid 12) := box27686_11_gram974_leftRows.map Grid.ofRows
theorem box27686_11_gram974_left_eq : splitChild? row27686Orientation.signs box27686_11_gram973_left 0 0 1 7 (-89453929917239) false = box27686_11_gram974_left := by decide +kernel

def box27686_11_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram973_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
def box27686_11_gram974_right : Option (Grid 12) := box27686_11_gram974_rightRows.map Grid.ofRows
theorem box27686_11_gram974_right_eq : splitChild? row27686Orientation.signs box27686_11_gram973_left 0 0 1 7 (-89453929917239) true = box27686_11_gram974_right := by decide +kernel

theorem box27686_11_gram1027_run : box27686_11_gram971_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram971_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram971_right

def box27686_11_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram971_right 0 0 1 10 (159384271114961) false).map Grid.toRows)
def box27686_11_gram1027_left : Option (Grid 12) := box27686_11_gram1027_leftRows.map Grid.ofRows
theorem box27686_11_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_11_gram971_right 0 0 1 10 (159384271114961) false = box27686_11_gram1027_left := by decide +kernel

def box27686_11_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram971_right 0 0 1 10 (159384271114961) true).map Grid.toRows)
def box27686_11_gram1027_right : Option (Grid 12) := box27686_11_gram1027_rightRows.map Grid.ofRows
theorem box27686_11_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_11_gram971_right 0 0 1 10 (159384271114961) true = box27686_11_gram1027_right := by decide +kernel

theorem box27686_11_gram1028_run : box27686_11_gram1027_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1027_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1027_left

def box27686_11_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1027_left 0 0 3 7 (85926422635378) false).map Grid.toRows)
def box27686_11_gram1028_left : Option (Grid 12) := box27686_11_gram1028_leftRows.map Grid.ofRows
theorem box27686_11_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1027_left 0 0 3 7 (85926422635378) false = box27686_11_gram1028_left := by decide +kernel

def box27686_11_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1027_left 0 0 3 7 (85926422635378) true).map Grid.toRows)
def box27686_11_gram1028_right : Option (Grid 12) := box27686_11_gram1028_rightRows.map Grid.ofRows
theorem box27686_11_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1027_left 0 0 3 7 (85926422635378) true = box27686_11_gram1028_right := by decide +kernel

theorem box27686_11_gram1029_run : box27686_11_gram1028_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1028_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1028_left

def box27686_11_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1028_left 0 0 1 7 (-42833702452091) false).map Grid.toRows)
def box27686_11_gram1029_left : Option (Grid 12) := box27686_11_gram1029_leftRows.map Grid.ofRows
theorem box27686_11_gram1029_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1028_left 0 0 1 7 (-42833702452091) false = box27686_11_gram1029_left := by decide +kernel

def box27686_11_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1028_left 0 0 1 7 (-42833702452091) true).map Grid.toRows)
def box27686_11_gram1029_right : Option (Grid 12) := box27686_11_gram1029_rightRows.map Grid.ofRows
theorem box27686_11_gram1029_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1028_left 0 0 1 7 (-42833702452091) true = box27686_11_gram1029_right := by decide +kernel

def box27686_11_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1029_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_11_gram1030_run0 : Option (Grid 12) := box27686_11_gram1030_run0Rows.map Grid.ofRows
theorem box27686_11_gram1030_run0_eq : (box27686_11_gram1029_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_11_gram1030_run0 := by decide +kernel

theorem box27686_11_gram1030_run : box27686_11_gram1029_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_11_gram1030_run0 :=
  box27686_11_gram1030_run0_eq

def box27686_11_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1030_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
def box27686_11_gram1030_left : Option (Grid 12) := box27686_11_gram1030_leftRows.map Grid.ofRows
theorem box27686_11_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1030_run0 0 0 1 10 (136074157382387) false = box27686_11_gram1030_left := by decide +kernel

def box27686_11_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1030_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
def box27686_11_gram1030_right : Option (Grid 12) := box27686_11_gram1030_rightRows.map Grid.ofRows
theorem box27686_11_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1030_run0 0 0 1 10 (136074157382387) true = box27686_11_gram1030_right := by decide +kernel

theorem box27686_11_gram1082_run : box27686_11_gram1028_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1028_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1028_right

def box27686_11_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1028_right 0 0 1 7 (-42833702452091) false).map Grid.toRows)
def box27686_11_gram1082_left : Option (Grid 12) := box27686_11_gram1082_leftRows.map Grid.ofRows
theorem box27686_11_gram1082_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1028_right 0 0 1 7 (-42833702452091) false = box27686_11_gram1082_left := by decide +kernel

def box27686_11_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1028_right 0 0 1 7 (-42833702452091) true).map Grid.toRows)
def box27686_11_gram1082_right : Option (Grid 12) := box27686_11_gram1082_rightRows.map Grid.ofRows
theorem box27686_11_gram1082_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1028_right 0 0 1 7 (-42833702452091) true = box27686_11_gram1082_right := by decide +kernel

def box27686_11_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1082_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_11_gram1083_run0 : Option (Grid 12) := box27686_11_gram1083_run0Rows.map Grid.ofRows
theorem box27686_11_gram1083_run0_eq : (box27686_11_gram1082_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_11_gram1083_run0 := by decide +kernel

theorem box27686_11_gram1083_run : box27686_11_gram1082_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_11_gram1083_run0 :=
  box27686_11_gram1083_run0_eq

def box27686_11_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1083_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
def box27686_11_gram1083_left : Option (Grid 12) := box27686_11_gram1083_leftRows.map Grid.ofRows
theorem box27686_11_gram1083_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1083_run0 0 0 1 10 (136074157382387) false = box27686_11_gram1083_left := by decide +kernel

def box27686_11_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1083_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
def box27686_11_gram1083_right : Option (Grid 12) := box27686_11_gram1083_rightRows.map Grid.ofRows
theorem box27686_11_gram1083_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1083_run0 0 0 1 10 (136074157382387) true = box27686_11_gram1083_right := by decide +kernel

theorem box27686_11_gram1134_run : box27686_11_gram410_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram410_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram410_right

def box27686_11_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram410_right 0 0 1 10 (112764043649813) false).map Grid.toRows)
def box27686_11_gram1134_left : Option (Grid 12) := box27686_11_gram1134_leftRows.map Grid.ofRows
theorem box27686_11_gram1134_left_eq : splitChild? row27686Orientation.signs box27686_11_gram410_right 0 0 1 10 (112764043649813) false = box27686_11_gram1134_left := by decide +kernel

def box27686_11_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram410_right 0 0 1 10 (112764043649813) true).map Grid.toRows)
def box27686_11_gram1134_right : Option (Grid 12) := box27686_11_gram1134_rightRows.map Grid.ofRows
theorem box27686_11_gram1134_right_eq : splitChild? row27686Orientation.signs box27686_11_gram410_right 0 0 1 10 (112764043649813) true = box27686_11_gram1134_right := by decide +kernel

theorem box27686_11_gram1135_run : box27686_11_gram1134_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1134_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1134_left

def box27686_11_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1134_left 0 0 1 7 (-87058485720075) false).map Grid.toRows)
def box27686_11_gram1135_left : Option (Grid 12) := box27686_11_gram1135_leftRows.map Grid.ofRows
theorem box27686_11_gram1135_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1134_left 0 0 1 7 (-87058485720075) false = box27686_11_gram1135_left := by decide +kernel

def box27686_11_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1134_left 0 0 1 7 (-87058485720075) true).map Grid.toRows)
def box27686_11_gram1135_right : Option (Grid 12) := box27686_11_gram1135_rightRows.map Grid.ofRows
theorem box27686_11_gram1135_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1134_left 0 0 1 7 (-87058485720075) true = box27686_11_gram1135_right := by decide +kernel

theorem box27686_11_gram1137_run : box27686_11_gram1135_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1135_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1135_right

def box27686_11_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1135_right 0 0 3 7 (157973268202217) false).map Grid.toRows)
def box27686_11_gram1137_left : Option (Grid 12) := box27686_11_gram1137_leftRows.map Grid.ofRows
theorem box27686_11_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1135_right 0 0 3 7 (157973268202217) false = box27686_11_gram1137_left := by decide +kernel

def box27686_11_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1135_right 0 0 3 7 (157973268202217) true).map Grid.toRows)
def box27686_11_gram1137_right : Option (Grid 12) := box27686_11_gram1137_rightRows.map Grid.ofRows
theorem box27686_11_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1135_right 0 0 3 7 (157973268202217) true = box27686_11_gram1137_right := by decide +kernel

theorem box27686_11_gram1138_run : box27686_11_gram1137_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1137_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1137_left

def box27686_11_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1137_left 0 0 1 10 (66143816184664) false).map Grid.toRows)
def box27686_11_gram1138_left : Option (Grid 12) := box27686_11_gram1138_leftRows.map Grid.ofRows
theorem box27686_11_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1137_left 0 0 1 10 (66143816184664) false = box27686_11_gram1138_left := by decide +kernel

def box27686_11_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1137_left 0 0 1 10 (66143816184664) true).map Grid.toRows)
def box27686_11_gram1138_right : Option (Grid 12) := box27686_11_gram1138_rightRows.map Grid.ofRows
theorem box27686_11_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1137_left 0 0 1 10 (66143816184664) true = box27686_11_gram1138_right := by decide +kernel

def box27686_11_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1138_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_11_gram1150_run0 : Option (Grid 12) := box27686_11_gram1150_run0Rows.map Grid.ofRows
theorem box27686_11_gram1150_run0_eq : (box27686_11_gram1138_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_11_gram1150_run0 := by decide +kernel

theorem box27686_11_gram1150_run : box27686_11_gram1138_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_11_gram1150_run0 :=
  box27686_11_gram1150_run0_eq

def box27686_11_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1150_run0 0 0 1 7 (-53291037219796) false).map Grid.toRows)
def box27686_11_gram1150_left : Option (Grid 12) := box27686_11_gram1150_leftRows.map Grid.ofRows
theorem box27686_11_gram1150_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1150_run0 0 0 1 7 (-53291037219796) false = box27686_11_gram1150_left := by decide +kernel

def box27686_11_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1150_run0 0 0 1 7 (-53291037219796) true).map Grid.toRows)
def box27686_11_gram1150_right : Option (Grid 12) := box27686_11_gram1150_rightRows.map Grid.ofRows
theorem box27686_11_gram1150_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1150_run0 0 0 1 7 (-53291037219796) true = box27686_11_gram1150_right := by decide +kernel

def box27686_11_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1150_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
def box27686_11_gram1156_run0 : Option (Grid 12) := box27686_11_gram1156_run0Rows.map Grid.ofRows
theorem box27686_11_gram1156_run0_eq : (box27686_11_gram1150_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_11_gram1156_run0 := by decide +kernel

theorem box27686_11_gram1156_run : box27686_11_gram1150_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_11_gram1156_run0 :=
  box27686_11_gram1156_run0_eq

def box27686_11_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1156_run0 0 0 3 7 (133957653013271) false).map Grid.toRows)
def box27686_11_gram1156_left : Option (Grid 12) := box27686_11_gram1156_leftRows.map Grid.ofRows
theorem box27686_11_gram1156_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1156_run0 0 0 3 7 (133957653013271) false = box27686_11_gram1156_left := by decide +kernel

def box27686_11_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1156_run0 0 0 3 7 (133957653013271) true).map Grid.toRows)
def box27686_11_gram1156_right : Option (Grid 12) := box27686_11_gram1156_rightRows.map Grid.ofRows
theorem box27686_11_gram1156_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1156_run0 0 0 3 7 (133957653013271) true = box27686_11_gram1156_right := by decide +kernel

theorem box27686_11_gram1157_run : box27686_11_gram1156_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram1156_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram1156_left

def box27686_11_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1156_left 0 0 1 10 (89453929917238) false).map Grid.toRows)
def box27686_11_gram1157_left : Option (Grid 12) := box27686_11_gram1157_leftRows.map Grid.ofRows
theorem box27686_11_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1156_left 0 0 1 10 (89453929917238) false = box27686_11_gram1157_left := by decide +kernel

def box27686_11_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1156_left 0 0 1 10 (89453929917238) true).map Grid.toRows)
def box27686_11_gram1157_right : Option (Grid 12) := box27686_11_gram1157_rightRows.map Grid.ofRows
theorem box27686_11_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1156_left 0 0 1 10 (89453929917238) true = box27686_11_gram1157_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
