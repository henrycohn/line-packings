module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30300_15_start : Option (Grid 12) := box30300_15_startRows.map Grid.ofRows
theorem box30300_15_start_eq : (some (angleStart row30300Pattern row30300Cuts (209329421742506, 209698857649439))) = box30300_15_start := by decide +kernel

def box30300_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_start.bind (run row30300Orientation.signs 6 0x53206032326096b87263b063))).map Grid.toRows)
def box30300_15_gram0_run0 : Option (Grid 12) := box30300_15_gram0_run0Rows.map Grid.ofRows
theorem box30300_15_gram0_run0_eq : (box30300_15_start.bind (run row30300Orientation.signs 6 0x53206032326096b87263b063)) = box30300_15_gram0_run0 := by decide +kernel

theorem box30300_15_gram0_run : box30300_15_start.bind (run row30300Orientation.signs 6 0x53206032326096b87263b063) = box30300_15_gram0_run0 :=
  box30300_15_gram0_run0_eq

def box30300_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram0_run0 0 0 4 5 (112202732696809) false).map Grid.toRows)
def box30300_15_gram0_left : Option (Grid 12) := box30300_15_gram0_leftRows.map Grid.ofRows
theorem box30300_15_gram0_left_eq : splitChild? row30300Orientation.signs box30300_15_gram0_run0 0 0 4 5 (112202732696809) false = box30300_15_gram0_left := by decide +kernel

def box30300_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram0_run0 0 0 4 5 (112202732696809) true).map Grid.toRows)
def box30300_15_gram0_right : Option (Grid 12) := box30300_15_gram0_rightRows.map Grid.ofRows
theorem box30300_15_gram0_right_eq : splitChild? row30300Orientation.signs box30300_15_gram0_run0 0 0 4 5 (112202732696809) true = box30300_15_gram0_right := by decide +kernel

theorem box30300_15_gram1_run : box30300_15_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_15_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_15_gram0_left

def box30300_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram0_left 0 0 5 6 (107157470436225) false).map Grid.toRows)
def box30300_15_gram1_left : Option (Grid 12) := box30300_15_gram1_leftRows.map Grid.ofRows
theorem box30300_15_gram1_left_eq : splitChild? row30300Orientation.signs box30300_15_gram0_left 0 0 5 6 (107157470436225) false = box30300_15_gram1_left := by decide +kernel

def box30300_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram0_left 0 0 5 6 (107157470436225) true).map Grid.toRows)
def box30300_15_gram1_right : Option (Grid 12) := box30300_15_gram1_rightRows.map Grid.ofRows
theorem box30300_15_gram1_right_eq : splitChild? row30300Orientation.signs box30300_15_gram0_left 0 0 5 6 (107157470436225) true = box30300_15_gram1_right := by decide +kernel

theorem box30300_15_gram2_run : box30300_15_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_15_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_15_gram1_left

def box30300_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram1_left 0 0 4 5 (71039552325205) false).map Grid.toRows)
def box30300_15_gram2_left : Option (Grid 12) := box30300_15_gram2_leftRows.map Grid.ofRows
theorem box30300_15_gram2_left_eq : splitChild? row30300Orientation.signs box30300_15_gram1_left 0 0 4 5 (71039552325205) false = box30300_15_gram2_left := by decide +kernel

def box30300_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram1_left 0 0 4 5 (71039552325205) true).map Grid.toRows)
def box30300_15_gram2_right : Option (Grid 12) := box30300_15_gram2_rightRows.map Grid.ofRows
theorem box30300_15_gram2_right_eq : splitChild? row30300Orientation.signs box30300_15_gram1_left 0 0 4 5 (71039552325205) true = box30300_15_gram2_right := by decide +kernel

def box30300_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_15_gram4_run0 : Option (Grid 12) := box30300_15_gram4_run0Rows.map Grid.ofRows
theorem box30300_15_gram4_run0_eq : (box30300_15_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_15_gram4_run0 := by decide +kernel

theorem box30300_15_gram4_run : box30300_15_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_15_gram4_run0 :=
  box30300_15_gram4_run0_eq

def box30300_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram4_run0 0 0 5 6 (68516921194913) false).map Grid.toRows)
def box30300_15_gram4_left : Option (Grid 12) := box30300_15_gram4_leftRows.map Grid.ofRows
theorem box30300_15_gram4_left_eq : splitChild? row30300Orientation.signs box30300_15_gram4_run0 0 0 5 6 (68516921194913) false = box30300_15_gram4_left := by decide +kernel

def box30300_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram4_run0 0 0 5 6 (68516921194913) true).map Grid.toRows)
def box30300_15_gram4_right : Option (Grid 12) := box30300_15_gram4_rightRows.map Grid.ofRows
theorem box30300_15_gram4_right_eq : splitChild? row30300Orientation.signs box30300_15_gram4_run0 0 0 5 6 (68516921194913) true = box30300_15_gram4_right := by decide +kernel

def box30300_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram4_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_15_gram5_run0 : Option (Grid 12) := box30300_15_gram5_run0Rows.map Grid.ofRows
theorem box30300_15_gram5_run0_eq : (box30300_15_gram4_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_15_gram5_run0 := by decide +kernel

theorem box30300_15_gram5_run : box30300_15_gram4_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_15_gram5_run0 :=
  box30300_15_gram5_run0_eq

def box30300_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram5_run0 0 0 4 5 (91621142511007) false).map Grid.toRows)
def box30300_15_gram5_left : Option (Grid 12) := box30300_15_gram5_leftRows.map Grid.ofRows
theorem box30300_15_gram5_left_eq : splitChild? row30300Orientation.signs box30300_15_gram5_run0 0 0 4 5 (91621142511007) false = box30300_15_gram5_left := by decide +kernel

def box30300_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram5_run0 0 0 4 5 (91621142511007) true).map Grid.toRows)
def box30300_15_gram5_right : Option (Grid 12) := box30300_15_gram5_rightRows.map Grid.ofRows
theorem box30300_15_gram5_right_eq : splitChild? row30300Orientation.signs box30300_15_gram5_run0 0 0 4 5 (91621142511007) true = box30300_15_gram5_right := by decide +kernel

def box30300_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram5_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
def box30300_15_gram6_run0 : Option (Grid 12) := box30300_15_gram6_run0Rows.map Grid.ofRows
theorem box30300_15_gram6_run0_eq : (box30300_15_gram5_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_15_gram6_run0 := by decide +kernel

theorem box30300_15_gram6_run : box30300_15_gram5_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_15_gram6_run0 :=
  box30300_15_gram6_run0_eq

def box30300_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram6_run0 0 0 5 6 (49196646574257) false).map Grid.toRows)
def box30300_15_gram6_left : Option (Grid 12) := box30300_15_gram6_leftRows.map Grid.ofRows
theorem box30300_15_gram6_left_eq : splitChild? row30300Orientation.signs box30300_15_gram6_run0 0 0 5 6 (49196646574257) false = box30300_15_gram6_left := by decide +kernel

def box30300_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram6_run0 0 0 5 6 (49196646574257) true).map Grid.toRows)
def box30300_15_gram6_right : Option (Grid 12) := box30300_15_gram6_rightRows.map Grid.ofRows
theorem box30300_15_gram6_right_eq : splitChild? row30300Orientation.signs box30300_15_gram6_run0 0 0 5 6 (49196646574257) true = box30300_15_gram6_right := by decide +kernel

def box30300_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram5_right.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
def box30300_15_gram21_run0 : Option (Grid 12) := box30300_15_gram21_run0Rows.map Grid.ofRows
theorem box30300_15_gram21_run0_eq : (box30300_15_gram5_right.bind (run row30300Orientation.signs 1 0x9154)) = box30300_15_gram21_run0 := by decide +kernel

theorem box30300_15_gram21_run : box30300_15_gram5_right.bind (run row30300Orientation.signs 1 0x9154) = box30300_15_gram21_run0 :=
  box30300_15_gram21_run0_eq

def box30300_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram21_run0 0 0 5 6 (49196646574257) false).map Grid.toRows)
def box30300_15_gram21_left : Option (Grid 12) := box30300_15_gram21_leftRows.map Grid.ofRows
theorem box30300_15_gram21_left_eq : splitChild? row30300Orientation.signs box30300_15_gram21_run0 0 0 5 6 (49196646574257) false = box30300_15_gram21_left := by decide +kernel

def box30300_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram21_run0 0 0 5 6 (49196646574257) true).map Grid.toRows)
def box30300_15_gram21_right : Option (Grid 12) := box30300_15_gram21_rightRows.map Grid.ofRows
theorem box30300_15_gram21_right_eq : splitChild? row30300Orientation.signs box30300_15_gram21_run0 0 0 5 6 (49196646574257) true = box30300_15_gram21_right := by decide +kernel

theorem box30300_15_gram38_run : box30300_15_gram4_right.bind (run row30300Orientation.signs 0 0x0) = box30300_15_gram4_right :=
  run_from_zero row30300Orientation.signs 0 box30300_15_gram4_right

def box30300_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram4_right 0 0 4 5 (91621142511007) false).map Grid.toRows)
def box30300_15_gram38_left : Option (Grid 12) := box30300_15_gram38_leftRows.map Grid.ofRows
theorem box30300_15_gram38_left_eq : splitChild? row30300Orientation.signs box30300_15_gram4_right 0 0 4 5 (91621142511007) false = box30300_15_gram38_left := by decide +kernel

def box30300_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram4_right 0 0 4 5 (91621142511007) true).map Grid.toRows)
def box30300_15_gram38_right : Option (Grid 12) := box30300_15_gram38_rightRows.map Grid.ofRows
theorem box30300_15_gram38_right_eq : splitChild? row30300Orientation.signs box30300_15_gram4_right 0 0 4 5 (91621142511007) true = box30300_15_gram38_right := by decide +kernel

def box30300_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram38_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
def box30300_15_gram39_run0 : Option (Grid 12) := box30300_15_gram39_run0Rows.map Grid.ofRows
theorem box30300_15_gram39_run0_eq : (box30300_15_gram38_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_15_gram39_run0 := by decide +kernel

theorem box30300_15_gram39_run : box30300_15_gram38_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_15_gram39_run0 :=
  box30300_15_gram39_run0_eq

def box30300_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram39_run0 0 0 5 6 (87837195815569) false).map Grid.toRows)
def box30300_15_gram39_left : Option (Grid 12) := box30300_15_gram39_leftRows.map Grid.ofRows
theorem box30300_15_gram39_left_eq : splitChild? row30300Orientation.signs box30300_15_gram39_run0 0 0 5 6 (87837195815569) false = box30300_15_gram39_left := by decide +kernel

def box30300_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram39_run0 0 0 5 6 (87837195815569) true).map Grid.toRows)
def box30300_15_gram39_right : Option (Grid 12) := box30300_15_gram39_rightRows.map Grid.ofRows
theorem box30300_15_gram39_right_eq : splitChild? row30300Orientation.signs box30300_15_gram39_run0 0 0 5 6 (87837195815569) true = box30300_15_gram39_right := by decide +kernel

theorem box30300_15_gram57_run : box30300_15_gram39_right.bind (run row30300Orientation.signs 0 0x0) = box30300_15_gram39_right :=
  run_from_zero row30300Orientation.signs 0 box30300_15_gram39_right

def box30300_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram39_right 0 0 4 5 (81330347418106) false).map Grid.toRows)
def box30300_15_gram57_left : Option (Grid 12) := box30300_15_gram57_leftRows.map Grid.ofRows
theorem box30300_15_gram57_left_eq : splitChild? row30300Orientation.signs box30300_15_gram39_right 0 0 4 5 (81330347418106) false = box30300_15_gram57_left := by decide +kernel

def box30300_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram39_right 0 0 4 5 (81330347418106) true).map Grid.toRows)
def box30300_15_gram57_right : Option (Grid 12) := box30300_15_gram57_rightRows.map Grid.ofRows
theorem box30300_15_gram57_right_eq : splitChild? row30300Orientation.signs box30300_15_gram39_right 0 0 4 5 (81330347418106) true = box30300_15_gram57_right := by decide +kernel

def box30300_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram38_right.bind (run row30300Orientation.signs 2 0xa654a254))).map Grid.toRows)
def box30300_15_gram86_run0 : Option (Grid 12) := box30300_15_gram86_run0Rows.map Grid.ofRows
theorem box30300_15_gram86_run0_eq : (box30300_15_gram38_right.bind (run row30300Orientation.signs 2 0xa654a254)) = box30300_15_gram86_run0 := by decide +kernel

theorem box30300_15_gram86_run : box30300_15_gram38_right.bind (run row30300Orientation.signs 2 0xa654a254) = box30300_15_gram86_run0 :=
  box30300_15_gram86_run0_eq

def box30300_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram86_run0 0 0 5 6 (87837195815569) false).map Grid.toRows)
def box30300_15_gram86_left : Option (Grid 12) := box30300_15_gram86_leftRows.map Grid.ofRows
theorem box30300_15_gram86_left_eq : splitChild? row30300Orientation.signs box30300_15_gram86_run0 0 0 5 6 (87837195815569) false = box30300_15_gram86_left := by decide +kernel

def box30300_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram86_run0 0 0 5 6 (87837195815569) true).map Grid.toRows)
def box30300_15_gram86_right : Option (Grid 12) := box30300_15_gram86_rightRows.map Grid.ofRows
theorem box30300_15_gram86_right_eq : splitChild? row30300Orientation.signs box30300_15_gram86_run0 0 0 5 6 (87837195815569) true = box30300_15_gram86_right := by decide +kernel

def box30300_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram86_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_15_gram87_run0 : Option (Grid 12) := box30300_15_gram87_run0Rows.map Grid.ofRows
theorem box30300_15_gram87_run0_eq : (box30300_15_gram86_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_15_gram87_run0 := by decide +kernel

theorem box30300_15_gram87_run : box30300_15_gram86_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_15_gram87_run0 :=
  box30300_15_gram87_run0_eq

def box30300_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram87_run0 0 0 4 5 (101911937603908) false).map Grid.toRows)
def box30300_15_gram87_left : Option (Grid 12) := box30300_15_gram87_leftRows.map Grid.ofRows
theorem box30300_15_gram87_left_eq : splitChild? row30300Orientation.signs box30300_15_gram87_run0 0 0 4 5 (101911937603908) false = box30300_15_gram87_left := by decide +kernel

def box30300_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram87_run0 0 0 4 5 (101911937603908) true).map Grid.toRows)
def box30300_15_gram87_right : Option (Grid 12) := box30300_15_gram87_rightRows.map Grid.ofRows
theorem box30300_15_gram87_right_eq : splitChild? row30300Orientation.signs box30300_15_gram87_run0 0 0 4 5 (101911937603908) true = box30300_15_gram87_right := by decide +kernel

def box30300_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram0_right.bind (run row30300Orientation.signs 8 0x314040515486b465a254504265415041))).map Grid.toRows)
def box30300_15_gram138_run0 : Option (Grid 12) := box30300_15_gram138_run0Rows.map Grid.ofRows
theorem box30300_15_gram138_run0_eq : (box30300_15_gram0_right.bind (run row30300Orientation.signs 8 0x314040515486b465a254504265415041)) = box30300_15_gram138_run0 := by decide +kernel

theorem box30300_15_gram138_run : box30300_15_gram0_right.bind (run row30300Orientation.signs 8 0x314040515486b465a254504265415041) = box30300_15_gram138_run0 :=
  box30300_15_gram138_run0_eq

def box30300_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram138_run0 0 0 5 6 (81724897360431) false).map Grid.toRows)
def box30300_15_gram138_left : Option (Grid 12) := box30300_15_gram138_leftRows.map Grid.ofRows
theorem box30300_15_gram138_left_eq : splitChild? row30300Orientation.signs box30300_15_gram138_run0 0 0 5 6 (81724897360431) false = box30300_15_gram138_left := by decide +kernel

def box30300_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram138_run0 0 0 5 6 (81724897360431) true).map Grid.toRows)
def box30300_15_gram138_right : Option (Grid 12) := box30300_15_gram138_rightRows.map Grid.ofRows
theorem box30300_15_gram138_right_eq : splitChild? row30300Orientation.signs box30300_15_gram138_run0 0 0 5 6 (81724897360431) true = box30300_15_gram138_right := by decide +kernel

theorem box30300_15_gram139_run : box30300_15_gram138_left.bind (run row30300Orientation.signs 0 0x0) = box30300_15_gram138_left :=
  run_from_zero row30300Orientation.signs 0 box30300_15_gram138_left

def box30300_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram138_left 0 0 5 6 (55800634657016) false).map Grid.toRows)
def box30300_15_gram139_left : Option (Grid 12) := box30300_15_gram139_leftRows.map Grid.ofRows
theorem box30300_15_gram139_left_eq : splitChild? row30300Orientation.signs box30300_15_gram138_left 0 0 5 6 (55800634657016) false = box30300_15_gram139_left := by decide +kernel

def box30300_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram138_left 0 0 5 6 (55800634657016) true).map Grid.toRows)
def box30300_15_gram139_right : Option (Grid 12) := box30300_15_gram139_rightRows.map Grid.ofRows
theorem box30300_15_gram139_right_eq : splitChild? row30300Orientation.signs box30300_15_gram138_left 0 0 5 6 (55800634657016) true = box30300_15_gram139_right := by decide +kernel

def box30300_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram139_left.bind (run row30300Orientation.signs 6 0x326053105486316553625062))).map Grid.toRows)
def box30300_15_gram140_run0 : Option (Grid 12) := box30300_15_gram140_run0Rows.map Grid.ofRows
theorem box30300_15_gram140_run0_eq : (box30300_15_gram139_left.bind (run row30300Orientation.signs 6 0x326053105486316553625062)) = box30300_15_gram140_run0 := by decide +kernel

theorem box30300_15_gram140_run : box30300_15_gram139_left.bind (run row30300Orientation.signs 6 0x326053105486316553625062) = box30300_15_gram140_run0 :=
  box30300_15_gram140_run0_eq

def box30300_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram140_run0 0 0 4 5 (132697834575949) false).map Grid.toRows)
def box30300_15_gram140_left : Option (Grid 12) := box30300_15_gram140_leftRows.map Grid.ofRows
theorem box30300_15_gram140_left_eq : splitChild? row30300Orientation.signs box30300_15_gram140_run0 0 0 4 5 (132697834575949) false = box30300_15_gram140_left := by decide +kernel

def box30300_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram140_run0 0 0 4 5 (132697834575949) true).map Grid.toRows)
def box30300_15_gram140_right : Option (Grid 12) := box30300_15_gram140_rightRows.map Grid.ofRows
theorem box30300_15_gram140_right_eq : splitChild? row30300Orientation.signs box30300_15_gram140_run0 0 0 4 5 (132697834575949) true = box30300_15_gram140_right := by decide +kernel

def box30300_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram139_right.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
def box30300_15_gram153_run0 : Option (Grid 12) := box30300_15_gram153_run0Rows.map Grid.ofRows
theorem box30300_15_gram153_run0_eq : (box30300_15_gram139_right.bind (run row30300Orientation.signs 1 0x5486)) = box30300_15_gram153_run0 := by decide +kernel

theorem box30300_15_gram153_run : box30300_15_gram139_right.bind (run row30300Orientation.signs 1 0x5486) = box30300_15_gram153_run0 :=
  box30300_15_gram153_run0_eq

def box30300_15_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram153_run0 0 0 4 5 (126006950153860) false).map Grid.toRows)
def box30300_15_gram153_left : Option (Grid 12) := box30300_15_gram153_leftRows.map Grid.ofRows
theorem box30300_15_gram153_left_eq : splitChild? row30300Orientation.signs box30300_15_gram153_run0 0 0 4 5 (126006950153860) false = box30300_15_gram153_left := by decide +kernel

def box30300_15_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram153_run0 0 0 4 5 (126006950153860) true).map Grid.toRows)
def box30300_15_gram153_right : Option (Grid 12) := box30300_15_gram153_rightRows.map Grid.ofRows
theorem box30300_15_gram153_right_eq : splitChild? row30300Orientation.signs box30300_15_gram153_run0 0 0 4 5 (126006950153860) true = box30300_15_gram153_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
