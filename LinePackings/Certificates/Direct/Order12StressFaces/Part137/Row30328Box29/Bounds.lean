module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_29_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (209144703789039, 209329421742506)))).map Grid.toRows)
def box30328_29_start : Option (Grid 12) := box30328_29_startRows.map Grid.ofRows
theorem box30328_29_start_eq : (some (angleStart row30328Pattern row30328Cuts (209144703789039, 209329421742506))) = box30328_29_start := by decide +kernel

def box30328_29_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_29_gram0_run0 : Option (Grid 12) := box30328_29_gram0_run0Rows.map Grid.ofRows
theorem box30328_29_gram0_run0_eq : (box30328_29_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_29_gram0_run0 := by decide +kernel

theorem box30328_29_gram0_run : box30328_29_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_29_gram0_run0 :=
  box30328_29_gram0_run0_eq

def box30328_29_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram0_run0 0 0 0 5 (119328273203173) false).map Grid.toRows)
def box30328_29_gram0_left : Option (Grid 12) := box30328_29_gram0_leftRows.map Grid.ofRows
theorem box30328_29_gram0_left_eq : splitChild? row30328Orientation.signs box30328_29_gram0_run0 0 0 0 5 (119328273203173) false = box30328_29_gram0_left := by decide +kernel

def box30328_29_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram0_run0 0 0 0 5 (119328273203173) true).map Grid.toRows)
def box30328_29_gram0_right : Option (Grid 12) := box30328_29_gram0_rightRows.map Grid.ofRows
theorem box30328_29_gram0_right_eq : splitChild? row30328Orientation.signs box30328_29_gram0_run0 0 0 0 5 (119328273203173) true = box30328_29_gram0_right := by decide +kernel

theorem box30328_29_gram1_run : box30328_29_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram0_left

def box30328_29_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram0_left 0 0 0 7 (119328273203173) false).map Grid.toRows)
def box30328_29_gram1_left : Option (Grid 12) := box30328_29_gram1_leftRows.map Grid.ofRows
theorem box30328_29_gram1_left_eq : splitChild? row30328Orientation.signs box30328_29_gram0_left 0 0 0 7 (119328273203173) false = box30328_29_gram1_left := by decide +kernel

def box30328_29_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram0_left 0 0 0 7 (119328273203173) true).map Grid.toRows)
def box30328_29_gram1_right : Option (Grid 12) := box30328_29_gram1_rightRows.map Grid.ofRows
theorem box30328_29_gram1_right_eq : splitChild? row30328Orientation.signs box30328_29_gram0_left 0 0 0 7 (119328273203173) true = box30328_29_gram1_right := by decide +kernel

theorem box30328_29_gram2_run : box30328_29_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram1_left

def box30328_29_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram1_left 0 0 5 7 (-129446081705519) false).map Grid.toRows)
def box30328_29_gram2_left : Option (Grid 12) := box30328_29_gram2_leftRows.map Grid.ofRows
theorem box30328_29_gram2_left_eq : splitChild? row30328Orientation.signs box30328_29_gram1_left 0 0 5 7 (-129446081705519) false = box30328_29_gram2_left := by decide +kernel

def box30328_29_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram1_left 0 0 5 7 (-129446081705519) true).map Grid.toRows)
def box30328_29_gram2_right : Option (Grid 12) := box30328_29_gram2_rightRows.map Grid.ofRows
theorem box30328_29_gram2_right_eq : splitChild? row30328Orientation.signs box30328_29_gram1_left 0 0 5 7 (-129446081705519) true = box30328_29_gram2_right := by decide +kernel

def box30328_29_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram2_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_29_gram3_run0 : Option (Grid 12) := box30328_29_gram3_run0Rows.map Grid.ofRows
theorem box30328_29_gram3_run0_eq : (box30328_29_gram2_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_29_gram3_run0 := by decide +kernel

theorem box30328_29_gram3_run : box30328_29_gram2_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_29_gram3_run0 :=
  box30328_29_gram3_run0_eq

def box30328_29_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram3_run0 0 0 0 5 (74327698933506) false).map Grid.toRows)
def box30328_29_gram3_left : Option (Grid 12) := box30328_29_gram3_leftRows.map Grid.ofRows
theorem box30328_29_gram3_left_eq : splitChild? row30328Orientation.signs box30328_29_gram3_run0 0 0 0 5 (74327698933506) false = box30328_29_gram3_left := by decide +kernel

def box30328_29_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram3_run0 0 0 0 5 (74327698933506) true).map Grid.toRows)
def box30328_29_gram3_right : Option (Grid 12) := box30328_29_gram3_rightRows.map Grid.ofRows
theorem box30328_29_gram3_right_eq : splitChild? row30328Orientation.signs box30328_29_gram3_run0 0 0 0 5 (74327698933506) true = box30328_29_gram3_right := by decide +kernel

theorem box30328_29_gram5_run : box30328_29_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram3_right

def box30328_29_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram3_right 0 0 0 7 (74327698933506) false).map Grid.toRows)
def box30328_29_gram5_left : Option (Grid 12) := box30328_29_gram5_leftRows.map Grid.ofRows
theorem box30328_29_gram5_left_eq : splitChild? row30328Orientation.signs box30328_29_gram3_right 0 0 0 7 (74327698933506) false = box30328_29_gram5_left := by decide +kernel

def box30328_29_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram3_right 0 0 0 7 (74327698933506) true).map Grid.toRows)
def box30328_29_gram5_right : Option (Grid 12) := box30328_29_gram5_rightRows.map Grid.ofRows
theorem box30328_29_gram5_right_eq : splitChild? row30328Orientation.signs box30328_29_gram3_right 0 0 0 7 (74327698933506) true = box30328_29_gram5_right := by decide +kernel

def box30328_29_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram5_right.bind (run row30328Orientation.signs 3 0x72a6a6727230))).map Grid.toRows)
def box30328_29_gram23_run0 : Option (Grid 12) := box30328_29_gram23_run0Rows.map Grid.ofRows
theorem box30328_29_gram23_run0_eq : (box30328_29_gram5_right.bind (run row30328Orientation.signs 3 0x72a6a6727230)) = box30328_29_gram23_run0 := by decide +kernel

theorem box30328_29_gram23_run : box30328_29_gram5_right.bind (run row30328Orientation.signs 3 0x72a6a6727230) = box30328_29_gram23_run0 :=
  box30328_29_gram23_run0_eq

def box30328_29_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram23_run0 0 0 5 7 (-169387751724013) false).map Grid.toRows)
def box30328_29_gram23_left : Option (Grid 12) := box30328_29_gram23_leftRows.map Grid.ofRows
theorem box30328_29_gram23_left_eq : splitChild? row30328Orientation.signs box30328_29_gram23_run0 0 0 5 7 (-169387751724013) false = box30328_29_gram23_left := by decide +kernel

def box30328_29_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram23_run0 0 0 5 7 (-169387751724013) true).map Grid.toRows)
def box30328_29_gram23_right : Option (Grid 12) := box30328_29_gram23_rightRows.map Grid.ofRows
theorem box30328_29_gram23_right_eq : splitChild? row30328Orientation.signs box30328_29_gram23_run0 0 0 5 7 (-169387751724013) true = box30328_29_gram23_right := by decide +kernel

def box30328_29_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram23_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_29_gram24_run0 : Option (Grid 12) := box30328_29_gram24_run0Rows.map Grid.ofRows
theorem box30328_29_gram24_run0_eq : (box30328_29_gram23_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_29_gram24_run0 := by decide +kernel

theorem box30328_29_gram24_run : box30328_29_gram23_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_29_gram24_run0 :=
  box30328_29_gram24_run0_eq

def box30328_29_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram24_run0 0 0 0 5 (96827986068339) false).map Grid.toRows)
def box30328_29_gram24_left : Option (Grid 12) := box30328_29_gram24_leftRows.map Grid.ofRows
theorem box30328_29_gram24_left_eq : splitChild? row30328Orientation.signs box30328_29_gram24_run0 0 0 0 5 (96827986068339) false = box30328_29_gram24_left := by decide +kernel

def box30328_29_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram24_run0 0 0 0 5 (96827986068339) true).map Grid.toRows)
def box30328_29_gram24_right : Option (Grid 12) := box30328_29_gram24_rightRows.map Grid.ofRows
theorem box30328_29_gram24_right_eq : splitChild? row30328Orientation.signs box30328_29_gram24_run0 0 0 0 5 (96827986068339) true = box30328_29_gram24_right := by decide +kernel

def box30328_29_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram24_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_29_gram25_run0 : Option (Grid 12) := box30328_29_gram25_run0Rows.map Grid.ofRows
theorem box30328_29_gram25_run0_eq : (box30328_29_gram24_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram25_run0 := by decide +kernel

theorem box30328_29_gram25_run : box30328_29_gram24_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram25_run0 :=
  box30328_29_gram25_run0_eq

def box30328_29_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram25_run0 0 0 0 7 (96827986068339) false).map Grid.toRows)
def box30328_29_gram25_left : Option (Grid 12) := box30328_29_gram25_leftRows.map Grid.ofRows
theorem box30328_29_gram25_left_eq : splitChild? row30328Orientation.signs box30328_29_gram25_run0 0 0 0 7 (96827986068339) false = box30328_29_gram25_left := by decide +kernel

def box30328_29_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram25_run0 0 0 0 7 (96827986068339) true).map Grid.toRows)
def box30328_29_gram25_right : Option (Grid 12) := box30328_29_gram25_rightRows.map Grid.ofRows
theorem box30328_29_gram25_right_eq : splitChild? row30328Orientation.signs box30328_29_gram25_run0 0 0 0 7 (96827986068339) true = box30328_29_gram25_right := by decide +kernel

def box30328_29_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram25_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_29_gram41_run0 : Option (Grid 12) := box30328_29_gram41_run0Rows.map Grid.ofRows
theorem box30328_29_gram41_run0_eq : (box30328_29_gram25_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_29_gram41_run0 := by decide +kernel

theorem box30328_29_gram41_run : box30328_29_gram25_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_29_gram41_run0 :=
  box30328_29_gram41_run0_eq

def box30328_29_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram41_run0 0 0 5 7 (-189358586733260) false).map Grid.toRows)
def box30328_29_gram41_left : Option (Grid 12) := box30328_29_gram41_leftRows.map Grid.ofRows
theorem box30328_29_gram41_left_eq : splitChild? row30328Orientation.signs box30328_29_gram41_run0 0 0 5 7 (-189358586733260) false = box30328_29_gram41_left := by decide +kernel

def box30328_29_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram41_run0 0 0 5 7 (-189358586733260) true).map Grid.toRows)
def box30328_29_gram41_right : Option (Grid 12) := box30328_29_gram41_rightRows.map Grid.ofRows
theorem box30328_29_gram41_right_eq : splitChild? row30328Orientation.signs box30328_29_gram41_run0 0 0 5 7 (-189358586733260) true = box30328_29_gram41_right := by decide +kernel

def box30328_29_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram24_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
def box30328_29_gram58_run0 : Option (Grid 12) := box30328_29_gram58_run0Rows.map Grid.ofRows
theorem box30328_29_gram58_run0_eq : (box30328_29_gram24_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_29_gram58_run0 := by decide +kernel

theorem box30328_29_gram58_run : box30328_29_gram24_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_29_gram58_run0 :=
  box30328_29_gram58_run0_eq

def box30328_29_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram58_run0 0 0 0 7 (96827986068339) false).map Grid.toRows)
def box30328_29_gram58_left : Option (Grid 12) := box30328_29_gram58_leftRows.map Grid.ofRows
theorem box30328_29_gram58_left_eq : splitChild? row30328Orientation.signs box30328_29_gram58_run0 0 0 0 7 (96827986068339) false = box30328_29_gram58_left := by decide +kernel

def box30328_29_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram58_run0 0 0 0 7 (96827986068339) true).map Grid.toRows)
def box30328_29_gram58_right : Option (Grid 12) := box30328_29_gram58_rightRows.map Grid.ofRows
theorem box30328_29_gram58_right_eq : splitChild? row30328Orientation.signs box30328_29_gram58_run0 0 0 0 7 (96827986068339) true = box30328_29_gram58_right := by decide +kernel

theorem box30328_29_gram59_run : box30328_29_gram58_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram58_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram58_left

def box30328_29_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram58_left 0 0 5 7 (-189358586733260) false).map Grid.toRows)
def box30328_29_gram59_left : Option (Grid 12) := box30328_29_gram59_leftRows.map Grid.ofRows
theorem box30328_29_gram59_left_eq : splitChild? row30328Orientation.signs box30328_29_gram58_left 0 0 5 7 (-189358586733260) false = box30328_29_gram59_left := by decide +kernel

def box30328_29_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram58_left 0 0 5 7 (-189358586733260) true).map Grid.toRows)
def box30328_29_gram59_right : Option (Grid 12) := box30328_29_gram59_rightRows.map Grid.ofRows
theorem box30328_29_gram59_right_eq : splitChild? row30328Orientation.signs box30328_29_gram58_left 0 0 5 7 (-189358586733260) true = box30328_29_gram59_right := by decide +kernel

def box30328_29_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram59_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_29_gram60_run0 : Option (Grid 12) := box30328_29_gram60_run0Rows.map Grid.ofRows
theorem box30328_29_gram60_run0_eq : (box30328_29_gram59_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_29_gram60_run0 := by decide +kernel

theorem box30328_29_gram60_run : box30328_29_gram59_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_29_gram60_run0 :=
  box30328_29_gram60_run0_eq

def box30328_29_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram60_run0 0 0 0 5 (108078129635756) false).map Grid.toRows)
def box30328_29_gram60_left : Option (Grid 12) := box30328_29_gram60_leftRows.map Grid.ofRows
theorem box30328_29_gram60_left_eq : splitChild? row30328Orientation.signs box30328_29_gram60_run0 0 0 0 5 (108078129635756) false = box30328_29_gram60_left := by decide +kernel

def box30328_29_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram60_run0 0 0 0 5 (108078129635756) true).map Grid.toRows)
def box30328_29_gram60_right : Option (Grid 12) := box30328_29_gram60_rightRows.map Grid.ofRows
theorem box30328_29_gram60_right_eq : splitChild? row30328Orientation.signs box30328_29_gram60_run0 0 0 0 5 (108078129635756) true = box30328_29_gram60_right := by decide +kernel

def box30328_29_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram58_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_29_gram90_run0 : Option (Grid 12) := box30328_29_gram90_run0Rows.map Grid.ofRows
theorem box30328_29_gram90_run0_eq : (box30328_29_gram58_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_29_gram90_run0 := by decide +kernel

theorem box30328_29_gram90_run : box30328_29_gram58_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_29_gram90_run0 :=
  box30328_29_gram90_run0_eq

def box30328_29_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram90_run0 0 0 5 7 (-189358586733260) false).map Grid.toRows)
def box30328_29_gram90_left : Option (Grid 12) := box30328_29_gram90_leftRows.map Grid.ofRows
theorem box30328_29_gram90_left_eq : splitChild? row30328Orientation.signs box30328_29_gram90_run0 0 0 5 7 (-189358586733260) false = box30328_29_gram90_left := by decide +kernel

def box30328_29_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram90_run0 0 0 5 7 (-189358586733260) true).map Grid.toRows)
def box30328_29_gram90_right : Option (Grid 12) := box30328_29_gram90_rightRows.map Grid.ofRows
theorem box30328_29_gram90_right_eq : splitChild? row30328Orientation.signs box30328_29_gram90_run0 0 0 5 7 (-189358586733260) true = box30328_29_gram90_right := by decide +kernel

def box30328_29_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram90_left.bind (run row30328Orientation.signs 9 0xb3a772b5a1b5b2a5ba75a372637232707250))).map Grid.toRows)
def box30328_29_gram91_run0 : Option (Grid 12) := box30328_29_gram91_run0Rows.map Grid.ofRows
theorem box30328_29_gram91_run0_eq : (box30328_29_gram90_left.bind (run row30328Orientation.signs 9 0xb3a772b5a1b5b2a5ba75a372637232707250)) = box30328_29_gram91_run0 := by decide +kernel

theorem box30328_29_gram91_run : box30328_29_gram90_left.bind (run row30328Orientation.signs 9 0xb3a772b5a1b5b2a5ba75a372637232707250) = box30328_29_gram91_run0 :=
  box30328_29_gram91_run0_eq

def box30328_29_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram91_run0 0 0 0 5 (108078129635756) false).map Grid.toRows)
def box30328_29_gram91_left : Option (Grid 12) := box30328_29_gram91_leftRows.map Grid.ofRows
theorem box30328_29_gram91_left_eq : splitChild? row30328Orientation.signs box30328_29_gram91_run0 0 0 0 5 (108078129635756) false = box30328_29_gram91_left := by decide +kernel

def box30328_29_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram91_run0 0 0 0 5 (108078129635756) true).map Grid.toRows)
def box30328_29_gram91_right : Option (Grid 12) := box30328_29_gram91_rightRows.map Grid.ofRows
theorem box30328_29_gram91_right_eq : splitChild? row30328Orientation.signs box30328_29_gram91_run0 0 0 0 5 (108078129635756) true = box30328_29_gram91_right := by decide +kernel

def box30328_29_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_29_gram159_run0 : Option (Grid 12) := box30328_29_gram159_run0Rows.map Grid.ofRows
theorem box30328_29_gram159_run0_eq : (box30328_29_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_29_gram159_run0 := by decide +kernel

theorem box30328_29_gram159_run : box30328_29_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_29_gram159_run0 :=
  box30328_29_gram159_run0_eq

def box30328_29_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram159_run0 0 0 5 7 (-129446081705519) false).map Grid.toRows)
def box30328_29_gram159_left : Option (Grid 12) := box30328_29_gram159_leftRows.map Grid.ofRows
theorem box30328_29_gram159_left_eq : splitChild? row30328Orientation.signs box30328_29_gram159_run0 0 0 5 7 (-129446081705519) false = box30328_29_gram159_left := by decide +kernel

def box30328_29_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram159_run0 0 0 5 7 (-129446081705519) true).map Grid.toRows)
def box30328_29_gram159_right : Option (Grid 12) := box30328_29_gram159_rightRows.map Grid.ofRows
theorem box30328_29_gram159_right_eq : splitChild? row30328Orientation.signs box30328_29_gram159_run0 0 0 5 7 (-129446081705519) true = box30328_29_gram159_right := by decide +kernel

theorem box30328_29_gram160_run : box30328_29_gram159_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram159_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram159_left

def box30328_29_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram159_left 0 0 0 5 (74327698933506) false).map Grid.toRows)
def box30328_29_gram160_left : Option (Grid 12) := box30328_29_gram160_leftRows.map Grid.ofRows
theorem box30328_29_gram160_left_eq : splitChild? row30328Orientation.signs box30328_29_gram159_left 0 0 0 5 (74327698933506) false = box30328_29_gram160_left := by decide +kernel

def box30328_29_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram159_left 0 0 0 5 (74327698933506) true).map Grid.toRows)
def box30328_29_gram160_right : Option (Grid 12) := box30328_29_gram160_rightRows.map Grid.ofRows
theorem box30328_29_gram160_right_eq : splitChild? row30328Orientation.signs box30328_29_gram159_left 0 0 0 5 (74327698933506) true = box30328_29_gram160_right := by decide +kernel

theorem box30328_29_gram162_run : box30328_29_gram160_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram160_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram160_right

def box30328_29_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram160_right 0 0 0 7 (164328847472839) false).map Grid.toRows)
def box30328_29_gram162_left : Option (Grid 12) := box30328_29_gram162_leftRows.map Grid.ofRows
theorem box30328_29_gram162_left_eq : splitChild? row30328Orientation.signs box30328_29_gram160_right 0 0 0 7 (164328847472839) false = box30328_29_gram162_left := by decide +kernel

def box30328_29_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram160_right 0 0 0 7 (164328847472839) true).map Grid.toRows)
def box30328_29_gram162_right : Option (Grid 12) := box30328_29_gram162_rightRows.map Grid.ofRows
theorem box30328_29_gram162_right_eq : splitChild? row30328Orientation.signs box30328_29_gram160_right 0 0 0 7 (164328847472839) true = box30328_29_gram162_right := by decide +kernel

def box30328_29_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram162_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_29_gram163_run0 : Option (Grid 12) := box30328_29_gram163_run0Rows.map Grid.ofRows
theorem box30328_29_gram163_run0_eq : (box30328_29_gram162_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_29_gram163_run0 := by decide +kernel

theorem box30328_29_gram163_run : box30328_29_gram162_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_29_gram163_run0 :=
  box30328_29_gram163_run0_eq

def box30328_29_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram163_run0 0 0 5 7 (-169387751724013) false).map Grid.toRows)
def box30328_29_gram163_left : Option (Grid 12) := box30328_29_gram163_leftRows.map Grid.ofRows
theorem box30328_29_gram163_left_eq : splitChild? row30328Orientation.signs box30328_29_gram163_run0 0 0 5 7 (-169387751724013) false = box30328_29_gram163_left := by decide +kernel

def box30328_29_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram163_run0 0 0 5 7 (-169387751724013) true).map Grid.toRows)
def box30328_29_gram163_right : Option (Grid 12) := box30328_29_gram163_rightRows.map Grid.ofRows
theorem box30328_29_gram163_right_eq : splitChild? row30328Orientation.signs box30328_29_gram163_run0 0 0 5 7 (-169387751724013) true = box30328_29_gram163_right := by decide +kernel

def box30328_29_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_29_gram230_run0 : Option (Grid 12) := box30328_29_gram230_run0Rows.map Grid.ofRows
theorem box30328_29_gram230_run0_eq : (box30328_29_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_29_gram230_run0 := by decide +kernel

theorem box30328_29_gram230_run : box30328_29_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_29_gram230_run0 :=
  box30328_29_gram230_run0_eq

def box30328_29_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram230_run0 0 0 0 7 (119328273203173) false).map Grid.toRows)
def box30328_29_gram230_left : Option (Grid 12) := box30328_29_gram230_leftRows.map Grid.ofRows
theorem box30328_29_gram230_left_eq : splitChild? row30328Orientation.signs box30328_29_gram230_run0 0 0 0 7 (119328273203173) false = box30328_29_gram230_left := by decide +kernel

def box30328_29_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram230_run0 0 0 0 7 (119328273203173) true).map Grid.toRows)
def box30328_29_gram230_right : Option (Grid 12) := box30328_29_gram230_rightRows.map Grid.ofRows
theorem box30328_29_gram230_right_eq : splitChild? row30328Orientation.signs box30328_29_gram230_run0 0 0 0 7 (119328273203173) true = box30328_29_gram230_right := by decide +kernel

theorem box30328_29_gram231_run : box30328_29_gram230_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram230_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram230_left

def box30328_29_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram230_left 0 0 5 7 (-129446081705519) false).map Grid.toRows)
def box30328_29_gram231_left : Option (Grid 12) := box30328_29_gram231_leftRows.map Grid.ofRows
theorem box30328_29_gram231_left_eq : splitChild? row30328Orientation.signs box30328_29_gram230_left 0 0 5 7 (-129446081705519) false = box30328_29_gram231_left := by decide +kernel

def box30328_29_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram230_left 0 0 5 7 (-129446081705519) true).map Grid.toRows)
def box30328_29_gram231_right : Option (Grid 12) := box30328_29_gram231_rightRows.map Grid.ofRows
theorem box30328_29_gram231_right_eq : splitChild? row30328Orientation.signs box30328_29_gram230_left 0 0 5 7 (-129446081705519) true = box30328_29_gram231_right := by decide +kernel

def box30328_29_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram231_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_29_gram232_run0 : Option (Grid 12) := box30328_29_gram232_run0Rows.map Grid.ofRows
theorem box30328_29_gram232_run0_eq : (box30328_29_gram231_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_29_gram232_run0 := by decide +kernel

theorem box30328_29_gram232_run : box30328_29_gram231_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_29_gram232_run0 :=
  box30328_29_gram232_run0_eq

def box30328_29_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram232_run0 0 0 0 5 (164328847472839) false).map Grid.toRows)
def box30328_29_gram232_left : Option (Grid 12) := box30328_29_gram232_leftRows.map Grid.ofRows
theorem box30328_29_gram232_left_eq : splitChild? row30328Orientation.signs box30328_29_gram232_run0 0 0 0 5 (164328847472839) false = box30328_29_gram232_left := by decide +kernel

def box30328_29_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram232_run0 0 0 0 5 (164328847472839) true).map Grid.toRows)
def box30328_29_gram232_right : Option (Grid 12) := box30328_29_gram232_rightRows.map Grid.ofRows
theorem box30328_29_gram232_right_eq : splitChild? row30328Orientation.signs box30328_29_gram232_run0 0 0 0 5 (164328847472839) true = box30328_29_gram232_right := by decide +kernel

theorem box30328_29_gram233_run : box30328_29_gram232_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram232_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram232_left

def box30328_29_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram232_left 0 0 0 7 (74327698933506) false).map Grid.toRows)
def box30328_29_gram233_left : Option (Grid 12) := box30328_29_gram233_leftRows.map Grid.ofRows
theorem box30328_29_gram233_left_eq : splitChild? row30328Orientation.signs box30328_29_gram232_left 0 0 0 7 (74327698933506) false = box30328_29_gram233_left := by decide +kernel

def box30328_29_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram232_left 0 0 0 7 (74327698933506) true).map Grid.toRows)
def box30328_29_gram233_right : Option (Grid 12) := box30328_29_gram233_rightRows.map Grid.ofRows
theorem box30328_29_gram233_right_eq : splitChild? row30328Orientation.signs box30328_29_gram232_left 0 0 0 7 (74327698933506) true = box30328_29_gram233_right := by decide +kernel

theorem box30328_29_gram234_run : box30328_29_gram233_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram233_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram233_left

def box30328_29_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram233_left 0 0 5 7 (-169387751724013) false).map Grid.toRows)
def box30328_29_gram234_left : Option (Grid 12) := box30328_29_gram234_leftRows.map Grid.ofRows
theorem box30328_29_gram234_left_eq : splitChild? row30328Orientation.signs box30328_29_gram233_left 0 0 5 7 (-169387751724013) false = box30328_29_gram234_left := by decide +kernel

def box30328_29_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram233_left 0 0 5 7 (-169387751724013) true).map Grid.toRows)
def box30328_29_gram234_right : Option (Grid 12) := box30328_29_gram234_rightRows.map Grid.ofRows
theorem box30328_29_gram234_right_eq : splitChild? row30328Orientation.signs box30328_29_gram233_left 0 0 5 7 (-169387751724013) true = box30328_29_gram234_right := by decide +kernel

def box30328_29_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram234_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_29_gram235_run0 : Option (Grid 12) := box30328_29_gram235_run0Rows.map Grid.ofRows
theorem box30328_29_gram235_run0_eq : (box30328_29_gram234_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_29_gram235_run0 := by decide +kernel

theorem box30328_29_gram235_run : box30328_29_gram234_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_29_gram235_run0 :=
  box30328_29_gram235_run0_eq

def box30328_29_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram235_run0 0 0 0 5 (141828560338006) false).map Grid.toRows)
def box30328_29_gram235_left : Option (Grid 12) := box30328_29_gram235_leftRows.map Grid.ofRows
theorem box30328_29_gram235_left_eq : splitChild? row30328Orientation.signs box30328_29_gram235_run0 0 0 0 5 (141828560338006) false = box30328_29_gram235_left := by decide +kernel

def box30328_29_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram235_run0 0 0 0 5 (141828560338006) true).map Grid.toRows)
def box30328_29_gram235_right : Option (Grid 12) := box30328_29_gram235_rightRows.map Grid.ofRows
theorem box30328_29_gram235_right_eq : splitChild? row30328Orientation.signs box30328_29_gram235_run0 0 0 0 5 (141828560338006) true = box30328_29_gram235_right := by decide +kernel

def box30328_29_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram233_right.bind (run row30328Orientation.signs 4 0xa67272a6a6727230))).map Grid.toRows)
def box30328_29_gram279_run0 : Option (Grid 12) := box30328_29_gram279_run0Rows.map Grid.ofRows
theorem box30328_29_gram279_run0_eq : (box30328_29_gram233_right.bind (run row30328Orientation.signs 4 0xa67272a6a6727230)) = box30328_29_gram279_run0 := by decide +kernel

theorem box30328_29_gram279_run : box30328_29_gram233_right.bind (run row30328Orientation.signs 4 0xa67272a6a6727230) = box30328_29_gram279_run0 :=
  box30328_29_gram279_run0_eq

def box30328_29_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram279_run0 0 0 5 7 (-169387751724013) false).map Grid.toRows)
def box30328_29_gram279_left : Option (Grid 12) := box30328_29_gram279_leftRows.map Grid.ofRows
theorem box30328_29_gram279_left_eq : splitChild? row30328Orientation.signs box30328_29_gram279_run0 0 0 5 7 (-169387751724013) false = box30328_29_gram279_left := by decide +kernel

def box30328_29_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram279_run0 0 0 5 7 (-169387751724013) true).map Grid.toRows)
def box30328_29_gram279_right : Option (Grid 12) := box30328_29_gram279_rightRows.map Grid.ofRows
theorem box30328_29_gram279_right_eq : splitChild? row30328Orientation.signs box30328_29_gram279_run0 0 0 5 7 (-169387751724013) true = box30328_29_gram279_right := by decide +kernel

theorem box30328_29_gram280_run : box30328_29_gram279_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram279_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram279_left

def box30328_29_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram279_left 0 0 0 7 (96827986068339) false).map Grid.toRows)
def box30328_29_gram280_left : Option (Grid 12) := box30328_29_gram280_leftRows.map Grid.ofRows
theorem box30328_29_gram280_left_eq : splitChild? row30328Orientation.signs box30328_29_gram279_left 0 0 0 7 (96827986068339) false = box30328_29_gram280_left := by decide +kernel

def box30328_29_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram279_left 0 0 0 7 (96827986068339) true).map Grid.toRows)
def box30328_29_gram280_right : Option (Grid 12) := box30328_29_gram280_rightRows.map Grid.ofRows
theorem box30328_29_gram280_right_eq : splitChild? row30328Orientation.signs box30328_29_gram279_left 0 0 0 7 (96827986068339) true = box30328_29_gram280_right := by decide +kernel

theorem box30328_29_gram281_run : box30328_29_gram280_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram280_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram280_left

def box30328_29_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram280_left 0 0 0 5 (141828560338006) false).map Grid.toRows)
def box30328_29_gram281_left : Option (Grid 12) := box30328_29_gram281_leftRows.map Grid.ofRows
theorem box30328_29_gram281_left_eq : splitChild? row30328Orientation.signs box30328_29_gram280_left 0 0 0 5 (141828560338006) false = box30328_29_gram281_left := by decide +kernel

def box30328_29_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram280_left 0 0 0 5 (141828560338006) true).map Grid.toRows)
def box30328_29_gram281_right : Option (Grid 12) := box30328_29_gram281_rightRows.map Grid.ofRows
theorem box30328_29_gram281_right_eq : splitChild? row30328Orientation.signs box30328_29_gram280_left 0 0 0 5 (141828560338006) true = box30328_29_gram281_right := by decide +kernel

theorem box30328_29_gram282_run : box30328_29_gram281_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram281_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram281_left

def box30328_29_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram281_left 0 0 5 7 (-189358586733260) false).map Grid.toRows)
def box30328_29_gram282_left : Option (Grid 12) := box30328_29_gram282_leftRows.map Grid.ofRows
theorem box30328_29_gram282_left_eq : splitChild? row30328Orientation.signs box30328_29_gram281_left 0 0 5 7 (-189358586733260) false = box30328_29_gram282_left := by decide +kernel

def box30328_29_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram281_left 0 0 5 7 (-189358586733260) true).map Grid.toRows)
def box30328_29_gram282_right : Option (Grid 12) := box30328_29_gram282_rightRows.map Grid.ofRows
theorem box30328_29_gram282_right_eq : splitChild? row30328Orientation.signs box30328_29_gram281_left 0 0 5 7 (-189358586733260) true = box30328_29_gram282_right := by decide +kernel

def box30328_29_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram282_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_29_gram283_run0 : Option (Grid 12) := box30328_29_gram283_run0Rows.map Grid.ofRows
theorem box30328_29_gram283_run0_eq : (box30328_29_gram282_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_29_gram283_run0 := by decide +kernel

theorem box30328_29_gram283_run : box30328_29_gram282_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_29_gram283_run0 :=
  box30328_29_gram283_run0_eq

def box30328_29_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram283_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
def box30328_29_gram283_left : Option (Grid 12) := box30328_29_gram283_leftRows.map Grid.ofRows
theorem box30328_29_gram283_left_eq : splitChild? row30328Orientation.signs box30328_29_gram283_run0 0 0 0 5 (130578416770589) false = box30328_29_gram283_left := by decide +kernel

def box30328_29_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram283_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
def box30328_29_gram283_right : Option (Grid 12) := box30328_29_gram283_rightRows.map Grid.ofRows
theorem box30328_29_gram283_right_eq : splitChild? row30328Orientation.signs box30328_29_gram283_run0 0 0 0 5 (130578416770589) true = box30328_29_gram283_right := by decide +kernel

def box30328_29_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram283_left.bind (run row30328Orientation.signs 5 0x4210b0a5b052a0512150))).map Grid.toRows)
def box30328_29_gram284_run0 : Option (Grid 12) := box30328_29_gram284_run0Rows.map Grid.ofRows
theorem box30328_29_gram284_run0_eq : (box30328_29_gram283_left.bind (run row30328Orientation.signs 5 0x4210b0a5b052a0512150)) = box30328_29_gram284_run0 := by decide +kernel

theorem box30328_29_gram284_run : box30328_29_gram283_left.bind (run row30328Orientation.signs 5 0x4210b0a5b052a0512150) = box30328_29_gram284_run0 :=
  box30328_29_gram284_run0_eq

def box30328_29_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram284_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
def box30328_29_gram284_left : Option (Grid 12) := box30328_29_gram284_leftRows.map Grid.ofRows
theorem box30328_29_gram284_left_eq : splitChild? row30328Orientation.signs box30328_29_gram284_run0 0 0 0 7 (85577842500922) false = box30328_29_gram284_left := by decide +kernel

def box30328_29_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram284_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
def box30328_29_gram284_right : Option (Grid 12) := box30328_29_gram284_rightRows.map Grid.ofRows
theorem box30328_29_gram284_right_eq : splitChild? row30328Orientation.signs box30328_29_gram284_run0 0 0 0 7 (85577842500922) true = box30328_29_gram284_right := by decide +kernel

def box30328_29_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram280_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_29_gram346_run0 : Option (Grid 12) := box30328_29_gram346_run0Rows.map Grid.ofRows
theorem box30328_29_gram346_run0_eq : (box30328_29_gram280_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_29_gram346_run0 := by decide +kernel

theorem box30328_29_gram346_run : box30328_29_gram280_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_29_gram346_run0 :=
  box30328_29_gram346_run0_eq

def box30328_29_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram346_run0 0 0 0 5 (141828560338006) false).map Grid.toRows)
def box30328_29_gram346_left : Option (Grid 12) := box30328_29_gram346_leftRows.map Grid.ofRows
theorem box30328_29_gram346_left_eq : splitChild? row30328Orientation.signs box30328_29_gram346_run0 0 0 0 5 (141828560338006) false = box30328_29_gram346_left := by decide +kernel

def box30328_29_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram346_run0 0 0 0 5 (141828560338006) true).map Grid.toRows)
def box30328_29_gram346_right : Option (Grid 12) := box30328_29_gram346_rightRows.map Grid.ofRows
theorem box30328_29_gram346_right_eq : splitChild? row30328Orientation.signs box30328_29_gram346_run0 0 0 0 5 (141828560338006) true = box30328_29_gram346_right := by decide +kernel

def box30328_29_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram346_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_29_gram347_run0 : Option (Grid 12) := box30328_29_gram347_run0Rows.map Grid.ofRows
theorem box30328_29_gram347_run0_eq : (box30328_29_gram346_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram347_run0 := by decide +kernel

theorem box30328_29_gram347_run : box30328_29_gram346_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram347_run0 :=
  box30328_29_gram347_run0_eq

def box30328_29_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram347_run0 0 0 5 7 (-189358586733260) false).map Grid.toRows)
def box30328_29_gram347_left : Option (Grid 12) := box30328_29_gram347_leftRows.map Grid.ofRows
theorem box30328_29_gram347_left_eq : splitChild? row30328Orientation.signs box30328_29_gram347_run0 0 0 5 7 (-189358586733260) false = box30328_29_gram347_left := by decide +kernel

def box30328_29_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram347_run0 0 0 5 7 (-189358586733260) true).map Grid.toRows)
def box30328_29_gram347_right : Option (Grid 12) := box30328_29_gram347_rightRows.map Grid.ofRows
theorem box30328_29_gram347_right_eq : splitChild? row30328Orientation.signs box30328_29_gram347_run0 0 0 5 7 (-189358586733260) true = box30328_29_gram347_right := by decide +kernel

def box30328_29_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram347_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_29_gram359_run0 : Option (Grid 12) := box30328_29_gram359_run0Rows.map Grid.ofRows
theorem box30328_29_gram359_run0_eq : (box30328_29_gram347_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_29_gram359_run0 := by decide +kernel

theorem box30328_29_gram359_run : box30328_29_gram347_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_29_gram359_run0 :=
  box30328_29_gram359_run0_eq

def box30328_29_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram359_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
def box30328_29_gram359_left : Option (Grid 12) := box30328_29_gram359_leftRows.map Grid.ofRows
theorem box30328_29_gram359_left_eq : splitChild? row30328Orientation.signs box30328_29_gram359_run0 0 0 0 7 (108078129635756) false = box30328_29_gram359_left := by decide +kernel

def box30328_29_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram359_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
def box30328_29_gram359_right : Option (Grid 12) := box30328_29_gram359_rightRows.map Grid.ofRows
theorem box30328_29_gram359_right_eq : splitChild? row30328Orientation.signs box30328_29_gram359_run0 0 0 0 7 (108078129635756) true = box30328_29_gram359_right := by decide +kernel

def box30328_29_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram279_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_29_gram389_run0 : Option (Grid 12) := box30328_29_gram389_run0Rows.map Grid.ofRows
theorem box30328_29_gram389_run0_eq : (box30328_29_gram279_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_29_gram389_run0 := by decide +kernel

theorem box30328_29_gram389_run : box30328_29_gram279_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_29_gram389_run0 :=
  box30328_29_gram389_run0_eq

def box30328_29_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram389_run0 0 0 0 7 (96827986068339) false).map Grid.toRows)
def box30328_29_gram389_left : Option (Grid 12) := box30328_29_gram389_leftRows.map Grid.ofRows
theorem box30328_29_gram389_left_eq : splitChild? row30328Orientation.signs box30328_29_gram389_run0 0 0 0 7 (96827986068339) false = box30328_29_gram389_left := by decide +kernel

def box30328_29_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram389_run0 0 0 0 7 (96827986068339) true).map Grid.toRows)
def box30328_29_gram389_right : Option (Grid 12) := box30328_29_gram389_rightRows.map Grid.ofRows
theorem box30328_29_gram389_right_eq : splitChild? row30328Orientation.signs box30328_29_gram389_run0 0 0 0 7 (96827986068339) true = box30328_29_gram389_right := by decide +kernel

def box30328_29_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram389_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_29_gram401_run0 : Option (Grid 12) := box30328_29_gram401_run0Rows.map Grid.ofRows
theorem box30328_29_gram401_run0_eq : (box30328_29_gram389_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_29_gram401_run0 := by decide +kernel

theorem box30328_29_gram401_run : box30328_29_gram389_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_29_gram401_run0 :=
  box30328_29_gram401_run0_eq

def box30328_29_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram401_run0 0 0 0 5 (141828560338006) false).map Grid.toRows)
def box30328_29_gram401_left : Option (Grid 12) := box30328_29_gram401_leftRows.map Grid.ofRows
theorem box30328_29_gram401_left_eq : splitChild? row30328Orientation.signs box30328_29_gram401_run0 0 0 0 5 (141828560338006) false = box30328_29_gram401_left := by decide +kernel

def box30328_29_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram401_run0 0 0 0 5 (141828560338006) true).map Grid.toRows)
def box30328_29_gram401_right : Option (Grid 12) := box30328_29_gram401_rightRows.map Grid.ofRows
theorem box30328_29_gram401_right_eq : splitChild? row30328Orientation.signs box30328_29_gram401_run0 0 0 0 5 (141828560338006) true = box30328_29_gram401_right := by decide +kernel

theorem box30328_29_gram421_run : box30328_29_gram401_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram401_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram401_right

def box30328_29_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram401_right 0 0 5 7 (-149416916714766) false).map Grid.toRows)
def box30328_29_gram421_left : Option (Grid 12) := box30328_29_gram421_leftRows.map Grid.ofRows
theorem box30328_29_gram421_left_eq : splitChild? row30328Orientation.signs box30328_29_gram401_right 0 0 5 7 (-149416916714766) false = box30328_29_gram421_left := by decide +kernel

def box30328_29_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram401_right 0 0 5 7 (-149416916714766) true).map Grid.toRows)
def box30328_29_gram421_right : Option (Grid 12) := box30328_29_gram421_rightRows.map Grid.ofRows
theorem box30328_29_gram421_right_eq : splitChild? row30328Orientation.signs box30328_29_gram401_right 0 0 5 7 (-149416916714766) true = box30328_29_gram421_right := by decide +kernel

theorem box30328_29_gram450_run : box30328_29_gram232_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram232_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram232_right

def box30328_29_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram232_right 0 0 0 7 (74327698933506) false).map Grid.toRows)
def box30328_29_gram450_left : Option (Grid 12) := box30328_29_gram450_leftRows.map Grid.ofRows
theorem box30328_29_gram450_left_eq : splitChild? row30328Orientation.signs box30328_29_gram232_right 0 0 0 7 (74327698933506) false = box30328_29_gram450_left := by decide +kernel

def box30328_29_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram232_right 0 0 0 7 (74327698933506) true).map Grid.toRows)
def box30328_29_gram450_right : Option (Grid 12) := box30328_29_gram450_rightRows.map Grid.ofRows
theorem box30328_29_gram450_right_eq : splitChild? row30328Orientation.signs box30328_29_gram232_right 0 0 0 7 (74327698933506) true = box30328_29_gram450_right := by decide +kernel

theorem box30328_29_gram451_run : box30328_29_gram450_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram450_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram450_left

def box30328_29_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram450_left 0 0 5 7 (-169387751724013) false).map Grid.toRows)
def box30328_29_gram451_left : Option (Grid 12) := box30328_29_gram451_leftRows.map Grid.ofRows
theorem box30328_29_gram451_left_eq : splitChild? row30328Orientation.signs box30328_29_gram450_left 0 0 5 7 (-169387751724013) false = box30328_29_gram451_left := by decide +kernel

def box30328_29_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram450_left 0 0 5 7 (-169387751724013) true).map Grid.toRows)
def box30328_29_gram451_right : Option (Grid 12) := box30328_29_gram451_rightRows.map Grid.ofRows
theorem box30328_29_gram451_right_eq : splitChild? row30328Orientation.signs box30328_29_gram450_left 0 0 5 7 (-169387751724013) true = box30328_29_gram451_right := by decide +kernel

def box30328_29_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram451_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_29_gram452_run0 : Option (Grid 12) := box30328_29_gram452_run0Rows.map Grid.ofRows
theorem box30328_29_gram452_run0_eq : (box30328_29_gram451_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_29_gram452_run0 := by decide +kernel

theorem box30328_29_gram452_run : box30328_29_gram451_left.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_29_gram452_run0 :=
  box30328_29_gram452_run0_eq

def box30328_29_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram452_run0 0 0 0 5 (186829134607672) false).map Grid.toRows)
def box30328_29_gram452_left : Option (Grid 12) := box30328_29_gram452_leftRows.map Grid.ofRows
theorem box30328_29_gram452_left_eq : splitChild? row30328Orientation.signs box30328_29_gram452_run0 0 0 0 5 (186829134607672) false = box30328_29_gram452_left := by decide +kernel

def box30328_29_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram452_run0 0 0 0 5 (186829134607672) true).map Grid.toRows)
def box30328_29_gram452_right : Option (Grid 12) := box30328_29_gram452_rightRows.map Grid.ofRows
theorem box30328_29_gram452_right_eq : splitChild? row30328Orientation.signs box30328_29_gram452_run0 0 0 0 5 (186829134607672) true = box30328_29_gram452_right := by decide +kernel

def box30328_29_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram452_left.bind (run row30328Orientation.signs 3 0x6120a0512150))).map Grid.toRows)
def box30328_29_gram453_run0 : Option (Grid 12) := box30328_29_gram453_run0Rows.map Grid.ofRows
theorem box30328_29_gram453_run0_eq : (box30328_29_gram452_left.bind (run row30328Orientation.signs 3 0x6120a0512150)) = box30328_29_gram453_run0 := by decide +kernel

theorem box30328_29_gram453_run : box30328_29_gram452_left.bind (run row30328Orientation.signs 3 0x6120a0512150) = box30328_29_gram453_run0 :=
  box30328_29_gram453_run0_eq

def box30328_29_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram453_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
def box30328_29_gram453_left : Option (Grid 12) := box30328_29_gram453_leftRows.map Grid.ofRows
theorem box30328_29_gram453_left_eq : splitChild? row30328Orientation.signs box30328_29_gram453_run0 0 0 0 7 (51827411798673) false = box30328_29_gram453_left := by decide +kernel

def box30328_29_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram453_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
def box30328_29_gram453_right : Option (Grid 12) := box30328_29_gram453_rightRows.map Grid.ofRows
theorem box30328_29_gram453_right_eq : splitChild? row30328Orientation.signs box30328_29_gram453_run0 0 0 0 7 (51827411798673) true = box30328_29_gram453_right := by decide +kernel

theorem box30328_29_gram463_run : box30328_29_gram453_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram453_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram453_right

def box30328_29_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram453_right 0 0 5 7 (-189358586733260) false).map Grid.toRows)
def box30328_29_gram463_left : Option (Grid 12) := box30328_29_gram463_leftRows.map Grid.ofRows
theorem box30328_29_gram463_left_eq : splitChild? row30328Orientation.signs box30328_29_gram453_right 0 0 5 7 (-189358586733260) false = box30328_29_gram463_left := by decide +kernel

def box30328_29_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram453_right 0 0 5 7 (-189358586733260) true).map Grid.toRows)
def box30328_29_gram463_right : Option (Grid 12) := box30328_29_gram463_rightRows.map Grid.ofRows
theorem box30328_29_gram463_right_eq : splitChild? row30328Orientation.signs box30328_29_gram453_right 0 0 5 7 (-189358586733260) true = box30328_29_gram463_right := by decide +kernel

def box30328_29_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram452_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
def box30328_29_gram480_run0 : Option (Grid 12) := box30328_29_gram480_run0Rows.map Grid.ofRows
theorem box30328_29_gram480_run0_eq : (box30328_29_gram452_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_29_gram480_run0 := by decide +kernel

theorem box30328_29_gram480_run : box30328_29_gram452_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_29_gram480_run0 :=
  box30328_29_gram480_run0_eq

def box30328_29_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram480_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
def box30328_29_gram480_left : Option (Grid 12) := box30328_29_gram480_leftRows.map Grid.ofRows
theorem box30328_29_gram480_left_eq : splitChild? row30328Orientation.signs box30328_29_gram480_run0 0 0 0 7 (51827411798673) false = box30328_29_gram480_left := by decide +kernel

def box30328_29_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram480_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
def box30328_29_gram480_right : Option (Grid 12) := box30328_29_gram480_rightRows.map Grid.ofRows
theorem box30328_29_gram480_right_eq : splitChild? row30328Orientation.signs box30328_29_gram480_run0 0 0 0 7 (51827411798673) true = box30328_29_gram480_right := by decide +kernel

theorem box30328_29_gram481_run : box30328_29_gram480_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram480_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram480_left

def box30328_29_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram480_left 0 0 5 7 (-189358586733260) false).map Grid.toRows)
def box30328_29_gram481_left : Option (Grid 12) := box30328_29_gram481_leftRows.map Grid.ofRows
theorem box30328_29_gram481_left_eq : splitChild? row30328Orientation.signs box30328_29_gram480_left 0 0 5 7 (-189358586733260) false = box30328_29_gram481_left := by decide +kernel

def box30328_29_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram480_left 0 0 5 7 (-189358586733260) true).map Grid.toRows)
def box30328_29_gram481_right : Option (Grid 12) := box30328_29_gram481_rightRows.map Grid.ofRows
theorem box30328_29_gram481_right_eq : splitChild? row30328Orientation.signs box30328_29_gram480_left 0 0 5 7 (-189358586733260) true = box30328_29_gram481_right := by decide +kernel

def box30328_29_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram451_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_29_gram501_run0 : Option (Grid 12) := box30328_29_gram501_run0Rows.map Grid.ofRows
theorem box30328_29_gram501_run0_eq : (box30328_29_gram451_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_29_gram501_run0 := by decide +kernel

theorem box30328_29_gram501_run : box30328_29_gram451_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_29_gram501_run0 :=
  box30328_29_gram501_run0_eq

def box30328_29_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram501_run0 0 0 0 5 (186829134607672) false).map Grid.toRows)
def box30328_29_gram501_left : Option (Grid 12) := box30328_29_gram501_leftRows.map Grid.ofRows
theorem box30328_29_gram501_left_eq : splitChild? row30328Orientation.signs box30328_29_gram501_run0 0 0 0 5 (186829134607672) false = box30328_29_gram501_left := by decide +kernel

def box30328_29_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram501_run0 0 0 0 5 (186829134607672) true).map Grid.toRows)
def box30328_29_gram501_right : Option (Grid 12) := box30328_29_gram501_rightRows.map Grid.ofRows
theorem box30328_29_gram501_right_eq : splitChild? row30328Orientation.signs box30328_29_gram501_run0 0 0 0 5 (186829134607672) true = box30328_29_gram501_right := by decide +kernel

def box30328_29_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram501_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_29_gram513_run0 : Option (Grid 12) := box30328_29_gram513_run0Rows.map Grid.ofRows
theorem box30328_29_gram513_run0_eq : (box30328_29_gram501_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram513_run0 := by decide +kernel

theorem box30328_29_gram513_run : box30328_29_gram501_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram513_run0 :=
  box30328_29_gram513_run0_eq

def box30328_29_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram513_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
def box30328_29_gram513_left : Option (Grid 12) := box30328_29_gram513_leftRows.map Grid.ofRows
theorem box30328_29_gram513_left_eq : splitChild? row30328Orientation.signs box30328_29_gram513_run0 0 0 0 7 (51827411798673) false = box30328_29_gram513_left := by decide +kernel

def box30328_29_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram513_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
def box30328_29_gram513_right : Option (Grid 12) := box30328_29_gram513_rightRows.map Grid.ofRows
theorem box30328_29_gram513_right_eq : splitChild? row30328Orientation.signs box30328_29_gram513_run0 0 0 0 7 (51827411798673) true = box30328_29_gram513_right := by decide +kernel

theorem box30328_29_gram525_run : box30328_29_gram513_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram513_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram513_right

def box30328_29_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram513_right 0 0 5 7 (-149416916714766) false).map Grid.toRows)
def box30328_29_gram525_left : Option (Grid 12) := box30328_29_gram525_leftRows.map Grid.ofRows
theorem box30328_29_gram525_left_eq : splitChild? row30328Orientation.signs box30328_29_gram513_right 0 0 5 7 (-149416916714766) false = box30328_29_gram525_left := by decide +kernel

def box30328_29_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram513_right 0 0 5 7 (-149416916714766) true).map Grid.toRows)
def box30328_29_gram525_right : Option (Grid 12) := box30328_29_gram525_rightRows.map Grid.ofRows
theorem box30328_29_gram525_right_eq : splitChild? row30328Orientation.signs box30328_29_gram513_right 0 0 5 7 (-149416916714766) true = box30328_29_gram525_right := by decide +kernel

def box30328_29_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram525_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75))).map Grid.toRows)
def box30328_29_gram543_run0 : Option (Grid 12) := box30328_29_gram543_run0Rows.map Grid.ofRows
theorem box30328_29_gram543_run0_eq : (box30328_29_gram525_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75)) = box30328_29_gram543_run0 := by decide +kernel

theorem box30328_29_gram543_run : box30328_29_gram525_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75) = box30328_29_gram543_run0 :=
  box30328_29_gram543_run0_eq

def box30328_29_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram543_run0 0 0 0 5 (198079278175089) false).map Grid.toRows)
def box30328_29_gram543_left : Option (Grid 12) := box30328_29_gram543_leftRows.map Grid.ofRows
theorem box30328_29_gram543_left_eq : splitChild? row30328Orientation.signs box30328_29_gram543_run0 0 0 0 5 (198079278175089) false = box30328_29_gram543_left := by decide +kernel

def box30328_29_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram543_run0 0 0 0 5 (198079278175089) true).map Grid.toRows)
def box30328_29_gram543_right : Option (Grid 12) := box30328_29_gram543_rightRows.map Grid.ofRows
theorem box30328_29_gram543_right_eq : splitChild? row30328Orientation.signs box30328_29_gram543_run0 0 0 0 5 (198079278175089) true = box30328_29_gram543_right := by decide +kernel

def box30328_29_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram543_right.bind (run row30328Orientation.signs 7 0xa67272a672b571a5a152b2512150))).map Grid.toRows)
def box30328_29_gram547_run0 : Option (Grid 12) := box30328_29_gram547_run0Rows.map Grid.ofRows
theorem box30328_29_gram547_run0_eq : (box30328_29_gram543_right.bind (run row30328Orientation.signs 7 0xa67272a672b571a5a152b2512150)) = box30328_29_gram547_run0 := by decide +kernel

theorem box30328_29_gram547_run : box30328_29_gram543_right.bind (run row30328Orientation.signs 7 0xa67272a672b571a5a152b2512150) = box30328_29_gram547_run0 :=
  box30328_29_gram547_run0_eq

def box30328_29_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram547_run0 0 0 0 7 (63077555366089) false).map Grid.toRows)
def box30328_29_gram547_left : Option (Grid 12) := box30328_29_gram547_leftRows.map Grid.ofRows
theorem box30328_29_gram547_left_eq : splitChild? row30328Orientation.signs box30328_29_gram547_run0 0 0 0 7 (63077555366089) false = box30328_29_gram547_left := by decide +kernel

def box30328_29_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram547_run0 0 0 0 7 (63077555366089) true).map Grid.toRows)
def box30328_29_gram547_right : Option (Grid 12) := box30328_29_gram547_rightRows.map Grid.ofRows
theorem box30328_29_gram547_right_eq : splitChild? row30328Orientation.signs box30328_29_gram547_run0 0 0 0 7 (63077555366089) true = box30328_29_gram547_right := by decide +kernel

def box30328_29_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram450_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_29_gram558_run0 : Option (Grid 12) := box30328_29_gram558_run0Rows.map Grid.ofRows
theorem box30328_29_gram558_run0_eq : (box30328_29_gram450_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_29_gram558_run0 := by decide +kernel

theorem box30328_29_gram558_run : box30328_29_gram450_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_29_gram558_run0 :=
  box30328_29_gram558_run0_eq

def box30328_29_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram558_run0 0 0 5 7 (-169387751724013) false).map Grid.toRows)
def box30328_29_gram558_left : Option (Grid 12) := box30328_29_gram558_leftRows.map Grid.ofRows
theorem box30328_29_gram558_left_eq : splitChild? row30328Orientation.signs box30328_29_gram558_run0 0 0 5 7 (-169387751724013) false = box30328_29_gram558_left := by decide +kernel

def box30328_29_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram558_run0 0 0 5 7 (-169387751724013) true).map Grid.toRows)
def box30328_29_gram558_right : Option (Grid 12) := box30328_29_gram558_rightRows.map Grid.ofRows
theorem box30328_29_gram558_right_eq : splitChild? row30328Orientation.signs box30328_29_gram558_run0 0 0 5 7 (-169387751724013) true = box30328_29_gram558_right := by decide +kernel

theorem box30328_29_gram572_run : box30328_29_gram558_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram558_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram558_right

def box30328_29_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram558_right 0 0 0 5 (186829134607672) false).map Grid.toRows)
def box30328_29_gram572_left : Option (Grid 12) := box30328_29_gram572_leftRows.map Grid.ofRows
theorem box30328_29_gram572_left_eq : splitChild? row30328Orientation.signs box30328_29_gram558_right 0 0 0 5 (186829134607672) false = box30328_29_gram572_left := by decide +kernel

def box30328_29_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram558_right 0 0 0 5 (186829134607672) true).map Grid.toRows)
def box30328_29_gram572_right : Option (Grid 12) := box30328_29_gram572_rightRows.map Grid.ofRows
theorem box30328_29_gram572_right_eq : splitChild? row30328Orientation.signs box30328_29_gram558_right 0 0 0 5 (186829134607672) true = box30328_29_gram572_right := by decide +kernel

theorem box30328_29_gram573_run : box30328_29_gram572_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram572_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram572_left

def box30328_29_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram572_left 0 0 0 7 (96827986068339) false).map Grid.toRows)
def box30328_29_gram573_left : Option (Grid 12) := box30328_29_gram573_leftRows.map Grid.ofRows
theorem box30328_29_gram573_left_eq : splitChild? row30328Orientation.signs box30328_29_gram572_left 0 0 0 7 (96827986068339) false = box30328_29_gram573_left := by decide +kernel

def box30328_29_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram572_left 0 0 0 7 (96827986068339) true).map Grid.toRows)
def box30328_29_gram573_right : Option (Grid 12) := box30328_29_gram573_rightRows.map Grid.ofRows
theorem box30328_29_gram573_right_eq : splitChild? row30328Orientation.signs box30328_29_gram572_left 0 0 0 7 (96827986068339) true = box30328_29_gram573_right := by decide +kernel

theorem box30328_29_gram574_run : box30328_29_gram573_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram573_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram573_left

def box30328_29_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram573_left 0 0 5 7 (-149416916714766) false).map Grid.toRows)
def box30328_29_gram574_left : Option (Grid 12) := box30328_29_gram574_leftRows.map Grid.ofRows
theorem box30328_29_gram574_left_eq : splitChild? row30328Orientation.signs box30328_29_gram573_left 0 0 5 7 (-149416916714766) false = box30328_29_gram574_left := by decide +kernel

def box30328_29_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram573_left 0 0 5 7 (-149416916714766) true).map Grid.toRows)
def box30328_29_gram574_right : Option (Grid 12) := box30328_29_gram574_rightRows.map Grid.ofRows
theorem box30328_29_gram574_right_eq : splitChild? row30328Orientation.signs box30328_29_gram573_left 0 0 5 7 (-149416916714766) true = box30328_29_gram574_right := by decide +kernel

theorem box30328_29_gram620_run : box30328_29_gram572_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram572_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram572_right

def box30328_29_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram572_right 0 0 0 7 (96827986068339) false).map Grid.toRows)
def box30328_29_gram620_left : Option (Grid 12) := box30328_29_gram620_leftRows.map Grid.ofRows
theorem box30328_29_gram620_left_eq : splitChild? row30328Orientation.signs box30328_29_gram572_right 0 0 0 7 (96827986068339) false = box30328_29_gram620_left := by decide +kernel

def box30328_29_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram572_right 0 0 0 7 (96827986068339) true).map Grid.toRows)
def box30328_29_gram620_right : Option (Grid 12) := box30328_29_gram620_rightRows.map Grid.ofRows
theorem box30328_29_gram620_right_eq : splitChild? row30328Orientation.signs box30328_29_gram572_right 0 0 0 7 (96827986068339) true = box30328_29_gram620_right := by decide +kernel

theorem box30328_29_gram621_run : box30328_29_gram620_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram620_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram620_left

def box30328_29_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram620_left 0 0 5 7 (-149416916714766) false).map Grid.toRows)
def box30328_29_gram621_left : Option (Grid 12) := box30328_29_gram621_leftRows.map Grid.ofRows
theorem box30328_29_gram621_left_eq : splitChild? row30328Orientation.signs box30328_29_gram620_left 0 0 5 7 (-149416916714766) false = box30328_29_gram621_left := by decide +kernel

def box30328_29_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram620_left 0 0 5 7 (-149416916714766) true).map Grid.toRows)
def box30328_29_gram621_right : Option (Grid 12) := box30328_29_gram621_rightRows.map Grid.ofRows
theorem box30328_29_gram621_right_eq : splitChild? row30328Orientation.signs box30328_29_gram620_left 0 0 5 7 (-149416916714766) true = box30328_29_gram621_right := by decide +kernel

def box30328_29_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram621_right.bind (run row30328Orientation.signs 2 0xa6b7ba75))).map Grid.toRows)
def box30328_29_gram629_run0 : Option (Grid 12) := box30328_29_gram629_run0Rows.map Grid.ofRows
theorem box30328_29_gram629_run0_eq : (box30328_29_gram621_right.bind (run row30328Orientation.signs 2 0xa6b7ba75)) = box30328_29_gram629_run0 := by decide +kernel

theorem box30328_29_gram629_run : box30328_29_gram621_right.bind (run row30328Orientation.signs 2 0xa6b7ba75) = box30328_29_gram629_run0 :=
  box30328_29_gram629_run0_eq

def box30328_29_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram629_run0 0 0 0 5 (198079278175089) false).map Grid.toRows)
def box30328_29_gram629_left : Option (Grid 12) := box30328_29_gram629_leftRows.map Grid.ofRows
theorem box30328_29_gram629_left_eq : splitChild? row30328Orientation.signs box30328_29_gram629_run0 0 0 0 5 (198079278175089) false = box30328_29_gram629_left := by decide +kernel

def box30328_29_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram629_run0 0 0 0 5 (198079278175089) true).map Grid.toRows)
def box30328_29_gram629_right : Option (Grid 12) := box30328_29_gram629_rightRows.map Grid.ofRows
theorem box30328_29_gram629_right_eq : splitChild? row30328Orientation.signs box30328_29_gram629_run0 0 0 0 5 (198079278175089) true = box30328_29_gram629_right := by decide +kernel

def box30328_29_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram231_right.bind (run row30328Orientation.signs 3 0x65b775a665a7))).map Grid.toRows)
def box30328_29_gram651_run0 : Option (Grid 12) := box30328_29_gram651_run0Rows.map Grid.ofRows
theorem box30328_29_gram651_run0_eq : (box30328_29_gram231_right.bind (run row30328Orientation.signs 3 0x65b775a665a7)) = box30328_29_gram651_run0 := by decide +kernel

theorem box30328_29_gram651_run : box30328_29_gram231_right.bind (run row30328Orientation.signs 3 0x65b775a665a7) = box30328_29_gram651_run0 :=
  box30328_29_gram651_run0_eq

def box30328_29_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram651_run0 0 0 0 5 (164328847472839) false).map Grid.toRows)
def box30328_29_gram651_left : Option (Grid 12) := box30328_29_gram651_leftRows.map Grid.ofRows
theorem box30328_29_gram651_left_eq : splitChild? row30328Orientation.signs box30328_29_gram651_run0 0 0 0 5 (164328847472839) false = box30328_29_gram651_left := by decide +kernel

def box30328_29_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram651_run0 0 0 0 5 (164328847472839) true).map Grid.toRows)
def box30328_29_gram651_right : Option (Grid 12) := box30328_29_gram651_rightRows.map Grid.ofRows
theorem box30328_29_gram651_right_eq : splitChild? row30328Orientation.signs box30328_29_gram651_run0 0 0 0 5 (164328847472839) true = box30328_29_gram651_right := by decide +kernel

def box30328_29_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram651_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
def box30328_29_gram663_run0 : Option (Grid 12) := box30328_29_gram663_run0Rows.map Grid.ofRows
theorem box30328_29_gram663_run0_eq : (box30328_29_gram651_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_29_gram663_run0 := by decide +kernel

theorem box30328_29_gram663_run : box30328_29_gram651_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_29_gram663_run0 :=
  box30328_29_gram663_run0_eq

def box30328_29_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram663_run0 0 0 0 7 (74327698933506) false).map Grid.toRows)
def box30328_29_gram663_left : Option (Grid 12) := box30328_29_gram663_leftRows.map Grid.ofRows
theorem box30328_29_gram663_left_eq : splitChild? row30328Orientation.signs box30328_29_gram663_run0 0 0 0 7 (74327698933506) false = box30328_29_gram663_left := by decide +kernel

def box30328_29_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram663_run0 0 0 0 7 (74327698933506) true).map Grid.toRows)
def box30328_29_gram663_right : Option (Grid 12) := box30328_29_gram663_rightRows.map Grid.ofRows
theorem box30328_29_gram663_right_eq : splitChild? row30328Orientation.signs box30328_29_gram663_run0 0 0 0 7 (74327698933506) true = box30328_29_gram663_right := by decide +kernel

def box30328_29_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram230_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_29_gram710_run0 : Option (Grid 12) := box30328_29_gram710_run0Rows.map Grid.ofRows
theorem box30328_29_gram710_run0_eq : (box30328_29_gram230_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_29_gram710_run0 := by decide +kernel

theorem box30328_29_gram710_run : box30328_29_gram230_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_29_gram710_run0 :=
  box30328_29_gram710_run0_eq

def box30328_29_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram710_run0 0 0 5 7 (-129446081705519) false).map Grid.toRows)
def box30328_29_gram710_left : Option (Grid 12) := box30328_29_gram710_leftRows.map Grid.ofRows
theorem box30328_29_gram710_left_eq : splitChild? row30328Orientation.signs box30328_29_gram710_run0 0 0 5 7 (-129446081705519) false = box30328_29_gram710_left := by decide +kernel

def box30328_29_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram710_run0 0 0 5 7 (-129446081705519) true).map Grid.toRows)
def box30328_29_gram710_right : Option (Grid 12) := box30328_29_gram710_rightRows.map Grid.ofRows
theorem box30328_29_gram710_right_eq : splitChild? row30328Orientation.signs box30328_29_gram710_run0 0 0 5 7 (-129446081705519) true = box30328_29_gram710_right := by decide +kernel

def box30328_29_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram710_left.bind (run row30328Orientation.signs 1 0x6572))).map Grid.toRows)
def box30328_29_gram711_run0 : Option (Grid 12) := box30328_29_gram711_run0Rows.map Grid.ofRows
theorem box30328_29_gram711_run0_eq : (box30328_29_gram710_left.bind (run row30328Orientation.signs 1 0x6572)) = box30328_29_gram711_run0 := by decide +kernel

theorem box30328_29_gram711_run : box30328_29_gram710_left.bind (run row30328Orientation.signs 1 0x6572) = box30328_29_gram711_run0 :=
  box30328_29_gram711_run0_eq

def box30328_29_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram711_run0 0 0 0 5 (164328847472839) false).map Grid.toRows)
def box30328_29_gram711_left : Option (Grid 12) := box30328_29_gram711_leftRows.map Grid.ofRows
theorem box30328_29_gram711_left_eq : splitChild? row30328Orientation.signs box30328_29_gram711_run0 0 0 0 5 (164328847472839) false = box30328_29_gram711_left := by decide +kernel

def box30328_29_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram711_run0 0 0 0 5 (164328847472839) true).map Grid.toRows)
def box30328_29_gram711_right : Option (Grid 12) := box30328_29_gram711_rightRows.map Grid.ofRows
theorem box30328_29_gram711_right_eq : splitChild? row30328Orientation.signs box30328_29_gram711_run0 0 0 0 5 (164328847472839) true = box30328_29_gram711_right := by decide +kernel

theorem box30328_29_gram712_run : box30328_29_gram711_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram711_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram711_left

def box30328_29_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram711_left 0 0 0 7 (164328847472839) false).map Grid.toRows)
def box30328_29_gram712_left : Option (Grid 12) := box30328_29_gram712_leftRows.map Grid.ofRows
theorem box30328_29_gram712_left_eq : splitChild? row30328Orientation.signs box30328_29_gram711_left 0 0 0 7 (164328847472839) false = box30328_29_gram712_left := by decide +kernel

def box30328_29_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram711_left 0 0 0 7 (164328847472839) true).map Grid.toRows)
def box30328_29_gram712_right : Option (Grid 12) := box30328_29_gram712_rightRows.map Grid.ofRows
theorem box30328_29_gram712_right_eq : splitChild? row30328Orientation.signs box30328_29_gram711_left 0 0 0 7 (164328847472839) true = box30328_29_gram712_right := by decide +kernel

def box30328_29_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram712_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_29_gram713_run0 : Option (Grid 12) := box30328_29_gram713_run0Rows.map Grid.ofRows
theorem box30328_29_gram713_run0_eq : (box30328_29_gram712_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_29_gram713_run0 := by decide +kernel

theorem box30328_29_gram713_run : box30328_29_gram712_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_29_gram713_run0 :=
  box30328_29_gram713_run0_eq

def box30328_29_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram713_run0 0 0 5 7 (-169387751724013) false).map Grid.toRows)
def box30328_29_gram713_left : Option (Grid 12) := box30328_29_gram713_leftRows.map Grid.ofRows
theorem box30328_29_gram713_left_eq : splitChild? row30328Orientation.signs box30328_29_gram713_run0 0 0 5 7 (-169387751724013) false = box30328_29_gram713_left := by decide +kernel

def box30328_29_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram713_run0 0 0 5 7 (-169387751724013) true).map Grid.toRows)
def box30328_29_gram713_right : Option (Grid 12) := box30328_29_gram713_rightRows.map Grid.ofRows
theorem box30328_29_gram713_right_eq : splitChild? row30328Orientation.signs box30328_29_gram713_run0 0 0 5 7 (-169387751724013) true = box30328_29_gram713_right := by decide +kernel

def box30328_29_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram713_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
def box30328_29_gram725_run0 : Option (Grid 12) := box30328_29_gram725_run0Rows.map Grid.ofRows
theorem box30328_29_gram725_run0_eq : (box30328_29_gram713_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_29_gram725_run0 := by decide +kernel

theorem box30328_29_gram725_run : box30328_29_gram713_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_29_gram725_run0 :=
  box30328_29_gram725_run0_eq

def box30328_29_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram725_run0 0 0 0 5 (141828560338006) false).map Grid.toRows)
def box30328_29_gram725_left : Option (Grid 12) := box30328_29_gram725_leftRows.map Grid.ofRows
theorem box30328_29_gram725_left_eq : splitChild? row30328Orientation.signs box30328_29_gram725_run0 0 0 0 5 (141828560338006) false = box30328_29_gram725_left := by decide +kernel

def box30328_29_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram725_run0 0 0 0 5 (141828560338006) true).map Grid.toRows)
def box30328_29_gram725_right : Option (Grid 12) := box30328_29_gram725_rightRows.map Grid.ofRows
theorem box30328_29_gram725_right_eq : splitChild? row30328Orientation.signs box30328_29_gram725_run0 0 0 0 5 (141828560338006) true = box30328_29_gram725_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
