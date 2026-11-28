module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (205080908812778, 205265626766245)))).map Grid.toRows)
def box30328_7_start : Option (Grid 12) := box30328_7_startRows.map Grid.ofRows
theorem box30328_7_start_eq : (some (angleStart row30328Pattern row30328Cuts (205080908812778, 205265626766245))) = box30328_7_start := by decide +kernel

theorem box30328_7_gram0_run : box30328_7_start.bind (run row30328Orientation.signs 0 0x0) = box30328_7_start :=
  run_from_zero row30328Orientation.signs 0 box30328_7_start

def box30328_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_start 0 0 0 5 (111315993433102) false).map Grid.toRows)
def box30328_7_gram0_left : Option (Grid 12) := box30328_7_gram0_leftRows.map Grid.ofRows
theorem box30328_7_gram0_left_eq : splitChild? row30328Orientation.signs box30328_7_start 0 0 0 5 (111315993433102) false = box30328_7_gram0_left := by decide +kernel

def box30328_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_start 0 0 0 5 (111315993433102) true).map Grid.toRows)
def box30328_7_gram0_right : Option (Grid 12) := box30328_7_gram0_rightRows.map Grid.ofRows
theorem box30328_7_gram0_right_eq : splitChild? row30328Orientation.signs box30328_7_start 0 0 0 5 (111315993433102) true = box30328_7_gram0_right := by decide +kernel

def box30328_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
def box30328_7_gram1_run0 : Option (Grid 12) := box30328_7_gram1_run0Rows.map Grid.ofRows
theorem box30328_7_gram1_run0_eq : (box30328_7_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_7_gram1_run0 := by decide +kernel

theorem box30328_7_gram1_run : box30328_7_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_7_gram1_run0 :=
  box30328_7_gram1_run0_eq

def box30328_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram1_run0 0 0 0 7 (111315993433102) false).map Grid.toRows)
def box30328_7_gram1_left : Option (Grid 12) := box30328_7_gram1_leftRows.map Grid.ofRows
theorem box30328_7_gram1_left_eq : splitChild? row30328Orientation.signs box30328_7_gram1_run0 0 0 0 7 (111315993433102) false = box30328_7_gram1_left := by decide +kernel

def box30328_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram1_run0 0 0 0 7 (111315993433102) true).map Grid.toRows)
def box30328_7_gram1_right : Option (Grid 12) := box30328_7_gram1_rightRows.map Grid.ofRows
theorem box30328_7_gram1_right_eq : splitChild? row30328Orientation.signs box30328_7_gram1_run0 0 0 0 7 (111315993433102) true = box30328_7_gram1_right := by decide +kernel

theorem box30328_7_gram80_run : box30328_7_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram0_right

def box30328_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram0_right 0 0 0 7 (111315993433102) false).map Grid.toRows)
def box30328_7_gram80_left : Option (Grid 12) := box30328_7_gram80_leftRows.map Grid.ofRows
theorem box30328_7_gram80_left_eq : splitChild? row30328Orientation.signs box30328_7_gram0_right 0 0 0 7 (111315993433102) false = box30328_7_gram80_left := by decide +kernel

def box30328_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram0_right 0 0 0 7 (111315993433102) true).map Grid.toRows)
def box30328_7_gram80_right : Option (Grid 12) := box30328_7_gram80_rightRows.map Grid.ofRows
theorem box30328_7_gram80_right_eq : splitChild? row30328Orientation.signs box30328_7_gram0_right 0 0 0 7 (111315993433102) true = box30328_7_gram80_right := by decide +kernel

theorem box30328_7_gram81_run : box30328_7_gram80_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram80_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram80_left

def box30328_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram80_left 0 0 5 7 (-115044865380636) false).map Grid.toRows)
def box30328_7_gram81_left : Option (Grid 12) := box30328_7_gram81_leftRows.map Grid.ofRows
theorem box30328_7_gram81_left_eq : splitChild? row30328Orientation.signs box30328_7_gram80_left 0 0 5 7 (-115044865380636) false = box30328_7_gram81_left := by decide +kernel

def box30328_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram80_left 0 0 5 7 (-115044865380636) true).map Grid.toRows)
def box30328_7_gram81_right : Option (Grid 12) := box30328_7_gram81_rightRows.map Grid.ofRows
theorem box30328_7_gram81_right_eq : splitChild? row30328Orientation.signs box30328_7_gram80_left 0 0 5 7 (-115044865380636) true = box30328_7_gram81_right := by decide +kernel

theorem box30328_7_gram82_run : box30328_7_gram81_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram81_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram81_left

def box30328_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram81_left 0 0 0 5 (158290810099673) false).map Grid.toRows)
def box30328_7_gram82_left : Option (Grid 12) := box30328_7_gram82_leftRows.map Grid.ofRows
theorem box30328_7_gram82_left_eq : splitChild? row30328Orientation.signs box30328_7_gram81_left 0 0 0 5 (158290810099673) false = box30328_7_gram82_left := by decide +kernel

def box30328_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram81_left 0 0 0 5 (158290810099673) true).map Grid.toRows)
def box30328_7_gram82_right : Option (Grid 12) := box30328_7_gram82_rightRows.map Grid.ofRows
theorem box30328_7_gram82_right_eq : splitChild? row30328Orientation.signs box30328_7_gram81_left 0 0 0 5 (158290810099673) true = box30328_7_gram82_right := by decide +kernel

def box30328_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram82_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_7_gram83_run0 : Option (Grid 12) := box30328_7_gram83_run0Rows.map Grid.ofRows
theorem box30328_7_gram83_run0_eq : (box30328_7_gram82_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_7_gram83_run0 := by decide +kernel

theorem box30328_7_gram83_run : box30328_7_gram82_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_7_gram83_run0 :=
  box30328_7_gram83_run0_eq

def box30328_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram83_run0 0 0 0 7 (64341176766531) false).map Grid.toRows)
def box30328_7_gram83_left : Option (Grid 12) := box30328_7_gram83_leftRows.map Grid.ofRows
theorem box30328_7_gram83_left_eq : splitChild? row30328Orientation.signs box30328_7_gram83_run0 0 0 0 7 (64341176766531) false = box30328_7_gram83_left := by decide +kernel

def box30328_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram83_run0 0 0 0 7 (64341176766531) true).map Grid.toRows)
def box30328_7_gram83_right : Option (Grid 12) := box30328_7_gram83_rightRows.map Grid.ofRows
theorem box30328_7_gram83_right_eq : splitChild? row30328Orientation.signs box30328_7_gram83_run0 0 0 0 7 (64341176766531) true = box30328_7_gram83_right := by decide +kernel

theorem box30328_7_gram91_run : box30328_7_gram83_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram83_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram83_right

def box30328_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram83_right 0 0 5 7 (-160155246073441) false).map Grid.toRows)
def box30328_7_gram91_left : Option (Grid 12) := box30328_7_gram91_leftRows.map Grid.ofRows
theorem box30328_7_gram91_left_eq : splitChild? row30328Orientation.signs box30328_7_gram83_right 0 0 5 7 (-160155246073441) false = box30328_7_gram91_left := by decide +kernel

def box30328_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram83_right 0 0 5 7 (-160155246073441) true).map Grid.toRows)
def box30328_7_gram91_right : Option (Grid 12) := box30328_7_gram91_rightRows.map Grid.ofRows
theorem box30328_7_gram91_right_eq : splitChild? row30328Orientation.signs box30328_7_gram83_right 0 0 5 7 (-160155246073441) true = box30328_7_gram91_right := by decide +kernel

def box30328_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram91_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_7_gram92_run0 : Option (Grid 12) := box30328_7_gram92_run0Rows.map Grid.ofRows
theorem box30328_7_gram92_run0_eq : (box30328_7_gram91_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_7_gram92_run0 := by decide +kernel

theorem box30328_7_gram92_run : box30328_7_gram91_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_7_gram92_run0 :=
  box30328_7_gram92_run0_eq

def box30328_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram92_run0 0 0 0 5 (134803401766387) false).map Grid.toRows)
def box30328_7_gram92_left : Option (Grid 12) := box30328_7_gram92_leftRows.map Grid.ofRows
theorem box30328_7_gram92_left_eq : splitChild? row30328Orientation.signs box30328_7_gram92_run0 0 0 0 5 (134803401766387) false = box30328_7_gram92_left := by decide +kernel

def box30328_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram92_run0 0 0 0 5 (134803401766387) true).map Grid.toRows)
def box30328_7_gram92_right : Option (Grid 12) := box30328_7_gram92_rightRows.map Grid.ofRows
theorem box30328_7_gram92_right_eq : splitChild? row30328Orientation.signs box30328_7_gram92_run0 0 0 0 5 (134803401766387) true = box30328_7_gram92_right := by decide +kernel

theorem box30328_7_gram134_run : box30328_7_gram82_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram82_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram82_right

def box30328_7_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram82_right 0 0 0 7 (64341176766531) false).map Grid.toRows)
def box30328_7_gram134_left : Option (Grid 12) := box30328_7_gram134_leftRows.map Grid.ofRows
theorem box30328_7_gram134_left_eq : splitChild? row30328Orientation.signs box30328_7_gram82_right 0 0 0 7 (64341176766531) false = box30328_7_gram134_left := by decide +kernel

def box30328_7_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram82_right 0 0 0 7 (64341176766531) true).map Grid.toRows)
def box30328_7_gram134_right : Option (Grid 12) := box30328_7_gram134_rightRows.map Grid.ofRows
theorem box30328_7_gram134_right_eq : splitChild? row30328Orientation.signs box30328_7_gram82_right 0 0 0 7 (64341176766531) true = box30328_7_gram134_right := by decide +kernel

def box30328_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram134_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_7_gram158_run0 : Option (Grid 12) := box30328_7_gram158_run0Rows.map Grid.ofRows
theorem box30328_7_gram158_run0_eq : (box30328_7_gram134_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_7_gram158_run0 := by decide +kernel

theorem box30328_7_gram158_run : box30328_7_gram134_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_7_gram158_run0 :=
  box30328_7_gram158_run0_eq

def box30328_7_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram158_run0 0 0 5 7 (-160155246073441) false).map Grid.toRows)
def box30328_7_gram158_left : Option (Grid 12) := box30328_7_gram158_leftRows.map Grid.ofRows
theorem box30328_7_gram158_left_eq : splitChild? row30328Orientation.signs box30328_7_gram158_run0 0 0 5 7 (-160155246073441) false = box30328_7_gram158_left := by decide +kernel

def box30328_7_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram158_run0 0 0 5 7 (-160155246073441) true).map Grid.toRows)
def box30328_7_gram158_right : Option (Grid 12) := box30328_7_gram158_rightRows.map Grid.ofRows
theorem box30328_7_gram158_right_eq : splitChild? row30328Orientation.signs box30328_7_gram158_run0 0 0 5 7 (-160155246073441) true = box30328_7_gram158_right := by decide +kernel

theorem box30328_7_gram178_run : box30328_7_gram158_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram158_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram158_right

def box30328_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram158_right 0 0 0 5 (181778218432959) false).map Grid.toRows)
def box30328_7_gram178_left : Option (Grid 12) := box30328_7_gram178_leftRows.map Grid.ofRows
theorem box30328_7_gram178_left_eq : splitChild? row30328Orientation.signs box30328_7_gram158_right 0 0 0 5 (181778218432959) false = box30328_7_gram178_left := by decide +kernel

def box30328_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram158_right 0 0 0 5 (181778218432959) true).map Grid.toRows)
def box30328_7_gram178_right : Option (Grid 12) := box30328_7_gram178_rightRows.map Grid.ofRows
theorem box30328_7_gram178_right_eq : splitChild? row30328Orientation.signs box30328_7_gram158_right 0 0 0 5 (181778218432959) true = box30328_7_gram178_right := by decide +kernel

def box30328_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram80_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_7_gram230_run0 : Option (Grid 12) := box30328_7_gram230_run0Rows.map Grid.ofRows
theorem box30328_7_gram230_run0_eq : (box30328_7_gram80_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_7_gram230_run0 := by decide +kernel

theorem box30328_7_gram230_run : box30328_7_gram80_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_7_gram230_run0 :=
  box30328_7_gram230_run0_eq

def box30328_7_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram230_run0 0 0 5 7 (-115044865380636) false).map Grid.toRows)
def box30328_7_gram230_left : Option (Grid 12) := box30328_7_gram230_leftRows.map Grid.ofRows
theorem box30328_7_gram230_left_eq : splitChild? row30328Orientation.signs box30328_7_gram230_run0 0 0 5 7 (-115044865380636) false = box30328_7_gram230_left := by decide +kernel

def box30328_7_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram230_run0 0 0 5 7 (-115044865380636) true).map Grid.toRows)
def box30328_7_gram230_right : Option (Grid 12) := box30328_7_gram230_rightRows.map Grid.ofRows
theorem box30328_7_gram230_right_eq : splitChild? row30328Orientation.signs box30328_7_gram230_run0 0 0 5 7 (-115044865380636) true = box30328_7_gram230_right := by decide +kernel

def box30328_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram230_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_7_gram231_run0 : Option (Grid 12) := box30328_7_gram231_run0Rows.map Grid.ofRows
theorem box30328_7_gram231_run0_eq : (box30328_7_gram230_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_7_gram231_run0 := by decide +kernel

theorem box30328_7_gram231_run : box30328_7_gram230_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_7_gram231_run0 :=
  box30328_7_gram231_run0_eq

def box30328_7_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram231_run0 0 0 0 5 (158290810099673) false).map Grid.toRows)
def box30328_7_gram231_left : Option (Grid 12) := box30328_7_gram231_leftRows.map Grid.ofRows
theorem box30328_7_gram231_left_eq : splitChild? row30328Orientation.signs box30328_7_gram231_run0 0 0 0 5 (158290810099673) false = box30328_7_gram231_left := by decide +kernel

def box30328_7_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram231_run0 0 0 0 5 (158290810099673) true).map Grid.toRows)
def box30328_7_gram231_right : Option (Grid 12) := box30328_7_gram231_rightRows.map Grid.ofRows
theorem box30328_7_gram231_right_eq : splitChild? row30328Orientation.signs box30328_7_gram231_run0 0 0 0 5 (158290810099673) true = box30328_7_gram231_right := by decide +kernel

theorem box30328_7_gram232_run : box30328_7_gram231_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram231_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram231_left

def box30328_7_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram231_left 0 0 0 7 (158290810099673) false).map Grid.toRows)
def box30328_7_gram232_left : Option (Grid 12) := box30328_7_gram232_leftRows.map Grid.ofRows
theorem box30328_7_gram232_left_eq : splitChild? row30328Orientation.signs box30328_7_gram231_left 0 0 0 7 (158290810099673) false = box30328_7_gram232_left := by decide +kernel

def box30328_7_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram231_left 0 0 0 7 (158290810099673) true).map Grid.toRows)
def box30328_7_gram232_right : Option (Grid 12) := box30328_7_gram232_rightRows.map Grid.ofRows
theorem box30328_7_gram232_right_eq : splitChild? row30328Orientation.signs box30328_7_gram231_left 0 0 0 7 (158290810099673) true = box30328_7_gram232_right := by decide +kernel

def box30328_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram232_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_7_gram233_run0 : Option (Grid 12) := box30328_7_gram233_run0Rows.map Grid.ofRows
theorem box30328_7_gram233_run0_eq : (box30328_7_gram232_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_7_gram233_run0 := by decide +kernel

theorem box30328_7_gram233_run : box30328_7_gram232_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_7_gram233_run0 :=
  box30328_7_gram233_run0_eq

def box30328_7_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram233_run0 0 0 5 7 (-160155246073441) false).map Grid.toRows)
def box30328_7_gram233_left : Option (Grid 12) := box30328_7_gram233_leftRows.map Grid.ofRows
theorem box30328_7_gram233_left_eq : splitChild? row30328Orientation.signs box30328_7_gram233_run0 0 0 5 7 (-160155246073441) false = box30328_7_gram233_left := by decide +kernel

def box30328_7_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram233_run0 0 0 5 7 (-160155246073441) true).map Grid.toRows)
def box30328_7_gram233_right : Option (Grid 12) := box30328_7_gram233_rightRows.map Grid.ofRows
theorem box30328_7_gram233_right_eq : splitChild? row30328Orientation.signs box30328_7_gram233_run0 0 0 5 7 (-160155246073441) true = box30328_7_gram233_right := by decide +kernel

theorem box30328_7_gram249_run : box30328_7_gram233_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram233_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram233_right

def box30328_7_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram233_right 0 0 0 5 (134803401766387) false).map Grid.toRows)
def box30328_7_gram249_left : Option (Grid 12) := box30328_7_gram249_leftRows.map Grid.ofRows
theorem box30328_7_gram249_left_eq : splitChild? row30328Orientation.signs box30328_7_gram233_right 0 0 0 5 (134803401766387) false = box30328_7_gram249_left := by decide +kernel

def box30328_7_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram233_right 0 0 0 5 (134803401766387) true).map Grid.toRows)
def box30328_7_gram249_right : Option (Grid 12) := box30328_7_gram249_rightRows.map Grid.ofRows
theorem box30328_7_gram249_right_eq : splitChild? row30328Orientation.signs box30328_7_gram233_right 0 0 0 5 (134803401766387) true = box30328_7_gram249_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
