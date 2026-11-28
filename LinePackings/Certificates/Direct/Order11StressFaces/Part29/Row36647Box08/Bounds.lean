module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (197656654458315, 198086519524310)))).map Grid.toRows)
def box36647_8_start : Option (Grid 11) := box36647_8_startRows.map Grid.ofRows
theorem box36647_8_start_eq : (some (angleStart row36647Pattern row36647Cuts (197656654458315, 198086519524310))) = box36647_8_start := by decide +kernel

def box36647_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_start.bind (run row36647Orientation.signs 2 0x92763270))).map Grid.toRows)
def box36647_8_gram0_run0 : Option (Grid 11) := box36647_8_gram0_run0Rows.map Grid.ofRows
theorem box36647_8_gram0_run0_eq : (box36647_8_start.bind (run row36647Orientation.signs 2 0x92763270)) = box36647_8_gram0_run0 := by decide +kernel

theorem box36647_8_gram0_run : box36647_8_start.bind (run row36647Orientation.signs 2 0x92763270) = box36647_8_gram0_run0 :=
  box36647_8_gram0_run0_eq

def box36647_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram0_run0 0 0 4 5 (97103733158908) false).map Grid.toRows)
def box36647_8_gram0_left : Option (Grid 11) := box36647_8_gram0_leftRows.map Grid.ofRows
theorem box36647_8_gram0_left_eq : splitChild? row36647Orientation.signs box36647_8_gram0_run0 0 0 4 5 (97103733158908) false = box36647_8_gram0_left := by decide +kernel

def box36647_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram0_run0 0 0 4 5 (97103733158908) true).map Grid.toRows)
def box36647_8_gram0_right : Option (Grid 11) := box36647_8_gram0_rightRows.map Grid.ofRows
theorem box36647_8_gram0_right_eq : splitChild? row36647Orientation.signs box36647_8_gram0_run0 0 0 4 5 (97103733158908) true = box36647_8_gram0_right := by decide +kernel

theorem box36647_8_gram1_run : box36647_8_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram0_left

def box36647_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram0_left 0 0 4 6 (-97103733158908) false).map Grid.toRows)
def box36647_8_gram1_left : Option (Grid 11) := box36647_8_gram1_leftRows.map Grid.ofRows
theorem box36647_8_gram1_left_eq : splitChild? row36647Orientation.signs box36647_8_gram0_left 0 0 4 6 (-97103733158908) false = box36647_8_gram1_left := by decide +kernel

def box36647_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram0_left 0 0 4 6 (-97103733158908) true).map Grid.toRows)
def box36647_8_gram1_right : Option (Grid 11) := box36647_8_gram1_rightRows.map Grid.ofRows
theorem box36647_8_gram1_right_eq : splitChild? row36647Orientation.signs box36647_8_gram0_left 0 0 4 6 (-97103733158908) true = box36647_8_gram1_right := by decide +kernel

theorem box36647_8_gram2_run : box36647_8_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram1_left

def box36647_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram1_left 0 0 5 6 (97103733158908) false).map Grid.toRows)
def box36647_8_gram2_left : Option (Grid 11) := box36647_8_gram2_leftRows.map Grid.ofRows
theorem box36647_8_gram2_left_eq : splitChild? row36647Orientation.signs box36647_8_gram1_left 0 0 5 6 (97103733158908) false = box36647_8_gram2_left := by decide +kernel

def box36647_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram1_left 0 0 5 6 (97103733158908) true).map Grid.toRows)
def box36647_8_gram2_right : Option (Grid 11) := box36647_8_gram2_rightRows.map Grid.ofRows
theorem box36647_8_gram2_right_eq : splitChild? row36647Orientation.signs box36647_8_gram1_left 0 0 5 6 (97103733158908) true = box36647_8_gram2_right := by decide +kernel

def box36647_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_8_gram3_run0 : Option (Grid 11) := box36647_8_gram3_run0Rows.map Grid.ofRows
theorem box36647_8_gram3_run0_eq : (box36647_8_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_8_gram3_run0 := by decide +kernel

theorem box36647_8_gram3_run : box36647_8_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_8_gram3_run0 :=
  box36647_8_gram3_run0_eq

def box36647_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram3_run0 0 0 4 5 (46612339976207) false).map Grid.toRows)
def box36647_8_gram3_left : Option (Grid 11) := box36647_8_gram3_leftRows.map Grid.ofRows
theorem box36647_8_gram3_left_eq : splitChild? row36647Orientation.signs box36647_8_gram3_run0 0 0 4 5 (46612339976207) false = box36647_8_gram3_left := by decide +kernel

def box36647_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram3_run0 0 0 4 5 (46612339976207) true).map Grid.toRows)
def box36647_8_gram3_right : Option (Grid 11) := box36647_8_gram3_rightRows.map Grid.ofRows
theorem box36647_8_gram3_right_eq : splitChild? row36647Orientation.signs box36647_8_gram3_run0 0 0 4 5 (46612339976207) true = box36647_8_gram3_right := by decide +kernel

theorem box36647_8_gram4_run : box36647_8_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram3_left

def box36647_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram3_left 0 0 4 6 (-147595126341609) false).map Grid.toRows)
def box36647_8_gram4_left : Option (Grid 11) := box36647_8_gram4_leftRows.map Grid.ofRows
theorem box36647_8_gram4_left_eq : splitChild? row36647Orientation.signs box36647_8_gram3_left 0 0 4 6 (-147595126341609) false = box36647_8_gram4_left := by decide +kernel

def box36647_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram3_left 0 0 4 6 (-147595126341609) true).map Grid.toRows)
def box36647_8_gram4_right : Option (Grid 11) := box36647_8_gram4_rightRows.map Grid.ofRows
theorem box36647_8_gram4_right_eq : splitChild? row36647Orientation.signs box36647_8_gram3_left 0 0 4 6 (-147595126341609) true = box36647_8_gram4_right := by decide +kernel

def box36647_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564))).map Grid.toRows)
def box36647_8_gram5_run0 : Option (Grid 11) := box36647_8_gram5_run0Rows.map Grid.ofRows
theorem box36647_8_gram5_run0_eq : (box36647_8_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564)) = box36647_8_gram5_run0 := by decide +kernel

theorem box36647_8_gram5_run : box36647_8_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564) = box36647_8_gram5_run0 :=
  box36647_8_gram5_run0_eq

def box36647_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram5_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
def box36647_8_gram5_left : Option (Grid 11) := box36647_8_gram5_leftRows.map Grid.ofRows
theorem box36647_8_gram5_left_eq : splitChild? row36647Orientation.signs box36647_8_gram5_run0 0 0 5 6 (46612339976207) false = box36647_8_gram5_left := by decide +kernel

def box36647_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram5_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
def box36647_8_gram5_right : Option (Grid 11) := box36647_8_gram5_rightRows.map Grid.ofRows
theorem box36647_8_gram5_right_eq : splitChild? row36647Orientation.signs box36647_8_gram5_run0 0 0 5 6 (46612339976207) true = box36647_8_gram5_right := by decide +kernel

def box36647_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram5_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_8_gram15_run0 : Option (Grid 11) := box36647_8_gram15_run0Rows.map Grid.ofRows
theorem box36647_8_gram15_run0_eq : (box36647_8_gram5_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram15_run0 := by decide +kernel

theorem box36647_8_gram15_run : box36647_8_gram5_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram15_run0 :=
  box36647_8_gram15_run0_eq

def box36647_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram15_run0 0 0 4 5 (21366643384856) false).map Grid.toRows)
def box36647_8_gram15_left : Option (Grid 11) := box36647_8_gram15_leftRows.map Grid.ofRows
theorem box36647_8_gram15_left_eq : splitChild? row36647Orientation.signs box36647_8_gram15_run0 0 0 4 5 (21366643384856) false = box36647_8_gram15_left := by decide +kernel

def box36647_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram15_run0 0 0 4 5 (21366643384856) true).map Grid.toRows)
def box36647_8_gram15_right : Option (Grid 11) := box36647_8_gram15_rightRows.map Grid.ofRows
theorem box36647_8_gram15_right_eq : splitChild? row36647Orientation.signs box36647_8_gram15_run0 0 0 4 5 (21366643384856) true = box36647_8_gram15_right := by decide +kernel

theorem box36647_8_gram75_run : box36647_8_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram3_right

def box36647_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram3_right 0 0 4 6 (-147595126341609) false).map Grid.toRows)
def box36647_8_gram75_left : Option (Grid 11) := box36647_8_gram75_leftRows.map Grid.ofRows
theorem box36647_8_gram75_left_eq : splitChild? row36647Orientation.signs box36647_8_gram3_right 0 0 4 6 (-147595126341609) false = box36647_8_gram75_left := by decide +kernel

def box36647_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram3_right 0 0 4 6 (-147595126341609) true).map Grid.toRows)
def box36647_8_gram75_right : Option (Grid 11) := box36647_8_gram75_rightRows.map Grid.ofRows
theorem box36647_8_gram75_right_eq : splitChild? row36647Orientation.signs box36647_8_gram3_right 0 0 4 6 (-147595126341609) true = box36647_8_gram75_right := by decide +kernel

def box36647_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram75_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_8_gram76_run0 : Option (Grid 11) := box36647_8_gram76_run0Rows.map Grid.ofRows
theorem box36647_8_gram76_run0_eq : (box36647_8_gram75_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_8_gram76_run0 := by decide +kernel

theorem box36647_8_gram76_run : box36647_8_gram75_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_8_gram76_run0 :=
  box36647_8_gram76_run0_eq

def box36647_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram76_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
def box36647_8_gram76_left : Option (Grid 11) := box36647_8_gram76_leftRows.map Grid.ofRows
theorem box36647_8_gram76_left_eq : splitChild? row36647Orientation.signs box36647_8_gram76_run0 0 0 5 6 (46612339976207) false = box36647_8_gram76_left := by decide +kernel

def box36647_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram76_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
def box36647_8_gram76_right : Option (Grid 11) := box36647_8_gram76_rightRows.map Grid.ofRows
theorem box36647_8_gram76_right_eq : splitChild? row36647Orientation.signs box36647_8_gram76_run0 0 0 5 6 (46612339976207) true = box36647_8_gram76_right := by decide +kernel

def box36647_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram76_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_8_gram86_run0 : Option (Grid 11) := box36647_8_gram86_run0Rows.map Grid.ofRows
theorem box36647_8_gram86_run0_eq : (box36647_8_gram76_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram86_run0 := by decide +kernel

theorem box36647_8_gram86_run : box36647_8_gram76_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram86_run0 :=
  box36647_8_gram86_run0_eq

def box36647_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram86_run0 0 0 4 5 (71858036567557) false).map Grid.toRows)
def box36647_8_gram86_left : Option (Grid 11) := box36647_8_gram86_leftRows.map Grid.ofRows
theorem box36647_8_gram86_left_eq : splitChild? row36647Orientation.signs box36647_8_gram86_run0 0 0 4 5 (71858036567557) false = box36647_8_gram86_left := by decide +kernel

def box36647_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram86_run0 0 0 4 5 (71858036567557) true).map Grid.toRows)
def box36647_8_gram86_right : Option (Grid 11) := box36647_8_gram86_rightRows.map Grid.ofRows
theorem box36647_8_gram86_right_eq : splitChild? row36647Orientation.signs box36647_8_gram86_run0 0 0 4 5 (71858036567557) true = box36647_8_gram86_right := by decide +kernel

theorem box36647_8_gram142_run : box36647_8_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram2_right

def box36647_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram2_right 0 0 4 5 (46612339976207) false).map Grid.toRows)
def box36647_8_gram142_left : Option (Grid 11) := box36647_8_gram142_leftRows.map Grid.ofRows
theorem box36647_8_gram142_left_eq : splitChild? row36647Orientation.signs box36647_8_gram2_right 0 0 4 5 (46612339976207) false = box36647_8_gram142_left := by decide +kernel

def box36647_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram2_right 0 0 4 5 (46612339976207) true).map Grid.toRows)
def box36647_8_gram142_right : Option (Grid 11) := box36647_8_gram142_rightRows.map Grid.ofRows
theorem box36647_8_gram142_right_eq : splitChild? row36647Orientation.signs box36647_8_gram2_right 0 0 4 5 (46612339976207) true = box36647_8_gram142_right := by decide +kernel

def box36647_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram142_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_8_gram143_run0 : Option (Grid 11) := box36647_8_gram143_run0Rows.map Grid.ofRows
theorem box36647_8_gram143_run0_eq : (box36647_8_gram142_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_8_gram143_run0 := by decide +kernel

theorem box36647_8_gram143_run : box36647_8_gram142_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_8_gram143_run0 :=
  box36647_8_gram143_run0_eq

def box36647_8_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram143_run0 0 0 4 6 (-147595126341609) false).map Grid.toRows)
def box36647_8_gram143_left : Option (Grid 11) := box36647_8_gram143_leftRows.map Grid.ofRows
theorem box36647_8_gram143_left_eq : splitChild? row36647Orientation.signs box36647_8_gram143_run0 0 0 4 6 (-147595126341609) false = box36647_8_gram143_left := by decide +kernel

def box36647_8_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram143_run0 0 0 4 6 (-147595126341609) true).map Grid.toRows)
def box36647_8_gram143_right : Option (Grid 11) := box36647_8_gram143_rightRows.map Grid.ofRows
theorem box36647_8_gram143_right_eq : splitChild? row36647Orientation.signs box36647_8_gram143_run0 0 0 4 6 (-147595126341609) true = box36647_8_gram143_right := by decide +kernel

def box36647_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram143_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_8_gram144_run0 : Option (Grid 11) := box36647_8_gram144_run0Rows.map Grid.ofRows
theorem box36647_8_gram144_run0_eq : (box36647_8_gram143_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_8_gram144_run0 := by decide +kernel

theorem box36647_8_gram144_run : box36647_8_gram143_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_8_gram144_run0 :=
  box36647_8_gram144_run0_eq

def box36647_8_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram144_run0 0 0 5 6 (147595126341609) false).map Grid.toRows)
def box36647_8_gram144_left : Option (Grid 11) := box36647_8_gram144_leftRows.map Grid.ofRows
theorem box36647_8_gram144_left_eq : splitChild? row36647Orientation.signs box36647_8_gram144_run0 0 0 5 6 (147595126341609) false = box36647_8_gram144_left := by decide +kernel

def box36647_8_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram144_run0 0 0 5 6 (147595126341609) true).map Grid.toRows)
def box36647_8_gram144_right : Option (Grid 11) := box36647_8_gram144_rightRows.map Grid.ofRows
theorem box36647_8_gram144_right_eq : splitChild? row36647Orientation.signs box36647_8_gram144_run0 0 0 5 6 (147595126341609) true = box36647_8_gram144_right := by decide +kernel

def box36647_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram144_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_8_gram145_run0 : Option (Grid 11) := box36647_8_gram145_run0Rows.map Grid.ofRows
theorem box36647_8_gram145_run0_eq : (box36647_8_gram144_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram145_run0 := by decide +kernel

theorem box36647_8_gram145_run : box36647_8_gram144_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram145_run0 :=
  box36647_8_gram145_run0_eq

def box36647_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram145_run0 0 0 4 5 (21366643384856) false).map Grid.toRows)
def box36647_8_gram145_left : Option (Grid 11) := box36647_8_gram145_leftRows.map Grid.ofRows
theorem box36647_8_gram145_left_eq : splitChild? row36647Orientation.signs box36647_8_gram145_run0 0 0 4 5 (21366643384856) false = box36647_8_gram145_left := by decide +kernel

def box36647_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram145_run0 0 0 4 5 (21366643384856) true).map Grid.toRows)
def box36647_8_gram145_right : Option (Grid 11) := box36647_8_gram145_rightRows.map Grid.ofRows
theorem box36647_8_gram145_right_eq : splitChild? row36647Orientation.signs box36647_8_gram145_run0 0 0 4 5 (21366643384856) true = box36647_8_gram145_right := by decide +kernel

def box36647_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram144_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_8_gram206_run0 : Option (Grid 11) := box36647_8_gram206_run0Rows.map Grid.ofRows
theorem box36647_8_gram206_run0_eq : (box36647_8_gram144_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_8_gram206_run0 := by decide +kernel

theorem box36647_8_gram206_run : box36647_8_gram144_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_8_gram206_run0 :=
  box36647_8_gram206_run0_eq

def box36647_8_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram206_run0 0 0 4 5 (21366643384856) false).map Grid.toRows)
def box36647_8_gram206_left : Option (Grid 11) := box36647_8_gram206_leftRows.map Grid.ofRows
theorem box36647_8_gram206_left_eq : splitChild? row36647Orientation.signs box36647_8_gram206_run0 0 0 4 5 (21366643384856) false = box36647_8_gram206_left := by decide +kernel

def box36647_8_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram206_run0 0 0 4 5 (21366643384856) true).map Grid.toRows)
def box36647_8_gram206_right : Option (Grid 11) := box36647_8_gram206_rightRows.map Grid.ofRows
theorem box36647_8_gram206_right_eq : splitChild? row36647Orientation.signs box36647_8_gram206_run0 0 0 4 5 (21366643384856) true = box36647_8_gram206_right := by decide +kernel

def box36647_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram206_left.bind (run row36647Orientation.signs 6 0x9041405191545062a4515041))).map Grid.toRows)
def box36647_8_gram207_run0 : Option (Grid 11) := box36647_8_gram207_run0Rows.map Grid.ofRows
theorem box36647_8_gram207_run0_eq : (box36647_8_gram206_left.bind (run row36647Orientation.signs 6 0x9041405191545062a4515041)) = box36647_8_gram207_run0 := by decide +kernel

theorem box36647_8_gram207_run : box36647_8_gram206_left.bind (run row36647Orientation.signs 6 0x9041405191545062a4515041) = box36647_8_gram207_run0 :=
  box36647_8_gram207_run0_eq

def box36647_8_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram207_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
def box36647_8_gram207_left : Option (Grid 11) := box36647_8_gram207_leftRows.map Grid.ofRows
theorem box36647_8_gram207_left_eq : splitChild? row36647Orientation.signs box36647_8_gram207_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram207_left := by decide +kernel

def box36647_8_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram207_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
def box36647_8_gram207_right : Option (Grid 11) := box36647_8_gram207_rightRows.map Grid.ofRows
theorem box36647_8_gram207_right_eq : splitChild? row36647Orientation.signs box36647_8_gram207_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram207_right := by decide +kernel

theorem box36647_8_gram328_run : box36647_8_gram142_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram142_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram142_right

def box36647_8_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram142_right 0 0 4 6 (-147595126341609) false).map Grid.toRows)
def box36647_8_gram328_left : Option (Grid 11) := box36647_8_gram328_leftRows.map Grid.ofRows
theorem box36647_8_gram328_left_eq : splitChild? row36647Orientation.signs box36647_8_gram142_right 0 0 4 6 (-147595126341609) false = box36647_8_gram328_left := by decide +kernel

def box36647_8_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram142_right 0 0 4 6 (-147595126341609) true).map Grid.toRows)
def box36647_8_gram328_right : Option (Grid 11) := box36647_8_gram328_rightRows.map Grid.ofRows
theorem box36647_8_gram328_right_eq : splitChild? row36647Orientation.signs box36647_8_gram142_right 0 0 4 6 (-147595126341609) true = box36647_8_gram328_right := by decide +kernel

def box36647_8_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram328_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_8_gram329_run0 : Option (Grid 11) := box36647_8_gram329_run0Rows.map Grid.ofRows
theorem box36647_8_gram329_run0_eq : (box36647_8_gram328_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_8_gram329_run0 := by decide +kernel

theorem box36647_8_gram329_run : box36647_8_gram328_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_8_gram329_run0 :=
  box36647_8_gram329_run0_eq

def box36647_8_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram329_run0 0 0 5 6 (147595126341609) false).map Grid.toRows)
def box36647_8_gram329_left : Option (Grid 11) := box36647_8_gram329_leftRows.map Grid.ofRows
theorem box36647_8_gram329_left_eq : splitChild? row36647Orientation.signs box36647_8_gram329_run0 0 0 5 6 (147595126341609) false = box36647_8_gram329_left := by decide +kernel

def box36647_8_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram329_run0 0 0 5 6 (147595126341609) true).map Grid.toRows)
def box36647_8_gram329_right : Option (Grid 11) := box36647_8_gram329_rightRows.map Grid.ofRows
theorem box36647_8_gram329_right_eq : splitChild? row36647Orientation.signs box36647_8_gram329_run0 0 0 5 6 (147595126341609) true = box36647_8_gram329_right := by decide +kernel

theorem box36647_8_gram330_run : box36647_8_gram329_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram329_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram329_left

def box36647_8_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram329_left 0 0 4 5 (71858036567557) false).map Grid.toRows)
def box36647_8_gram330_left : Option (Grid 11) := box36647_8_gram330_leftRows.map Grid.ofRows
theorem box36647_8_gram330_left_eq : splitChild? row36647Orientation.signs box36647_8_gram329_left 0 0 4 5 (71858036567557) false = box36647_8_gram330_left := by decide +kernel

def box36647_8_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram329_left 0 0 4 5 (71858036567557) true).map Grid.toRows)
def box36647_8_gram330_right : Option (Grid 11) := box36647_8_gram330_rightRows.map Grid.ofRows
theorem box36647_8_gram330_right_eq : splitChild? row36647Orientation.signs box36647_8_gram329_left 0 0 4 5 (71858036567557) true = box36647_8_gram330_right := by decide +kernel

def box36647_8_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_8_gram450_run0 : Option (Grid 11) := box36647_8_gram450_run0Rows.map Grid.ofRows
theorem box36647_8_gram450_run0_eq : (box36647_8_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_8_gram450_run0 := by decide +kernel

theorem box36647_8_gram450_run : box36647_8_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_8_gram450_run0 :=
  box36647_8_gram450_run0_eq

def box36647_8_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram450_run0 0 0 4 6 (-97103733158908) false).map Grid.toRows)
def box36647_8_gram450_left : Option (Grid 11) := box36647_8_gram450_leftRows.map Grid.ofRows
theorem box36647_8_gram450_left_eq : splitChild? row36647Orientation.signs box36647_8_gram450_run0 0 0 4 6 (-97103733158908) false = box36647_8_gram450_left := by decide +kernel

def box36647_8_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram450_run0 0 0 4 6 (-97103733158908) true).map Grid.toRows)
def box36647_8_gram450_right : Option (Grid 11) := box36647_8_gram450_rightRows.map Grid.ofRows
theorem box36647_8_gram450_right_eq : splitChild? row36647Orientation.signs box36647_8_gram450_run0 0 0 4 6 (-97103733158908) true = box36647_8_gram450_right := by decide +kernel

theorem box36647_8_gram451_run : box36647_8_gram450_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram450_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram450_left

def box36647_8_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram450_left 0 0 5 6 (97103733158908) false).map Grid.toRows)
def box36647_8_gram451_left : Option (Grid 11) := box36647_8_gram451_leftRows.map Grid.ofRows
theorem box36647_8_gram451_left_eq : splitChild? row36647Orientation.signs box36647_8_gram450_left 0 0 5 6 (97103733158908) false = box36647_8_gram451_left := by decide +kernel

def box36647_8_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram450_left 0 0 5 6 (97103733158908) true).map Grid.toRows)
def box36647_8_gram451_right : Option (Grid 11) := box36647_8_gram451_rightRows.map Grid.ofRows
theorem box36647_8_gram451_right_eq : splitChild? row36647Orientation.signs box36647_8_gram450_left 0 0 5 6 (97103733158908) true = box36647_8_gram451_right := by decide +kernel

def box36647_8_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram451_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_8_gram452_run0 : Option (Grid 11) := box36647_8_gram452_run0Rows.map Grid.ofRows
theorem box36647_8_gram452_run0_eq : (box36647_8_gram451_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_8_gram452_run0 := by decide +kernel

theorem box36647_8_gram452_run : box36647_8_gram451_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_8_gram452_run0 :=
  box36647_8_gram452_run0_eq

def box36647_8_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram452_run0 0 0 4 5 (147595126341609) false).map Grid.toRows)
def box36647_8_gram452_left : Option (Grid 11) := box36647_8_gram452_leftRows.map Grid.ofRows
theorem box36647_8_gram452_left_eq : splitChild? row36647Orientation.signs box36647_8_gram452_run0 0 0 4 5 (147595126341609) false = box36647_8_gram452_left := by decide +kernel

def box36647_8_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram452_run0 0 0 4 5 (147595126341609) true).map Grid.toRows)
def box36647_8_gram452_right : Option (Grid 11) := box36647_8_gram452_rightRows.map Grid.ofRows
theorem box36647_8_gram452_right_eq : splitChild? row36647Orientation.signs box36647_8_gram452_run0 0 0 4 5 (147595126341609) true = box36647_8_gram452_right := by decide +kernel

theorem box36647_8_gram453_run : box36647_8_gram452_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram452_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram452_left

def box36647_8_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram452_left 0 0 4 6 (-147595126341609) false).map Grid.toRows)
def box36647_8_gram453_left : Option (Grid 11) := box36647_8_gram453_leftRows.map Grid.ofRows
theorem box36647_8_gram453_left_eq : splitChild? row36647Orientation.signs box36647_8_gram452_left 0 0 4 6 (-147595126341609) false = box36647_8_gram453_left := by decide +kernel

def box36647_8_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram452_left 0 0 4 6 (-147595126341609) true).map Grid.toRows)
def box36647_8_gram453_right : Option (Grid 11) := box36647_8_gram453_rightRows.map Grid.ofRows
theorem box36647_8_gram453_right_eq : splitChild? row36647Orientation.signs box36647_8_gram452_left 0 0 4 6 (-147595126341609) true = box36647_8_gram453_right := by decide +kernel

def box36647_8_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram453_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_8_gram454_run0 : Option (Grid 11) := box36647_8_gram454_run0Rows.map Grid.ofRows
theorem box36647_8_gram454_run0_eq : (box36647_8_gram453_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_8_gram454_run0 := by decide +kernel

theorem box36647_8_gram454_run : box36647_8_gram453_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_8_gram454_run0 :=
  box36647_8_gram454_run0_eq

def box36647_8_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram454_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
def box36647_8_gram454_left : Option (Grid 11) := box36647_8_gram454_leftRows.map Grid.ofRows
theorem box36647_8_gram454_left_eq : splitChild? row36647Orientation.signs box36647_8_gram454_run0 0 0 5 6 (46612339976207) false = box36647_8_gram454_left := by decide +kernel

def box36647_8_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram454_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
def box36647_8_gram454_right : Option (Grid 11) := box36647_8_gram454_rightRows.map Grid.ofRows
theorem box36647_8_gram454_right_eq : splitChild? row36647Orientation.signs box36647_8_gram454_run0 0 0 5 6 (46612339976207) true = box36647_8_gram454_right := by decide +kernel

def box36647_8_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram454_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_8_gram462_run0 : Option (Grid 11) := box36647_8_gram462_run0Rows.map Grid.ofRows
theorem box36647_8_gram462_run0_eq : (box36647_8_gram454_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram462_run0 := by decide +kernel

theorem box36647_8_gram462_run : box36647_8_gram454_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram462_run0 :=
  box36647_8_gram462_run0_eq

def box36647_8_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram462_run0 0 0 4 5 (122349429750258) false).map Grid.toRows)
def box36647_8_gram462_left : Option (Grid 11) := box36647_8_gram462_leftRows.map Grid.ofRows
theorem box36647_8_gram462_left_eq : splitChild? row36647Orientation.signs box36647_8_gram462_run0 0 0 4 5 (122349429750258) false = box36647_8_gram462_left := by decide +kernel

def box36647_8_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram462_run0 0 0 4 5 (122349429750258) true).map Grid.toRows)
def box36647_8_gram462_right : Option (Grid 11) := box36647_8_gram462_rightRows.map Grid.ofRows
theorem box36647_8_gram462_right_eq : splitChild? row36647Orientation.signs box36647_8_gram462_run0 0 0 4 5 (122349429750258) true = box36647_8_gram462_right := by decide +kernel

def box36647_8_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram452_right.bind (run row36647Orientation.signs 6 0x2150915495415041a4514051))).map Grid.toRows)
def box36647_8_gram530_run0 : Option (Grid 11) := box36647_8_gram530_run0Rows.map Grid.ofRows
theorem box36647_8_gram530_run0_eq : (box36647_8_gram452_right.bind (run row36647Orientation.signs 6 0x2150915495415041a4514051)) = box36647_8_gram530_run0 := by decide +kernel

theorem box36647_8_gram530_run : box36647_8_gram452_right.bind (run row36647Orientation.signs 6 0x2150915495415041a4514051) = box36647_8_gram530_run0 :=
  box36647_8_gram530_run0_eq

def box36647_8_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram530_run0 0 0 4 6 (-147595126341609) false).map Grid.toRows)
def box36647_8_gram530_left : Option (Grid 11) := box36647_8_gram530_leftRows.map Grid.ofRows
theorem box36647_8_gram530_left_eq : splitChild? row36647Orientation.signs box36647_8_gram530_run0 0 0 4 6 (-147595126341609) false = box36647_8_gram530_left := by decide +kernel

def box36647_8_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram530_run0 0 0 4 6 (-147595126341609) true).map Grid.toRows)
def box36647_8_gram530_right : Option (Grid 11) := box36647_8_gram530_rightRows.map Grid.ofRows
theorem box36647_8_gram530_right_eq : splitChild? row36647Orientation.signs box36647_8_gram530_run0 0 0 4 6 (-147595126341609) true = box36647_8_gram530_right := by decide +kernel

def box36647_8_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram530_left.bind (run row36647Orientation.signs 3 0x9864a49686a4))).map Grid.toRows)
def box36647_8_gram531_run0 : Option (Grid 11) := box36647_8_gram531_run0Rows.map Grid.ofRows
theorem box36647_8_gram531_run0_eq : (box36647_8_gram530_left.bind (run row36647Orientation.signs 3 0x9864a49686a4)) = box36647_8_gram531_run0 := by decide +kernel

theorem box36647_8_gram531_run : box36647_8_gram530_left.bind (run row36647Orientation.signs 3 0x9864a49686a4) = box36647_8_gram531_run0 :=
  box36647_8_gram531_run0_eq

def box36647_8_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram531_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
def box36647_8_gram531_left : Option (Grid 11) := box36647_8_gram531_leftRows.map Grid.ofRows
theorem box36647_8_gram531_left_eq : splitChild? row36647Orientation.signs box36647_8_gram531_run0 0 0 5 6 (46612339976207) false = box36647_8_gram531_left := by decide +kernel

def box36647_8_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram531_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
def box36647_8_gram531_right : Option (Grid 11) := box36647_8_gram531_rightRows.map Grid.ofRows
theorem box36647_8_gram531_right_eq : splitChild? row36647Orientation.signs box36647_8_gram531_run0 0 0 5 6 (46612339976207) true = box36647_8_gram531_right := by decide +kernel

def box36647_8_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram451_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_8_gram563_run0 : Option (Grid 11) := box36647_8_gram563_run0Rows.map Grid.ofRows
theorem box36647_8_gram563_run0_eq : (box36647_8_gram451_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_8_gram563_run0 := by decide +kernel

theorem box36647_8_gram563_run : box36647_8_gram451_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_8_gram563_run0 :=
  box36647_8_gram563_run0_eq

def box36647_8_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram563_run0 0 0 4 5 (147595126341609) false).map Grid.toRows)
def box36647_8_gram563_left : Option (Grid 11) := box36647_8_gram563_leftRows.map Grid.ofRows
theorem box36647_8_gram563_left_eq : splitChild? row36647Orientation.signs box36647_8_gram563_run0 0 0 4 5 (147595126341609) false = box36647_8_gram563_left := by decide +kernel

def box36647_8_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram563_run0 0 0 4 5 (147595126341609) true).map Grid.toRows)
def box36647_8_gram563_right : Option (Grid 11) := box36647_8_gram563_rightRows.map Grid.ofRows
theorem box36647_8_gram563_right_eq : splitChild? row36647Orientation.signs box36647_8_gram563_run0 0 0 4 5 (147595126341609) true = box36647_8_gram563_right := by decide +kernel

theorem box36647_8_gram564_run : box36647_8_gram563_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram563_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram563_left

def box36647_8_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram563_left 0 0 4 6 (-147595126341609) false).map Grid.toRows)
def box36647_8_gram564_left : Option (Grid 11) := box36647_8_gram564_leftRows.map Grid.ofRows
theorem box36647_8_gram564_left_eq : splitChild? row36647Orientation.signs box36647_8_gram563_left 0 0 4 6 (-147595126341609) false = box36647_8_gram564_left := by decide +kernel

def box36647_8_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram563_left 0 0 4 6 (-147595126341609) true).map Grid.toRows)
def box36647_8_gram564_right : Option (Grid 11) := box36647_8_gram564_rightRows.map Grid.ofRows
theorem box36647_8_gram564_right_eq : splitChild? row36647Orientation.signs box36647_8_gram563_left 0 0 4 6 (-147595126341609) true = box36647_8_gram564_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
