module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (197656654458315, 198086519524310)))).map Grid.toRows)
def box36653_8_start : Option (Grid 11) := box36653_8_startRows.map Grid.ofRows
theorem box36653_8_start_eq : (some (angleStart row36653Pattern row36653Cuts (197656654458315, 198086519524310))) = box36653_8_start := by decide +kernel

def box36653_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_start.bind (run row36653Orientation.signs 4 0x3260603254a13260))).map Grid.toRows)
def box36653_8_gram0_run0 : Option (Grid 11) := box36653_8_gram0_run0Rows.map Grid.ofRows
theorem box36653_8_gram0_run0_eq : (box36653_8_start.bind (run row36653Orientation.signs 4 0x3260603254a13260)) = box36653_8_gram0_run0 := by decide +kernel

theorem box36653_8_gram0_run : box36653_8_start.bind (run row36653Orientation.signs 4 0x3260603254a13260) = box36653_8_gram0_run0 :=
  box36653_8_gram0_run0_eq

def box36653_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram0_run0 0 0 0 5 (97103733158908) false).map Grid.toRows)
def box36653_8_gram0_left : Option (Grid 11) := box36653_8_gram0_leftRows.map Grid.ofRows
theorem box36653_8_gram0_left_eq : splitChild? row36653Orientation.signs box36653_8_gram0_run0 0 0 0 5 (97103733158908) false = box36653_8_gram0_left := by decide +kernel

def box36653_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram0_run0 0 0 0 5 (97103733158908) true).map Grid.toRows)
def box36653_8_gram0_right : Option (Grid 11) := box36653_8_gram0_rightRows.map Grid.ofRows
theorem box36653_8_gram0_right_eq : splitChild? row36653Orientation.signs box36653_8_gram0_run0 0 0 0 5 (97103733158908) true = box36653_8_gram0_right := by decide +kernel

theorem box36653_8_gram1_run : box36653_8_gram0_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram0_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram0_left

def box36653_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram0_left 0 0 0 8 (97103733158908) false).map Grid.toRows)
def box36653_8_gram1_left : Option (Grid 11) := box36653_8_gram1_leftRows.map Grid.ofRows
theorem box36653_8_gram1_left_eq : splitChild? row36653Orientation.signs box36653_8_gram0_left 0 0 0 8 (97103733158908) false = box36653_8_gram1_left := by decide +kernel

def box36653_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram0_left 0 0 0 8 (97103733158908) true).map Grid.toRows)
def box36653_8_gram1_right : Option (Grid 11) := box36653_8_gram1_rightRows.map Grid.ofRows
theorem box36653_8_gram1_right_eq : splitChild? row36653Orientation.signs box36653_8_gram0_left 0 0 0 8 (97103733158908) true = box36653_8_gram1_right := by decide +kernel

def box36653_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_8_gram134_run0 : Option (Grid 11) := box36653_8_gram134_run0Rows.map Grid.ofRows
theorem box36653_8_gram134_run0_eq : (box36653_8_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_8_gram134_run0 := by decide +kernel

theorem box36653_8_gram134_run : box36653_8_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_8_gram134_run0 :=
  box36653_8_gram134_run0_eq

def box36653_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram134_run0 0 0 0 8 (97103733158908) false).map Grid.toRows)
def box36653_8_gram134_left : Option (Grid 11) := box36653_8_gram134_leftRows.map Grid.ofRows
theorem box36653_8_gram134_left_eq : splitChild? row36653Orientation.signs box36653_8_gram134_run0 0 0 0 8 (97103733158908) false = box36653_8_gram134_left := by decide +kernel

def box36653_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram134_run0 0 0 0 8 (97103733158908) true).map Grid.toRows)
def box36653_8_gram134_right : Option (Grid 11) := box36653_8_gram134_rightRows.map Grid.ofRows
theorem box36653_8_gram134_right_eq : splitChild? row36653Orientation.signs box36653_8_gram134_run0 0 0 0 8 (97103733158908) true = box36653_8_gram134_right := by decide +kernel

theorem box36653_8_gram135_run : box36653_8_gram134_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram134_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram134_left

def box36653_8_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram134_left 0 0 5 8 (-97103733158908) false).map Grid.toRows)
def box36653_8_gram135_left : Option (Grid 11) := box36653_8_gram135_leftRows.map Grid.ofRows
theorem box36653_8_gram135_left_eq : splitChild? row36653Orientation.signs box36653_8_gram134_left 0 0 5 8 (-97103733158908) false = box36653_8_gram135_left := by decide +kernel

def box36653_8_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram134_left 0 0 5 8 (-97103733158908) true).map Grid.toRows)
def box36653_8_gram135_right : Option (Grid 11) := box36653_8_gram135_rightRows.map Grid.ofRows
theorem box36653_8_gram135_right_eq : splitChild? row36653Orientation.signs box36653_8_gram134_left 0 0 5 8 (-97103733158908) true = box36653_8_gram135_right := by decide +kernel

theorem box36653_8_gram136_run : box36653_8_gram135_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram135_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram135_left

def box36653_8_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram135_left 0 0 0 5 (147595126341609) false).map Grid.toRows)
def box36653_8_gram136_left : Option (Grid 11) := box36653_8_gram136_leftRows.map Grid.ofRows
theorem box36653_8_gram136_left_eq : splitChild? row36653Orientation.signs box36653_8_gram135_left 0 0 0 5 (147595126341609) false = box36653_8_gram136_left := by decide +kernel

def box36653_8_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram135_left 0 0 0 5 (147595126341609) true).map Grid.toRows)
def box36653_8_gram136_right : Option (Grid 11) := box36653_8_gram136_rightRows.map Grid.ofRows
theorem box36653_8_gram136_right_eq : splitChild? row36653Orientation.signs box36653_8_gram135_left 0 0 0 5 (147595126341609) true = box36653_8_gram136_right := by decide +kernel

theorem box36653_8_gram178_run : box36653_8_gram136_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram136_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram136_right

def box36653_8_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram136_right 0 0 0 8 (46612339976207) false).map Grid.toRows)
def box36653_8_gram178_left : Option (Grid 11) := box36653_8_gram178_leftRows.map Grid.ofRows
theorem box36653_8_gram178_left_eq : splitChild? row36653Orientation.signs box36653_8_gram136_right 0 0 0 8 (46612339976207) false = box36653_8_gram178_left := by decide +kernel

def box36653_8_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram136_right 0 0 0 8 (46612339976207) true).map Grid.toRows)
def box36653_8_gram178_right : Option (Grid 11) := box36653_8_gram178_rightRows.map Grid.ofRows
theorem box36653_8_gram178_right_eq : splitChild? row36653Orientation.signs box36653_8_gram136_right 0 0 0 8 (46612339976207) true = box36653_8_gram178_right := by decide +kernel

theorem box36653_8_gram251_run : box36653_8_gram135_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram135_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram135_right

def box36653_8_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram135_right 0 0 0 5 (147595126341609) false).map Grid.toRows)
def box36653_8_gram251_left : Option (Grid 11) := box36653_8_gram251_leftRows.map Grid.ofRows
theorem box36653_8_gram251_left_eq : splitChild? row36653Orientation.signs box36653_8_gram135_right 0 0 0 5 (147595126341609) false = box36653_8_gram251_left := by decide +kernel

def box36653_8_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram135_right 0 0 0 5 (147595126341609) true).map Grid.toRows)
def box36653_8_gram251_right : Option (Grid 11) := box36653_8_gram251_rightRows.map Grid.ofRows
theorem box36653_8_gram251_right_eq : splitChild? row36653Orientation.signs box36653_8_gram135_right 0 0 0 5 (147595126341609) true = box36653_8_gram251_right := by decide +kernel

theorem box36653_8_gram273_run : box36653_8_gram251_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram251_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram251_right

def box36653_8_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram251_right 0 0 0 8 (46612339976207) false).map Grid.toRows)
def box36653_8_gram273_left : Option (Grid 11) := box36653_8_gram273_leftRows.map Grid.ofRows
theorem box36653_8_gram273_left_eq : splitChild? row36653Orientation.signs box36653_8_gram251_right 0 0 0 8 (46612339976207) false = box36653_8_gram273_left := by decide +kernel

def box36653_8_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram251_right 0 0 0 8 (46612339976207) true).map Grid.toRows)
def box36653_8_gram273_right : Option (Grid 11) := box36653_8_gram273_rightRows.map Grid.ofRows
theorem box36653_8_gram273_right_eq : splitChild? row36653Orientation.signs box36653_8_gram251_right 0 0 0 8 (46612339976207) true = box36653_8_gram273_right := by decide +kernel

theorem box36653_8_gram338_run : box36653_8_gram134_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram134_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram134_right

def box36653_8_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram134_right 0 0 5 8 (-97103733158908) false).map Grid.toRows)
def box36653_8_gram338_left : Option (Grid 11) := box36653_8_gram338_leftRows.map Grid.ofRows
theorem box36653_8_gram338_left_eq : splitChild? row36653Orientation.signs box36653_8_gram134_right 0 0 5 8 (-97103733158908) false = box36653_8_gram338_left := by decide +kernel

def box36653_8_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram134_right 0 0 5 8 (-97103733158908) true).map Grid.toRows)
def box36653_8_gram338_right : Option (Grid 11) := box36653_8_gram338_rightRows.map Grid.ofRows
theorem box36653_8_gram338_right_eq : splitChild? row36653Orientation.signs box36653_8_gram134_right 0 0 5 8 (-97103733158908) true = box36653_8_gram338_right := by decide +kernel

theorem box36653_8_gram402_run : box36653_8_gram338_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram338_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram338_right

def box36653_8_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram338_right 0 0 0 5 (147595126341609) false).map Grid.toRows)
def box36653_8_gram402_left : Option (Grid 11) := box36653_8_gram402_leftRows.map Grid.ofRows
theorem box36653_8_gram402_left_eq : splitChild? row36653Orientation.signs box36653_8_gram338_right 0 0 0 5 (147595126341609) false = box36653_8_gram402_left := by decide +kernel

def box36653_8_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram338_right 0 0 0 5 (147595126341609) true).map Grid.toRows)
def box36653_8_gram402_right : Option (Grid 11) := box36653_8_gram402_rightRows.map Grid.ofRows
theorem box36653_8_gram402_right_eq : splitChild? row36653Orientation.signs box36653_8_gram338_right 0 0 0 5 (147595126341609) true = box36653_8_gram402_right := by decide +kernel

theorem box36653_8_gram448_run : box36653_8_gram402_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram402_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram402_right

def box36653_8_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram402_right 0 0 0 8 (147595126341609) false).map Grid.toRows)
def box36653_8_gram448_left : Option (Grid 11) := box36653_8_gram448_leftRows.map Grid.ofRows
theorem box36653_8_gram448_left_eq : splitChild? row36653Orientation.signs box36653_8_gram402_right 0 0 0 8 (147595126341609) false = box36653_8_gram448_left := by decide +kernel

def box36653_8_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram402_right 0 0 0 8 (147595126341609) true).map Grid.toRows)
def box36653_8_gram448_right : Option (Grid 11) := box36653_8_gram448_rightRows.map Grid.ofRows
theorem box36653_8_gram448_right_eq : splitChild? row36653Orientation.signs box36653_8_gram402_right 0 0 0 8 (147595126341609) true = box36653_8_gram448_right := by decide +kernel

theorem box36653_8_gram449_run : box36653_8_gram448_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram448_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram448_left

def box36653_8_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram448_left 0 0 5 8 (-46612339976207) false).map Grid.toRows)
def box36653_8_gram449_left : Option (Grid 11) := box36653_8_gram449_leftRows.map Grid.ofRows
theorem box36653_8_gram449_left_eq : splitChild? row36653Orientation.signs box36653_8_gram448_left 0 0 5 8 (-46612339976207) false = box36653_8_gram449_left := by decide +kernel

def box36653_8_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram448_left 0 0 5 8 (-46612339976207) true).map Grid.toRows)
def box36653_8_gram449_right : Option (Grid 11) := box36653_8_gram449_rightRows.map Grid.ofRows
theorem box36653_8_gram449_right_eq : splitChild? row36653Orientation.signs box36653_8_gram448_left 0 0 5 8 (-46612339976207) true = box36653_8_gram449_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
