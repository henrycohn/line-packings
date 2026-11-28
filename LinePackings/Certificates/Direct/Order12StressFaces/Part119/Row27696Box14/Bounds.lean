module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27696_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27696_14_start : Option (Grid 12) := box27696_14_startRows.map Grid.ofRows
theorem box27696_14_start_eq : (some (angleStart row27696Pattern row27696Cuts (209329421742506, 209698857649439))) = box27696_14_start := by decide +kernel

def box27696_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_start.bind (run row27696Orientation.signs 6 0xa695b1846184856364818531))).map Grid.toRows)
def box27696_14_gram0_run0 : Option (Grid 12) := box27696_14_gram0_run0Rows.map Grid.ofRows
theorem box27696_14_gram0_run0_eq : (box27696_14_start.bind (run row27696Orientation.signs 6 0xa695b1846184856364818531)) = box27696_14_gram0_run0 := by decide +kernel

theorem box27696_14_gram0_run : box27696_14_start.bind (run row27696Orientation.signs 6 0xa695b1846184856364818531) = box27696_14_gram0_run0 :=
  box27696_14_gram0_run0_eq

def box27696_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram0_run0 0 0 7 11 (-108346583253018) false).map Grid.toRows)
def box27696_14_gram0_left : Option (Grid 12) := box27696_14_gram0_leftRows.map Grid.ofRows
theorem box27696_14_gram0_left_eq : splitChild? row27696Orientation.signs box27696_14_gram0_run0 0 0 7 11 (-108346583253018) false = box27696_14_gram0_left := by decide +kernel

def box27696_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram0_run0 0 0 7 11 (-108346583253018) true).map Grid.toRows)
def box27696_14_gram0_right : Option (Grid 12) := box27696_14_gram0_rightRows.map Grid.ofRows
theorem box27696_14_gram0_right_eq : splitChild? row27696Orientation.signs box27696_14_gram0_run0 0 0 7 11 (-108346583253018) true = box27696_14_gram0_right := by decide +kernel

theorem box27696_14_gram16_run : box27696_14_gram0_right.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram0_right :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram0_right

def box27696_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram0_right 0 0 6 7 (95157150744308) false).map Grid.toRows)
def box27696_14_gram16_left : Option (Grid 12) := box27696_14_gram16_leftRows.map Grid.ofRows
theorem box27696_14_gram16_left_eq : splitChild? row27696Orientation.signs box27696_14_gram0_right 0 0 6 7 (95157150744308) false = box27696_14_gram16_left := by decide +kernel

def box27696_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram0_right 0 0 6 7 (95157150744308) true).map Grid.toRows)
def box27696_14_gram16_right : Option (Grid 12) := box27696_14_gram16_rightRows.map Grid.ofRows
theorem box27696_14_gram16_right_eq : splitChild? row27696Orientation.signs box27696_14_gram0_right 0 0 6 7 (95157150744308) true = box27696_14_gram16_right := by decide +kernel

theorem box27696_14_gram17_run : box27696_14_gram16_left.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram16_left :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram16_left

def box27696_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram16_left 0 0 7 11 (-69111477603310) false).map Grid.toRows)
def box27696_14_gram17_left : Option (Grid 12) := box27696_14_gram17_leftRows.map Grid.ofRows
theorem box27696_14_gram17_left_eq : splitChild? row27696Orientation.signs box27696_14_gram16_left 0 0 7 11 (-69111477603310) false = box27696_14_gram17_left := by decide +kernel

def box27696_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram16_left 0 0 7 11 (-69111477603310) true).map Grid.toRows)
def box27696_14_gram17_right : Option (Grid 12) := box27696_14_gram17_rightRows.map Grid.ofRows
theorem box27696_14_gram17_right_eq : splitChild? row27696Orientation.signs box27696_14_gram16_left 0 0 7 11 (-69111477603310) true = box27696_14_gram17_right := by decide +kernel

theorem box27696_14_gram18_run : box27696_14_gram17_left.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram17_left :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram17_left

def box27696_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram17_left 0 0 6 7 (62516761348955) false).map Grid.toRows)
def box27696_14_gram18_left : Option (Grid 12) := box27696_14_gram18_leftRows.map Grid.ofRows
theorem box27696_14_gram18_left_eq : splitChild? row27696Orientation.signs box27696_14_gram17_left 0 0 6 7 (62516761348955) false = box27696_14_gram18_left := by decide +kernel

def box27696_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram17_left 0 0 6 7 (62516761348955) true).map Grid.toRows)
def box27696_14_gram18_right : Option (Grid 12) := box27696_14_gram18_rightRows.map Grid.ofRows
theorem box27696_14_gram18_right_eq : splitChild? row27696Orientation.signs box27696_14_gram17_left 0 0 6 7 (62516761348955) true = box27696_14_gram18_right := by decide +kernel

theorem box27696_14_gram19_run : box27696_14_gram18_left.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram18_left :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram18_left

def box27696_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram18_left 0 0 7 11 (-88729030428164) false).map Grid.toRows)
def box27696_14_gram19_left : Option (Grid 12) := box27696_14_gram19_leftRows.map Grid.ofRows
theorem box27696_14_gram19_left_eq : splitChild? row27696Orientation.signs box27696_14_gram18_left 0 0 7 11 (-88729030428164) false = box27696_14_gram19_left := by decide +kernel

def box27696_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram18_left 0 0 7 11 (-88729030428164) true).map Grid.toRows)
def box27696_14_gram19_right : Option (Grid 12) := box27696_14_gram19_rightRows.map Grid.ofRows
theorem box27696_14_gram19_right_eq : splitChild? row27696Orientation.signs box27696_14_gram18_left 0 0 7 11 (-88729030428164) true = box27696_14_gram19_right := by decide +kernel

theorem box27696_14_gram48_run : box27696_14_gram18_right.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram18_right :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram18_right

def box27696_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram18_right 0 0 7 11 (-88729030428164) false).map Grid.toRows)
def box27696_14_gram48_left : Option (Grid 12) := box27696_14_gram48_leftRows.map Grid.ofRows
theorem box27696_14_gram48_left_eq : splitChild? row27696Orientation.signs box27696_14_gram18_right 0 0 7 11 (-88729030428164) false = box27696_14_gram48_left := by decide +kernel

def box27696_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram18_right 0 0 7 11 (-88729030428164) true).map Grid.toRows)
def box27696_14_gram48_right : Option (Grid 12) := box27696_14_gram48_rightRows.map Grid.ofRows
theorem box27696_14_gram48_right_eq : splitChild? row27696Orientation.signs box27696_14_gram18_right 0 0 7 11 (-88729030428164) true = box27696_14_gram48_right := by decide +kernel

theorem box27696_14_gram49_run : box27696_14_gram48_left.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram48_left :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram48_left

def box27696_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram48_left 0 0 6 7 (78836956046631) false).map Grid.toRows)
def box27696_14_gram49_left : Option (Grid 12) := box27696_14_gram49_leftRows.map Grid.ofRows
theorem box27696_14_gram49_left_eq : splitChild? row27696Orientation.signs box27696_14_gram48_left 0 0 6 7 (78836956046631) false = box27696_14_gram49_left := by decide +kernel

def box27696_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram48_left 0 0 6 7 (78836956046631) true).map Grid.toRows)
def box27696_14_gram49_right : Option (Grid 12) := box27696_14_gram49_rightRows.map Grid.ofRows
theorem box27696_14_gram49_right_eq : splitChild? row27696Orientation.signs box27696_14_gram48_left 0 0 6 7 (78836956046631) true = box27696_14_gram49_right := by decide +kernel

theorem box27696_14_gram50_run : box27696_14_gram49_left.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram49_left :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram49_left

def box27696_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram49_left 0 0 7 11 (-98537806840591) false).map Grid.toRows)
def box27696_14_gram50_left : Option (Grid 12) := box27696_14_gram50_leftRows.map Grid.ofRows
theorem box27696_14_gram50_left_eq : splitChild? row27696Orientation.signs box27696_14_gram49_left 0 0 7 11 (-98537806840591) false = box27696_14_gram50_left := by decide +kernel

def box27696_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram49_left 0 0 7 11 (-98537806840591) true).map Grid.toRows)
def box27696_14_gram50_right : Option (Grid 12) := box27696_14_gram50_rightRows.map Grid.ofRows
theorem box27696_14_gram50_right_eq : splitChild? row27696Orientation.signs box27696_14_gram49_left 0 0 7 11 (-98537806840591) true = box27696_14_gram50_right := by decide +kernel

def box27696_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram48_right.bind (run row27696Orientation.signs 1 0xa8b7))).map Grid.toRows)
def box27696_14_gram74_run0 : Option (Grid 12) := box27696_14_gram74_run0Rows.map Grid.ofRows
theorem box27696_14_gram74_run0_eq : (box27696_14_gram48_right.bind (run row27696Orientation.signs 1 0xa8b7)) = box27696_14_gram74_run0 := by decide +kernel

theorem box27696_14_gram74_run : box27696_14_gram48_right.bind (run row27696Orientation.signs 1 0xa8b7) = box27696_14_gram74_run0 :=
  box27696_14_gram74_run0_eq

def box27696_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram74_run0 0 0 6 7 (78836956046631) false).map Grid.toRows)
def box27696_14_gram74_left : Option (Grid 12) := box27696_14_gram74_leftRows.map Grid.ofRows
theorem box27696_14_gram74_left_eq : splitChild? row27696Orientation.signs box27696_14_gram74_run0 0 0 6 7 (78836956046631) false = box27696_14_gram74_left := by decide +kernel

def box27696_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram74_run0 0 0 6 7 (78836956046631) true).map Grid.toRows)
def box27696_14_gram74_right : Option (Grid 12) := box27696_14_gram74_rightRows.map Grid.ofRows
theorem box27696_14_gram74_right_eq : splitChild? row27696Orientation.signs box27696_14_gram74_run0 0 0 6 7 (78836956046631) true = box27696_14_gram74_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
