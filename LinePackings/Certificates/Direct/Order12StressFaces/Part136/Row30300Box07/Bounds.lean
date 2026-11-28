module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box30300_7_start : Option (Grid 12) := box30300_7_startRows.map Grid.ofRows
theorem box30300_7_start_eq : (some (angleStart row30300Pattern row30300Cuts (206373934487043, 206743370393976))) = box30300_7_start := by decide +kernel

def box30300_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_start.bind (run row30300Orientation.signs 5 0x532060323260603296b8))).map Grid.toRows)
def box30300_7_gram0_run0 : Option (Grid 12) := box30300_7_gram0_run0Rows.map Grid.ofRows
theorem box30300_7_gram0_run0_eq : (box30300_7_start.bind (run row30300Orientation.signs 5 0x532060323260603296b8)) = box30300_7_gram0_run0 := by decide +kernel

theorem box30300_7_gram0_run : box30300_7_start.bind (run row30300Orientation.signs 5 0x532060323260603296b8) = box30300_7_gram0_run0 :=
  box30300_7_gram0_run0_eq

def box30300_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram0_run0 0 0 4 5 (113944985933378) false).map Grid.toRows)
def box30300_7_gram0_left : Option (Grid 12) := box30300_7_gram0_leftRows.map Grid.ofRows
theorem box30300_7_gram0_left_eq : splitChild? row30300Orientation.signs box30300_7_gram0_run0 0 0 4 5 (113944985933378) false = box30300_7_gram0_left := by decide +kernel

def box30300_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram0_run0 0 0 4 5 (113944985933378) true).map Grid.toRows)
def box30300_7_gram0_right : Option (Grid 12) := box30300_7_gram0_rightRows.map Grid.ofRows
theorem box30300_7_gram0_right_eq : splitChild? row30300Orientation.signs box30300_7_gram0_run0 0 0 4 5 (113944985933378) true = box30300_7_gram0_right := by decide +kernel

theorem box30300_7_gram1_run : box30300_7_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram0_left

def box30300_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram0_left 0 0 5 6 (105967486754700) false).map Grid.toRows)
def box30300_7_gram1_left : Option (Grid 12) := box30300_7_gram1_leftRows.map Grid.ofRows
theorem box30300_7_gram1_left_eq : splitChild? row30300Orientation.signs box30300_7_gram0_left 0 0 5 6 (105967486754700) false = box30300_7_gram1_left := by decide +kernel

def box30300_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram0_left 0 0 5 6 (105967486754700) true).map Grid.toRows)
def box30300_7_gram1_right : Option (Grid 12) := box30300_7_gram1_rightRows.map Grid.ofRows
theorem box30300_7_gram1_right_eq : splitChild? row30300Orientation.signs box30300_7_gram0_left 0 0 5 6 (105967486754700) true = box30300_7_gram1_right := by decide +kernel

theorem box30300_7_gram2_run : box30300_7_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram1_left

def box30300_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram1_left 0 0 4 5 (67545793703079) false).map Grid.toRows)
def box30300_7_gram2_left : Option (Grid 12) := box30300_7_gram2_leftRows.map Grid.ofRows
theorem box30300_7_gram2_left_eq : splitChild? row30300Orientation.signs box30300_7_gram1_left 0 0 4 5 (67545793703079) false = box30300_7_gram2_left := by decide +kernel

def box30300_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram1_left 0 0 4 5 (67545793703079) true).map Grid.toRows)
def box30300_7_gram2_right : Option (Grid 12) := box30300_7_gram2_rightRows.map Grid.ofRows
theorem box30300_7_gram2_right_eq : splitChild? row30300Orientation.signs box30300_7_gram1_left 0 0 4 5 (67545793703079) true = box30300_7_gram2_right := by decide +kernel

def box30300_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_7_gram6_run0 : Option (Grid 12) := box30300_7_gram6_run0Rows.map Grid.ofRows
theorem box30300_7_gram6_run0_eq : (box30300_7_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_7_gram6_run0 := by decide +kernel

theorem box30300_7_gram6_run : box30300_7_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_7_gram6_run0 :=
  box30300_7_gram6_run0_eq

def box30300_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram6_run0 0 0 5 6 (63557044113740) false).map Grid.toRows)
def box30300_7_gram6_left : Option (Grid 12) := box30300_7_gram6_leftRows.map Grid.ofRows
theorem box30300_7_gram6_left_eq : splitChild? row30300Orientation.signs box30300_7_gram6_run0 0 0 5 6 (63557044113740) false = box30300_7_gram6_left := by decide +kernel

def box30300_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram6_run0 0 0 5 6 (63557044113740) true).map Grid.toRows)
def box30300_7_gram6_right : Option (Grid 12) := box30300_7_gram6_rightRows.map Grid.ofRows
theorem box30300_7_gram6_right_eq : splitChild? row30300Orientation.signs box30300_7_gram6_run0 0 0 5 6 (63557044113740) true = box30300_7_gram6_right := by decide +kernel

theorem box30300_7_gram22_run : box30300_7_gram6_right.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram6_right :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram6_right

def box30300_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram6_right 0 0 4 5 (90745389818228) false).map Grid.toRows)
def box30300_7_gram22_left : Option (Grid 12) := box30300_7_gram22_leftRows.map Grid.ofRows
theorem box30300_7_gram22_left_eq : splitChild? row30300Orientation.signs box30300_7_gram6_right 0 0 4 5 (90745389818228) false = box30300_7_gram22_left := by decide +kernel

def box30300_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram6_right 0 0 4 5 (90745389818228) true).map Grid.toRows)
def box30300_7_gram22_right : Option (Grid 12) := box30300_7_gram22_rightRows.map Grid.ofRows
theorem box30300_7_gram22_right_eq : splitChild? row30300Orientation.signs box30300_7_gram6_right 0 0 4 5 (90745389818228) true = box30300_7_gram22_right := by decide +kernel

def box30300_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram22_right.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
def box30300_7_gram38_run0 : Option (Grid 12) := box30300_7_gram38_run0Rows.map Grid.ofRows
theorem box30300_7_gram38_run0_eq : (box30300_7_gram22_right.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_7_gram38_run0 := by decide +kernel

theorem box30300_7_gram38_run : box30300_7_gram22_right.bind (run row30300Orientation.signs 2 0x21949154) = box30300_7_gram38_run0 :=
  box30300_7_gram38_run0_eq

def box30300_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram38_run0 0 0 5 6 (84762265434220) false).map Grid.toRows)
def box30300_7_gram38_left : Option (Grid 12) := box30300_7_gram38_leftRows.map Grid.ofRows
theorem box30300_7_gram38_left_eq : splitChild? row30300Orientation.signs box30300_7_gram38_run0 0 0 5 6 (84762265434220) false = box30300_7_gram38_left := by decide +kernel

def box30300_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram38_run0 0 0 5 6 (84762265434220) true).map Grid.toRows)
def box30300_7_gram38_right : Option (Grid 12) := box30300_7_gram38_rightRows.map Grid.ofRows
theorem box30300_7_gram38_right_eq : splitChild? row30300Orientation.signs box30300_7_gram38_run0 0 0 5 6 (84762265434220) true = box30300_7_gram38_right := by decide +kernel

def box30300_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram0_right.bind (run row30300Orientation.signs 3 0xa25450425041))).map Grid.toRows)
def box30300_7_gram88_run0 : Option (Grid 12) := box30300_7_gram88_run0Rows.map Grid.ofRows
theorem box30300_7_gram88_run0_eq : (box30300_7_gram0_right.bind (run row30300Orientation.signs 3 0xa25450425041)) = box30300_7_gram88_run0 := by decide +kernel

theorem box30300_7_gram88_run : box30300_7_gram0_right.bind (run row30300Orientation.signs 3 0xa25450425041) = box30300_7_gram88_run0 :=
  box30300_7_gram88_run0_eq

def box30300_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram88_run0 0 0 5 6 (78040691734400) false).map Grid.toRows)
def box30300_7_gram88_left : Option (Grid 12) := box30300_7_gram88_leftRows.map Grid.ofRows
theorem box30300_7_gram88_left_eq : splitChild? row30300Orientation.signs box30300_7_gram88_run0 0 0 5 6 (78040691734400) false = box30300_7_gram88_left := by decide +kernel

def box30300_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram88_run0 0 0 5 6 (78040691734400) true).map Grid.toRows)
def box30300_7_gram88_right : Option (Grid 12) := box30300_7_gram88_rightRows.map Grid.ofRows
theorem box30300_7_gram88_right_eq : splitChild? row30300Orientation.signs box30300_7_gram88_run0 0 0 5 6 (78040691734400) true = box30300_7_gram88_right := by decide +kernel

def box30300_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram88_left.bind (run row30300Orientation.signs 3 0x314040515486))).map Grid.toRows)
def box30300_7_gram89_run0 : Option (Grid 12) := box30300_7_gram89_run0Rows.map Grid.ofRows
theorem box30300_7_gram89_run0_eq : (box30300_7_gram88_left.bind (run row30300Orientation.signs 3 0x314040515486)) = box30300_7_gram89_run0 := by decide +kernel

theorem box30300_7_gram89_run : box30300_7_gram88_left.bind (run row30300Orientation.signs 3 0x314040515486) = box30300_7_gram89_run0 :=
  box30300_7_gram89_run0_eq

def box30300_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram89_run0 0 0 4 5 (143977201584703) false).map Grid.toRows)
def box30300_7_gram89_left : Option (Grid 12) := box30300_7_gram89_leftRows.map Grid.ofRows
theorem box30300_7_gram89_left_eq : splitChild? row30300Orientation.signs box30300_7_gram89_run0 0 0 4 5 (143977201584703) false = box30300_7_gram89_left := by decide +kernel

def box30300_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram89_run0 0 0 4 5 (143977201584703) true).map Grid.toRows)
def box30300_7_gram89_right : Option (Grid 12) := box30300_7_gram89_rightRows.map Grid.ofRows
theorem box30300_7_gram89_right_eq : splitChild? row30300Orientation.signs box30300_7_gram89_run0 0 0 4 5 (143977201584703) true = box30300_7_gram89_right := by decide +kernel

theorem box30300_7_gram90_run : box30300_7_gram89_left.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram89_left :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram89_left

def box30300_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram89_left 0 0 5 6 (49593646603590) false).map Grid.toRows)
def box30300_7_gram90_left : Option (Grid 12) := box30300_7_gram90_leftRows.map Grid.ofRows
theorem box30300_7_gram90_left_eq : splitChild? row30300Orientation.signs box30300_7_gram89_left 0 0 5 6 (49593646603590) false = box30300_7_gram90_left := by decide +kernel

def box30300_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram89_left 0 0 5 6 (49593646603590) true).map Grid.toRows)
def box30300_7_gram90_right : Option (Grid 12) := box30300_7_gram90_rightRows.map Grid.ofRows
theorem box30300_7_gram90_right_eq : splitChild? row30300Orientation.signs box30300_7_gram89_left 0 0 5 6 (49593646603590) true = box30300_7_gram90_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
