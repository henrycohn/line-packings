module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box12133_11_start : Option (Grid 12) := box12133_11_startRows.map Grid.ofRows
theorem box12133_11_start_eq : (some (angleStart row12133Pattern row12133Cuts (207851678114774, 208221114021707))) = box12133_11_start := by decide +kernel

def box12133_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_start.bind (run row12133Orientation.signs 19 0x612021303210213032102130321021303210213032102130321084b9a89587b3b083b1732130))).map Grid.toRows)
def box12133_11_gram0_run0 : Option (Grid 12) := box12133_11_gram0_run0Rows.map Grid.ofRows
theorem box12133_11_gram0_run0_eq : (box12133_11_start.bind (run row12133Orientation.signs 19 0x612021303210213032102130321021303210213032102130321084b9a89587b3b083b1732130)) = box12133_11_gram0_run0 := by decide +kernel

theorem box12133_11_gram0_run : box12133_11_start.bind (run row12133Orientation.signs 19 0x612021303210213032102130321021303210213032102130321084b9a89587b3b083b1732130) = box12133_11_gram0_run0 :=
  box12133_11_gram0_run0_eq

def box12133_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram0_run0 0 0 1 10 (116858542213402) false).map Grid.toRows)
def box12133_11_gram0_left : Option (Grid 12) := box12133_11_gram0_leftRows.map Grid.ofRows
theorem box12133_11_gram0_left_eq : splitChild? row12133Orientation.signs box12133_11_gram0_run0 0 0 1 10 (116858542213402) false = box12133_11_gram0_left := by decide +kernel

def box12133_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram0_run0 0 0 1 10 (116858542213402) true).map Grid.toRows)
def box12133_11_gram0_right : Option (Grid 12) := box12133_11_gram0_rightRows.map Grid.ofRows
theorem box12133_11_gram0_right_eq : splitChild? row12133Orientation.signs box12133_11_gram0_run0 0 0 1 10 (116858542213402) true = box12133_11_gram0_right := by decide +kernel

theorem box12133_11_gram1_run : box12133_11_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram0_left

def box12133_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram0_left 0 0 1 8 (118922601472234) false).map Grid.toRows)
def box12133_11_gram1_left : Option (Grid 12) := box12133_11_gram1_leftRows.map Grid.ofRows
theorem box12133_11_gram1_left_eq : splitChild? row12133Orientation.signs box12133_11_gram0_left 0 0 1 8 (118922601472234) false = box12133_11_gram1_left := by decide +kernel

def box12133_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram0_left 0 0 1 8 (118922601472234) true).map Grid.toRows)
def box12133_11_gram1_right : Option (Grid 12) := box12133_11_gram1_rightRows.map Grid.ofRows
theorem box12133_11_gram1_right_eq : splitChild? row12133Orientation.signs box12133_11_gram0_left 0 0 1 8 (118922601472234) true = box12133_11_gram1_right := by decide +kernel

theorem box12133_11_gram2_run : box12133_11_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram1_left

def box12133_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram1_left 0 0 4 8 (101517968705586) false).map Grid.toRows)
def box12133_11_gram2_left : Option (Grid 12) := box12133_11_gram2_leftRows.map Grid.ofRows
theorem box12133_11_gram2_left_eq : splitChild? row12133Orientation.signs box12133_11_gram1_left 0 0 4 8 (101517968705586) false = box12133_11_gram2_left := by decide +kernel

def box12133_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram1_left 0 0 4 8 (101517968705586) true).map Grid.toRows)
def box12133_11_gram2_right : Option (Grid 12) := box12133_11_gram2_rightRows.map Grid.ofRows
theorem box12133_11_gram2_right_eq : splitChild? row12133Orientation.signs box12133_11_gram1_left 0 0 4 8 (101517968705586) true = box12133_11_gram2_right := by decide +kernel

def box12133_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_11_gram3_run0 : Option (Grid 12) := box12133_11_gram3_run0Rows.map Grid.ofRows
theorem box12133_11_gram3_run0_eq : (box12133_11_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_11_gram3_run0 := by decide +kernel

theorem box12133_11_gram3_run : box12133_11_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_11_gram3_run0 :=
  box12133_11_gram3_run0_eq

def box12133_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram3_run0 0 0 1 10 (71177256309250) false).map Grid.toRows)
def box12133_11_gram3_left : Option (Grid 12) := box12133_11_gram3_leftRows.map Grid.ofRows
theorem box12133_11_gram3_left_eq : splitChild? row12133Orientation.signs box12133_11_gram3_run0 0 0 1 10 (71177256309250) false = box12133_11_gram3_left := by decide +kernel

def box12133_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram3_run0 0 0 1 10 (71177256309250) true).map Grid.toRows)
def box12133_11_gram3_right : Option (Grid 12) := box12133_11_gram3_rightRows.map Grid.ofRows
theorem box12133_11_gram3_right_eq : splitChild? row12133Orientation.signs box12133_11_gram3_run0 0 0 1 10 (71177256309250) true = box12133_11_gram3_right := by decide +kernel

theorem box12133_11_gram29_run : box12133_11_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram3_right

def box12133_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram3_right 0 0 1 8 (74273345197498) false).map Grid.toRows)
def box12133_11_gram29_left : Option (Grid 12) := box12133_11_gram29_leftRows.map Grid.ofRows
theorem box12133_11_gram29_left_eq : splitChild? row12133Orientation.signs box12133_11_gram3_right 0 0 1 8 (74273345197498) false = box12133_11_gram29_left := by decide +kernel

def box12133_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram3_right 0 0 1 8 (74273345197498) true).map Grid.toRows)
def box12133_11_gram29_right : Option (Grid 12) := box12133_11_gram29_rightRows.map Grid.ofRows
theorem box12133_11_gram29_right_eq : splitChild? row12133Orientation.signs box12133_11_gram3_right 0 0 1 8 (74273345197498) true = box12133_11_gram29_right := by decide +kernel

theorem box12133_11_gram83_run : box12133_11_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram1_right

def box12133_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram1_right 0 0 4 8 (101517968705586) false).map Grid.toRows)
def box12133_11_gram83_left : Option (Grid 12) := box12133_11_gram83_leftRows.map Grid.ofRows
theorem box12133_11_gram83_left_eq : splitChild? row12133Orientation.signs box12133_11_gram1_right 0 0 4 8 (101517968705586) false = box12133_11_gram83_left := by decide +kernel

def box12133_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram1_right 0 0 4 8 (101517968705586) true).map Grid.toRows)
def box12133_11_gram83_right : Option (Grid 12) := box12133_11_gram83_rightRows.map Grid.ofRows
theorem box12133_11_gram83_right_eq : splitChild? row12133Orientation.signs box12133_11_gram1_right 0 0 4 8 (101517968705586) true = box12133_11_gram83_right := by decide +kernel

theorem box12133_11_gram84_run : box12133_11_gram83_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram83_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram83_left

def box12133_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram83_left 0 0 1 10 (71177256309250) false).map Grid.toRows)
def box12133_11_gram84_left : Option (Grid 12) := box12133_11_gram84_leftRows.map Grid.ofRows
theorem box12133_11_gram84_left_eq : splitChild? row12133Orientation.signs box12133_11_gram83_left 0 0 1 10 (71177256309250) false = box12133_11_gram84_left := by decide +kernel

def box12133_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram83_left 0 0 1 10 (71177256309250) true).map Grid.toRows)
def box12133_11_gram84_right : Option (Grid 12) := box12133_11_gram84_rightRows.map Grid.ofRows
theorem box12133_11_gram84_right_eq : splitChild? row12133Orientation.signs box12133_11_gram83_left 0 0 1 10 (71177256309250) true = box12133_11_gram84_right := by decide +kernel

theorem box12133_11_gram85_run : box12133_11_gram84_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram84_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram84_left

def box12133_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram84_left 0 0 1 8 (163571857746970) false).map Grid.toRows)
def box12133_11_gram85_left : Option (Grid 12) := box12133_11_gram85_leftRows.map Grid.ofRows
theorem box12133_11_gram85_left_eq : splitChild? row12133Orientation.signs box12133_11_gram84_left 0 0 1 8 (163571857746970) false = box12133_11_gram85_left := by decide +kernel

def box12133_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram84_left 0 0 1 8 (163571857746970) true).map Grid.toRows)
def box12133_11_gram85_right : Option (Grid 12) := box12133_11_gram85_rightRows.map Grid.ofRows
theorem box12133_11_gram85_right_eq : splitChild? row12133Orientation.signs box12133_11_gram84_left 0 0 1 8 (163571857746970) true = box12133_11_gram85_right := by decide +kernel

theorem box12133_11_gram86_run : box12133_11_gram85_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram85_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram85_left

def box12133_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram85_left 0 0 4 8 (63506969555342) false).map Grid.toRows)
def box12133_11_gram86_left : Option (Grid 12) := box12133_11_gram86_leftRows.map Grid.ofRows
theorem box12133_11_gram86_left_eq : splitChild? row12133Orientation.signs box12133_11_gram85_left 0 0 4 8 (63506969555342) false = box12133_11_gram86_left := by decide +kernel

def box12133_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram85_left 0 0 4 8 (63506969555342) true).map Grid.toRows)
def box12133_11_gram86_right : Option (Grid 12) := box12133_11_gram86_rightRows.map Grid.ofRows
theorem box12133_11_gram86_right_eq : splitChild? row12133Orientation.signs box12133_11_gram85_left 0 0 4 8 (63506969555342) true = box12133_11_gram86_right := by decide +kernel

def box12133_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram85_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
def box12133_11_gram145_run0 : Option (Grid 12) := box12133_11_gram145_run0Rows.map Grid.ofRows
theorem box12133_11_gram145_run0_eq : (box12133_11_gram85_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_11_gram145_run0 := by decide +kernel

theorem box12133_11_gram145_run : box12133_11_gram85_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_11_gram145_run0 :=
  box12133_11_gram145_run0_eq

def box12133_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram145_run0 0 0 4 8 (67061368043269) false).map Grid.toRows)
def box12133_11_gram145_left : Option (Grid 12) := box12133_11_gram145_leftRows.map Grid.ofRows
theorem box12133_11_gram145_left_eq : splitChild? row12133Orientation.signs box12133_11_gram145_run0 0 0 4 8 (67061368043269) false = box12133_11_gram145_left := by decide +kernel

def box12133_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram145_run0 0 0 4 8 (67061368043269) true).map Grid.toRows)
def box12133_11_gram145_right : Option (Grid 12) := box12133_11_gram145_rightRows.map Grid.ofRows
theorem box12133_11_gram145_right_eq : splitChild? row12133Orientation.signs box12133_11_gram145_run0 0 0 4 8 (67061368043269) true = box12133_11_gram145_right := by decide +kernel

theorem box12133_11_gram184_run : box12133_11_gram84_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram84_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram84_right

def box12133_11_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram84_right 0 0 1 8 (163571857746970) false).map Grid.toRows)
def box12133_11_gram184_left : Option (Grid 12) := box12133_11_gram184_leftRows.map Grid.ofRows
theorem box12133_11_gram184_left_eq : splitChild? row12133Orientation.signs box12133_11_gram84_right 0 0 1 8 (163571857746970) false = box12133_11_gram184_left := by decide +kernel

def box12133_11_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram84_right 0 0 1 8 (163571857746970) true).map Grid.toRows)
def box12133_11_gram184_right : Option (Grid 12) := box12133_11_gram184_rightRows.map Grid.ofRows
theorem box12133_11_gram184_right_eq : splitChild? row12133Orientation.signs box12133_11_gram84_right 0 0 1 8 (163571857746970) true = box12133_11_gram184_right := by decide +kernel

def box12133_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_11_gram246_run0 : Option (Grid 12) := box12133_11_gram246_run0Rows.map Grid.ofRows
theorem box12133_11_gram246_run0_eq : (box12133_11_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_11_gram246_run0 := by decide +kernel

theorem box12133_11_gram246_run : box12133_11_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_11_gram246_run0 :=
  box12133_11_gram246_run0_eq

def box12133_11_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram246_run0 0 0 1 8 (118922601472234) false).map Grid.toRows)
def box12133_11_gram246_left : Option (Grid 12) := box12133_11_gram246_leftRows.map Grid.ofRows
theorem box12133_11_gram246_left_eq : splitChild? row12133Orientation.signs box12133_11_gram246_run0 0 0 1 8 (118922601472234) false = box12133_11_gram246_left := by decide +kernel

def box12133_11_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram246_run0 0 0 1 8 (118922601472234) true).map Grid.toRows)
def box12133_11_gram246_right : Option (Grid 12) := box12133_11_gram246_rightRows.map Grid.ofRows
theorem box12133_11_gram246_right_eq : splitChild? row12133Orientation.signs box12133_11_gram246_run0 0 0 1 8 (118922601472234) true = box12133_11_gram246_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
