module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30502_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box30502_10_start : Option (Grid 12) := box30502_10_startRows.map Grid.ofRows
theorem box30502_10_start_eq : (some (angleStart row30502Pattern row30502Cuts (207482242207841, 207851678114774))) = box30502_10_start := by decide +kernel

def box30502_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_start.bind (run row30502Orientation.signs 6 0x927676929276329750612160))).map Grid.toRows)
def box30502_10_gram0_run0 : Option (Grid 12) := box30502_10_gram0_run0Rows.map Grid.ofRows
theorem box30502_10_gram0_run0_eq : (box30502_10_start.bind (run row30502Orientation.signs 6 0x927676929276329750612160)) = box30502_10_gram0_run0 := by decide +kernel

theorem box30502_10_gram0_run : box30502_10_start.bind (run row30502Orientation.signs 6 0x927676929276329750612160) = box30502_10_gram0_run0 :=
  box30502_10_gram0_run0_eq

def box30502_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram0_run0 0 0 2 3 (113523452323222) false).map Grid.toRows)
def box30502_10_gram0_left : Option (Grid 12) := box30502_10_gram0_leftRows.map Grid.ofRows
theorem box30502_10_gram0_left_eq : splitChild? row30502Orientation.signs box30502_10_gram0_run0 0 0 2 3 (113523452323222) false = box30502_10_gram0_left := by decide +kernel

def box30502_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram0_run0 0 0 2 3 (113523452323222) true).map Grid.toRows)
def box30502_10_gram0_right : Option (Grid 12) := box30502_10_gram0_rightRows.map Grid.ofRows
theorem box30502_10_gram0_right_eq : splitChild? row30502Orientation.signs box30502_10_gram0_run0 0 0 2 3 (113523452323222) true = box30502_10_gram0_right := by decide +kernel

theorem box30502_10_gram1_run : box30502_10_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_10_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_10_gram0_left

def box30502_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram0_left 0 0 0 5 (130641247215582) false).map Grid.toRows)
def box30502_10_gram1_left : Option (Grid 12) := box30502_10_gram1_leftRows.map Grid.ofRows
theorem box30502_10_gram1_left_eq : splitChild? row30502Orientation.signs box30502_10_gram0_left 0 0 0 5 (130641247215582) false = box30502_10_gram1_left := by decide +kernel

def box30502_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram0_left 0 0 0 5 (130641247215582) true).map Grid.toRows)
def box30502_10_gram1_right : Option (Grid 12) := box30502_10_gram1_rightRows.map Grid.ofRows
theorem box30502_10_gram1_right_eq : splitChild? row30502Orientation.signs box30502_10_gram0_left 0 0 0 5 (130641247215582) true = box30502_10_gram1_right := by decide +kernel

theorem box30502_10_gram7_run : box30502_10_gram1_right.bind (run row30502Orientation.signs 0 0x0) = box30502_10_gram1_right :=
  run_from_zero row30502Orientation.signs 0 box30502_10_gram1_right

def box30502_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram1_right 0 0 2 3 (68964585593736) false).map Grid.toRows)
def box30502_10_gram7_left : Option (Grid 12) := box30502_10_gram7_leftRows.map Grid.ofRows
theorem box30502_10_gram7_left_eq : splitChild? row30502Orientation.signs box30502_10_gram1_right 0 0 2 3 (68964585593736) false = box30502_10_gram7_left := by decide +kernel

def box30502_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram1_right 0 0 2 3 (68964585593736) true).map Grid.toRows)
def box30502_10_gram7_right : Option (Grid 12) := box30502_10_gram7_rightRows.map Grid.ofRows
theorem box30502_10_gram7_right_eq : splitChild? row30502Orientation.signs box30502_10_gram1_right 0 0 2 3 (68964585593736) true = box30502_10_gram7_right := by decide +kernel

def box30502_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
def box30502_10_gram9_run0 : Option (Grid 12) := box30502_10_gram9_run0Rows.map Grid.ofRows
theorem box30502_10_gram9_run0_eq : (box30502_10_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_10_gram9_run0 := by decide +kernel

theorem box30502_10_gram9_run : box30502_10_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_10_gram9_run0 :=
  box30502_10_gram9_run0_eq

def box30502_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram9_run0 0 0 0 5 (169246462665178) false).map Grid.toRows)
def box30502_10_gram9_left : Option (Grid 12) := box30502_10_gram9_leftRows.map Grid.ofRows
theorem box30502_10_gram9_left_eq : splitChild? row30502Orientation.signs box30502_10_gram9_run0 0 0 0 5 (169246462665178) false = box30502_10_gram9_left := by decide +kernel

def box30502_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram9_run0 0 0 0 5 (169246462665178) true).map Grid.toRows)
def box30502_10_gram9_right : Option (Grid 12) := box30502_10_gram9_rightRows.map Grid.ofRows
theorem box30502_10_gram9_right_eq : splitChild? row30502Orientation.signs box30502_10_gram9_run0 0 0 0 5 (169246462665178) true = box30502_10_gram9_right := by decide +kernel

def box30502_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_10_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150))).map Grid.toRows)
def box30502_10_gram11_run0 : Option (Grid 12) := box30502_10_gram11_run0Rows.map Grid.ofRows
theorem box30502_10_gram11_run0_eq : (box30502_10_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150)) = box30502_10_gram11_run0 := by decide +kernel

theorem box30502_10_gram11_run : box30502_10_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150) = box30502_10_gram11_run0 :=
  box30502_10_gram11_run0_eq

def box30502_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram11_run0 0 0 2 3 (91244018958479) false).map Grid.toRows)
def box30502_10_gram11_left : Option (Grid 12) := box30502_10_gram11_leftRows.map Grid.ofRows
theorem box30502_10_gram11_left_eq : splitChild? row30502Orientation.signs box30502_10_gram11_run0 0 0 2 3 (91244018958479) false = box30502_10_gram11_left := by decide +kernel

def box30502_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_10_gram11_run0 0 0 2 3 (91244018958479) true).map Grid.toRows)
def box30502_10_gram11_right : Option (Grid 12) := box30502_10_gram11_rightRows.map Grid.ofRows
theorem box30502_10_gram11_right_eq : splitChild? row30502Orientation.signs box30502_10_gram11_run0 0 0 2 3 (91244018958479) true = box30502_10_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
