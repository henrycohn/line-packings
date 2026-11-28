module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21932 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21932_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21932Pattern row21932Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box21932_11_start : Option (Grid 12) := box21932_11_startRows.map Grid.ofRows
theorem box21932_11_start_eq : (some (angleStart row21932Pattern row21932Cuts (207851678114774, 208221114021707))) = box21932_11_start := by decide +kernel

def box21932_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_start.bind (run row21932Orientation.signs 4 0x4371735185319460))).map Grid.toRows)
def box21932_11_gram0_run0 : Option (Grid 12) := box21932_11_gram0_run0Rows.map Grid.ofRows
theorem box21932_11_gram0_run0_eq : (box21932_11_start.bind (run row21932Orientation.signs 4 0x4371735185319460)) = box21932_11_gram0_run0 := by decide +kernel

theorem box21932_11_gram0_run : box21932_11_start.bind (run row21932Orientation.signs 4 0x4371735185319460) = box21932_11_gram0_run0 :=
  box21932_11_gram0_run0_eq

def box21932_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram0_run0 0 0 2 4 (-106592834265143) false).map Grid.toRows)
def box21932_11_gram0_left : Option (Grid 12) := box21932_11_gram0_leftRows.map Grid.ofRows
theorem box21932_11_gram0_left_eq : splitChild? row21932Orientation.signs box21932_11_gram0_run0 0 0 2 4 (-106592834265143) false = box21932_11_gram0_left := by decide +kernel

def box21932_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram0_run0 0 0 2 4 (-106592834265143) true).map Grid.toRows)
def box21932_11_gram0_right : Option (Grid 12) := box21932_11_gram0_rightRows.map Grid.ofRows
theorem box21932_11_gram0_right_eq : splitChild? row21932Orientation.signs box21932_11_gram0_run0 0 0 2 4 (-106592834265143) true = box21932_11_gram0_right := by decide +kernel

theorem box21932_11_gram16_run : box21932_11_gram0_right.bind (run row21932Orientation.signs 0 0x0) = box21932_11_gram0_right :=
  run_from_zero row21932Orientation.signs 0 box21932_11_gram0_right

def box21932_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram0_right 0 0 2 4 (-66044402335121) false).map Grid.toRows)
def box21932_11_gram16_left : Option (Grid 12) := box21932_11_gram16_leftRows.map Grid.ofRows
theorem box21932_11_gram16_left_eq : splitChild? row21932Orientation.signs box21932_11_gram0_right 0 0 2 4 (-66044402335121) false = box21932_11_gram16_left := by decide +kernel

def box21932_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram0_right 0 0 2 4 (-66044402335121) true).map Grid.toRows)
def box21932_11_gram16_right : Option (Grid 12) := box21932_11_gram16_rightRows.map Grid.ofRows
theorem box21932_11_gram16_right_eq : splitChild? row21932Orientation.signs box21932_11_gram0_right 0 0 2 4 (-66044402335121) true = box21932_11_gram16_right := by decide +kernel

theorem box21932_11_gram17_run : box21932_11_gram16_left.bind (run row21932Orientation.signs 0 0x0) = box21932_11_gram16_left :=
  run_from_zero row21932Orientation.signs 0 box21932_11_gram16_left

def box21932_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram16_left 0 0 1 2 (85260356554444) false).map Grid.toRows)
def box21932_11_gram17_left : Option (Grid 12) := box21932_11_gram17_leftRows.map Grid.ofRows
theorem box21932_11_gram17_left_eq : splitChild? row21932Orientation.signs box21932_11_gram16_left 0 0 1 2 (85260356554444) false = box21932_11_gram17_left := by decide +kernel

def box21932_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram16_left 0 0 1 2 (85260356554444) true).map Grid.toRows)
def box21932_11_gram17_right : Option (Grid 12) := box21932_11_gram17_rightRows.map Grid.ofRows
theorem box21932_11_gram17_right_eq : splitChild? row21932Orientation.signs box21932_11_gram16_left 0 0 1 2 (85260356554444) true = box21932_11_gram17_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
