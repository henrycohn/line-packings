module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6980 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box6980_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6980Pattern row6980Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box6980_4_start : Option (Grid 12) := box6980_4_startRows.map Grid.ofRows
theorem box6980_4_start_eq : (some (angleStart row6980Pattern row6980Cuts (205265626766245, 205635062673177))) = box6980_4_start := by decide +kernel

def box6980_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_start.bind (run row6980Orientation.signs 8 0x8261213032103261213032103261217095867261))).map Grid.toRows)
def box6980_4_gram0_run0 : Option (Grid 12) := box6980_4_gram0_run0Rows.map Grid.ofRows
theorem box6980_4_gram0_run0_eq : (box6980_4_start.bind (run row6980Orientation.signs 8 0x8261213032103261213032103261217095867261)) = box6980_4_gram0_run0 := by decide +kernel

def box6980_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram0_run0.bind (run row6980Orientation.signs 2 0x82612130))).map Grid.toRows)
def box6980_4_gram0_run8 : Option (Grid 12) := box6980_4_gram0_run8Rows.map Grid.ofRows
theorem box6980_4_gram0_run8_eq : (box6980_4_gram0_run0.bind (run row6980Orientation.signs 2 0x82612130)) = box6980_4_gram0_run8 := by decide +kernel

theorem box6980_4_gram0_run : box6980_4_start.bind (run row6980Orientation.signs 10 0x8261213032103261213032103261217095867261) = box6980_4_gram0_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x8261213032103261213032103261217095867261 box6980_4_gram0_run0_eq (box6980_4_gram0_run8_eq)

def box6980_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram0_run8 0 0 1 5 (-39117224756177) false).map Grid.toRows)
def box6980_4_gram0_left : Option (Grid 12) := box6980_4_gram0_leftRows.map Grid.ofRows
theorem box6980_4_gram0_left_eq : splitChild? row6980Orientation.signs box6980_4_gram0_run8 0 0 1 5 (-39117224756177) false = box6980_4_gram0_left := by decide +kernel

def box6980_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram0_run8 0 0 1 5 (-39117224756177) true).map Grid.toRows)
def box6980_4_gram0_right : Option (Grid 12) := box6980_4_gram0_rightRows.map Grid.ofRows
theorem box6980_4_gram0_right_eq : splitChild? row6980Orientation.signs box6980_4_gram0_run8 0 0 1 5 (-39117224756177) true = box6980_4_gram0_right := by decide +kernel

def box6980_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram0_right.bind (run row6980Orientation.signs 1 0x7261))).map Grid.toRows)
def box6980_4_gram6_run0 : Option (Grid 12) := box6980_4_gram6_run0Rows.map Grid.ofRows
theorem box6980_4_gram6_run0_eq : (box6980_4_gram0_right.bind (run row6980Orientation.signs 1 0x7261)) = box6980_4_gram6_run0 := by decide +kernel

theorem box6980_4_gram6_run : box6980_4_gram0_right.bind (run row6980Orientation.signs 1 0x7261) = box6980_4_gram6_run0 :=
  box6980_4_gram6_run0_eq

def box6980_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram6_run0 0 0 3 4 (111770001300543) false).map Grid.toRows)
def box6980_4_gram6_left : Option (Grid 12) := box6980_4_gram6_leftRows.map Grid.ofRows
theorem box6980_4_gram6_left_eq : splitChild? row6980Orientation.signs box6980_4_gram6_run0 0 0 3 4 (111770001300543) false = box6980_4_gram6_left := by decide +kernel

def box6980_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram6_run0 0 0 3 4 (111770001300543) true).map Grid.toRows)
def box6980_4_gram6_right : Option (Grid 12) := box6980_4_gram6_rightRows.map Grid.ofRows
theorem box6980_4_gram6_right_eq : splitChild? row6980Orientation.signs box6980_4_gram6_run0 0 0 3 4 (111770001300543) true = box6980_4_gram6_right := by decide +kernel

theorem box6980_4_gram7_run : box6980_4_gram6_left.bind (run row6980Orientation.signs 0 0x0) = box6980_4_gram6_left :=
  run_from_zero row6980Orientation.signs 0 box6980_4_gram6_left

def box6980_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram6_left 0 0 3 5 (-82207319003352) false).map Grid.toRows)
def box6980_4_gram7_left : Option (Grid 12) := box6980_4_gram7_leftRows.map Grid.ofRows
theorem box6980_4_gram7_left_eq : splitChild? row6980Orientation.signs box6980_4_gram6_left 0 0 3 5 (-82207319003352) false = box6980_4_gram7_left := by decide +kernel

def box6980_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram6_left 0 0 3 5 (-82207319003352) true).map Grid.toRows)
def box6980_4_gram7_right : Option (Grid 12) := box6980_4_gram7_rightRows.map Grid.ofRows
theorem box6980_4_gram7_right_eq : splitChild? row6980Orientation.signs box6980_4_gram6_left 0 0 3 5 (-82207319003352) true = box6980_4_gram7_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
