module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box30498_4_start : Option (Grid 12) := box30498_4_startRows.map Grid.ofRows
theorem box30498_4_start_eq : (some (angleStart row30498Pattern row30498Cuts (205265626766245, 205635062673177))) = box30498_4_start := by decide +kernel

def box30498_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_start.bind (run row30498Orientation.signs 1 0x9574))).map Grid.toRows)
def box30498_4_gram0_run0 : Option (Grid 12) := box30498_4_gram0_run0Rows.map Grid.ofRows
theorem box30498_4_gram0_run0_eq : (box30498_4_start.bind (run row30498Orientation.signs 1 0x9574)) = box30498_4_gram0_run0 := by decide +kernel

theorem box30498_4_gram0_run : box30498_4_start.bind (run row30498Orientation.signs 1 0x9574) = box30498_4_gram0_run0 :=
  box30498_4_gram0_run0_eq

def box30498_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram0_run0 0 0 2 10 (-111770001300544) false).map Grid.toRows)
def box30498_4_gram0_left : Option (Grid 12) := box30498_4_gram0_leftRows.map Grid.ofRows
theorem box30498_4_gram0_left_eq : splitChild? row30498Orientation.signs box30498_4_gram0_run0 0 0 2 10 (-111770001300544) false = box30498_4_gram0_left := by decide +kernel

def box30498_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram0_run0 0 0 2 10 (-111770001300544) true).map Grid.toRows)
def box30498_4_gram0_right : Option (Grid 12) := box30498_4_gram0_rightRows.map Grid.ofRows
theorem box30498_4_gram0_right_eq : splitChild? row30498Orientation.signs box30498_4_gram0_run0 0 0 2 10 (-111770001300544) true = box30498_4_gram0_right := by decide +kernel

theorem box30498_4_gram4_run : box30498_4_gram0_right.bind (run row30498Orientation.signs 0 0x0) = box30498_4_gram0_right :=
  run_from_zero row30498Orientation.signs 0 box30498_4_gram0_right

def box30498_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram0_right 0 0 5 10 (101004760933428) false).map Grid.toRows)
def box30498_4_gram4_left : Option (Grid 12) := box30498_4_gram4_leftRows.map Grid.ofRows
theorem box30498_4_gram4_left_eq : splitChild? row30498Orientation.signs box30498_4_gram0_right 0 0 5 10 (101004760933428) false = box30498_4_gram4_left := by decide +kernel

def box30498_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram0_right 0 0 5 10 (101004760933428) true).map Grid.toRows)
def box30498_4_gram4_right : Option (Grid 12) := box30498_4_gram4_rightRows.map Grid.ofRows
theorem box30498_4_gram4_right_eq : splitChild? row30498Orientation.signs box30498_4_gram0_right 0 0 5 10 (101004760933428) true = box30498_4_gram4_right := by decide +kernel

theorem box30498_4_gram5_run : box30498_4_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_4_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_4_gram4_left

def box30498_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram4_left 0 0 2 10 (-64837470614227) false).map Grid.toRows)
def box30498_4_gram5_left : Option (Grid 12) := box30498_4_gram5_leftRows.map Grid.ofRows
theorem box30498_4_gram5_left_eq : splitChild? row30498Orientation.signs box30498_4_gram4_left 0 0 2 10 (-64837470614227) false = box30498_4_gram5_left := by decide +kernel

def box30498_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram4_left 0 0 2 10 (-64837470614227) true).map Grid.toRows)
def box30498_4_gram5_right : Option (Grid 12) := box30498_4_gram5_rightRows.map Grid.ofRows
theorem box30498_4_gram5_right_eq : splitChild? row30498Orientation.signs box30498_4_gram4_left 0 0 2 10 (-64837470614227) true = box30498_4_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
