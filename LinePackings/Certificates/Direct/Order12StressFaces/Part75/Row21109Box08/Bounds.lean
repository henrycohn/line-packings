module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21109_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box21109_8_start : Option (Grid 12) := box21109_8_startRows.map Grid.ofRows
theorem box21109_8_start_eq : (some (angleStart row21109Pattern row21109Cuts (207851678114774, 208221114021707))) = box21109_8_start := by decide +kernel

def box21109_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_start.bind (run row21109Orientation.signs 32 0x21538043548184535481213032108453213054103210b08321535432502121303210b37521538051502121303210748573859875847521539043634032406140213063103210))).map Grid.toRows)
def box21109_8_gram0_run0 : Option (Grid 12) := box21109_8_gram0_run0Rows.map Grid.ofRows
theorem box21109_8_gram0_run0_eq : (box21109_8_start.bind (run row21109Orientation.signs 32 0x21538043548184535481213032108453213054103210b08321535432502121303210b37521538051502121303210748573859875847521539043634032406140213063103210)) = box21109_8_gram0_run0 := by decide +kernel

def box21109_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram0_run0.bind (run row21109Orientation.signs 3 0x215380435481))).map Grid.toRows)
def box21109_8_gram0_run32 : Option (Grid 12) := box21109_8_gram0_run32Rows.map Grid.ofRows
theorem box21109_8_gram0_run32_eq : (box21109_8_gram0_run0.bind (run row21109Orientation.signs 3 0x215380435481)) = box21109_8_gram0_run32 := by decide +kernel

theorem box21109_8_gram0_run : box21109_8_start.bind (run row21109Orientation.signs 35 0x21538043548184535481213032108453213054103210b08321535432502121303210b37521538051502121303210748573859875847521539043634032406140213063103210) = box21109_8_gram0_run32 :=
  run_from_eq row21109Orientation.signs 32 3 0x21538043548184535481213032108453213054103210b08321535432502121303210b37521538051502121303210748573859875847521539043634032406140213063103210 box21109_8_gram0_run0_eq (box21109_8_gram0_run32_eq)

def box21109_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram0_run32 0 0 0 7 (143109137161080) false).map Grid.toRows)
def box21109_8_gram0_left : Option (Grid 12) := box21109_8_gram0_leftRows.map Grid.ofRows
theorem box21109_8_gram0_left_eq : splitChild? row21109Orientation.signs box21109_8_gram0_run32 0 0 0 7 (143109137161080) false = box21109_8_gram0_left := by decide +kernel

def box21109_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram0_run32 0 0 0 7 (143109137161080) true).map Grid.toRows)
def box21109_8_gram0_right : Option (Grid 12) := box21109_8_gram0_rightRows.map Grid.ofRows
theorem box21109_8_gram0_right_eq : splitChild? row21109Orientation.signs box21109_8_gram0_run32 0 0 0 7 (143109137161080) true = box21109_8_gram0_right := by decide +kernel

theorem box21109_8_gram2_run : box21109_8_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_8_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_8_gram0_right

def box21109_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram0_right 0 0 1 2 (85062988361073) false).map Grid.toRows)
def box21109_8_gram2_left : Option (Grid 12) := box21109_8_gram2_leftRows.map Grid.ofRows
theorem box21109_8_gram2_left_eq : splitChild? row21109Orientation.signs box21109_8_gram0_right 0 0 1 2 (85062988361073) false = box21109_8_gram2_left := by decide +kernel

def box21109_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram0_right 0 0 1 2 (85062988361073) true).map Grid.toRows)
def box21109_8_gram2_right : Option (Grid 12) := box21109_8_gram2_rightRows.map Grid.ofRows
theorem box21109_8_gram2_right_eq : splitChild? row21109Orientation.signs box21109_8_gram0_right 0 0 1 2 (85062988361073) true = box21109_8_gram2_right := by decide +kernel

def box21109_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram2_left.bind (run row21109Orientation.signs 27 0x5321a253215380436052541032107385b184a0549054845321536543a432423153215021541032102153532150213210215332515321))).map Grid.toRows)
def box21109_8_gram3_run0 : Option (Grid 12) := box21109_8_gram3_run0Rows.map Grid.ofRows
theorem box21109_8_gram3_run0_eq : (box21109_8_gram2_left.bind (run row21109Orientation.signs 27 0x5321a253215380436052541032107385b184a0549054845321536543a432423153215021541032102153532150213210215332515321)) = box21109_8_gram3_run0 := by decide +kernel

theorem box21109_8_gram3_run : box21109_8_gram2_left.bind (run row21109Orientation.signs 27 0x5321a253215380436052541032107385b184a0549054845321536543a432423153215021541032102153532150213210215332515321) = box21109_8_gram3_run0 :=
  box21109_8_gram3_run0_eq

def box21109_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram3_run0 0 0 0 7 (175665125591393) false).map Grid.toRows)
def box21109_8_gram3_left : Option (Grid 12) := box21109_8_gram3_leftRows.map Grid.ofRows
theorem box21109_8_gram3_left_eq : splitChild? row21109Orientation.signs box21109_8_gram3_run0 0 0 0 7 (175665125591393) false = box21109_8_gram3_left := by decide +kernel

def box21109_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram3_run0 0 0 0 7 (175665125591393) true).map Grid.toRows)
def box21109_8_gram3_right : Option (Grid 12) := box21109_8_gram3_rightRows.map Grid.ofRows
theorem box21109_8_gram3_right_eq : splitChild? row21109Orientation.signs box21109_8_gram3_run0 0 0 0 7 (175665125591393) true = box21109_8_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
