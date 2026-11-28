module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (205635062673177, 205819780626643)))).map Grid.toRows)
def box19941_10_start : Option (Grid 12) := box19941_10_startRows.map Grid.ofRows
theorem box19941_10_start_eq : (some (angleStart row19941Pattern row19941Cuts (205635062673177, 205819780626643))) = box19941_10_start := by decide +kernel

def box19941_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_start.bind (run row19941Orientation.signs 15 0x213032102153213032102153213032102153213032102153753121303210))).map Grid.toRows)
def box19941_10_gram0_run0 : Option (Grid 12) := box19941_10_gram0_run0Rows.map Grid.ofRows
theorem box19941_10_gram0_run0_eq : (box19941_10_start.bind (run row19941Orientation.signs 15 0x213032102153213032102153213032102153213032102153753121303210)) = box19941_10_gram0_run0 := by decide +kernel

theorem box19941_10_gram0_run : box19941_10_start.bind (run row19941Orientation.signs 15 0x213032102153213032102153213032102153213032102153753121303210) = box19941_10_gram0_run0 :=
  box19941_10_gram0_run0_eq

def box19941_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram0_run0 0 0 1 11 (112401667432164) false).map Grid.toRows)
def box19941_10_gram0_left : Option (Grid 12) := box19941_10_gram0_leftRows.map Grid.ofRows
theorem box19941_10_gram0_left_eq : splitChild? row19941Orientation.signs box19941_10_gram0_run0 0 0 1 11 (112401667432164) false = box19941_10_gram0_left := by decide +kernel

def box19941_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram0_run0 0 0 1 11 (112401667432164) true).map Grid.toRows)
def box19941_10_gram0_right : Option (Grid 12) := box19941_10_gram0_rightRows.map Grid.ofRows
theorem box19941_10_gram0_right_eq : splitChild? row19941Orientation.signs box19941_10_gram0_run0 0 0 1 11 (112401667432164) true = box19941_10_gram0_right := by decide +kernel

def box19941_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram0_left.bind (run row19941Orientation.signs 25 0x6571632042103210725321536052603250218230213061203210215321303210215360526032502121303210215321303210))).map Grid.toRows)
def box19941_10_gram1_run0 : Option (Grid 12) := box19941_10_gram1_run0Rows.map Grid.ofRows
theorem box19941_10_gram1_run0_eq : (box19941_10_gram0_left.bind (run row19941Orientation.signs 25 0x6571632042103210725321536052603250218230213061203210215321303210215360526032502121303210215321303210)) = box19941_10_gram1_run0 := by decide +kernel

theorem box19941_10_gram1_run : box19941_10_gram0_left.bind (run row19941Orientation.signs 25 0x6571632042103210725321536052603250218230213061203210215321303210215360526032502121303210215321303210) = box19941_10_gram1_run0 :=
  box19941_10_gram1_run0_eq

def box19941_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram1_run0 0 0 3 11 (-112401667432165) false).map Grid.toRows)
def box19941_10_gram1_left : Option (Grid 12) := box19941_10_gram1_leftRows.map Grid.ofRows
theorem box19941_10_gram1_left_eq : splitChild? row19941Orientation.signs box19941_10_gram1_run0 0 0 3 11 (-112401667432165) false = box19941_10_gram1_left := by decide +kernel

def box19941_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram1_run0 0 0 3 11 (-112401667432165) true).map Grid.toRows)
def box19941_10_gram1_right : Option (Grid 12) := box19941_10_gram1_rightRows.map Grid.ofRows
theorem box19941_10_gram1_right_eq : splitChild? row19941Orientation.signs box19941_10_gram1_run0 0 0 3 11 (-112401667432165) true = box19941_10_gram1_right := by decide +kernel

def box19941_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_10_gram2_run0 : Option (Grid 12) := box19941_10_gram2_run0Rows.map Grid.ofRows
theorem box19941_10_gram2_run0_eq : (box19941_10_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_10_gram2_run0 := by decide +kernel

theorem box19941_10_gram2_run : box19941_10_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_10_gram2_run0 :=
  box19941_10_gram2_run0_eq

def box19941_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram2_run0 0 0 4 11 (112401667432164) false).map Grid.toRows)
def box19941_10_gram2_left : Option (Grid 12) := box19941_10_gram2_leftRows.map Grid.ofRows
theorem box19941_10_gram2_left_eq : splitChild? row19941Orientation.signs box19941_10_gram2_run0 0 0 4 11 (112401667432164) false = box19941_10_gram2_left := by decide +kernel

def box19941_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram2_run0 0 0 4 11 (112401667432164) true).map Grid.toRows)
def box19941_10_gram2_right : Option (Grid 12) := box19941_10_gram2_rightRows.map Grid.ofRows
theorem box19941_10_gram2_right_eq : splitChild? row19941Orientation.signs box19941_10_gram2_run0 0 0 4 11 (112401667432164) true = box19941_10_gram2_right := by decide +kernel

theorem box19941_10_gram3_run : box19941_10_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram2_left

def box19941_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram2_left 0 0 1 11 (65692610834925) false).map Grid.toRows)
def box19941_10_gram3_left : Option (Grid 12) := box19941_10_gram3_leftRows.map Grid.ofRows
theorem box19941_10_gram3_left_eq : splitChild? row19941Orientation.signs box19941_10_gram2_left 0 0 1 11 (65692610834925) false = box19941_10_gram3_left := by decide +kernel

def box19941_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram2_left 0 0 1 11 (65692610834925) true).map Grid.toRows)
def box19941_10_gram3_right : Option (Grid 12) := box19941_10_gram3_rightRows.map Grid.ofRows
theorem box19941_10_gram3_right_eq : splitChild? row19941Orientation.signs box19941_10_gram2_left 0 0 1 11 (65692610834925) true = box19941_10_gram3_right := by decide +kernel

theorem box19941_10_gram4_run : box19941_10_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram3_left

def box19941_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram3_left 0 0 3 11 (-159110724029404) false).map Grid.toRows)
def box19941_10_gram4_left : Option (Grid 12) := box19941_10_gram4_leftRows.map Grid.ofRows
theorem box19941_10_gram4_left_eq : splitChild? row19941Orientation.signs box19941_10_gram3_left 0 0 3 11 (-159110724029404) false = box19941_10_gram4_left := by decide +kernel

def box19941_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram3_left 0 0 3 11 (-159110724029404) true).map Grid.toRows)
def box19941_10_gram4_right : Option (Grid 12) := box19941_10_gram4_rightRows.map Grid.ofRows
theorem box19941_10_gram4_right_eq : splitChild? row19941Orientation.signs box19941_10_gram3_left 0 0 3 11 (-159110724029404) true = box19941_10_gram4_right := by decide +kernel

theorem box19941_10_gram18_run : box19941_10_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram4_right

def box19941_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram4_right 0 0 4 11 (65692610834925) false).map Grid.toRows)
def box19941_10_gram18_left : Option (Grid 12) := box19941_10_gram18_leftRows.map Grid.ofRows
theorem box19941_10_gram18_left_eq : splitChild? row19941Orientation.signs box19941_10_gram4_right 0 0 4 11 (65692610834925) false = box19941_10_gram18_left := by decide +kernel

def box19941_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram4_right 0 0 4 11 (65692610834925) true).map Grid.toRows)
def box19941_10_gram18_right : Option (Grid 12) := box19941_10_gram18_rightRows.map Grid.ofRows
theorem box19941_10_gram18_right_eq : splitChild? row19941Orientation.signs box19941_10_gram4_right 0 0 4 11 (65692610834925) true = box19941_10_gram18_right := by decide +kernel

theorem box19941_10_gram19_run : box19941_10_gram18_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram18_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram18_left

def box19941_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram18_left 0 0 1 11 (42338082536305) false).map Grid.toRows)
def box19941_10_gram19_left : Option (Grid 12) := box19941_10_gram19_leftRows.map Grid.ofRows
theorem box19941_10_gram19_left_eq : splitChild? row19941Orientation.signs box19941_10_gram18_left 0 0 1 11 (42338082536305) false = box19941_10_gram19_left := by decide +kernel

def box19941_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram18_left 0 0 1 11 (42338082536305) true).map Grid.toRows)
def box19941_10_gram19_right : Option (Grid 12) := box19941_10_gram19_rightRows.map Grid.ofRows
theorem box19941_10_gram19_right_eq : splitChild? row19941Orientation.signs box19941_10_gram18_left 0 0 1 11 (42338082536305) true = box19941_10_gram19_right := by decide +kernel

def box19941_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_10_gram91_run0 : Option (Grid 12) := box19941_10_gram91_run0Rows.map Grid.ofRows
theorem box19941_10_gram91_run0_eq : (box19941_10_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_10_gram91_run0 := by decide +kernel

theorem box19941_10_gram91_run : box19941_10_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_10_gram91_run0 :=
  box19941_10_gram91_run0_eq

def box19941_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram91_run0 0 0 4 11 (65692610834925) false).map Grid.toRows)
def box19941_10_gram91_left : Option (Grid 12) := box19941_10_gram91_leftRows.map Grid.ofRows
theorem box19941_10_gram91_left_eq : splitChild? row19941Orientation.signs box19941_10_gram91_run0 0 0 4 11 (65692610834925) false = box19941_10_gram91_left := by decide +kernel

def box19941_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram91_run0 0 0 4 11 (65692610834925) true).map Grid.toRows)
def box19941_10_gram91_right : Option (Grid 12) := box19941_10_gram91_rightRows.map Grid.ofRows
theorem box19941_10_gram91_right_eq : splitChild? row19941Orientation.signs box19941_10_gram91_run0 0 0 4 11 (65692610834925) true = box19941_10_gram91_right := by decide +kernel

theorem box19941_10_gram92_run : box19941_10_gram91_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram91_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram91_left

def box19941_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram91_left 0 0 3 11 (-139258773428301) false).map Grid.toRows)
def box19941_10_gram92_left : Option (Grid 12) := box19941_10_gram92_leftRows.map Grid.ofRows
theorem box19941_10_gram92_left_eq : splitChild? row19941Orientation.signs box19941_10_gram91_left 0 0 3 11 (-139258773428301) false = box19941_10_gram92_left := by decide +kernel

def box19941_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram91_left 0 0 3 11 (-139258773428301) true).map Grid.toRows)
def box19941_10_gram92_right : Option (Grid 12) := box19941_10_gram92_rightRows.map Grid.ofRows
theorem box19941_10_gram92_right_eq : splitChild? row19941Orientation.signs box19941_10_gram91_left 0 0 3 11 (-139258773428301) true = box19941_10_gram92_right := by decide +kernel

theorem box19941_10_gram94_run : box19941_10_gram92_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram92_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram92_right

def box19941_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram92_right 0 0 1 11 (89047139133544) false).map Grid.toRows)
def box19941_10_gram94_left : Option (Grid 12) := box19941_10_gram94_leftRows.map Grid.ofRows
theorem box19941_10_gram94_left_eq : splitChild? row19941Orientation.signs box19941_10_gram92_right 0 0 1 11 (89047139133544) false = box19941_10_gram94_left := by decide +kernel

def box19941_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram92_right 0 0 1 11 (89047139133544) true).map Grid.toRows)
def box19941_10_gram94_right : Option (Grid 12) := box19941_10_gram94_rightRows.map Grid.ofRows
theorem box19941_10_gram94_right_eq : splitChild? row19941Orientation.signs box19941_10_gram92_right 0 0 1 11 (89047139133544) true = box19941_10_gram94_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
