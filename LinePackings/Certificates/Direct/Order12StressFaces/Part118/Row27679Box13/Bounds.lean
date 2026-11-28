module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27679_13_start : Option (Grid 12) := box27679_13_startRows.map Grid.ofRows
theorem box27679_13_start_eq : (some (angleStart row27679Pattern row27679Cuts (208590549928640, 208959985835573))) = box27679_13_start := by decide +kernel

def box27679_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_start.bind (run row27679Orientation.signs 7 0xa8b4b18475637163853121303210))).map Grid.toRows)
def box27679_13_gram0_run0 : Option (Grid 12) := box27679_13_gram0_run0Rows.map Grid.ofRows
theorem box27679_13_gram0_run0_eq : (box27679_13_start.bind (run row27679Orientation.signs 7 0xa8b4b18475637163853121303210)) = box27679_13_gram0_run0 := by decide +kernel

theorem box27679_13_gram0_run : box27679_13_start.bind (run row27679Orientation.signs 7 0xa8b4b18475637163853121303210) = box27679_13_gram0_run0 :=
  box27679_13_gram0_run0_eq

def box27679_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram0_run0 0 0 3 4 (126676915688970) false).map Grid.toRows)
def box27679_13_gram0_left : Option (Grid 12) := box27679_13_gram0_leftRows.map Grid.ofRows
theorem box27679_13_gram0_left_eq : splitChild? row27679Orientation.signs box27679_13_gram0_run0 0 0 3 4 (126676915688970) false = box27679_13_gram0_left := by decide +kernel

def box27679_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram0_run0 0 0 3 4 (126676915688970) true).map Grid.toRows)
def box27679_13_gram0_right : Option (Grid 12) := box27679_13_gram0_rightRows.map Grid.ofRows
theorem box27679_13_gram0_right_eq : splitChild? row27679Orientation.signs box27679_13_gram0_run0 0 0 3 4 (126676915688970) true = box27679_13_gram0_right := by decide +kernel

def box27679_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431))).map Grid.toRows)
def box27679_13_gram1_run0 : Option (Grid 12) := box27679_13_gram1_run0Rows.map Grid.ofRows
theorem box27679_13_gram1_run0_eq : (box27679_13_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431)) = box27679_13_gram1_run0 := by decide +kernel

theorem box27679_13_gram1_run : box27679_13_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431) = box27679_13_gram1_run0 :=
  box27679_13_gram1_run0_eq

def box27679_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram1_run0 0 0 1 7 (-97036024737693) false).map Grid.toRows)
def box27679_13_gram1_left : Option (Grid 12) := box27679_13_gram1_leftRows.map Grid.ofRows
theorem box27679_13_gram1_left_eq : splitChild? row27679Orientation.signs box27679_13_gram1_run0 0 0 1 7 (-97036024737693) false = box27679_13_gram1_left := by decide +kernel

def box27679_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram1_run0 0 0 1 7 (-97036024737693) true).map Grid.toRows)
def box27679_13_gram1_right : Option (Grid 12) := box27679_13_gram1_rightRows.map Grid.ofRows
theorem box27679_13_gram1_right_eq : splitChild? row27679Orientation.signs box27679_13_gram1_run0 0 0 1 7 (-97036024737693) true = box27679_13_gram1_right := by decide +kernel

theorem box27679_13_gram15_run : box27679_13_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram1_right

def box27679_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram1_right 0 0 1 7 (-62359158420011) false).map Grid.toRows)
def box27679_13_gram15_left : Option (Grid 12) := box27679_13_gram15_leftRows.map Grid.ofRows
theorem box27679_13_gram15_left_eq : splitChild? row27679Orientation.signs box27679_13_gram1_right 0 0 1 7 (-62359158420011) false = box27679_13_gram15_left := by decide +kernel

def box27679_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram1_right 0 0 1 7 (-62359158420011) true).map Grid.toRows)
def box27679_13_gram15_right : Option (Grid 12) := box27679_13_gram15_rightRows.map Grid.ofRows
theorem box27679_13_gram15_right_eq : splitChild? row27679Orientation.signs box27679_13_gram1_right 0 0 1 7 (-62359158420011) true = box27679_13_gram15_right := by decide +kernel

def box27679_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_13_gram52_run0 : Option (Grid 12) := box27679_13_gram52_run0Rows.map Grid.ofRows
theorem box27679_13_gram52_run0_eq : (box27679_13_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_13_gram52_run0 := by decide +kernel

theorem box27679_13_gram52_run : box27679_13_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_13_gram52_run0 :=
  box27679_13_gram52_run0_eq

def box27679_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram52_run0 0 0 1 7 (-97036024737693) false).map Grid.toRows)
def box27679_13_gram52_left : Option (Grid 12) := box27679_13_gram52_leftRows.map Grid.ofRows
theorem box27679_13_gram52_left_eq : splitChild? row27679Orientation.signs box27679_13_gram52_run0 0 0 1 7 (-97036024737693) false = box27679_13_gram52_left := by decide +kernel

def box27679_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram52_run0 0 0 1 7 (-97036024737693) true).map Grid.toRows)
def box27679_13_gram52_right : Option (Grid 12) := box27679_13_gram52_rightRows.map Grid.ofRows
theorem box27679_13_gram52_right_eq : splitChild? row27679Orientation.signs box27679_13_gram52_run0 0 0 1 7 (-97036024737693) true = box27679_13_gram52_right := by decide +kernel

theorem box27679_13_gram53_run : box27679_13_gram52_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram52_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram52_left

def box27679_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram52_left 0 0 3 4 (164707495450670) false).map Grid.toRows)
def box27679_13_gram53_left : Option (Grid 12) := box27679_13_gram53_leftRows.map Grid.ofRows
theorem box27679_13_gram53_left_eq : splitChild? row27679Orientation.signs box27679_13_gram52_left 0 0 3 4 (164707495450670) false = box27679_13_gram53_left := by decide +kernel

def box27679_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram52_left 0 0 3 4 (164707495450670) true).map Grid.toRows)
def box27679_13_gram53_right : Option (Grid 12) := box27679_13_gram53_rightRows.map Grid.ofRows
theorem box27679_13_gram53_right_eq : splitChild? row27679Orientation.signs box27679_13_gram52_left 0 0 3 4 (164707495450670) true = box27679_13_gram53_right := by decide +kernel

def box27679_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram53_left.bind (run row27679Orientation.signs 3 0x914340313210))).map Grid.toRows)
def box27679_13_gram54_run0 : Option (Grid 12) := box27679_13_gram54_run0Rows.map Grid.ofRows
theorem box27679_13_gram54_run0_eq : (box27679_13_gram53_left.bind (run row27679Orientation.signs 3 0x914340313210)) = box27679_13_gram54_run0 := by decide +kernel

theorem box27679_13_gram54_run : box27679_13_gram53_left.bind (run row27679Orientation.signs 3 0x914340313210) = box27679_13_gram54_run0 :=
  box27679_13_gram54_run0_eq

def box27679_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram54_run0 0 0 1 7 (-131712891055375) false).map Grid.toRows)
def box27679_13_gram54_left : Option (Grid 12) := box27679_13_gram54_leftRows.map Grid.ofRows
theorem box27679_13_gram54_left_eq : splitChild? row27679Orientation.signs box27679_13_gram54_run0 0 0 1 7 (-131712891055375) false = box27679_13_gram54_left := by decide +kernel

def box27679_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram54_run0 0 0 1 7 (-131712891055375) true).map Grid.toRows)
def box27679_13_gram54_right : Option (Grid 12) := box27679_13_gram54_rightRows.map Grid.ofRows
theorem box27679_13_gram54_right_eq : splitChild? row27679Orientation.signs box27679_13_gram54_run0 0 0 1 7 (-131712891055375) true = box27679_13_gram54_right := by decide +kernel

theorem box27679_13_gram56_run : box27679_13_gram54_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram54_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram54_right

def box27679_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram54_right 0 0 3 4 (145692205569820) false).map Grid.toRows)
def box27679_13_gram56_left : Option (Grid 12) := box27679_13_gram56_leftRows.map Grid.ofRows
theorem box27679_13_gram56_left_eq : splitChild? row27679Orientation.signs box27679_13_gram54_right 0 0 3 4 (145692205569820) false = box27679_13_gram56_left := by decide +kernel

def box27679_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram54_right 0 0 3 4 (145692205569820) true).map Grid.toRows)
def box27679_13_gram56_right : Option (Grid 12) := box27679_13_gram56_rightRows.map Grid.ofRows
theorem box27679_13_gram56_right_eq : splitChild? row27679Orientation.signs box27679_13_gram54_right 0 0 3 4 (145692205569820) true = box27679_13_gram56_right := by decide +kernel

def box27679_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram56_left.bind (run row27679Orientation.signs 4 0xb083804375415431))).map Grid.toRows)
def box27679_13_gram57_run0 : Option (Grid 12) := box27679_13_gram57_run0Rows.map Grid.ofRows
theorem box27679_13_gram57_run0_eq : (box27679_13_gram56_left.bind (run row27679Orientation.signs 4 0xb083804375415431)) = box27679_13_gram57_run0 := by decide +kernel

theorem box27679_13_gram57_run : box27679_13_gram56_left.bind (run row27679Orientation.signs 4 0xb083804375415431) = box27679_13_gram57_run0 :=
  box27679_13_gram57_run0_eq

def box27679_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram57_run0 0 0 1 7 (-114374457896534) false).map Grid.toRows)
def box27679_13_gram57_left : Option (Grid 12) := box27679_13_gram57_leftRows.map Grid.ofRows
theorem box27679_13_gram57_left_eq : splitChild? row27679Orientation.signs box27679_13_gram57_run0 0 0 1 7 (-114374457896534) false = box27679_13_gram57_left := by decide +kernel

def box27679_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram57_run0 0 0 1 7 (-114374457896534) true).map Grid.toRows)
def box27679_13_gram57_right : Option (Grid 12) := box27679_13_gram57_rightRows.map Grid.ofRows
theorem box27679_13_gram57_right_eq : splitChild? row27679Orientation.signs box27679_13_gram57_run0 0 0 1 7 (-114374457896534) true = box27679_13_gram57_right := by decide +kernel

def box27679_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram56_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_13_gram76_run0 : Option (Grid 12) := box27679_13_gram76_run0Rows.map Grid.ofRows
theorem box27679_13_gram76_run0_eq : (box27679_13_gram56_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_13_gram76_run0 := by decide +kernel

theorem box27679_13_gram76_run : box27679_13_gram56_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_13_gram76_run0 :=
  box27679_13_gram76_run0_eq

def box27679_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram76_run0 0 0 1 7 (-114374457896534) false).map Grid.toRows)
def box27679_13_gram76_left : Option (Grid 12) := box27679_13_gram76_leftRows.map Grid.ofRows
theorem box27679_13_gram76_left_eq : splitChild? row27679Orientation.signs box27679_13_gram76_run0 0 0 1 7 (-114374457896534) false = box27679_13_gram76_left := by decide +kernel

def box27679_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram76_run0 0 0 1 7 (-114374457896534) true).map Grid.toRows)
def box27679_13_gram76_right : Option (Grid 12) := box27679_13_gram76_rightRows.map Grid.ofRows
theorem box27679_13_gram76_right_eq : splitChild? row27679Orientation.signs box27679_13_gram76_run0 0 0 1 7 (-114374457896534) true = box27679_13_gram76_right := by decide +kernel

def box27679_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram76_left.bind (run row27679Orientation.signs 3 0x213032717531))).map Grid.toRows)
def box27679_13_gram77_run0 : Option (Grid 12) := box27679_13_gram77_run0Rows.map Grid.ofRows
theorem box27679_13_gram77_run0_eq : (box27679_13_gram76_left.bind (run row27679Orientation.signs 3 0x213032717531)) = box27679_13_gram77_run0 := by decide +kernel

theorem box27679_13_gram77_run : box27679_13_gram76_left.bind (run row27679Orientation.signs 3 0x213032717531) = box27679_13_gram77_run0 :=
  box27679_13_gram77_run0_eq

def box27679_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram77_run0 0 0 3 4 (155199850510245) false).map Grid.toRows)
def box27679_13_gram77_left : Option (Grid 12) := box27679_13_gram77_leftRows.map Grid.ofRows
theorem box27679_13_gram77_left_eq : splitChild? row27679Orientation.signs box27679_13_gram77_run0 0 0 3 4 (155199850510245) false = box27679_13_gram77_left := by decide +kernel

def box27679_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram77_run0 0 0 3 4 (155199850510245) true).map Grid.toRows)
def box27679_13_gram77_right : Option (Grid 12) := box27679_13_gram77_rightRows.map Grid.ofRows
theorem box27679_13_gram77_right_eq : splitChild? row27679Orientation.signs box27679_13_gram77_run0 0 0 3 4 (155199850510245) true = box27679_13_gram77_right := by decide +kernel

theorem box27679_13_gram88_run : box27679_13_gram76_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram76_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram76_right

def box27679_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram76_right 0 0 3 4 (155199850510245) false).map Grid.toRows)
def box27679_13_gram88_left : Option (Grid 12) := box27679_13_gram88_leftRows.map Grid.ofRows
theorem box27679_13_gram88_left_eq : splitChild? row27679Orientation.signs box27679_13_gram76_right 0 0 3 4 (155199850510245) false = box27679_13_gram88_left := by decide +kernel

def box27679_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram76_right 0 0 3 4 (155199850510245) true).map Grid.toRows)
def box27679_13_gram88_right : Option (Grid 12) := box27679_13_gram88_rightRows.map Grid.ofRows
theorem box27679_13_gram88_right_eq : splitChild? row27679Orientation.signs box27679_13_gram76_right 0 0 3 4 (155199850510245) true = box27679_13_gram88_right := by decide +kernel

theorem box27679_13_gram89_run : box27679_13_gram88_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram88_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram88_left

def box27679_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram88_left 0 0 1 7 (-105705241317114) false).map Grid.toRows)
def box27679_13_gram89_left : Option (Grid 12) := box27679_13_gram89_leftRows.map Grid.ofRows
theorem box27679_13_gram89_left_eq : splitChild? row27679Orientation.signs box27679_13_gram88_left 0 0 1 7 (-105705241317114) false = box27679_13_gram89_left := by decide +kernel

def box27679_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram88_left 0 0 1 7 (-105705241317114) true).map Grid.toRows)
def box27679_13_gram89_right : Option (Grid 12) := box27679_13_gram89_rightRows.map Grid.ofRows
theorem box27679_13_gram89_right_eq : splitChild? row27679Orientation.signs box27679_13_gram88_left 0 0 1 7 (-105705241317114) true = box27679_13_gram89_right := by decide +kernel

theorem box27679_13_gram99_run : box27679_13_gram89_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram89_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram89_right

def box27679_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram89_right 0 0 3 4 (150446028040032) false).map Grid.toRows)
def box27679_13_gram99_left : Option (Grid 12) := box27679_13_gram99_leftRows.map Grid.ofRows
theorem box27679_13_gram99_left_eq : splitChild? row27679Orientation.signs box27679_13_gram89_right 0 0 3 4 (150446028040032) false = box27679_13_gram99_left := by decide +kernel

def box27679_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram89_right 0 0 3 4 (150446028040032) true).map Grid.toRows)
def box27679_13_gram99_right : Option (Grid 12) := box27679_13_gram99_rightRows.map Grid.ofRows
theorem box27679_13_gram99_right_eq : splitChild? row27679Orientation.signs box27679_13_gram89_right 0 0 3 4 (150446028040032) true = box27679_13_gram99_right := by decide +kernel

def box27679_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram88_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_13_gram112_run0 : Option (Grid 12) := box27679_13_gram112_run0Rows.map Grid.ofRows
theorem box27679_13_gram112_run0_eq : (box27679_13_gram88_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_13_gram112_run0 := by decide +kernel

theorem box27679_13_gram112_run : box27679_13_gram88_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_13_gram112_run0 :=
  box27679_13_gram112_run0_eq

def box27679_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram112_run0 0 0 1 7 (-105705241317114) false).map Grid.toRows)
def box27679_13_gram112_left : Option (Grid 12) := box27679_13_gram112_leftRows.map Grid.ofRows
theorem box27679_13_gram112_left_eq : splitChild? row27679Orientation.signs box27679_13_gram112_run0 0 0 1 7 (-105705241317114) false = box27679_13_gram112_left := by decide +kernel

def box27679_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram112_run0 0 0 1 7 (-105705241317114) true).map Grid.toRows)
def box27679_13_gram112_right : Option (Grid 12) := box27679_13_gram112_rightRows.map Grid.ofRows
theorem box27679_13_gram112_right_eq : splitChild? row27679Orientation.signs box27679_13_gram112_run0 0 0 1 7 (-105705241317114) true = box27679_13_gram112_right := by decide +kernel

theorem box27679_13_gram146_run : box27679_13_gram52_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram52_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram52_right

def box27679_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram52_right 0 0 3 4 (164707495450670) false).map Grid.toRows)
def box27679_13_gram146_left : Option (Grid 12) := box27679_13_gram146_leftRows.map Grid.ofRows
theorem box27679_13_gram146_left_eq : splitChild? row27679Orientation.signs box27679_13_gram52_right 0 0 3 4 (164707495450670) false = box27679_13_gram146_left := by decide +kernel

def box27679_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram52_right 0 0 3 4 (164707495450670) true).map Grid.toRows)
def box27679_13_gram146_right : Option (Grid 12) := box27679_13_gram146_rightRows.map Grid.ofRows
theorem box27679_13_gram146_right_eq : splitChild? row27679Orientation.signs box27679_13_gram52_right 0 0 3 4 (164707495450670) true = box27679_13_gram146_right := by decide +kernel

def box27679_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram146_left.bind (run row27679Orientation.signs 4 0xb193914091434031))).map Grid.toRows)
def box27679_13_gram147_run0 : Option (Grid 12) := box27679_13_gram147_run0Rows.map Grid.ofRows
theorem box27679_13_gram147_run0_eq : (box27679_13_gram146_left.bind (run row27679Orientation.signs 4 0xb193914091434031)) = box27679_13_gram147_run0 := by decide +kernel

theorem box27679_13_gram147_run : box27679_13_gram146_left.bind (run row27679Orientation.signs 4 0xb193914091434031) = box27679_13_gram147_run0 :=
  box27679_13_gram147_run0_eq

def box27679_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram147_run0 0 0 1 7 (-62359158420011) false).map Grid.toRows)
def box27679_13_gram147_left : Option (Grid 12) := box27679_13_gram147_leftRows.map Grid.ofRows
theorem box27679_13_gram147_left_eq : splitChild? row27679Orientation.signs box27679_13_gram147_run0 0 0 1 7 (-62359158420011) false = box27679_13_gram147_left := by decide +kernel

def box27679_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram147_run0 0 0 1 7 (-62359158420011) true).map Grid.toRows)
def box27679_13_gram147_right : Option (Grid 12) := box27679_13_gram147_rightRows.map Grid.ofRows
theorem box27679_13_gram147_right_eq : splitChild? row27679Orientation.signs box27679_13_gram147_run0 0 0 1 7 (-62359158420011) true = box27679_13_gram147_right := by decide +kernel

theorem box27679_13_gram148_run : box27679_13_gram147_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram147_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram147_left

def box27679_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram147_left 0 0 3 4 (145692205569820) false).map Grid.toRows)
def box27679_13_gram148_left : Option (Grid 12) := box27679_13_gram148_leftRows.map Grid.ofRows
theorem box27679_13_gram148_left_eq : splitChild? row27679Orientation.signs box27679_13_gram147_left 0 0 3 4 (145692205569820) false = box27679_13_gram148_left := by decide +kernel

def box27679_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram147_left 0 0 3 4 (145692205569820) true).map Grid.toRows)
def box27679_13_gram148_right : Option (Grid 12) := box27679_13_gram148_rightRows.map Grid.ofRows
theorem box27679_13_gram148_right_eq : splitChild? row27679Orientation.signs box27679_13_gram147_left 0 0 3 4 (145692205569820) true = box27679_13_gram148_right := by decide +kernel

def box27679_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram148_left.bind (run row27679Orientation.signs 4 0xb193b08391435431))).map Grid.toRows)
def box27679_13_gram149_run0 : Option (Grid 12) := box27679_13_gram149_run0Rows.map Grid.ofRows
theorem box27679_13_gram149_run0_eq : (box27679_13_gram148_left.bind (run row27679Orientation.signs 4 0xb193b08391435431)) = box27679_13_gram149_run0 := by decide +kernel

theorem box27679_13_gram149_run : box27679_13_gram148_left.bind (run row27679Orientation.signs 4 0xb193b08391435431) = box27679_13_gram149_run0 :=
  box27679_13_gram149_run0_eq

def box27679_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram149_run0 0 0 1 7 (-79697591578852) false).map Grid.toRows)
def box27679_13_gram149_left : Option (Grid 12) := box27679_13_gram149_leftRows.map Grid.ofRows
theorem box27679_13_gram149_left_eq : splitChild? row27679Orientation.signs box27679_13_gram149_run0 0 0 1 7 (-79697591578852) false = box27679_13_gram149_left := by decide +kernel

def box27679_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram149_run0 0 0 1 7 (-79697591578852) true).map Grid.toRows)
def box27679_13_gram149_right : Option (Grid 12) := box27679_13_gram149_rightRows.map Grid.ofRows
theorem box27679_13_gram149_right_eq : splitChild? row27679Orientation.signs box27679_13_gram149_run0 0 0 1 7 (-79697591578852) true = box27679_13_gram149_right := by decide +kernel

theorem box27679_13_gram150_run : box27679_13_gram149_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram149_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram149_left

def box27679_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram149_left 0 0 3 4 (136184560629395) false).map Grid.toRows)
def box27679_13_gram150_left : Option (Grid 12) := box27679_13_gram150_leftRows.map Grid.ofRows
theorem box27679_13_gram150_left_eq : splitChild? row27679Orientation.signs box27679_13_gram149_left 0 0 3 4 (136184560629395) false = box27679_13_gram150_left := by decide +kernel

def box27679_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram149_left 0 0 3 4 (136184560629395) true).map Grid.toRows)
def box27679_13_gram150_right : Option (Grid 12) := box27679_13_gram150_rightRows.map Grid.ofRows
theorem box27679_13_gram150_right_eq : splitChild? row27679Orientation.signs box27679_13_gram149_left 0 0 3 4 (136184560629395) true = box27679_13_gram150_right := by decide +kernel

def box27679_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram150_left.bind (run row27679Orientation.signs 5 0x91439043754154314031))).map Grid.toRows)
def box27679_13_gram151_run0 : Option (Grid 12) := box27679_13_gram151_run0Rows.map Grid.ofRows
theorem box27679_13_gram151_run0_eq : (box27679_13_gram150_left.bind (run row27679Orientation.signs 5 0x91439043754154314031)) = box27679_13_gram151_run0 := by decide +kernel

theorem box27679_13_gram151_run : box27679_13_gram150_left.bind (run row27679Orientation.signs 5 0x91439043754154314031) = box27679_13_gram151_run0 :=
  box27679_13_gram151_run0_eq

def box27679_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram151_run0 0 0 1 7 (-88366808158273) false).map Grid.toRows)
def box27679_13_gram151_left : Option (Grid 12) := box27679_13_gram151_leftRows.map Grid.ofRows
theorem box27679_13_gram151_left_eq : splitChild? row27679Orientation.signs box27679_13_gram151_run0 0 0 1 7 (-88366808158273) false = box27679_13_gram151_left := by decide +kernel

def box27679_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram151_run0 0 0 1 7 (-88366808158273) true).map Grid.toRows)
def box27679_13_gram151_right : Option (Grid 12) := box27679_13_gram151_rightRows.map Grid.ofRows
theorem box27679_13_gram151_right_eq : splitChild? row27679Orientation.signs box27679_13_gram151_run0 0 0 1 7 (-88366808158273) true = box27679_13_gram151_right := by decide +kernel

def box27679_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram151_right.bind (run row27679Orientation.signs 32 0xa387a4535471a490a840a09575a3a973a073a453a490a387a840a095a4535031a4905341a073547175a3a973a097a387a08784717031a897a3978173807350437091987195715471974173417041))).map Grid.toRows)
def box27679_13_gram155_run0 : Option (Grid 12) := box27679_13_gram155_run0Rows.map Grid.ofRows
theorem box27679_13_gram155_run0_eq : (box27679_13_gram151_right.bind (run row27679Orientation.signs 32 0xa387a4535471a490a840a09575a3a973a073a453a490a387a840a095a4535031a4905341a073547175a3a973a097a387a08784717031a897a3978173807350437091987195715471974173417041)) = box27679_13_gram155_run0 := by decide +kernel

def box27679_13_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram155_run0.bind (run row27679Orientation.signs 7 0xa387a4535471a490a840a09575a3))).map Grid.toRows)
def box27679_13_gram155_run32 : Option (Grid 12) := box27679_13_gram155_run32Rows.map Grid.ofRows
theorem box27679_13_gram155_run32_eq : (box27679_13_gram155_run0.bind (run row27679Orientation.signs 7 0xa387a4535471a490a840a09575a3)) = box27679_13_gram155_run32 := by decide +kernel

theorem box27679_13_gram155_run : box27679_13_gram151_right.bind (run row27679Orientation.signs 39 0xa387a4535471a490a840a09575a3a973a073a453a490a387a840a095a4535031a4905341a073547175a3a973a097a387a08784717031a897a3978173807350437091987195715471974173417041) = box27679_13_gram155_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0xa387a4535471a490a840a09575a3a973a073a453a490a387a840a095a4535031a4905341a073547175a3a973a097a387a08784717031a897a3978173807350437091987195715471974173417041 box27679_13_gram155_run0_eq (box27679_13_gram155_run32_eq)

def box27679_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram155_run32 0 0 3 4 (131430738159182) false).map Grid.toRows)
def box27679_13_gram155_left : Option (Grid 12) := box27679_13_gram155_leftRows.map Grid.ofRows
theorem box27679_13_gram155_left_eq : splitChild? row27679Orientation.signs box27679_13_gram155_run32 0 0 3 4 (131430738159182) false = box27679_13_gram155_left := by decide +kernel

def box27679_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram155_run32 0 0 3 4 (131430738159182) true).map Grid.toRows)
def box27679_13_gram155_right : Option (Grid 12) := box27679_13_gram155_rightRows.map Grid.ofRows
theorem box27679_13_gram155_right_eq : splitChild? row27679Orientation.signs box27679_13_gram155_run32 0 0 3 4 (131430738159182) true = box27679_13_gram155_right := by decide +kernel

def box27679_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram150_right.bind (run row27679Orientation.signs 4 0xb384914373414031))).map Grid.toRows)
def box27679_13_gram162_run0 : Option (Grid 12) := box27679_13_gram162_run0Rows.map Grid.ofRows
theorem box27679_13_gram162_run0_eq : (box27679_13_gram150_right.bind (run row27679Orientation.signs 4 0xb384914373414031)) = box27679_13_gram162_run0 := by decide +kernel

theorem box27679_13_gram162_run : box27679_13_gram150_right.bind (run row27679Orientation.signs 4 0xb384914373414031) = box27679_13_gram162_run0 :=
  box27679_13_gram162_run0_eq

def box27679_13_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram162_run0 0 0 1 7 (-88366808158273) false).map Grid.toRows)
def box27679_13_gram162_left : Option (Grid 12) := box27679_13_gram162_leftRows.map Grid.ofRows
theorem box27679_13_gram162_left_eq : splitChild? row27679Orientation.signs box27679_13_gram162_run0 0 0 1 7 (-88366808158273) false = box27679_13_gram162_left := by decide +kernel

def box27679_13_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram162_run0 0 0 1 7 (-88366808158273) true).map Grid.toRows)
def box27679_13_gram162_right : Option (Grid 12) := box27679_13_gram162_rightRows.map Grid.ofRows
theorem box27679_13_gram162_right_eq : splitChild? row27679Orientation.signs box27679_13_gram162_run0 0 0 1 7 (-88366808158273) true = box27679_13_gram162_right := by decide +kernel

def box27679_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram162_left.bind (run row27679Orientation.signs 13 0x5471a387a087a897807375639871847197417541734170417031))).map Grid.toRows)
def box27679_13_gram163_run0 : Option (Grid 12) := box27679_13_gram163_run0Rows.map Grid.ofRows
theorem box27679_13_gram163_run0_eq : (box27679_13_gram162_left.bind (run row27679Orientation.signs 13 0x5471a387a087a897807375639871847197417541734170417031)) = box27679_13_gram163_run0 := by decide +kernel

theorem box27679_13_gram163_run : box27679_13_gram162_left.bind (run row27679Orientation.signs 13 0x5471a387a087a897807375639871847197417541734170417031) = box27679_13_gram163_run0 :=
  box27679_13_gram163_run0_eq

def box27679_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram163_run0 0 0 3 4 (140938383099607) false).map Grid.toRows)
def box27679_13_gram163_left : Option (Grid 12) := box27679_13_gram163_leftRows.map Grid.ofRows
theorem box27679_13_gram163_left_eq : splitChild? row27679Orientation.signs box27679_13_gram163_run0 0 0 3 4 (140938383099607) false = box27679_13_gram163_left := by decide +kernel

def box27679_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram163_run0 0 0 3 4 (140938383099607) true).map Grid.toRows)
def box27679_13_gram163_right : Option (Grid 12) := box27679_13_gram163_rightRows.map Grid.ofRows
theorem box27679_13_gram163_right_eq : splitChild? row27679Orientation.signs box27679_13_gram163_run0 0 0 3 4 (140938383099607) true = box27679_13_gram163_right := by decide +kernel

def box27679_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram149_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741))).map Grid.toRows)
def box27679_13_gram191_run0 : Option (Grid 12) := box27679_13_gram191_run0Rows.map Grid.ofRows
theorem box27679_13_gram191_run0_eq : (box27679_13_gram149_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741)) = box27679_13_gram191_run0 := by decide +kernel

theorem box27679_13_gram191_run : box27679_13_gram149_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741) = box27679_13_gram191_run0 :=
  box27679_13_gram191_run0_eq

def box27679_13_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram191_run0 0 0 3 4 (136184560629395) false).map Grid.toRows)
def box27679_13_gram191_left : Option (Grid 12) := box27679_13_gram191_leftRows.map Grid.ofRows
theorem box27679_13_gram191_left_eq : splitChild? row27679Orientation.signs box27679_13_gram191_run0 0 0 3 4 (136184560629395) false = box27679_13_gram191_left := by decide +kernel

def box27679_13_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram191_run0 0 0 3 4 (136184560629395) true).map Grid.toRows)
def box27679_13_gram191_right : Option (Grid 12) := box27679_13_gram191_rightRows.map Grid.ofRows
theorem box27679_13_gram191_right_eq : splitChild? row27679Orientation.signs box27679_13_gram191_run0 0 0 3 4 (136184560629395) true = box27679_13_gram191_right := by decide +kernel

def box27679_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram191_left.bind (run row27679Orientation.signs 5 0xb1939843914390434031))).map Grid.toRows)
def box27679_13_gram192_run0 : Option (Grid 12) := box27679_13_gram192_run0Rows.map Grid.ofRows
theorem box27679_13_gram192_run0_eq : (box27679_13_gram191_left.bind (run row27679Orientation.signs 5 0xb1939843914390434031)) = box27679_13_gram192_run0 := by decide +kernel

theorem box27679_13_gram192_run : box27679_13_gram191_left.bind (run row27679Orientation.signs 5 0xb1939843914390434031) = box27679_13_gram192_run0 :=
  box27679_13_gram192_run0_eq

def box27679_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram192_run0 0 0 1 7 (-71028374999432) false).map Grid.toRows)
def box27679_13_gram192_left : Option (Grid 12) := box27679_13_gram192_leftRows.map Grid.ofRows
theorem box27679_13_gram192_left_eq : splitChild? row27679Orientation.signs box27679_13_gram192_run0 0 0 1 7 (-71028374999432) false = box27679_13_gram192_left := by decide +kernel

def box27679_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram192_run0 0 0 1 7 (-71028374999432) true).map Grid.toRows)
def box27679_13_gram192_right : Option (Grid 12) := box27679_13_gram192_rightRows.map Grid.ofRows
theorem box27679_13_gram192_right_eq : splitChild? row27679Orientation.signs box27679_13_gram192_run0 0 0 1 7 (-71028374999432) true = box27679_13_gram192_right := by decide +kernel

def box27679_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram192_left.bind (run row27679Orientation.signs 32 0x85baa387a89575a3a973b571857185baa387a89575a3a973b5718571547185baa387a89575a3a973b5718571534185baa387a89575a3a973b57185715471534185ba75a3b5715471a387a8b775a3b78198717031a397a3878173957197417341))).map Grid.toRows)
def box27679_13_gram193_run0 : Option (Grid 12) := box27679_13_gram193_run0Rows.map Grid.ofRows
theorem box27679_13_gram193_run0_eq : (box27679_13_gram192_left.bind (run row27679Orientation.signs 32 0x85baa387a89575a3a973b571857185baa387a89575a3a973b5718571547185baa387a89575a3a973b5718571534185baa387a89575a3a973b57185715471534185ba75a3b5715471a387a8b775a3b78198717031a397a3878173957197417341)) = box27679_13_gram193_run0 := by decide +kernel

def box27679_13_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram193_run0.bind (run row27679Orientation.signs 16 0x85baa387a89575a3a973b571857185baa387a89575a3a973b5718571547185ba))).map Grid.toRows)
def box27679_13_gram193_run32 : Option (Grid 12) := box27679_13_gram193_run32Rows.map Grid.ofRows
theorem box27679_13_gram193_run32_eq : (box27679_13_gram193_run0.bind (run row27679Orientation.signs 16 0x85baa387a89575a3a973b571857185baa387a89575a3a973b5718571547185ba)) = box27679_13_gram193_run32 := by decide +kernel

theorem box27679_13_gram193_run : box27679_13_gram192_left.bind (run row27679Orientation.signs 48 0x85baa387a89575a3a973b571857185baa387a89575a3a973b5718571547185baa387a89575a3a973b5718571534185baa387a89575a3a973b57185715471534185ba75a3b5715471a387a8b775a3b78198717031a397a3878173957197417341) = box27679_13_gram193_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x85baa387a89575a3a973b571857185baa387a89575a3a973b5718571547185baa387a89575a3a973b5718571534185baa387a89575a3a973b57185715471534185ba75a3b5715471a387a8b775a3b78198717031a397a3878173957197417341 box27679_13_gram193_run0_eq (box27679_13_gram193_run32_eq)

def box27679_13_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram193_run32 0 0 3 4 (131430738159182) false).map Grid.toRows)
def box27679_13_gram193_left : Option (Grid 12) := box27679_13_gram193_leftRows.map Grid.ofRows
theorem box27679_13_gram193_left_eq : splitChild? row27679Orientation.signs box27679_13_gram193_run32 0 0 3 4 (131430738159182) false = box27679_13_gram193_left := by decide +kernel

def box27679_13_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram193_run32 0 0 3 4 (131430738159182) true).map Grid.toRows)
def box27679_13_gram193_right : Option (Grid 12) := box27679_13_gram193_rightRows.map Grid.ofRows
theorem box27679_13_gram193_right_eq : splitChild? row27679Orientation.signs box27679_13_gram193_run32 0 0 3 4 (131430738159182) true = box27679_13_gram193_right := by decide +kernel

def box27679_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram191_right.bind (run row27679Orientation.signs 1 0x9143))).map Grid.toRows)
def box27679_13_gram207_run0 : Option (Grid 12) := box27679_13_gram207_run0Rows.map Grid.ofRows
theorem box27679_13_gram207_run0_eq : (box27679_13_gram191_right.bind (run row27679Orientation.signs 1 0x9143)) = box27679_13_gram207_run0 := by decide +kernel

theorem box27679_13_gram207_run : box27679_13_gram191_right.bind (run row27679Orientation.signs 1 0x9143) = box27679_13_gram207_run0 :=
  box27679_13_gram207_run0_eq

def box27679_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram207_run0 0 0 1 7 (-71028374999432) false).map Grid.toRows)
def box27679_13_gram207_left : Option (Grid 12) := box27679_13_gram207_leftRows.map Grid.ofRows
theorem box27679_13_gram207_left_eq : splitChild? row27679Orientation.signs box27679_13_gram207_run0 0 0 1 7 (-71028374999432) false = box27679_13_gram207_left := by decide +kernel

def box27679_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram207_run0 0 0 1 7 (-71028374999432) true).map Grid.toRows)
def box27679_13_gram207_right : Option (Grid 12) := box27679_13_gram207_rightRows.map Grid.ofRows
theorem box27679_13_gram207_right_eq : splitChild? row27679Orientation.signs box27679_13_gram207_run0 0 0 1 7 (-71028374999432) true = box27679_13_gram207_right := by decide +kernel

def box27679_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram148_right.bind (run row27679Orientation.signs 3 0xb384b1939143))).map Grid.toRows)
def box27679_13_gram234_run0 : Option (Grid 12) := box27679_13_gram234_run0Rows.map Grid.ofRows
theorem box27679_13_gram234_run0_eq : (box27679_13_gram148_right.bind (run row27679Orientation.signs 3 0xb384b1939143)) = box27679_13_gram234_run0 := by decide +kernel

theorem box27679_13_gram234_run : box27679_13_gram148_right.bind (run row27679Orientation.signs 3 0xb384b1939143) = box27679_13_gram234_run0 :=
  box27679_13_gram234_run0_eq

def box27679_13_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram234_run0 0 0 1 7 (-79697591578852) false).map Grid.toRows)
def box27679_13_gram234_left : Option (Grid 12) := box27679_13_gram234_leftRows.map Grid.ofRows
theorem box27679_13_gram234_left_eq : splitChild? row27679Orientation.signs box27679_13_gram234_run0 0 0 1 7 (-79697591578852) false = box27679_13_gram234_left := by decide +kernel

def box27679_13_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram234_run0 0 0 1 7 (-79697591578852) true).map Grid.toRows)
def box27679_13_gram234_right : Option (Grid 12) := box27679_13_gram234_rightRows.map Grid.ofRows
theorem box27679_13_gram234_right_eq : splitChild? row27679Orientation.signs box27679_13_gram234_run0 0 0 1 7 (-79697591578852) true = box27679_13_gram234_right := by decide +kernel

theorem box27679_13_gram235_run : box27679_13_gram234_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram234_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram234_left

def box27679_13_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram234_left 0 0 3 4 (155199850510245) false).map Grid.toRows)
def box27679_13_gram235_left : Option (Grid 12) := box27679_13_gram235_leftRows.map Grid.ofRows
theorem box27679_13_gram235_left_eq : splitChild? row27679Orientation.signs box27679_13_gram234_left 0 0 3 4 (155199850510245) false = box27679_13_gram235_left := by decide +kernel

def box27679_13_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram234_left 0 0 3 4 (155199850510245) true).map Grid.toRows)
def box27679_13_gram235_right : Option (Grid 12) := box27679_13_gram235_rightRows.map Grid.ofRows
theorem box27679_13_gram235_right_eq : splitChild? row27679Orientation.signs box27679_13_gram234_left 0 0 3 4 (155199850510245) true = box27679_13_gram235_right := by decide +kernel

theorem box27679_13_gram236_run : box27679_13_gram235_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram235_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram235_left

def box27679_13_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram235_left 0 0 1 7 (-88366808158273) false).map Grid.toRows)
def box27679_13_gram236_left : Option (Grid 12) := box27679_13_gram236_leftRows.map Grid.ofRows
theorem box27679_13_gram236_left_eq : splitChild? row27679Orientation.signs box27679_13_gram235_left 0 0 1 7 (-88366808158273) false = box27679_13_gram236_left := by decide +kernel

def box27679_13_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram235_left 0 0 1 7 (-88366808158273) true).map Grid.toRows)
def box27679_13_gram236_right : Option (Grid 12) := box27679_13_gram236_rightRows.map Grid.ofRows
theorem box27679_13_gram236_right_eq : splitChild? row27679Orientation.signs box27679_13_gram235_left 0 0 1 7 (-88366808158273) true = box27679_13_gram236_right := by decide +kernel

theorem box27679_13_gram237_run : box27679_13_gram236_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram236_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram236_left

def box27679_13_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram236_left 0 0 3 4 (150446028040032) false).map Grid.toRows)
def box27679_13_gram237_left : Option (Grid 12) := box27679_13_gram237_leftRows.map Grid.ofRows
theorem box27679_13_gram237_left_eq : splitChild? row27679Orientation.signs box27679_13_gram236_left 0 0 3 4 (150446028040032) false = box27679_13_gram237_left := by decide +kernel

def box27679_13_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram236_left 0 0 3 4 (150446028040032) true).map Grid.toRows)
def box27679_13_gram237_right : Option (Grid 12) := box27679_13_gram237_rightRows.map Grid.ofRows
theorem box27679_13_gram237_right_eq : splitChild? row27679Orientation.signs box27679_13_gram236_left 0 0 3 4 (150446028040032) true = box27679_13_gram237_right := by decide +kernel

def box27679_13_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram235_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
def box27679_13_gram265_run0 : Option (Grid 12) := box27679_13_gram265_run0Rows.map Grid.ofRows
theorem box27679_13_gram265_run0_eq : (box27679_13_gram235_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_13_gram265_run0 := by decide +kernel

theorem box27679_13_gram265_run : box27679_13_gram235_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_13_gram265_run0 :=
  box27679_13_gram265_run0_eq

def box27679_13_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram265_run0 0 0 1 7 (-88366808158273) false).map Grid.toRows)
def box27679_13_gram265_left : Option (Grid 12) := box27679_13_gram265_leftRows.map Grid.ofRows
theorem box27679_13_gram265_left_eq : splitChild? row27679Orientation.signs box27679_13_gram265_run0 0 0 1 7 (-88366808158273) false = box27679_13_gram265_left := by decide +kernel

def box27679_13_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram265_run0 0 0 1 7 (-88366808158273) true).map Grid.toRows)
def box27679_13_gram265_right : Option (Grid 12) := box27679_13_gram265_rightRows.map Grid.ofRows
theorem box27679_13_gram265_right_eq : splitChild? row27679Orientation.signs box27679_13_gram265_run0 0 0 1 7 (-88366808158273) true = box27679_13_gram265_right := by decide +kernel

theorem box27679_13_gram266_run : box27679_13_gram265_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram265_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram265_left

def box27679_13_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram265_left 0 0 3 4 (159953672980457) false).map Grid.toRows)
def box27679_13_gram266_left : Option (Grid 12) := box27679_13_gram266_leftRows.map Grid.ofRows
theorem box27679_13_gram266_left_eq : splitChild? row27679Orientation.signs box27679_13_gram265_left 0 0 3 4 (159953672980457) false = box27679_13_gram266_left := by decide +kernel

def box27679_13_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram265_left 0 0 3 4 (159953672980457) true).map Grid.toRows)
def box27679_13_gram266_right : Option (Grid 12) := box27679_13_gram266_rightRows.map Grid.ofRows
theorem box27679_13_gram266_right_eq : splitChild? row27679Orientation.signs box27679_13_gram265_left 0 0 3 4 (159953672980457) true = box27679_13_gram266_right := by decide +kernel

def box27679_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram234_right.bind (run row27679Orientation.signs 2 0xb7417341))).map Grid.toRows)
def box27679_13_gram294_run0 : Option (Grid 12) := box27679_13_gram294_run0Rows.map Grid.ofRows
theorem box27679_13_gram294_run0_eq : (box27679_13_gram234_right.bind (run row27679Orientation.signs 2 0xb7417341)) = box27679_13_gram294_run0 := by decide +kernel

theorem box27679_13_gram294_run : box27679_13_gram234_right.bind (run row27679Orientation.signs 2 0xb7417341) = box27679_13_gram294_run0 :=
  box27679_13_gram294_run0_eq

def box27679_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram294_run0 0 0 3 4 (155199850510245) false).map Grid.toRows)
def box27679_13_gram294_left : Option (Grid 12) := box27679_13_gram294_leftRows.map Grid.ofRows
theorem box27679_13_gram294_left_eq : splitChild? row27679Orientation.signs box27679_13_gram294_run0 0 0 3 4 (155199850510245) false = box27679_13_gram294_left := by decide +kernel

def box27679_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram294_run0 0 0 3 4 (155199850510245) true).map Grid.toRows)
def box27679_13_gram294_right : Option (Grid 12) := box27679_13_gram294_rightRows.map Grid.ofRows
theorem box27679_13_gram294_right_eq : splitChild? row27679Orientation.signs box27679_13_gram294_run0 0 0 3 4 (155199850510245) true = box27679_13_gram294_right := by decide +kernel

theorem box27679_13_gram295_run : box27679_13_gram294_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram294_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram294_left

def box27679_13_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram294_left 0 0 1 7 (-71028374999432) false).map Grid.toRows)
def box27679_13_gram295_left : Option (Grid 12) := box27679_13_gram295_leftRows.map Grid.ofRows
theorem box27679_13_gram295_left_eq : splitChild? row27679Orientation.signs box27679_13_gram294_left 0 0 1 7 (-71028374999432) false = box27679_13_gram295_left := by decide +kernel

def box27679_13_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram294_left 0 0 1 7 (-71028374999432) true).map Grid.toRows)
def box27679_13_gram295_right : Option (Grid 12) := box27679_13_gram295_rightRows.map Grid.ofRows
theorem box27679_13_gram295_right_eq : splitChild? row27679Orientation.signs box27679_13_gram294_left 0 0 1 7 (-71028374999432) true = box27679_13_gram295_right := by decide +kernel

def box27679_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram147_right.bind (run row27679Orientation.signs 5 0xa187a8b7a175b781b741))).map Grid.toRows)
def box27679_13_gram329_run0 : Option (Grid 12) := box27679_13_gram329_run0Rows.map Grid.ofRows
theorem box27679_13_gram329_run0_eq : (box27679_13_gram147_right.bind (run row27679Orientation.signs 5 0xa187a8b7a175b781b741)) = box27679_13_gram329_run0 := by decide +kernel

theorem box27679_13_gram329_run : box27679_13_gram147_right.bind (run row27679Orientation.signs 5 0xa187a8b7a175b781b741) = box27679_13_gram329_run0 :=
  box27679_13_gram329_run0_eq

def box27679_13_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram329_run0 0 0 3 4 (145692205569820) false).map Grid.toRows)
def box27679_13_gram329_left : Option (Grid 12) := box27679_13_gram329_leftRows.map Grid.ofRows
theorem box27679_13_gram329_left_eq : splitChild? row27679Orientation.signs box27679_13_gram329_run0 0 0 3 4 (145692205569820) false = box27679_13_gram329_left := by decide +kernel

def box27679_13_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram329_run0 0 0 3 4 (145692205569820) true).map Grid.toRows)
def box27679_13_gram329_right : Option (Grid 12) := box27679_13_gram329_rightRows.map Grid.ofRows
theorem box27679_13_gram329_right_eq : splitChild? row27679Orientation.signs box27679_13_gram329_run0 0 0 3 4 (145692205569820) true = box27679_13_gram329_right := by decide +kernel

def box27679_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram329_left.bind (run row27679Orientation.signs 4 0x5493914390434031))).map Grid.toRows)
def box27679_13_gram330_run0 : Option (Grid 12) := box27679_13_gram330_run0Rows.map Grid.ofRows
theorem box27679_13_gram330_run0_eq : (box27679_13_gram329_left.bind (run row27679Orientation.signs 4 0x5493914390434031)) = box27679_13_gram330_run0 := by decide +kernel

theorem box27679_13_gram330_run : box27679_13_gram329_left.bind (run row27679Orientation.signs 4 0x5493914390434031) = box27679_13_gram330_run0 :=
  box27679_13_gram330_run0_eq

def box27679_13_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram330_run0 0 0 1 7 (-45020725261170) false).map Grid.toRows)
def box27679_13_gram330_left : Option (Grid 12) := box27679_13_gram330_leftRows.map Grid.ofRows
theorem box27679_13_gram330_left_eq : splitChild? row27679Orientation.signs box27679_13_gram330_run0 0 0 1 7 (-45020725261170) false = box27679_13_gram330_left := by decide +kernel

def box27679_13_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram330_run0 0 0 1 7 (-45020725261170) true).map Grid.toRows)
def box27679_13_gram330_right : Option (Grid 12) := box27679_13_gram330_rightRows.map Grid.ofRows
theorem box27679_13_gram330_right_eq : splitChild? row27679Orientation.signs box27679_13_gram330_run0 0 0 1 7 (-45020725261170) true = box27679_13_gram330_right := by decide +kernel

def box27679_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram330_left.bind (run row27679Orientation.signs 3 0xa091a1875471))).map Grid.toRows)
def box27679_13_gram331_run0 : Option (Grid 12) := box27679_13_gram331_run0Rows.map Grid.ofRows
theorem box27679_13_gram331_run0_eq : (box27679_13_gram330_left.bind (run row27679Orientation.signs 3 0xa091a1875471)) = box27679_13_gram331_run0 := by decide +kernel

theorem box27679_13_gram331_run : box27679_13_gram330_left.bind (run row27679Orientation.signs 3 0xa091a1875471) = box27679_13_gram331_run0 :=
  box27679_13_gram331_run0_eq

def box27679_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram331_run0 0 0 3 4 (136184560629395) false).map Grid.toRows)
def box27679_13_gram331_left : Option (Grid 12) := box27679_13_gram331_leftRows.map Grid.ofRows
theorem box27679_13_gram331_left_eq : splitChild? row27679Orientation.signs box27679_13_gram331_run0 0 0 3 4 (136184560629395) false = box27679_13_gram331_left := by decide +kernel

def box27679_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram331_run0 0 0 3 4 (136184560629395) true).map Grid.toRows)
def box27679_13_gram331_right : Option (Grid 12) := box27679_13_gram331_rightRows.map Grid.ofRows
theorem box27679_13_gram331_right_eq : splitChild? row27679Orientation.signs box27679_13_gram331_run0 0 0 3 4 (136184560629395) true = box27679_13_gram331_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
