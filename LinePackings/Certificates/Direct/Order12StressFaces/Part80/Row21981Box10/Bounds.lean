module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21981_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21981_10_start : Option (Grid 12) := box21981_10_startRows.map Grid.ofRows
theorem box21981_10_start_eq : (some (angleStart row21981Pattern row21981Cuts (209329421742506, 209698857649439))) = box21981_10_start := by decide +kernel

def box21981_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_10_start.bind (run row21981Orientation.signs 21 0x21303210215321303210215321303210215321303210215321303210738565a371532153946021303210))).map Grid.toRows)
def box21981_10_gram0_run0 : Option (Grid 12) := box21981_10_gram0_run0Rows.map Grid.ofRows
theorem box21981_10_gram0_run0_eq : (box21981_10_start.bind (run row21981Orientation.signs 21 0x21303210215321303210215321303210215321303210215321303210738565a371532153946021303210)) = box21981_10_gram0_run0 := by decide +kernel

theorem box21981_10_gram0_run : box21981_10_start.bind (run row21981Orientation.signs 21 0x21303210215321303210215321303210215321303210215321303210738565a371532153946021303210) = box21981_10_gram0_run0 :=
  box21981_10_gram0_run0_eq

def box21981_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_10_gram0_run0 0 0 0 7 (137199510677045) false).map Grid.toRows)
def box21981_10_gram0_left : Option (Grid 12) := box21981_10_gram0_leftRows.map Grid.ofRows
theorem box21981_10_gram0_left_eq : splitChild? row21981Orientation.signs box21981_10_gram0_run0 0 0 0 7 (137199510677045) false = box21981_10_gram0_left := by decide +kernel

def box21981_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_10_gram0_run0 0 0 0 7 (137199510677045) true).map Grid.toRows)
def box21981_10_gram0_right : Option (Grid 12) := box21981_10_gram0_rightRows.map Grid.ofRows
theorem box21981_10_gram0_right_eq : splitChild? row21981Orientation.signs box21981_10_gram0_run0 0 0 0 7 (137199510677045) true = box21981_10_gram0_right := by decide +kernel

theorem box21981_10_gram2_run : box21981_10_gram0_right.bind (run row21981Orientation.signs 0 0x0) = box21981_10_gram0_right :=
  run_from_zero row21981Orientation.signs 0 box21981_10_gram0_right

def box21981_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_10_gram0_right 0 0 1 2 (88202709901412) false).map Grid.toRows)
def box21981_10_gram2_left : Option (Grid 12) := box21981_10_gram2_leftRows.map Grid.ofRows
theorem box21981_10_gram2_left_eq : splitChild? row21981Orientation.signs box21981_10_gram0_right 0 0 1 2 (88202709901412) false = box21981_10_gram2_left := by decide +kernel

def box21981_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_10_gram0_right 0 0 1 2 (88202709901412) true).map Grid.toRows)
def box21981_10_gram2_right : Option (Grid 12) := box21981_10_gram2_rightRows.map Grid.ofRows
theorem box21981_10_gram2_right_eq : splitChild? row21981Orientation.signs box21981_10_gram0_right 0 0 1 2 (88202709901412) true = box21981_10_gram2_right := by decide +kernel

def box21981_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_10_gram2_right.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b2838253a1327132b25140515421b3215321502121303210a3b8a2b5b1a5b352a132b251b32153212130321021303210a2b5b1a5b283a132b251b32121303210a2b5b1a5ba85b2838532a132b251b32121303210b1a5ba85b2835432a1328571b251432121307120321021303210))).map Grid.toRows)
def box21981_10_gram10_run0 : Option (Grid 12) := box21981_10_gram10_run0Rows.map Grid.ofRows
theorem box21981_10_gram10_run0_eq : (box21981_10_gram2_right.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b2838253a1327132b25140515421b3215321502121303210a3b8a2b5b1a5b352a132b251b32153212130321021303210a2b5b1a5b283a132b251b32121303210a2b5b1a5ba85b2838532a132b251b32121303210b1a5ba85b2835432a1328571b251432121307120321021303210)) = box21981_10_gram10_run0 := by decide +kernel

def box21981_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_10_gram10_run0.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b2838253a1327132b25140515421b3215321502121303210a3b8a2b5b1a5b352a132b251b3215321213032102130))).map Grid.toRows)
def box21981_10_gram10_run32 : Option (Grid 12) := box21981_10_gram10_run32Rows.map Grid.ofRows
theorem box21981_10_gram10_run32_eq : (box21981_10_gram10_run0.bind (run row21981Orientation.signs 32 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b2838253a1327132b25140515421b3215321502121303210a3b8a2b5b1a5b352a132b251b3215321213032102130)) = box21981_10_gram10_run32 := by decide +kernel

def box21981_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_10_gram10_run32.bind (run row21981Orientation.signs 10 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5))).map Grid.toRows)
def box21981_10_gram10_run64 : Option (Grid 12) := box21981_10_gram10_run64Rows.map Grid.ofRows
theorem box21981_10_gram10_run64_eq : (box21981_10_gram10_run32.bind (run row21981Orientation.signs 10 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5)) = box21981_10_gram10_run64 := by decide +kernel

theorem box21981_10_gram10_run : box21981_10_gram2_right.bind (run row21981Orientation.signs 74 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b2838253a1327132b25140515421b3215321502121303210a3b8a2b5b1a5b352a132b251b32153212130321021303210a2b5b1a5b283a132b251b32121303210a2b5b1a5ba85b2838532a132b251b32121303210b1a5ba85b2835432a1328571b251432121307120321021303210) = box21981_10_gram10_run64 :=
  run_from_eq row21981Orientation.signs 32 42 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b2838253a1327132b25140515421b3215321502121303210a3b8a2b5b1a5b352a132b251b32153212130321021303210a2b5b1a5b283a132b251b32121303210a2b5b1a5ba85b2838532a132b251b32121303210b1a5ba85b2835432a1328571b251432121307120321021303210 box21981_10_gram10_run0_eq (run_from_eq row21981Orientation.signs 32 10 0xa3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b283b352a132b251b321a3b8a2b5b1a5b2838253a1327132b25140515421b3215321502121303210a3b8a2b5b1a5b352a132b251b3215321213032102130 box21981_10_gram10_run32_eq (box21981_10_gram10_run64_eq))

def box21981_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_10_gram10_run64 0 0 0 7 (173449184163242) false).map Grid.toRows)
def box21981_10_gram10_left : Option (Grid 12) := box21981_10_gram10_leftRows.map Grid.ofRows
theorem box21981_10_gram10_left_eq : splitChild? row21981Orientation.signs box21981_10_gram10_run64 0 0 0 7 (173449184163242) false = box21981_10_gram10_left := by decide +kernel

def box21981_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_10_gram10_run64 0 0 0 7 (173449184163242) true).map Grid.toRows)
def box21981_10_gram10_right : Option (Grid 12) := box21981_10_gram10_rightRows.map Grid.ofRows
theorem box21981_10_gram10_right_eq : splitChild? row21981Orientation.signs box21981_10_gram10_run64 0 0 0 7 (173449184163242) true = box21981_10_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
