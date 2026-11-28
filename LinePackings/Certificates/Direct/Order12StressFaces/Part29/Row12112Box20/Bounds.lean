module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_20_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (207482242207841, 207666960161307)))).map Grid.toRows)
def box12112_20_start : Option (Grid 12) := box12112_20_startRows.map Grid.ofRows
theorem box12112_20_start_eq : (some (angleStart row12112Pattern row12112Cuts (207482242207841, 207666960161307))) = box12112_20_start := by decide +kernel

def box12112_20_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_20_gram0_run0 : Option (Grid 12) := box12112_20_gram0_run0Rows.map Grid.ofRows
theorem box12112_20_gram0_run0_eq : (box12112_20_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_20_gram0_run0 := by decide +kernel

theorem box12112_20_gram0_run : box12112_20_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_20_gram0_run0 :=
  box12112_20_gram0_run0_eq

def box12112_20_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram0_run0 0 0 3 6 (17587172896734) false).map Grid.toRows)
def box12112_20_gram0_left : Option (Grid 12) := box12112_20_gram0_leftRows.map Grid.ofRows
theorem box12112_20_gram0_left_eq : splitChild? row12112Orientation.signs box12112_20_gram0_run0 0 0 3 6 (17587172896734) false = box12112_20_gram0_left := by decide +kernel

def box12112_20_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram0_run0 0 0 3 6 (17587172896734) true).map Grid.toRows)
def box12112_20_gram0_right : Option (Grid 12) := box12112_20_gram0_rightRows.map Grid.ofRows
theorem box12112_20_gram0_right_eq : splitChild? row12112Orientation.signs box12112_20_gram0_run0 0 0 3 6 (17587172896734) true = box12112_20_gram0_right := by decide +kernel

theorem box12112_20_gram1_run : box12112_20_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram0_left

def box12112_20_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram0_left 0 0 3 6 (-77452720735552) false).map Grid.toRows)
def box12112_20_gram1_left : Option (Grid 12) := box12112_20_gram1_leftRows.map Grid.ofRows
theorem box12112_20_gram1_left_eq : splitChild? row12112Orientation.signs box12112_20_gram0_left 0 0 3 6 (-77452720735552) false = box12112_20_gram1_left := by decide +kernel

def box12112_20_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram0_left 0 0 3 6 (-77452720735552) true).map Grid.toRows)
def box12112_20_gram1_right : Option (Grid 12) := box12112_20_gram1_rightRows.map Grid.ofRows
theorem box12112_20_gram1_right_eq : splitChild? row12112Orientation.signs box12112_20_gram0_left 0 0 3 6 (-77452720735552) true = box12112_20_gram1_right := by decide +kernel

theorem box12112_20_gram73_run : box12112_20_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram1_right

def box12112_20_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram1_right 0 0 2 8 (-116036339512779) false).map Grid.toRows)
def box12112_20_gram73_left : Option (Grid 12) := box12112_20_gram73_leftRows.map Grid.ofRows
theorem box12112_20_gram73_left_eq : splitChild? row12112Orientation.signs box12112_20_gram1_right 0 0 2 8 (-116036339512779) false = box12112_20_gram73_left := by decide +kernel

def box12112_20_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram1_right 0 0 2 8 (-116036339512779) true).map Grid.toRows)
def box12112_20_gram73_right : Option (Grid 12) := box12112_20_gram73_rightRows.map Grid.ofRows
theorem box12112_20_gram73_right_eq : splitChild? row12112Orientation.signs box12112_20_gram1_right 0 0 2 8 (-116036339512779) true = box12112_20_gram73_right := by decide +kernel

def box12112_20_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram73_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_20_gram74_run0 : Option (Grid 12) := box12112_20_gram74_run0Rows.map Grid.ofRows
theorem box12112_20_gram74_run0_eq : (box12112_20_gram73_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_20_gram74_run0 := by decide +kernel

theorem box12112_20_gram74_run : box12112_20_gram73_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_20_gram74_run0 :=
  box12112_20_gram74_run0_eq

def box12112_20_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram74_run0 0 0 2 3 (77784968516956) false).map Grid.toRows)
def box12112_20_gram74_left : Option (Grid 12) := box12112_20_gram74_leftRows.map Grid.ofRows
theorem box12112_20_gram74_left_eq : splitChild? row12112Orientation.signs box12112_20_gram74_run0 0 0 2 3 (77784968516956) false = box12112_20_gram74_left := by decide +kernel

def box12112_20_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram74_run0 0 0 2 3 (77784968516956) true).map Grid.toRows)
def box12112_20_gram74_right : Option (Grid 12) := box12112_20_gram74_rightRows.map Grid.ofRows
theorem box12112_20_gram74_right_eq : splitChild? row12112Orientation.signs box12112_20_gram74_run0 0 0 2 3 (77784968516956) true = box12112_20_gram74_right := by decide +kernel

def box12112_20_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram74_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_20_gram75_run0 : Option (Grid 12) := box12112_20_gram75_run0Rows.map Grid.ofRows
theorem box12112_20_gram75_run0_eq : (box12112_20_gram74_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_20_gram75_run0 := by decide +kernel

theorem box12112_20_gram75_run : box12112_20_gram74_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_20_gram75_run0 :=
  box12112_20_gram75_run0_eq

def box12112_20_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram75_run0 0 0 3 6 (-29932773919409) false).map Grid.toRows)
def box12112_20_gram75_left : Option (Grid 12) := box12112_20_gram75_leftRows.map Grid.ofRows
theorem box12112_20_gram75_left_eq : splitChild? row12112Orientation.signs box12112_20_gram75_run0 0 0 3 6 (-29932773919409) false = box12112_20_gram75_left := by decide +kernel

def box12112_20_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram75_run0 0 0 3 6 (-29932773919409) true).map Grid.toRows)
def box12112_20_gram75_right : Option (Grid 12) := box12112_20_gram75_rightRows.map Grid.ofRows
theorem box12112_20_gram75_right_eq : splitChild? row12112Orientation.signs box12112_20_gram75_run0 0 0 3 6 (-29932773919409) true = box12112_20_gram75_right := by decide +kernel

theorem box12112_20_gram76_run : box12112_20_gram75_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram75_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram75_left

def box12112_20_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram75_left 0 0 2 8 (-161851649837043) false).map Grid.toRows)
def box12112_20_gram76_left : Option (Grid 12) := box12112_20_gram76_leftRows.map Grid.ofRows
theorem box12112_20_gram76_left_eq : splitChild? row12112Orientation.signs box12112_20_gram75_left 0 0 2 8 (-161851649837043) false = box12112_20_gram76_left := by decide +kernel

def box12112_20_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram75_left 0 0 2 8 (-161851649837043) true).map Grid.toRows)
def box12112_20_gram76_right : Option (Grid 12) := box12112_20_gram76_rightRows.map Grid.ofRows
theorem box12112_20_gram76_right_eq : splitChild? row12112Orientation.signs box12112_20_gram75_left 0 0 2 8 (-161851649837043) true = box12112_20_gram76_right := by decide +kernel

def box12112_20_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram75_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_20_gram163_run0 : Option (Grid 12) := box12112_20_gram163_run0Rows.map Grid.ofRows
theorem box12112_20_gram163_run0_eq : (box12112_20_gram75_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_20_gram163_run0 := by decide +kernel

theorem box12112_20_gram163_run : box12112_20_gram75_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_20_gram163_run0 :=
  box12112_20_gram163_run0_eq

def box12112_20_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram163_run0 0 0 2 8 (-161851649837043) false).map Grid.toRows)
def box12112_20_gram163_left : Option (Grid 12) := box12112_20_gram163_leftRows.map Grid.ofRows
theorem box12112_20_gram163_left_eq : splitChild? row12112Orientation.signs box12112_20_gram163_run0 0 0 2 8 (-161851649837043) false = box12112_20_gram163_left := by decide +kernel

def box12112_20_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram163_run0 0 0 2 8 (-161851649837043) true).map Grid.toRows)
def box12112_20_gram163_right : Option (Grid 12) := box12112_20_gram163_rightRows.map Grid.ofRows
theorem box12112_20_gram163_right_eq : splitChild? row12112Orientation.signs box12112_20_gram163_run0 0 0 2 8 (-161851649837043) true = box12112_20_gram163_right := by decide +kernel

theorem box12112_20_gram213_run : box12112_20_gram163_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram163_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram163_right

def box12112_20_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram163_right 0 0 2 3 (51095343690603) false).map Grid.toRows)
def box12112_20_gram213_left : Option (Grid 12) := box12112_20_gram213_leftRows.map Grid.ofRows
theorem box12112_20_gram213_left_eq : splitChild? row12112Orientation.signs box12112_20_gram163_right 0 0 2 3 (51095343690603) false = box12112_20_gram213_left := by decide +kernel

def box12112_20_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram163_right 0 0 2 3 (51095343690603) true).map Grid.toRows)
def box12112_20_gram213_right : Option (Grid 12) := box12112_20_gram213_rightRows.map Grid.ofRows
theorem box12112_20_gram213_right_eq : splitChild? row12112Orientation.signs box12112_20_gram163_right 0 0 2 3 (51095343690603) true = box12112_20_gram213_right := by decide +kernel

def box12112_20_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram213_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_20_gram214_run0 : Option (Grid 12) := box12112_20_gram214_run0Rows.map Grid.ofRows
theorem box12112_20_gram214_run0_eq : (box12112_20_gram213_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_20_gram214_run0 := by decide +kernel

theorem box12112_20_gram214_run : box12112_20_gram213_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_20_gram214_run0 :=
  box12112_20_gram214_run0_eq

def box12112_20_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram214_run0 0 0 3 6 (-6172800511338) false).map Grid.toRows)
def box12112_20_gram214_left : Option (Grid 12) := box12112_20_gram214_leftRows.map Grid.ofRows
theorem box12112_20_gram214_left_eq : splitChild? row12112Orientation.signs box12112_20_gram214_run0 0 0 3 6 (-6172800511338) false = box12112_20_gram214_left := by decide +kernel

def box12112_20_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram214_run0 0 0 3 6 (-6172800511338) true).map Grid.toRows)
def box12112_20_gram214_right : Option (Grid 12) := box12112_20_gram214_rightRows.map Grid.ofRows
theorem box12112_20_gram214_right_eq : splitChild? row12112Orientation.signs box12112_20_gram214_run0 0 0 3 6 (-6172800511338) true = box12112_20_gram214_right := by decide +kernel

def box12112_20_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram73_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_20_gram327_run0 : Option (Grid 12) := box12112_20_gram327_run0Rows.map Grid.ofRows
theorem box12112_20_gram327_run0_eq : (box12112_20_gram73_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_20_gram327_run0 := by decide +kernel

theorem box12112_20_gram327_run : box12112_20_gram73_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_20_gram327_run0 :=
  box12112_20_gram327_run0_eq

def box12112_20_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram327_run0 0 0 2 3 (88741077341920) false).map Grid.toRows)
def box12112_20_gram327_left : Option (Grid 12) := box12112_20_gram327_leftRows.map Grid.ofRows
theorem box12112_20_gram327_left_eq : splitChild? row12112Orientation.signs box12112_20_gram327_run0 0 0 2 3 (88741077341920) false = box12112_20_gram327_left := by decide +kernel

def box12112_20_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram327_run0 0 0 2 3 (88741077341920) true).map Grid.toRows)
def box12112_20_gram327_right : Option (Grid 12) := box12112_20_gram327_rightRows.map Grid.ofRows
theorem box12112_20_gram327_right_eq : splitChild? row12112Orientation.signs box12112_20_gram327_run0 0 0 2 3 (88741077341920) true = box12112_20_gram327_right := by decide +kernel

def box12112_20_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram327_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_20_gram328_run0 : Option (Grid 12) := box12112_20_gram328_run0Rows.map Grid.ofRows
theorem box12112_20_gram328_run0_eq : (box12112_20_gram327_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_20_gram328_run0 := by decide +kernel

theorem box12112_20_gram328_run : box12112_20_gram327_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_20_gram328_run0 :=
  box12112_20_gram328_run0_eq

def box12112_20_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram328_run0 0 0 3 6 (-29932773919409) false).map Grid.toRows)
def box12112_20_gram328_left : Option (Grid 12) := box12112_20_gram328_leftRows.map Grid.ofRows
theorem box12112_20_gram328_left_eq : splitChild? row12112Orientation.signs box12112_20_gram328_run0 0 0 3 6 (-29932773919409) false = box12112_20_gram328_left := by decide +kernel

def box12112_20_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram328_run0 0 0 3 6 (-29932773919409) true).map Grid.toRows)
def box12112_20_gram328_right : Option (Grid 12) := box12112_20_gram328_rightRows.map Grid.ofRows
theorem box12112_20_gram328_right_eq : splitChild? row12112Orientation.signs box12112_20_gram328_run0 0 0 3 6 (-29932773919409) true = box12112_20_gram328_right := by decide +kernel

def box12112_20_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram328_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_20_gram329_run0 : Option (Grid 12) := box12112_20_gram329_run0Rows.map Grid.ofRows
theorem box12112_20_gram329_run0_eq : (box12112_20_gram328_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_20_gram329_run0 := by decide +kernel

theorem box12112_20_gram329_run : box12112_20_gram328_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_20_gram329_run0 :=
  box12112_20_gram329_run0_eq

def box12112_20_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram329_run0 0 0 2 8 (-70221029188515) false).map Grid.toRows)
def box12112_20_gram329_left : Option (Grid 12) := box12112_20_gram329_leftRows.map Grid.ofRows
theorem box12112_20_gram329_left_eq : splitChild? row12112Orientation.signs box12112_20_gram329_run0 0 0 2 8 (-70221029188515) false = box12112_20_gram329_left := by decide +kernel

def box12112_20_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram329_run0 0 0 2 8 (-70221029188515) true).map Grid.toRows)
def box12112_20_gram329_right : Option (Grid 12) := box12112_20_gram329_rightRows.map Grid.ofRows
theorem box12112_20_gram329_right_eq : splitChild? row12112Orientation.signs box12112_20_gram329_run0 0 0 2 8 (-70221029188515) true = box12112_20_gram329_right := by decide +kernel

theorem box12112_20_gram330_run : box12112_20_gram329_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram329_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram329_left

def box12112_20_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram329_left 0 0 2 3 (56573398103085) false).map Grid.toRows)
def box12112_20_gram330_left : Option (Grid 12) := box12112_20_gram330_leftRows.map Grid.ofRows
theorem box12112_20_gram330_left_eq : splitChild? row12112Orientation.signs box12112_20_gram329_left 0 0 2 3 (56573398103085) false = box12112_20_gram330_left := by decide +kernel

def box12112_20_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram329_left 0 0 2 3 (56573398103085) true).map Grid.toRows)
def box12112_20_gram330_right : Option (Grid 12) := box12112_20_gram330_rightRows.map Grid.ofRows
theorem box12112_20_gram330_right_eq : splitChild? row12112Orientation.signs box12112_20_gram329_left 0 0 2 3 (56573398103085) true = box12112_20_gram330_right := by decide +kernel

def box12112_20_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram328_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_20_gram404_run0 : Option (Grid 12) := box12112_20_gram404_run0Rows.map Grid.ofRows
theorem box12112_20_gram404_run0_eq : (box12112_20_gram328_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_20_gram404_run0 := by decide +kernel

theorem box12112_20_gram404_run : box12112_20_gram328_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_20_gram404_run0 :=
  box12112_20_gram404_run0_eq

def box12112_20_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram404_run0 0 0 2 8 (-70221029188515) false).map Grid.toRows)
def box12112_20_gram404_left : Option (Grid 12) := box12112_20_gram404_leftRows.map Grid.ofRows
theorem box12112_20_gram404_left_eq : splitChild? row12112Orientation.signs box12112_20_gram404_run0 0 0 2 8 (-70221029188515) false = box12112_20_gram404_left := by decide +kernel

def box12112_20_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram404_run0 0 0 2 8 (-70221029188515) true).map Grid.toRows)
def box12112_20_gram404_right : Option (Grid 12) := box12112_20_gram404_rightRows.map Grid.ofRows
theorem box12112_20_gram404_right_eq : splitChild? row12112Orientation.signs box12112_20_gram404_run0 0 0 2 8 (-70221029188515) true = box12112_20_gram404_right := by decide +kernel

theorem box12112_20_gram405_run : box12112_20_gram404_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram404_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram404_left

def box12112_20_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram404_left 0 0 2 3 (56573398103085) false).map Grid.toRows)
def box12112_20_gram405_left : Option (Grid 12) := box12112_20_gram405_leftRows.map Grid.ofRows
theorem box12112_20_gram405_left_eq : splitChild? row12112Orientation.signs box12112_20_gram404_left 0 0 2 3 (56573398103085) false = box12112_20_gram405_left := by decide +kernel

def box12112_20_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram404_left 0 0 2 3 (56573398103085) true).map Grid.toRows)
def box12112_20_gram405_right : Option (Grid 12) := box12112_20_gram405_rightRows.map Grid.ofRows
theorem box12112_20_gram405_right_eq : splitChild? row12112Orientation.signs box12112_20_gram404_left 0 0 2 3 (56573398103085) true = box12112_20_gram405_right := by decide +kernel

def box12112_20_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram405_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_20_gram413_run0 : Option (Grid 12) := box12112_20_gram413_run0Rows.map Grid.ofRows
theorem box12112_20_gram413_run0_eq : (box12112_20_gram405_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_20_gram413_run0 := by decide +kernel

theorem box12112_20_gram413_run : box12112_20_gram405_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_20_gram413_run0 :=
  box12112_20_gram413_run0_eq

def box12112_20_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram413_run0 0 0 3 6 (-6172800511338) false).map Grid.toRows)
def box12112_20_gram413_left : Option (Grid 12) := box12112_20_gram413_leftRows.map Grid.ofRows
theorem box12112_20_gram413_left_eq : splitChild? row12112Orientation.signs box12112_20_gram413_run0 0 0 3 6 (-6172800511338) false = box12112_20_gram413_left := by decide +kernel

def box12112_20_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram413_run0 0 0 3 6 (-6172800511338) true).map Grid.toRows)
def box12112_20_gram413_right : Option (Grid 12) := box12112_20_gram413_rightRows.map Grid.ofRows
theorem box12112_20_gram413_right_eq : splitChild? row12112Orientation.signs box12112_20_gram413_run0 0 0 3 6 (-6172800511338) true = box12112_20_gram413_right := by decide +kernel

theorem box12112_20_gram520_run : box12112_20_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram0_right

def box12112_20_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram0_right 0 0 3 6 (112627066529020) false).map Grid.toRows)
def box12112_20_gram520_left : Option (Grid 12) := box12112_20_gram520_leftRows.map Grid.ofRows
theorem box12112_20_gram520_left_eq : splitChild? row12112Orientation.signs box12112_20_gram0_right 0 0 3 6 (112627066529020) false = box12112_20_gram520_left := by decide +kernel

def box12112_20_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram0_right 0 0 3 6 (112627066529020) true).map Grid.toRows)
def box12112_20_gram520_right : Option (Grid 12) := box12112_20_gram520_rightRows.map Grid.ofRows
theorem box12112_20_gram520_right_eq : splitChild? row12112Orientation.signs box12112_20_gram0_right 0 0 3 6 (112627066529020) true = box12112_20_gram520_right := by decide +kernel

def box12112_20_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram520_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
def box12112_20_gram521_run0 : Option (Grid 12) := box12112_20_gram521_run0Rows.map Grid.ofRows
theorem box12112_20_gram521_run0_eq : (box12112_20_gram520_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_20_gram521_run0 := by decide +kernel

theorem box12112_20_gram521_run : box12112_20_gram520_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_20_gram521_run0 :=
  box12112_20_gram521_run0_eq

def box12112_20_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram521_run0 0 0 2 8 (-116036339512779) false).map Grid.toRows)
def box12112_20_gram521_left : Option (Grid 12) := box12112_20_gram521_leftRows.map Grid.ofRows
theorem box12112_20_gram521_left_eq : splitChild? row12112Orientation.signs box12112_20_gram521_run0 0 0 2 8 (-116036339512779) false = box12112_20_gram521_left := by decide +kernel

def box12112_20_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram521_run0 0 0 2 8 (-116036339512779) true).map Grid.toRows)
def box12112_20_gram521_right : Option (Grid 12) := box12112_20_gram521_rightRows.map Grid.ofRows
theorem box12112_20_gram521_right_eq : splitChild? row12112Orientation.signs box12112_20_gram521_run0 0 0 2 8 (-116036339512779) true = box12112_20_gram521_right := by decide +kernel

def box12112_20_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram521_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_20_gram522_run0 : Option (Grid 12) := box12112_20_gram522_run0Rows.map Grid.ofRows
theorem box12112_20_gram522_run0_eq : (box12112_20_gram521_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_20_gram522_run0 := by decide +kernel

theorem box12112_20_gram522_run : box12112_20_gram521_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_20_gram522_run0 :=
  box12112_20_gram522_run0_eq

def box12112_20_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram522_run0 0 0 2 3 (77784968516956) false).map Grid.toRows)
def box12112_20_gram522_left : Option (Grid 12) := box12112_20_gram522_leftRows.map Grid.ofRows
theorem box12112_20_gram522_left_eq : splitChild? row12112Orientation.signs box12112_20_gram522_run0 0 0 2 3 (77784968516956) false = box12112_20_gram522_left := by decide +kernel

def box12112_20_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram522_run0 0 0 2 3 (77784968516956) true).map Grid.toRows)
def box12112_20_gram522_right : Option (Grid 12) := box12112_20_gram522_rightRows.map Grid.ofRows
theorem box12112_20_gram522_right_eq : splitChild? row12112Orientation.signs box12112_20_gram522_run0 0 0 2 3 (77784968516956) true = box12112_20_gram522_right := by decide +kernel

theorem box12112_20_gram523_run : box12112_20_gram522_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram522_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram522_left

def box12112_20_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram522_left 0 0 3 6 (65107119712877) false).map Grid.toRows)
def box12112_20_gram523_left : Option (Grid 12) := box12112_20_gram523_leftRows.map Grid.ofRows
theorem box12112_20_gram523_left_eq : splitChild? row12112Orientation.signs box12112_20_gram522_left 0 0 3 6 (65107119712877) false = box12112_20_gram523_left := by decide +kernel

def box12112_20_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram522_left 0 0 3 6 (65107119712877) true).map Grid.toRows)
def box12112_20_gram523_right : Option (Grid 12) := box12112_20_gram523_rightRows.map Grid.ofRows
theorem box12112_20_gram523_right_eq : splitChild? row12112Orientation.signs box12112_20_gram522_left 0 0 3 6 (65107119712877) true = box12112_20_gram523_right := by decide +kernel

def box12112_20_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram523_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_20_gram524_run0 : Option (Grid 12) := box12112_20_gram524_run0Rows.map Grid.ofRows
theorem box12112_20_gram524_run0_eq : (box12112_20_gram523_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_20_gram524_run0 := by decide +kernel

theorem box12112_20_gram524_run : box12112_20_gram523_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_20_gram524_run0 :=
  box12112_20_gram524_run0_eq

def box12112_20_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram524_run0 0 0 2 8 (-161851649837043) false).map Grid.toRows)
def box12112_20_gram524_left : Option (Grid 12) := box12112_20_gram524_leftRows.map Grid.ofRows
theorem box12112_20_gram524_left_eq : splitChild? row12112Orientation.signs box12112_20_gram524_run0 0 0 2 8 (-161851649837043) false = box12112_20_gram524_left := by decide +kernel

def box12112_20_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram524_run0 0 0 2 8 (-161851649837043) true).map Grid.toRows)
def box12112_20_gram524_right : Option (Grid 12) := box12112_20_gram524_rightRows.map Grid.ofRows
theorem box12112_20_gram524_right_eq : splitChild? row12112Orientation.signs box12112_20_gram524_run0 0 0 2 8 (-161851649837043) true = box12112_20_gram524_right := by decide +kernel

theorem box12112_20_gram556_run : box12112_20_gram524_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram524_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram524_right

def box12112_20_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram524_right 0 0 2 3 (51095343690603) false).map Grid.toRows)
def box12112_20_gram556_left : Option (Grid 12) := box12112_20_gram556_leftRows.map Grid.ofRows
theorem box12112_20_gram556_left_eq : splitChild? row12112Orientation.signs box12112_20_gram524_right 0 0 2 3 (51095343690603) false = box12112_20_gram556_left := by decide +kernel

def box12112_20_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram524_right 0 0 2 3 (51095343690603) true).map Grid.toRows)
def box12112_20_gram556_right : Option (Grid 12) := box12112_20_gram556_rightRows.map Grid.ofRows
theorem box12112_20_gram556_right_eq : splitChild? row12112Orientation.signs box12112_20_gram524_right 0 0 2 3 (51095343690603) true = box12112_20_gram556_right := by decide +kernel

def box12112_20_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram556_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_20_gram557_run0 : Option (Grid 12) := box12112_20_gram557_run0Rows.map Grid.ofRows
theorem box12112_20_gram557_run0_eq : (box12112_20_gram556_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_20_gram557_run0 := by decide +kernel

theorem box12112_20_gram557_run : box12112_20_gram556_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_20_gram557_run0 :=
  box12112_20_gram557_run0_eq

def box12112_20_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram557_run0 0 0 3 6 (41347146304805) false).map Grid.toRows)
def box12112_20_gram557_left : Option (Grid 12) := box12112_20_gram557_leftRows.map Grid.ofRows
theorem box12112_20_gram557_left_eq : splitChild? row12112Orientation.signs box12112_20_gram557_run0 0 0 3 6 (41347146304805) false = box12112_20_gram557_left := by decide +kernel

def box12112_20_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram557_run0 0 0 3 6 (41347146304805) true).map Grid.toRows)
def box12112_20_gram557_right : Option (Grid 12) := box12112_20_gram557_rightRows.map Grid.ofRows
theorem box12112_20_gram557_right_eq : splitChild? row12112Orientation.signs box12112_20_gram557_run0 0 0 3 6 (41347146304805) true = box12112_20_gram557_right := by decide +kernel

def box12112_20_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram556_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
def box12112_20_gram606_run0 : Option (Grid 12) := box12112_20_gram606_run0Rows.map Grid.ofRows
theorem box12112_20_gram606_run0_eq : (box12112_20_gram556_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_20_gram606_run0 := by decide +kernel

theorem box12112_20_gram606_run : box12112_20_gram556_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_20_gram606_run0 :=
  box12112_20_gram606_run0_eq

def box12112_20_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram606_run0 0 0 3 6 (41347146304805) false).map Grid.toRows)
def box12112_20_gram606_left : Option (Grid 12) := box12112_20_gram606_leftRows.map Grid.ofRows
theorem box12112_20_gram606_left_eq : splitChild? row12112Orientation.signs box12112_20_gram606_run0 0 0 3 6 (41347146304805) false = box12112_20_gram606_left := by decide +kernel

def box12112_20_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram606_run0 0 0 3 6 (41347146304805) true).map Grid.toRows)
def box12112_20_gram606_right : Option (Grid 12) := box12112_20_gram606_rightRows.map Grid.ofRows
theorem box12112_20_gram606_right_eq : splitChild? row12112Orientation.signs box12112_20_gram606_run0 0 0 3 6 (41347146304805) true = box12112_20_gram606_right := by decide +kernel

def box12112_20_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram523_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_20_gram661_run0 : Option (Grid 12) := box12112_20_gram661_run0Rows.map Grid.ofRows
theorem box12112_20_gram661_run0_eq : (box12112_20_gram523_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_20_gram661_run0 := by decide +kernel

theorem box12112_20_gram661_run : box12112_20_gram523_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_20_gram661_run0 :=
  box12112_20_gram661_run0_eq

def box12112_20_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram661_run0 0 0 2 8 (-161851649837043) false).map Grid.toRows)
def box12112_20_gram661_left : Option (Grid 12) := box12112_20_gram661_leftRows.map Grid.ofRows
theorem box12112_20_gram661_left_eq : splitChild? row12112Orientation.signs box12112_20_gram661_run0 0 0 2 8 (-161851649837043) false = box12112_20_gram661_left := by decide +kernel

def box12112_20_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram661_run0 0 0 2 8 (-161851649837043) true).map Grid.toRows)
def box12112_20_gram661_right : Option (Grid 12) := box12112_20_gram661_rightRows.map Grid.ofRows
theorem box12112_20_gram661_right_eq : splitChild? row12112Orientation.signs box12112_20_gram661_run0 0 0 2 8 (-161851649837043) true = box12112_20_gram661_right := by decide +kernel

def box12112_20_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram521_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_20_gram737_run0 : Option (Grid 12) := box12112_20_gram737_run0Rows.map Grid.ofRows
theorem box12112_20_gram737_run0_eq : (box12112_20_gram521_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_20_gram737_run0 := by decide +kernel

theorem box12112_20_gram737_run : box12112_20_gram521_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_20_gram737_run0 :=
  box12112_20_gram737_run0_eq

def box12112_20_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram737_run0 0 0 2 3 (88910632826944) false).map Grid.toRows)
def box12112_20_gram737_left : Option (Grid 12) := box12112_20_gram737_leftRows.map Grid.ofRows
theorem box12112_20_gram737_left_eq : splitChild? row12112Orientation.signs box12112_20_gram737_run0 0 0 2 3 (88910632826944) false = box12112_20_gram737_left := by decide +kernel

def box12112_20_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram737_run0 0 0 2 3 (88910632826944) true).map Grid.toRows)
def box12112_20_gram737_right : Option (Grid 12) := box12112_20_gram737_rightRows.map Grid.ofRows
theorem box12112_20_gram737_right_eq : splitChild? row12112Orientation.signs box12112_20_gram737_run0 0 0 2 3 (88910632826944) true = box12112_20_gram737_right := by decide +kernel

theorem box12112_20_gram738_run : box12112_20_gram737_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram737_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram737_left

def box12112_20_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram737_left 0 0 3 6 (65107119712877) false).map Grid.toRows)
def box12112_20_gram738_left : Option (Grid 12) := box12112_20_gram738_leftRows.map Grid.ofRows
theorem box12112_20_gram738_left_eq : splitChild? row12112Orientation.signs box12112_20_gram737_left 0 0 3 6 (65107119712877) false = box12112_20_gram738_left := by decide +kernel

def box12112_20_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram737_left 0 0 3 6 (65107119712877) true).map Grid.toRows)
def box12112_20_gram738_right : Option (Grid 12) := box12112_20_gram738_rightRows.map Grid.ofRows
theorem box12112_20_gram738_right_eq : splitChild? row12112Orientation.signs box12112_20_gram737_left 0 0 3 6 (65107119712877) true = box12112_20_gram738_right := by decide +kernel

theorem box12112_20_gram870_run : box12112_20_gram520_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram520_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram520_right

def box12112_20_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram520_right 0 0 2 8 (-116036339512779) false).map Grid.toRows)
def box12112_20_gram870_left : Option (Grid 12) := box12112_20_gram870_leftRows.map Grid.ofRows
theorem box12112_20_gram870_left_eq : splitChild? row12112Orientation.signs box12112_20_gram520_right 0 0 2 8 (-116036339512779) false = box12112_20_gram870_left := by decide +kernel

def box12112_20_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram520_right 0 0 2 8 (-116036339512779) true).map Grid.toRows)
def box12112_20_gram870_right : Option (Grid 12) := box12112_20_gram870_rightRows.map Grid.ofRows
theorem box12112_20_gram870_right_eq : splitChild? row12112Orientation.signs box12112_20_gram520_right 0 0 2 8 (-116036339512779) true = box12112_20_gram870_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
