module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_21_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (207666960161307, 207851678114774)))).map Grid.toRows)
def box23860_21_start : Option (Grid 12) := box23860_21_startRows.map Grid.ofRows
theorem box23860_21_start_eq : (some (angleStart row23860Pattern row23860Cuts (207666960161307, 207851678114774))) = box23860_21_start := by decide +kernel

def box23860_21_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_start.bind (run row23860Orientation.signs 5 0x215321303210b1852153))).map Grid.toRows)
def box23860_21_gram0_run0 : Option (Grid 12) := box23860_21_gram0_run0Rows.map Grid.ofRows
theorem box23860_21_gram0_run0_eq : (box23860_21_start.bind (run row23860Orientation.signs 5 0x215321303210b1852153)) = box23860_21_gram0_run0 := by decide +kernel

theorem box23860_21_gram0_run : box23860_21_start.bind (run row23860Orientation.signs 5 0x215321303210b1852153) = box23860_21_gram0_run0 :=
  box23860_21_gram0_run0_eq

def box23860_21_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram0_run0 0 0 1 11 (114610332168136) false).map Grid.toRows)
def box23860_21_gram0_left : Option (Grid 12) := box23860_21_gram0_leftRows.map Grid.ofRows
theorem box23860_21_gram0_left_eq : splitChild? row23860Orientation.signs box23860_21_gram0_run0 0 0 1 11 (114610332168136) false = box23860_21_gram0_left := by decide +kernel

def box23860_21_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram0_run0 0 0 1 11 (114610332168136) true).map Grid.toRows)
def box23860_21_gram0_right : Option (Grid 12) := box23860_21_gram0_rightRows.map Grid.ofRows
theorem box23860_21_gram0_right_eq : splitChild? row23860Orientation.signs box23860_21_gram0_run0 0 0 1 11 (114610332168136) true = box23860_21_gram0_right := by decide +kernel

def box23860_21_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram0_left.bind (run row23860Orientation.signs 8 0x50212130321021532130321021533210))).map Grid.toRows)
def box23860_21_gram1_run0 : Option (Grid 12) := box23860_21_gram1_run0Rows.map Grid.ofRows
theorem box23860_21_gram1_run0_eq : (box23860_21_gram0_left.bind (run row23860Orientation.signs 8 0x50212130321021532130321021533210)) = box23860_21_gram1_run0 := by decide +kernel

theorem box23860_21_gram1_run : box23860_21_gram0_left.bind (run row23860Orientation.signs 8 0x50212130321021532130321021533210) = box23860_21_gram1_run0 :=
  box23860_21_gram1_run0_eq

def box23860_21_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram1_run0 0 0 1 11 (69780467180248) false).map Grid.toRows)
def box23860_21_gram1_left : Option (Grid 12) := box23860_21_gram1_leftRows.map Grid.ofRows
theorem box23860_21_gram1_left_eq : splitChild? row23860Orientation.signs box23860_21_gram1_run0 0 0 1 11 (69780467180248) false = box23860_21_gram1_left := by decide +kernel

def box23860_21_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram1_run0 0 0 1 11 (69780467180248) true).map Grid.toRows)
def box23860_21_gram1_right : Option (Grid 12) := box23860_21_gram1_rightRows.map Grid.ofRows
theorem box23860_21_gram1_right_eq : splitChild? row23860Orientation.signs box23860_21_gram1_run0 0 0 1 11 (69780467180248) true = box23860_21_gram1_right := by decide +kernel

theorem box23860_21_gram3_run : box23860_21_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_21_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_21_gram1_right

def box23860_21_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram1_right 0 0 0 5 (166883675720888) false).map Grid.toRows)
def box23860_21_gram3_left : Option (Grid 12) := box23860_21_gram3_leftRows.map Grid.ofRows
theorem box23860_21_gram3_left_eq : splitChild? row23860Orientation.signs box23860_21_gram1_right 0 0 0 5 (166883675720888) false = box23860_21_gram3_left := by decide +kernel

def box23860_21_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram1_right 0 0 0 5 (166883675720888) true).map Grid.toRows)
def box23860_21_gram3_right : Option (Grid 12) := box23860_21_gram3_rightRows.map Grid.ofRows
theorem box23860_21_gram3_right_eq : splitChild? row23860Orientation.signs box23860_21_gram1_right 0 0 0 5 (166883675720888) true = box23860_21_gram3_right := by decide +kernel

theorem box23860_21_gram5_run : box23860_21_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_21_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_21_gram3_right

def box23860_21_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram3_right 0 0 1 11 (92195399674192) false).map Grid.toRows)
def box23860_21_gram5_left : Option (Grid 12) := box23860_21_gram5_leftRows.map Grid.ofRows
theorem box23860_21_gram5_left_eq : splitChild? row23860Orientation.signs box23860_21_gram3_right 0 0 1 11 (92195399674192) false = box23860_21_gram5_left := by decide +kernel

def box23860_21_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram3_right 0 0 1 11 (92195399674192) true).map Grid.toRows)
def box23860_21_gram5_right : Option (Grid 12) := box23860_21_gram5_rightRows.map Grid.ofRows
theorem box23860_21_gram5_right_eq : splitChild? row23860Orientation.signs box23860_21_gram3_right 0 0 1 11 (92195399674192) true = box23860_21_gram5_right := by decide +kernel

def box23860_21_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_21_gram6_run0 : Option (Grid 12) := box23860_21_gram6_run0Rows.map Grid.ofRows
theorem box23860_21_gram6_run0_eq : (box23860_21_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_21_gram6_run0 := by decide +kernel

theorem box23860_21_gram6_run : box23860_21_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_21_gram6_run0 :=
  box23860_21_gram6_run0_eq

def box23860_21_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram6_run0 0 0 0 5 (187367676917831) false).map Grid.toRows)
def box23860_21_gram6_left : Option (Grid 12) := box23860_21_gram6_leftRows.map Grid.ofRows
theorem box23860_21_gram6_left_eq : splitChild? row23860Orientation.signs box23860_21_gram6_run0 0 0 0 5 (187367676917831) false = box23860_21_gram6_left := by decide +kernel

def box23860_21_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram6_run0 0 0 0 5 (187367676917831) true).map Grid.toRows)
def box23860_21_gram6_right : Option (Grid 12) := box23860_21_gram6_rightRows.map Grid.ofRows
theorem box23860_21_gram6_right_eq : splitChild? row23860Orientation.signs box23860_21_gram6_run0 0 0 0 5 (187367676917831) true = box23860_21_gram6_right := by decide +kernel

theorem box23860_21_gram7_run : box23860_21_gram6_left.bind (run row23860Orientation.signs 0 0x0) = box23860_21_gram6_left :=
  run_from_zero row23860Orientation.signs 0 box23860_21_gram6_left

def box23860_21_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram6_left 0 0 1 11 (80987933427220) false).map Grid.toRows)
def box23860_21_gram7_left : Option (Grid 12) := box23860_21_gram7_leftRows.map Grid.ofRows
theorem box23860_21_gram7_left_eq : splitChild? row23860Orientation.signs box23860_21_gram6_left 0 0 1 11 (80987933427220) false = box23860_21_gram7_left := by decide +kernel

def box23860_21_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram6_left 0 0 1 11 (80987933427220) true).map Grid.toRows)
def box23860_21_gram7_right : Option (Grid 12) := box23860_21_gram7_rightRows.map Grid.ofRows
theorem box23860_21_gram7_right_eq : splitChild? row23860Orientation.signs box23860_21_gram6_left 0 0 1 11 (80987933427220) true = box23860_21_gram7_right := by decide +kernel

def box23860_21_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram6_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_21_gram28_run0 : Option (Grid 12) := box23860_21_gram28_run0Rows.map Grid.ofRows
theorem box23860_21_gram28_run0_eq : (box23860_21_gram6_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_21_gram28_run0 := by decide +kernel

theorem box23860_21_gram28_run : box23860_21_gram6_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_21_gram28_run0 :=
  box23860_21_gram28_run0_eq

def box23860_21_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram28_run0 0 0 1 11 (80987933427220) false).map Grid.toRows)
def box23860_21_gram28_left : Option (Grid 12) := box23860_21_gram28_leftRows.map Grid.ofRows
theorem box23860_21_gram28_left_eq : splitChild? row23860Orientation.signs box23860_21_gram28_run0 0 0 1 11 (80987933427220) false = box23860_21_gram28_left := by decide +kernel

def box23860_21_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram28_run0 0 0 1 11 (80987933427220) true).map Grid.toRows)
def box23860_21_gram28_right : Option (Grid 12) := box23860_21_gram28_rightRows.map Grid.ofRows
theorem box23860_21_gram28_right_eq : splitChild? row23860Orientation.signs box23860_21_gram28_run0 0 0 1 11 (80987933427220) true = box23860_21_gram28_right := by decide +kernel

def box23860_21_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram28_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_21_gram38_run0 : Option (Grid 12) := box23860_21_gram38_run0Rows.map Grid.ofRows
theorem box23860_21_gram38_run0_eq : (box23860_21_gram28_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_21_gram38_run0 := by decide +kernel

theorem box23860_21_gram38_run : box23860_21_gram28_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_21_gram38_run0 :=
  box23860_21_gram38_run0_eq

def box23860_21_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram38_run0 0 0 0 5 (197609677516302) false).map Grid.toRows)
def box23860_21_gram38_left : Option (Grid 12) := box23860_21_gram38_leftRows.map Grid.ofRows
theorem box23860_21_gram38_left_eq : splitChild? row23860Orientation.signs box23860_21_gram38_run0 0 0 0 5 (197609677516302) false = box23860_21_gram38_left := by decide +kernel

def box23860_21_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram38_run0 0 0 0 5 (197609677516302) true).map Grid.toRows)
def box23860_21_gram38_right : Option (Grid 12) := box23860_21_gram38_rightRows.map Grid.ofRows
theorem box23860_21_gram38_right_eq : splitChild? row23860Orientation.signs box23860_21_gram38_run0 0 0 0 5 (197609677516302) true = box23860_21_gram38_right := by decide +kernel

def box23860_21_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_21_gram53_run0 : Option (Grid 12) := box23860_21_gram53_run0Rows.map Grid.ofRows
theorem box23860_21_gram53_run0_eq : (box23860_21_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_21_gram53_run0 := by decide +kernel

theorem box23860_21_gram53_run : box23860_21_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_21_gram53_run0 :=
  box23860_21_gram53_run0_eq

def box23860_21_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram53_run0 0 0 0 5 (187367676917831) false).map Grid.toRows)
def box23860_21_gram53_left : Option (Grid 12) := box23860_21_gram53_leftRows.map Grid.ofRows
theorem box23860_21_gram53_left_eq : splitChild? row23860Orientation.signs box23860_21_gram53_run0 0 0 0 5 (187367676917831) false = box23860_21_gram53_left := by decide +kernel

def box23860_21_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram53_run0 0 0 0 5 (187367676917831) true).map Grid.toRows)
def box23860_21_gram53_right : Option (Grid 12) := box23860_21_gram53_rightRows.map Grid.ofRows
theorem box23860_21_gram53_right_eq : splitChild? row23860Orientation.signs box23860_21_gram53_run0 0 0 0 5 (187367676917831) true = box23860_21_gram53_right := by decide +kernel

theorem box23860_21_gram67_run : box23860_21_gram53_right.bind (run row23860Orientation.signs 0 0x0) = box23860_21_gram53_right :=
  run_from_zero row23860Orientation.signs 0 box23860_21_gram53_right

def box23860_21_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram53_right 0 0 1 11 (103402865921164) false).map Grid.toRows)
def box23860_21_gram67_left : Option (Grid 12) := box23860_21_gram67_leftRows.map Grid.ofRows
theorem box23860_21_gram67_left_eq : splitChild? row23860Orientation.signs box23860_21_gram53_right 0 0 1 11 (103402865921164) false = box23860_21_gram67_left := by decide +kernel

def box23860_21_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram53_right 0 0 1 11 (103402865921164) true).map Grid.toRows)
def box23860_21_gram67_right : Option (Grid 12) := box23860_21_gram67_rightRows.map Grid.ofRows
theorem box23860_21_gram67_right_eq : splitChild? row23860Orientation.signs box23860_21_gram53_right 0 0 1 11 (103402865921164) true = box23860_21_gram67_right := by decide +kernel

def box23860_21_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram0_right.bind (run row23860Orientation.signs 17 0x32102153213032102153502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_21_gram86_run0 : Option (Grid 12) := box23860_21_gram86_run0Rows.map Grid.ofRows
theorem box23860_21_gram86_run0_eq : (box23860_21_gram0_right.bind (run row23860Orientation.signs 17 0x32102153213032102153502121303210215321303210215321303210215321303210)) = box23860_21_gram86_run0 := by decide +kernel

theorem box23860_21_gram86_run : box23860_21_gram0_right.bind (run row23860Orientation.signs 17 0x32102153213032102153502121303210215321303210215321303210215321303210) = box23860_21_gram86_run0 :=
  box23860_21_gram86_run0_eq

def box23860_21_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram86_run0 0 0 1 11 (159440197156024) false).map Grid.toRows)
def box23860_21_gram86_left : Option (Grid 12) := box23860_21_gram86_leftRows.map Grid.ofRows
theorem box23860_21_gram86_left_eq : splitChild? row23860Orientation.signs box23860_21_gram86_run0 0 0 1 11 (159440197156024) false = box23860_21_gram86_left := by decide +kernel

def box23860_21_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram86_run0 0 0 1 11 (159440197156024) true).map Grid.toRows)
def box23860_21_gram86_right : Option (Grid 12) := box23860_21_gram86_rightRows.map Grid.ofRows
theorem box23860_21_gram86_right_eq : splitChild? row23860Orientation.signs box23860_21_gram86_run0 0 0 1 11 (159440197156024) true = box23860_21_gram86_right := by decide +kernel

theorem box23860_21_gram87_run : box23860_21_gram86_left.bind (run row23860Orientation.signs 0 0x0) = box23860_21_gram86_left :=
  run_from_zero row23860Orientation.signs 0 box23860_21_gram86_left

def box23860_21_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram86_left 0 0 0 5 (166883675720888) false).map Grid.toRows)
def box23860_21_gram87_left : Option (Grid 12) := box23860_21_gram87_leftRows.map Grid.ofRows
theorem box23860_21_gram87_left_eq : splitChild? row23860Orientation.signs box23860_21_gram86_left 0 0 0 5 (166883675720888) false = box23860_21_gram87_left := by decide +kernel

def box23860_21_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram86_left 0 0 0 5 (166883675720888) true).map Grid.toRows)
def box23860_21_gram87_right : Option (Grid 12) := box23860_21_gram87_rightRows.map Grid.ofRows
theorem box23860_21_gram87_right_eq : splitChild? row23860Orientation.signs box23860_21_gram86_left 0 0 0 5 (166883675720888) true = box23860_21_gram87_right := by decide +kernel

theorem box23860_21_gram89_run : box23860_21_gram87_right.bind (run row23860Orientation.signs 0 0x0) = box23860_21_gram87_right :=
  run_from_zero row23860Orientation.signs 0 box23860_21_gram87_right

def box23860_21_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram87_right 0 0 1 11 (137025264662080) false).map Grid.toRows)
def box23860_21_gram89_left : Option (Grid 12) := box23860_21_gram89_leftRows.map Grid.ofRows
theorem box23860_21_gram89_left_eq : splitChild? row23860Orientation.signs box23860_21_gram87_right 0 0 1 11 (137025264662080) false = box23860_21_gram89_left := by decide +kernel

def box23860_21_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram87_right 0 0 1 11 (137025264662080) true).map Grid.toRows)
def box23860_21_gram89_right : Option (Grid 12) := box23860_21_gram89_rightRows.map Grid.ofRows
theorem box23860_21_gram89_right_eq : splitChild? row23860Orientation.signs box23860_21_gram87_right 0 0 1 11 (137025264662080) true = box23860_21_gram89_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
