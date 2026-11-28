module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_23_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (208036396068240, 208221114021707)))).map Grid.toRows)
def box23860_23_start : Option (Grid 12) := box23860_23_startRows.map Grid.ofRows
theorem box23860_23_start_eq : (some (angleStart row23860Pattern row23860Cuts (208036396068240, 208221114021707))) = box23860_23_start := by decide +kernel

def box23860_23_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_start.bind (run row23860Orientation.signs 5 0x21532130321021532130))).map Grid.toRows)
def box23860_23_gram0_run0 : Option (Grid 12) := box23860_23_gram0_run0Rows.map Grid.ofRows
theorem box23860_23_gram0_run0_eq : (box23860_23_start.bind (run row23860Orientation.signs 5 0x21532130321021532130)) = box23860_23_gram0_run0 := by decide +kernel

theorem box23860_23_gram0_run : box23860_23_start.bind (run row23860Orientation.signs 5 0x21532130321021532130) = box23860_23_gram0_run0 :=
  box23860_23_gram0_run0_eq

def box23860_23_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram0_run0 0 0 1 11 (114693406501548) false).map Grid.toRows)
def box23860_23_gram0_left : Option (Grid 12) := box23860_23_gram0_leftRows.map Grid.ofRows
theorem box23860_23_gram0_left_eq : splitChild? row23860Orientation.signs box23860_23_gram0_run0 0 0 1 11 (114693406501548) false = box23860_23_gram0_left := by decide +kernel

def box23860_23_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram0_run0 0 0 1 11 (114693406501548) true).map Grid.toRows)
def box23860_23_gram0_right : Option (Grid 12) := box23860_23_gram0_rightRows.map Grid.ofRows
theorem box23860_23_gram0_right_eq : splitChild? row23860Orientation.signs box23860_23_gram0_run0 0 0 1 11 (114693406501548) true = box23860_23_gram0_right := by decide +kernel

def box23860_23_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram0_left.bind (run row23860Orientation.signs 13 0x5021213032102153213032102153213032102153321021303210))).map Grid.toRows)
def box23860_23_gram1_run0 : Option (Grid 12) := box23860_23_gram1_run0Rows.map Grid.ofRows
theorem box23860_23_gram1_run0_eq : (box23860_23_gram0_left.bind (run row23860Orientation.signs 13 0x5021213032102153213032102153213032102153321021303210)) = box23860_23_gram1_run0 := by decide +kernel

theorem box23860_23_gram1_run : box23860_23_gram0_left.bind (run row23860Orientation.signs 13 0x5021213032102153213032102153213032102153321021303210) = box23860_23_gram1_run0 :=
  box23860_23_gram1_run0_eq

def box23860_23_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram1_run0 0 0 1 11 (70367615002005) false).map Grid.toRows)
def box23860_23_gram1_left : Option (Grid 12) := box23860_23_gram1_leftRows.map Grid.ofRows
theorem box23860_23_gram1_left_eq : splitChild? row23860Orientation.signs box23860_23_gram1_run0 0 0 1 11 (70367615002005) false = box23860_23_gram1_left := by decide +kernel

def box23860_23_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram1_run0 0 0 1 11 (70367615002005) true).map Grid.toRows)
def box23860_23_gram1_right : Option (Grid 12) := box23860_23_gram1_rightRows.map Grid.ofRows
theorem box23860_23_gram1_right_eq : splitChild? row23860Orientation.signs box23860_23_gram1_run0 0 0 1 11 (70367615002005) true = box23860_23_gram1_right := by decide +kernel

theorem box23860_23_gram3_run : box23860_23_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_23_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_23_gram1_right

def box23860_23_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram1_right 0 0 0 5 (167284980761421) false).map Grid.toRows)
def box23860_23_gram3_left : Option (Grid 12) := box23860_23_gram3_leftRows.map Grid.ofRows
theorem box23860_23_gram3_left_eq : splitChild? row23860Orientation.signs box23860_23_gram1_right 0 0 0 5 (167284980761421) false = box23860_23_gram3_left := by decide +kernel

def box23860_23_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram1_right 0 0 0 5 (167284980761421) true).map Grid.toRows)
def box23860_23_gram3_right : Option (Grid 12) := box23860_23_gram3_rightRows.map Grid.ofRows
theorem box23860_23_gram3_right_eq : splitChild? row23860Orientation.signs box23860_23_gram1_right 0 0 0 5 (167284980761421) true = box23860_23_gram3_right := by decide +kernel

theorem box23860_23_gram5_run : box23860_23_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_23_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_23_gram3_right

def box23860_23_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram3_right 0 0 1 11 (92530510751776) false).map Grid.toRows)
def box23860_23_gram5_left : Option (Grid 12) := box23860_23_gram5_leftRows.map Grid.ofRows
theorem box23860_23_gram5_left_eq : splitChild? row23860Orientation.signs box23860_23_gram3_right 0 0 1 11 (92530510751776) false = box23860_23_gram5_left := by decide +kernel

def box23860_23_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram3_right 0 0 1 11 (92530510751776) true).map Grid.toRows)
def box23860_23_gram5_right : Option (Grid 12) := box23860_23_gram5_rightRows.map Grid.ofRows
theorem box23860_23_gram5_right_eq : splitChild? row23860Orientation.signs box23860_23_gram3_right 0 0 1 11 (92530510751776) true = box23860_23_gram5_right := by decide +kernel

def box23860_23_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_23_gram6_run0 : Option (Grid 12) := box23860_23_gram6_run0Rows.map Grid.ofRows
theorem box23860_23_gram6_run0_eq : (box23860_23_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_23_gram6_run0 := by decide +kernel

theorem box23860_23_gram6_run : box23860_23_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_23_gram6_run0 :=
  box23860_23_gram6_run0_eq

def box23860_23_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram6_run0 0 0 0 5 (187753047391564) false).map Grid.toRows)
def box23860_23_gram6_left : Option (Grid 12) := box23860_23_gram6_leftRows.map Grid.ofRows
theorem box23860_23_gram6_left_eq : splitChild? row23860Orientation.signs box23860_23_gram6_run0 0 0 0 5 (187753047391564) false = box23860_23_gram6_left := by decide +kernel

def box23860_23_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram6_run0 0 0 0 5 (187753047391564) true).map Grid.toRows)
def box23860_23_gram6_right : Option (Grid 12) := box23860_23_gram6_rightRows.map Grid.ofRows
theorem box23860_23_gram6_right_eq : splitChild? row23860Orientation.signs box23860_23_gram6_run0 0 0 0 5 (187753047391564) true = box23860_23_gram6_right := by decide +kernel

theorem box23860_23_gram7_run : box23860_23_gram6_left.bind (run row23860Orientation.signs 0 0x0) = box23860_23_gram6_left :=
  run_from_zero row23860Orientation.signs 0 box23860_23_gram6_left

def box23860_23_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram6_left 0 0 1 11 (81449062876890) false).map Grid.toRows)
def box23860_23_gram7_left : Option (Grid 12) := box23860_23_gram7_leftRows.map Grid.ofRows
theorem box23860_23_gram7_left_eq : splitChild? row23860Orientation.signs box23860_23_gram6_left 0 0 1 11 (81449062876890) false = box23860_23_gram7_left := by decide +kernel

def box23860_23_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram6_left 0 0 1 11 (81449062876890) true).map Grid.toRows)
def box23860_23_gram7_right : Option (Grid 12) := box23860_23_gram7_rightRows.map Grid.ofRows
theorem box23860_23_gram7_right_eq : splitChild? row23860Orientation.signs box23860_23_gram6_left 0 0 1 11 (81449062876890) true = box23860_23_gram7_right := by decide +kernel

theorem box23860_23_gram32_run : box23860_23_gram6_right.bind (run row23860Orientation.signs 0 0x0) = box23860_23_gram6_right :=
  run_from_zero row23860Orientation.signs 0 box23860_23_gram6_right

def box23860_23_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram6_right 0 0 1 11 (81449062876890) false).map Grid.toRows)
def box23860_23_gram32_left : Option (Grid 12) := box23860_23_gram32_leftRows.map Grid.ofRows
theorem box23860_23_gram32_left_eq : splitChild? row23860Orientation.signs box23860_23_gram6_right 0 0 1 11 (81449062876890) false = box23860_23_gram32_left := by decide +kernel

def box23860_23_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram6_right 0 0 1 11 (81449062876890) true).map Grid.toRows)
def box23860_23_gram32_right : Option (Grid 12) := box23860_23_gram32_rightRows.map Grid.ofRows
theorem box23860_23_gram32_right_eq : splitChild? row23860Orientation.signs box23860_23_gram6_right 0 0 1 11 (81449062876890) true = box23860_23_gram32_right := by decide +kernel

def box23860_23_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram32_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_23_gram44_run0 : Option (Grid 12) := box23860_23_gram44_run0Rows.map Grid.ofRows
theorem box23860_23_gram44_run0_eq : (box23860_23_gram32_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_23_gram44_run0 := by decide +kernel

theorem box23860_23_gram44_run : box23860_23_gram32_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_23_gram44_run0 :=
  box23860_23_gram44_run0_eq

def box23860_23_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram44_run0 0 0 0 5 (197987080706635) false).map Grid.toRows)
def box23860_23_gram44_left : Option (Grid 12) := box23860_23_gram44_leftRows.map Grid.ofRows
theorem box23860_23_gram44_left_eq : splitChild? row23860Orientation.signs box23860_23_gram44_run0 0 0 0 5 (197987080706635) false = box23860_23_gram44_left := by decide +kernel

def box23860_23_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram44_run0 0 0 0 5 (197987080706635) true).map Grid.toRows)
def box23860_23_gram44_right : Option (Grid 12) := box23860_23_gram44_rightRows.map Grid.ofRows
theorem box23860_23_gram44_right_eq : splitChild? row23860Orientation.signs box23860_23_gram44_run0 0 0 0 5 (197987080706635) true = box23860_23_gram44_right := by decide +kernel

def box23860_23_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_23_gram59_run0 : Option (Grid 12) := box23860_23_gram59_run0Rows.map Grid.ofRows
theorem box23860_23_gram59_run0_eq : (box23860_23_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_23_gram59_run0 := by decide +kernel

theorem box23860_23_gram59_run : box23860_23_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_23_gram59_run0 :=
  box23860_23_gram59_run0_eq

def box23860_23_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram59_run0 0 0 0 5 (187753047391564) false).map Grid.toRows)
def box23860_23_gram59_left : Option (Grid 12) := box23860_23_gram59_leftRows.map Grid.ofRows
theorem box23860_23_gram59_left_eq : splitChild? row23860Orientation.signs box23860_23_gram59_run0 0 0 0 5 (187753047391564) false = box23860_23_gram59_left := by decide +kernel

def box23860_23_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram59_run0 0 0 0 5 (187753047391564) true).map Grid.toRows)
def box23860_23_gram59_right : Option (Grid 12) := box23860_23_gram59_rightRows.map Grid.ofRows
theorem box23860_23_gram59_right_eq : splitChild? row23860Orientation.signs box23860_23_gram59_run0 0 0 0 5 (187753047391564) true = box23860_23_gram59_right := by decide +kernel

theorem box23860_23_gram75_run : box23860_23_gram59_right.bind (run row23860Orientation.signs 0 0x0) = box23860_23_gram59_right :=
  run_from_zero row23860Orientation.signs 0 box23860_23_gram59_right

def box23860_23_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram59_right 0 0 1 11 (103611958626662) false).map Grid.toRows)
def box23860_23_gram75_left : Option (Grid 12) := box23860_23_gram75_leftRows.map Grid.ofRows
theorem box23860_23_gram75_left_eq : splitChild? row23860Orientation.signs box23860_23_gram59_right 0 0 1 11 (103611958626662) false = box23860_23_gram75_left := by decide +kernel

def box23860_23_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram59_right 0 0 1 11 (103611958626662) true).map Grid.toRows)
def box23860_23_gram75_right : Option (Grid 12) := box23860_23_gram75_rightRows.map Grid.ofRows
theorem box23860_23_gram75_right_eq : splitChild? row23860Orientation.signs box23860_23_gram59_right 0 0 1 11 (103611958626662) true = box23860_23_gram75_right := by decide +kernel

def box23860_23_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram75_left.bind (run row23860Orientation.signs 3 0x845161b554b1))).map Grid.toRows)
def box23860_23_gram76_run0 : Option (Grid 12) := box23860_23_gram76_run0Rows.map Grid.ofRows
theorem box23860_23_gram76_run0_eq : (box23860_23_gram75_left.bind (run row23860Orientation.signs 3 0x845161b554b1)) = box23860_23_gram76_run0 := by decide +kernel

theorem box23860_23_gram76_run : box23860_23_gram75_left.bind (run row23860Orientation.signs 3 0x845161b554b1) = box23860_23_gram76_run0 :=
  box23860_23_gram76_run0_eq

def box23860_23_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram76_run0 0 0 0 5 (197987080706635) false).map Grid.toRows)
def box23860_23_gram76_left : Option (Grid 12) := box23860_23_gram76_leftRows.map Grid.ofRows
theorem box23860_23_gram76_left_eq : splitChild? row23860Orientation.signs box23860_23_gram76_run0 0 0 0 5 (197987080706635) false = box23860_23_gram76_left := by decide +kernel

def box23860_23_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram76_run0 0 0 0 5 (197987080706635) true).map Grid.toRows)
def box23860_23_gram76_right : Option (Grid 12) := box23860_23_gram76_rightRows.map Grid.ofRows
theorem box23860_23_gram76_right_eq : splitChild? row23860Orientation.signs box23860_23_gram76_run0 0 0 0 5 (197987080706635) true = box23860_23_gram76_right := by decide +kernel

def box23860_23_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram0_right.bind (run row23860Orientation.signs 17 0x32102153502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_23_gram100_run0 : Option (Grid 12) := box23860_23_gram100_run0Rows.map Grid.ofRows
theorem box23860_23_gram100_run0_eq : (box23860_23_gram0_right.bind (run row23860Orientation.signs 17 0x32102153502121303210215321303210215321303210215321303210215321303210)) = box23860_23_gram100_run0 := by decide +kernel

theorem box23860_23_gram100_run : box23860_23_gram0_right.bind (run row23860Orientation.signs 17 0x32102153502121303210215321303210215321303210215321303210215321303210) = box23860_23_gram100_run0 :=
  box23860_23_gram100_run0_eq

def box23860_23_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram100_run0 0 0 1 11 (159019198001091) false).map Grid.toRows)
def box23860_23_gram100_left : Option (Grid 12) := box23860_23_gram100_leftRows.map Grid.ofRows
theorem box23860_23_gram100_left_eq : splitChild? row23860Orientation.signs box23860_23_gram100_run0 0 0 1 11 (159019198001091) false = box23860_23_gram100_left := by decide +kernel

def box23860_23_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram100_run0 0 0 1 11 (159019198001091) true).map Grid.toRows)
def box23860_23_gram100_right : Option (Grid 12) := box23860_23_gram100_rightRows.map Grid.ofRows
theorem box23860_23_gram100_right_eq : splitChild? row23860Orientation.signs box23860_23_gram100_run0 0 0 1 11 (159019198001091) true = box23860_23_gram100_right := by decide +kernel

theorem box23860_23_gram101_run : box23860_23_gram100_left.bind (run row23860Orientation.signs 0 0x0) = box23860_23_gram100_left :=
  run_from_zero row23860Orientation.signs 0 box23860_23_gram100_left

def box23860_23_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram100_left 0 0 0 5 (167284980761421) false).map Grid.toRows)
def box23860_23_gram101_left : Option (Grid 12) := box23860_23_gram101_leftRows.map Grid.ofRows
theorem box23860_23_gram101_left_eq : splitChild? row23860Orientation.signs box23860_23_gram100_left 0 0 0 5 (167284980761421) false = box23860_23_gram101_left := by decide +kernel

def box23860_23_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram100_left 0 0 0 5 (167284980761421) true).map Grid.toRows)
def box23860_23_gram101_right : Option (Grid 12) := box23860_23_gram101_rightRows.map Grid.ofRows
theorem box23860_23_gram101_right_eq : splitChild? row23860Orientation.signs box23860_23_gram100_left 0 0 0 5 (167284980761421) true = box23860_23_gram101_right := by decide +kernel

theorem box23860_23_gram103_run : box23860_23_gram101_right.bind (run row23860Orientation.signs 0 0x0) = box23860_23_gram101_right :=
  run_from_zero row23860Orientation.signs 0 box23860_23_gram101_right

def box23860_23_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram101_right 0 0 1 11 (136856302251319) false).map Grid.toRows)
def box23860_23_gram103_left : Option (Grid 12) := box23860_23_gram103_leftRows.map Grid.ofRows
theorem box23860_23_gram103_left_eq : splitChild? row23860Orientation.signs box23860_23_gram101_right 0 0 1 11 (136856302251319) false = box23860_23_gram103_left := by decide +kernel

def box23860_23_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram101_right 0 0 1 11 (136856302251319) true).map Grid.toRows)
def box23860_23_gram103_right : Option (Grid 12) := box23860_23_gram103_rightRows.map Grid.ofRows
theorem box23860_23_gram103_right_eq : splitChild? row23860Orientation.signs box23860_23_gram101_right 0 0 1 11 (136856302251319) true = box23860_23_gram103_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
