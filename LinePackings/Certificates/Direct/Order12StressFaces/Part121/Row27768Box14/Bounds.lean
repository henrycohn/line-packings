module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27768 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27768_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27768Pattern row27768Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27768_14_start : Option (Grid 12) := box27768_14_startRows.map Grid.ofRows
theorem box27768_14_start_eq : (some (angleStart row27768Pattern row27768Cuts (208959985835573, 209329421742506))) = box27768_14_start := by decide +kernel

def box27768_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_start.bind (run row27768Orientation.signs 7 0x21303210b264926475a121303210))).map Grid.toRows)
def box27768_14_gram0_run0 : Option (Grid 12) := box27768_14_gram0_run0Rows.map Grid.ofRows
theorem box27768_14_gram0_run0_eq : (box27768_14_start.bind (run row27768Orientation.signs 7 0x21303210b264926475a121303210)) = box27768_14_gram0_run0 := by decide +kernel

theorem box27768_14_gram0_run : box27768_14_start.bind (run row27768Orientation.signs 7 0x21303210b264926475a121303210) = box27768_14_gram0_run0 :=
  box27768_14_gram0_run0_eq

def box27768_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram0_run0 0 0 0 5 (121023470286590) false).map Grid.toRows)
def box27768_14_gram0_left : Option (Grid 12) := box27768_14_gram0_leftRows.map Grid.ofRows
theorem box27768_14_gram0_left_eq : splitChild? row27768Orientation.signs box27768_14_gram0_run0 0 0 0 5 (121023470286590) false = box27768_14_gram0_left := by decide +kernel

def box27768_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram0_run0 0 0 0 5 (121023470286590) true).map Grid.toRows)
def box27768_14_gram0_right : Option (Grid 12) := box27768_14_gram0_rightRows.map Grid.ofRows
theorem box27768_14_gram0_right_eq : splitChild? row27768Orientation.signs box27768_14_gram0_run0 0 0 0 5 (121023470286590) true = box27768_14_gram0_right := by decide +kernel

theorem box27768_14_gram1_run : box27768_14_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_14_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_14_gram0_left

def box27768_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram0_left 0 0 1 2 (92434832834617) false).map Grid.toRows)
def box27768_14_gram1_left : Option (Grid 12) := box27768_14_gram1_leftRows.map Grid.ofRows
theorem box27768_14_gram1_left_eq : splitChild? row27768Orientation.signs box27768_14_gram0_left 0 0 1 2 (92434832834617) false = box27768_14_gram1_left := by decide +kernel

def box27768_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram0_left 0 0 1 2 (92434832834617) true).map Grid.toRows)
def box27768_14_gram1_right : Option (Grid 12) := box27768_14_gram1_rightRows.map Grid.ofRows
theorem box27768_14_gram1_right_eq : splitChild? row27768Orientation.signs box27768_14_gram0_left 0 0 1 2 (92434832834617) true = box27768_14_gram1_right := by decide +kernel

theorem box27768_14_gram2_run : box27768_14_gram1_left.bind (run row27768Orientation.signs 0 0x0) = box27768_14_gram1_left :=
  run_from_zero row27768Orientation.signs 0 box27768_14_gram1_left

def box27768_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram1_left 0 0 0 5 (76870494558632) false).map Grid.toRows)
def box27768_14_gram2_left : Option (Grid 12) := box27768_14_gram2_leftRows.map Grid.ofRows
theorem box27768_14_gram2_left_eq : splitChild? row27768Orientation.signs box27768_14_gram1_left 0 0 0 5 (76870494558632) false = box27768_14_gram2_left := by decide +kernel

def box27768_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram1_left 0 0 0 5 (76870494558632) true).map Grid.toRows)
def box27768_14_gram2_right : Option (Grid 12) := box27768_14_gram2_rightRows.map Grid.ofRows
theorem box27768_14_gram2_right_eq : splitChild? row27768Orientation.signs box27768_14_gram1_left 0 0 0 5 (76870494558632) true = box27768_14_gram2_right := by decide +kernel

theorem box27768_14_gram10_run : box27768_14_gram2_right.bind (run row27768Orientation.signs 0 0x0) = box27768_14_gram2_right :=
  run_from_zero row27768Orientation.signs 0 box27768_14_gram2_right

def box27768_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram2_right 0 0 1 2 (60606597546663) false).map Grid.toRows)
def box27768_14_gram10_left : Option (Grid 12) := box27768_14_gram10_leftRows.map Grid.ofRows
theorem box27768_14_gram10_left_eq : splitChild? row27768Orientation.signs box27768_14_gram2_right 0 0 1 2 (60606597546663) false = box27768_14_gram10_left := by decide +kernel

def box27768_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram2_right 0 0 1 2 (60606597546663) true).map Grid.toRows)
def box27768_14_gram10_right : Option (Grid 12) := box27768_14_gram10_rightRows.map Grid.ofRows
theorem box27768_14_gram10_right_eq : splitChild? row27768Orientation.signs box27768_14_gram2_right 0 0 1 2 (60606597546663) true = box27768_14_gram10_right := by decide +kernel

def box27768_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram10_right.bind (run row27768Orientation.signs 1 0x3210))).map Grid.toRows)
def box27768_14_gram24_run0 : Option (Grid 12) := box27768_14_gram24_run0Rows.map Grid.ofRows
theorem box27768_14_gram24_run0_eq : (box27768_14_gram10_right.bind (run row27768Orientation.signs 1 0x3210)) = box27768_14_gram24_run0 := by decide +kernel

theorem box27768_14_gram24_run : box27768_14_gram10_right.bind (run row27768Orientation.signs 1 0x3210) = box27768_14_gram24_run0 :=
  box27768_14_gram24_run0_eq

def box27768_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram24_run0 0 0 0 5 (98946982422611) false).map Grid.toRows)
def box27768_14_gram24_left : Option (Grid 12) := box27768_14_gram24_leftRows.map Grid.ofRows
theorem box27768_14_gram24_left_eq : splitChild? row27768Orientation.signs box27768_14_gram24_run0 0 0 0 5 (98946982422611) false = box27768_14_gram24_left := by decide +kernel

def box27768_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram24_run0 0 0 0 5 (98946982422611) true).map Grid.toRows)
def box27768_14_gram24_right : Option (Grid 12) := box27768_14_gram24_rightRows.map Grid.ofRows
theorem box27768_14_gram24_right_eq : splitChild? row27768Orientation.signs box27768_14_gram24_run0 0 0 0 5 (98946982422611) true = box27768_14_gram24_right := by decide +kernel

def box27768_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram1_right.bind (run row27768Orientation.signs 16 0x213032108231a321732121303210502121303210213032102130321021303210))).map Grid.toRows)
def box27768_14_gram53_run0 : Option (Grid 12) := box27768_14_gram53_run0Rows.map Grid.ofRows
theorem box27768_14_gram53_run0_eq : (box27768_14_gram1_right.bind (run row27768Orientation.signs 16 0x213032108231a321732121303210502121303210213032102130321021303210)) = box27768_14_gram53_run0 := by decide +kernel

theorem box27768_14_gram53_run : box27768_14_gram1_right.bind (run row27768Orientation.signs 16 0x213032108231a321732121303210502121303210213032102130321021303210) = box27768_14_gram53_run0 :=
  box27768_14_gram53_run0_eq

def box27768_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram53_run0 0 0 0 5 (78681035791122) false).map Grid.toRows)
def box27768_14_gram53_left : Option (Grid 12) := box27768_14_gram53_leftRows.map Grid.ofRows
theorem box27768_14_gram53_left_eq : splitChild? row27768Orientation.signs box27768_14_gram53_run0 0 0 0 5 (78681035791122) false = box27768_14_gram53_left := by decide +kernel

def box27768_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram53_run0 0 0 0 5 (78681035791122) true).map Grid.toRows)
def box27768_14_gram53_right : Option (Grid 12) := box27768_14_gram53_rightRows.map Grid.ofRows
theorem box27768_14_gram53_right_eq : splitChild? row27768Orientation.signs box27768_14_gram53_run0 0 0 0 5 (78681035791122) true = box27768_14_gram53_right := by decide +kernel

theorem box27768_14_gram68_run : box27768_14_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_14_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_14_gram0_right

def box27768_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram0_right 0 0 1 2 (92434832834617) false).map Grid.toRows)
def box27768_14_gram68_left : Option (Grid 12) := box27768_14_gram68_leftRows.map Grid.ofRows
theorem box27768_14_gram68_left_eq : splitChild? row27768Orientation.signs box27768_14_gram0_right 0 0 1 2 (92434832834617) false = box27768_14_gram68_left := by decide +kernel

def box27768_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram0_right 0 0 1 2 (92434832834617) true).map Grid.toRows)
def box27768_14_gram68_right : Option (Grid 12) := box27768_14_gram68_rightRows.map Grid.ofRows
theorem box27768_14_gram68_right_eq : splitChild? row27768Orientation.signs box27768_14_gram0_right 0 0 1 2 (92434832834617) true = box27768_14_gram68_right := by decide +kernel

theorem box27768_14_gram69_run : box27768_14_gram68_left.bind (run row27768Orientation.signs 0 0x0) = box27768_14_gram68_left :=
  run_from_zero row27768Orientation.signs 0 box27768_14_gram68_left

def box27768_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram68_left 0 0 0 5 (165176446014548) false).map Grid.toRows)
def box27768_14_gram69_left : Option (Grid 12) := box27768_14_gram69_leftRows.map Grid.ofRows
theorem box27768_14_gram69_left_eq : splitChild? row27768Orientation.signs box27768_14_gram68_left 0 0 0 5 (165176446014548) false = box27768_14_gram69_left := by decide +kernel

def box27768_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram68_left 0 0 0 5 (165176446014548) true).map Grid.toRows)
def box27768_14_gram69_right : Option (Grid 12) := box27768_14_gram69_rightRows.map Grid.ofRows
theorem box27768_14_gram69_right_eq : splitChild? row27768Orientation.signs box27768_14_gram68_left 0 0 0 5 (165176446014548) true = box27768_14_gram69_right := by decide +kernel

def box27768_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram69_left.bind (run row27768Orientation.signs 2 0x43904051))).map Grid.toRows)
def box27768_14_gram70_run0 : Option (Grid 12) := box27768_14_gram70_run0Rows.map Grid.ofRows
theorem box27768_14_gram70_run0_eq : (box27768_14_gram69_left.bind (run row27768Orientation.signs 2 0x43904051)) = box27768_14_gram70_run0 := by decide +kernel

theorem box27768_14_gram70_run : box27768_14_gram69_left.bind (run row27768Orientation.signs 2 0x43904051) = box27768_14_gram70_run0 :=
  box27768_14_gram70_run0_eq

def box27768_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram70_run0 0 0 1 2 (60606597546663) false).map Grid.toRows)
def box27768_14_gram70_left : Option (Grid 12) := box27768_14_gram70_leftRows.map Grid.ofRows
theorem box27768_14_gram70_left_eq : splitChild? row27768Orientation.signs box27768_14_gram70_run0 0 0 1 2 (60606597546663) false = box27768_14_gram70_left := by decide +kernel

def box27768_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram70_run0 0 0 1 2 (60606597546663) true).map Grid.toRows)
def box27768_14_gram70_right : Option (Grid 12) := box27768_14_gram70_rightRows.map Grid.ofRows
theorem box27768_14_gram70_right_eq : splitChild? row27768Orientation.signs box27768_14_gram70_run0 0 0 1 2 (60606597546663) true = box27768_14_gram70_right := by decide +kernel

def box27768_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram70_left.bind (run row27768Orientation.signs 1 0xa271))).map Grid.toRows)
def box27768_14_gram71_run0 : Option (Grid 12) := box27768_14_gram71_run0Rows.map Grid.ofRows
theorem box27768_14_gram71_run0_eq : (box27768_14_gram70_left.bind (run row27768Orientation.signs 1 0xa271)) = box27768_14_gram71_run0 := by decide +kernel

theorem box27768_14_gram71_run : box27768_14_gram70_left.bind (run row27768Orientation.signs 1 0xa271) = box27768_14_gram71_run0 :=
  box27768_14_gram71_run0_eq

def box27768_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram71_run0 0 0 0 5 (143099958150569) false).map Grid.toRows)
def box27768_14_gram71_left : Option (Grid 12) := box27768_14_gram71_leftRows.map Grid.ofRows
theorem box27768_14_gram71_left_eq : splitChild? row27768Orientation.signs box27768_14_gram71_run0 0 0 0 5 (143099958150569) false = box27768_14_gram71_left := by decide +kernel

def box27768_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram71_run0 0 0 0 5 (143099958150569) true).map Grid.toRows)
def box27768_14_gram71_right : Option (Grid 12) := box27768_14_gram71_rightRows.map Grid.ofRows
theorem box27768_14_gram71_right_eq : splitChild? row27768Orientation.signs box27768_14_gram71_run0 0 0 0 5 (143099958150569) true = box27768_14_gram71_right := by decide +kernel

def box27768_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram71_left.bind (run row27768Orientation.signs 4 0x73a27642a3213250))).map Grid.toRows)
def box27768_14_gram72_run0 : Option (Grid 12) := box27768_14_gram72_run0Rows.map Grid.ofRows
theorem box27768_14_gram72_run0_eq : (box27768_14_gram71_left.bind (run row27768Orientation.signs 4 0x73a27642a3213250)) = box27768_14_gram72_run0 := by decide +kernel

theorem box27768_14_gram72_run : box27768_14_gram71_left.bind (run row27768Orientation.signs 4 0x73a27642a3213250) = box27768_14_gram72_run0 :=
  box27768_14_gram72_run0_eq

def box27768_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram72_run0 0 0 1 2 (44692479902686) false).map Grid.toRows)
def box27768_14_gram72_left : Option (Grid 12) := box27768_14_gram72_leftRows.map Grid.ofRows
theorem box27768_14_gram72_left_eq : splitChild? row27768Orientation.signs box27768_14_gram72_run0 0 0 1 2 (44692479902686) false = box27768_14_gram72_left := by decide +kernel

def box27768_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram72_run0 0 0 1 2 (44692479902686) true).map Grid.toRows)
def box27768_14_gram72_right : Option (Grid 12) := box27768_14_gram72_rightRows.map Grid.ofRows
theorem box27768_14_gram72_right_eq : splitChild? row27768Orientation.signs box27768_14_gram72_run0 0 0 1 2 (44692479902686) true = box27768_14_gram72_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
