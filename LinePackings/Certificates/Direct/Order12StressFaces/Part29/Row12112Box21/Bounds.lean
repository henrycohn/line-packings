module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_21_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (207666960161307, 207851678114774)))).map Grid.toRows)
def box12112_21_start : Option (Grid 12) := box12112_21_startRows.map Grid.ofRows
theorem box12112_21_start_eq : (some (angleStart row12112Pattern row12112Cuts (207666960161307, 207851678114774))) = box12112_21_start := by decide +kernel

def box12112_21_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_21_gram0_run0 : Option (Grid 12) := box12112_21_gram0_run0Rows.map Grid.ofRows
theorem box12112_21_gram0_run0_eq : (box12112_21_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_21_gram0_run0 := by decide +kernel

theorem box12112_21_gram0_run : box12112_21_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_21_gram0_run0 :=
  box12112_21_gram0_run0_eq

def box12112_21_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram0_run0 0 0 3 6 (18004473245913) false).map Grid.toRows)
def box12112_21_gram0_left : Option (Grid 12) := box12112_21_gram0_leftRows.map Grid.ofRows
theorem box12112_21_gram0_left_eq : splitChild? row12112Orientation.signs box12112_21_gram0_run0 0 0 3 6 (18004473245913) false = box12112_21_gram0_left := by decide +kernel

def box12112_21_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram0_run0 0 0 3 6 (18004473245913) true).map Grid.toRows)
def box12112_21_gram0_right : Option (Grid 12) := box12112_21_gram0_rightRows.map Grid.ofRows
theorem box12112_21_gram0_right_eq : splitChild? row12112Orientation.signs box12112_21_gram0_run0 0 0 3 6 (18004473245913) true = box12112_21_gram0_right := by decide +kernel

theorem box12112_21_gram1_run : box12112_21_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram0_left

def box12112_21_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram0_left 0 0 3 6 (-76919129188517) false).map Grid.toRows)
def box12112_21_gram1_left : Option (Grid 12) := box12112_21_gram1_leftRows.map Grid.ofRows
theorem box12112_21_gram1_left_eq : splitChild? row12112Orientation.signs box12112_21_gram0_left 0 0 3 6 (-76919129188517) false = box12112_21_gram1_left := by decide +kernel

def box12112_21_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram0_left 0 0 3 6 (-76919129188517) true).map Grid.toRows)
def box12112_21_gram1_right : Option (Grid 12) := box12112_21_gram1_rightRows.map Grid.ofRows
theorem box12112_21_gram1_right_eq : splitChild? row12112Orientation.signs box12112_21_gram0_left 0 0 3 6 (-76919129188517) true = box12112_21_gram1_right := by decide +kernel

theorem box12112_21_gram73_run : box12112_21_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram1_right

def box12112_21_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram1_right 0 0 2 8 (-116401140153567) false).map Grid.toRows)
def box12112_21_gram73_left : Option (Grid 12) := box12112_21_gram73_leftRows.map Grid.ofRows
theorem box12112_21_gram73_left_eq : splitChild? row12112Orientation.signs box12112_21_gram1_right 0 0 2 8 (-116401140153567) false = box12112_21_gram73_left := by decide +kernel

def box12112_21_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram1_right 0 0 2 8 (-116401140153567) true).map Grid.toRows)
def box12112_21_gram73_right : Option (Grid 12) := box12112_21_gram73_rightRows.map Grid.ofRows
theorem box12112_21_gram73_right_eq : splitChild? row12112Orientation.signs box12112_21_gram1_right 0 0 2 8 (-116401140153567) true = box12112_21_gram73_right := by decide +kernel

def box12112_21_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram73_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_21_gram74_run0 : Option (Grid 12) := box12112_21_gram74_run0Rows.map Grid.ofRows
theorem box12112_21_gram74_run0_eq : (box12112_21_gram73_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_21_gram74_run0 := by decide +kernel

theorem box12112_21_gram74_run : box12112_21_gram73_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_21_gram74_run0 :=
  box12112_21_gram74_run0_eq

def box12112_21_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram74_run0 0 0 2 3 (77789176948210) false).map Grid.toRows)
def box12112_21_gram74_left : Option (Grid 12) := box12112_21_gram74_leftRows.map Grid.ofRows
theorem box12112_21_gram74_left_eq : splitChild? row12112Orientation.signs box12112_21_gram74_run0 0 0 2 3 (77789176948210) false = box12112_21_gram74_left := by decide +kernel

def box12112_21_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram74_run0 0 0 2 3 (77789176948210) true).map Grid.toRows)
def box12112_21_gram74_right : Option (Grid 12) := box12112_21_gram74_rightRows.map Grid.ofRows
theorem box12112_21_gram74_right_eq : splitChild? row12112Orientation.signs box12112_21_gram74_run0 0 0 2 3 (77789176948210) true = box12112_21_gram74_right := by decide +kernel

def box12112_21_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram74_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_21_gram75_run0 : Option (Grid 12) := box12112_21_gram75_run0Rows.map Grid.ofRows
theorem box12112_21_gram75_run0_eq : (box12112_21_gram74_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_21_gram75_run0 := by decide +kernel

theorem box12112_21_gram75_run : box12112_21_gram74_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_21_gram75_run0 :=
  box12112_21_gram75_run0_eq

def box12112_21_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram75_run0 0 0 3 6 (-29457327971302) false).map Grid.toRows)
def box12112_21_gram75_left : Option (Grid 12) := box12112_21_gram75_leftRows.map Grid.ofRows
theorem box12112_21_gram75_left_eq : splitChild? row12112Orientation.signs box12112_21_gram75_run0 0 0 3 6 (-29457327971302) false = box12112_21_gram75_left := by decide +kernel

def box12112_21_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram75_run0 0 0 3 6 (-29457327971302) true).map Grid.toRows)
def box12112_21_gram75_right : Option (Grid 12) := box12112_21_gram75_rightRows.map Grid.ofRows
theorem box12112_21_gram75_right_eq : splitChild? row12112Orientation.signs box12112_21_gram75_run0 0 0 3 6 (-29457327971302) true = box12112_21_gram75_right := by decide +kernel

theorem box12112_21_gram76_run : box12112_21_gram75_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram75_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram75_left

def box12112_21_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram75_left 0 0 2 8 (-162126409134171) false).map Grid.toRows)
def box12112_21_gram76_left : Option (Grid 12) := box12112_21_gram76_leftRows.map Grid.ofRows
theorem box12112_21_gram76_left_eq : splitChild? row12112Orientation.signs box12112_21_gram75_left 0 0 2 8 (-162126409134171) false = box12112_21_gram76_left := by decide +kernel

def box12112_21_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram75_left 0 0 2 8 (-162126409134171) true).map Grid.toRows)
def box12112_21_gram76_right : Option (Grid 12) := box12112_21_gram76_rightRows.map Grid.ofRows
theorem box12112_21_gram76_right_eq : splitChild? row12112Orientation.signs box12112_21_gram75_left 0 0 2 8 (-162126409134171) true = box12112_21_gram76_right := by decide +kernel

theorem box12112_21_gram92_run : box12112_21_gram76_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram76_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram76_right

def box12112_21_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram76_right 0 0 2 3 (51369889570285) false).map Grid.toRows)
def box12112_21_gram92_left : Option (Grid 12) := box12112_21_gram92_leftRows.map Grid.ofRows
theorem box12112_21_gram92_left_eq : splitChild? row12112Orientation.signs box12112_21_gram76_right 0 0 2 3 (51369889570285) false = box12112_21_gram92_left := by decide +kernel

def box12112_21_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram76_right 0 0 2 3 (51369889570285) true).map Grid.toRows)
def box12112_21_gram92_right : Option (Grid 12) := box12112_21_gram92_rightRows.map Grid.ofRows
theorem box12112_21_gram92_right_eq : splitChild? row12112Orientation.signs box12112_21_gram76_right 0 0 2 3 (51369889570285) true = box12112_21_gram92_right := by decide +kernel

def box12112_21_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram92_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_21_gram93_run0 : Option (Grid 12) := box12112_21_gram93_run0Rows.map Grid.ofRows
theorem box12112_21_gram93_run0_eq : (box12112_21_gram92_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_21_gram93_run0 := by decide +kernel

theorem box12112_21_gram93_run : box12112_21_gram92_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_21_gram93_run0 :=
  box12112_21_gram93_run0_eq

def box12112_21_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram93_run0 0 0 3 6 (-53188228579910) false).map Grid.toRows)
def box12112_21_gram93_left : Option (Grid 12) := box12112_21_gram93_leftRows.map Grid.ofRows
theorem box12112_21_gram93_left_eq : splitChild? row12112Orientation.signs box12112_21_gram93_run0 0 0 3 6 (-53188228579910) false = box12112_21_gram93_left := by decide +kernel

def box12112_21_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram93_run0 0 0 3 6 (-53188228579910) true).map Grid.toRows)
def box12112_21_gram93_right : Option (Grid 12) := box12112_21_gram93_rightRows.map Grid.ofRows
theorem box12112_21_gram93_right_eq : splitChild? row12112Orientation.signs box12112_21_gram93_run0 0 0 3 6 (-53188228579910) true = box12112_21_gram93_right := by decide +kernel

def box12112_21_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram75_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_21_gram165_run0 : Option (Grid 12) := box12112_21_gram165_run0Rows.map Grid.ofRows
theorem box12112_21_gram165_run0_eq : (box12112_21_gram75_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_21_gram165_run0 := by decide +kernel

theorem box12112_21_gram165_run : box12112_21_gram75_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_21_gram165_run0 :=
  box12112_21_gram165_run0_eq

def box12112_21_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram165_run0 0 0 2 8 (-162126409134171) false).map Grid.toRows)
def box12112_21_gram165_left : Option (Grid 12) := box12112_21_gram165_leftRows.map Grid.ofRows
theorem box12112_21_gram165_left_eq : splitChild? row12112Orientation.signs box12112_21_gram165_run0 0 0 2 8 (-162126409134171) false = box12112_21_gram165_left := by decide +kernel

def box12112_21_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram165_run0 0 0 2 8 (-162126409134171) true).map Grid.toRows)
def box12112_21_gram165_right : Option (Grid 12) := box12112_21_gram165_rightRows.map Grid.ofRows
theorem box12112_21_gram165_right_eq : splitChild? row12112Orientation.signs box12112_21_gram165_run0 0 0 2 8 (-162126409134171) true = box12112_21_gram165_right := by decide +kernel

theorem box12112_21_gram166_run : box12112_21_gram165_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram165_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram165_left

def box12112_21_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram165_left 0 0 3 6 (-5726427362695) false).map Grid.toRows)
def box12112_21_gram166_left : Option (Grid 12) := box12112_21_gram166_leftRows.map Grid.ofRows
theorem box12112_21_gram166_left_eq : splitChild? row12112Orientation.signs box12112_21_gram165_left 0 0 3 6 (-5726427362695) false = box12112_21_gram166_left := by decide +kernel

def box12112_21_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram165_left 0 0 3 6 (-5726427362695) true).map Grid.toRows)
def box12112_21_gram166_right : Option (Grid 12) := box12112_21_gram166_rightRows.map Grid.ofRows
theorem box12112_21_gram166_right_eq : splitChild? row12112Orientation.signs box12112_21_gram165_left 0 0 3 6 (-5726427362695) true = box12112_21_gram166_right := by decide +kernel

theorem box12112_21_gram215_run : box12112_21_gram165_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram165_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram165_right

def box12112_21_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram165_right 0 0 2 3 (51369889570285) false).map Grid.toRows)
def box12112_21_gram215_left : Option (Grid 12) := box12112_21_gram215_leftRows.map Grid.ofRows
theorem box12112_21_gram215_left_eq : splitChild? row12112Orientation.signs box12112_21_gram165_right 0 0 2 3 (51369889570285) false = box12112_21_gram215_left := by decide +kernel

def box12112_21_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram165_right 0 0 2 3 (51369889570285) true).map Grid.toRows)
def box12112_21_gram215_right : Option (Grid 12) := box12112_21_gram215_rightRows.map Grid.ofRows
theorem box12112_21_gram215_right_eq : splitChild? row12112Orientation.signs box12112_21_gram165_right 0 0 2 3 (51369889570285) true = box12112_21_gram215_right := by decide +kernel

def box12112_21_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram215_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_21_gram216_run0 : Option (Grid 12) := box12112_21_gram216_run0Rows.map Grid.ofRows
theorem box12112_21_gram216_run0_eq : (box12112_21_gram215_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_21_gram216_run0 := by decide +kernel

theorem box12112_21_gram216_run : box12112_21_gram215_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_21_gram216_run0 :=
  box12112_21_gram216_run0_eq

def box12112_21_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram216_run0 0 0 3 6 (-5726427362695) false).map Grid.toRows)
def box12112_21_gram216_left : Option (Grid 12) := box12112_21_gram216_leftRows.map Grid.ofRows
theorem box12112_21_gram216_left_eq : splitChild? row12112Orientation.signs box12112_21_gram216_run0 0 0 3 6 (-5726427362695) false = box12112_21_gram216_left := by decide +kernel

def box12112_21_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram216_run0 0 0 3 6 (-5726427362695) true).map Grid.toRows)
def box12112_21_gram216_right : Option (Grid 12) := box12112_21_gram216_rightRows.map Grid.ofRows
theorem box12112_21_gram216_right_eq : splitChild? row12112Orientation.signs box12112_21_gram216_run0 0 0 3 6 (-5726427362695) true = box12112_21_gram216_right := by decide +kernel

def box12112_21_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram73_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_21_gram333_run0 : Option (Grid 12) := box12112_21_gram333_run0Rows.map Grid.ofRows
theorem box12112_21_gram333_run0_eq : (box12112_21_gram73_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_21_gram333_run0 := by decide +kernel

theorem box12112_21_gram333_run : box12112_21_gram73_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_21_gram333_run0 :=
  box12112_21_gram333_run0_eq

def box12112_21_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram333_run0 0 0 2 3 (89149800307558) false).map Grid.toRows)
def box12112_21_gram333_left : Option (Grid 12) := box12112_21_gram333_leftRows.map Grid.ofRows
theorem box12112_21_gram333_left_eq : splitChild? row12112Orientation.signs box12112_21_gram333_run0 0 0 2 3 (89149800307558) false = box12112_21_gram333_left := by decide +kernel

def box12112_21_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram333_run0 0 0 2 3 (89149800307558) true).map Grid.toRows)
def box12112_21_gram333_right : Option (Grid 12) := box12112_21_gram333_rightRows.map Grid.ofRows
theorem box12112_21_gram333_right_eq : splitChild? row12112Orientation.signs box12112_21_gram333_run0 0 0 2 3 (89149800307558) true = box12112_21_gram333_right := by decide +kernel

def box12112_21_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram333_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_21_gram334_run0 : Option (Grid 12) := box12112_21_gram334_run0Rows.map Grid.ofRows
theorem box12112_21_gram334_run0_eq : (box12112_21_gram333_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_21_gram334_run0 := by decide +kernel

theorem box12112_21_gram334_run : box12112_21_gram333_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_21_gram334_run0 :=
  box12112_21_gram334_run0_eq

def box12112_21_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram334_run0 0 0 3 6 (-29457327971302) false).map Grid.toRows)
def box12112_21_gram334_left : Option (Grid 12) := box12112_21_gram334_leftRows.map Grid.ofRows
theorem box12112_21_gram334_left_eq : splitChild? row12112Orientation.signs box12112_21_gram334_run0 0 0 3 6 (-29457327971302) false = box12112_21_gram334_left := by decide +kernel

def box12112_21_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram334_run0 0 0 3 6 (-29457327971302) true).map Grid.toRows)
def box12112_21_gram334_right : Option (Grid 12) := box12112_21_gram334_rightRows.map Grid.ofRows
theorem box12112_21_gram334_right_eq : splitChild? row12112Orientation.signs box12112_21_gram334_run0 0 0 3 6 (-29457327971302) true = box12112_21_gram334_right := by decide +kernel

def box12112_21_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram334_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_21_gram335_run0 : Option (Grid 12) := box12112_21_gram335_run0Rows.map Grid.ofRows
theorem box12112_21_gram335_run0_eq : (box12112_21_gram334_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_21_gram335_run0 := by decide +kernel

theorem box12112_21_gram335_run : box12112_21_gram334_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_21_gram335_run0 :=
  box12112_21_gram335_run0_eq

def box12112_21_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram335_run0 0 0 2 8 (-70675871172964) false).map Grid.toRows)
def box12112_21_gram335_left : Option (Grid 12) := box12112_21_gram335_leftRows.map Grid.ofRows
theorem box12112_21_gram335_left_eq : splitChild? row12112Orientation.signs box12112_21_gram335_run0 0 0 2 8 (-70675871172964) false = box12112_21_gram335_left := by decide +kernel

def box12112_21_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram335_run0 0 0 2 8 (-70675871172964) true).map Grid.toRows)
def box12112_21_gram335_right : Option (Grid 12) := box12112_21_gram335_rightRows.map Grid.ofRows
theorem box12112_21_gram335_right_eq : splitChild? row12112Orientation.signs box12112_21_gram335_run0 0 0 2 8 (-70675871172964) true = box12112_21_gram335_right := by decide +kernel

theorem box12112_21_gram336_run : box12112_21_gram335_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram335_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram335_left

def box12112_21_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram335_left 0 0 2 3 (57050201249959) false).map Grid.toRows)
def box12112_21_gram336_left : Option (Grid 12) := box12112_21_gram336_leftRows.map Grid.ofRows
theorem box12112_21_gram336_left_eq : splitChild? row12112Orientation.signs box12112_21_gram335_left 0 0 2 3 (57050201249959) false = box12112_21_gram336_left := by decide +kernel

def box12112_21_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram335_left 0 0 2 3 (57050201249959) true).map Grid.toRows)
def box12112_21_gram336_right : Option (Grid 12) := box12112_21_gram336_rightRows.map Grid.ofRows
theorem box12112_21_gram336_right_eq : splitChild? row12112Orientation.signs box12112_21_gram335_left 0 0 2 3 (57050201249959) true = box12112_21_gram336_right := by decide +kernel

def box12112_21_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram334_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_21_gram414_run0 : Option (Grid 12) := box12112_21_gram414_run0Rows.map Grid.ofRows
theorem box12112_21_gram414_run0_eq : (box12112_21_gram334_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_21_gram414_run0 := by decide +kernel

theorem box12112_21_gram414_run : box12112_21_gram334_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_21_gram414_run0 :=
  box12112_21_gram414_run0_eq

def box12112_21_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram414_run0 0 0 2 8 (-70675871172964) false).map Grid.toRows)
def box12112_21_gram414_left : Option (Grid 12) := box12112_21_gram414_leftRows.map Grid.ofRows
theorem box12112_21_gram414_left_eq : splitChild? row12112Orientation.signs box12112_21_gram414_run0 0 0 2 8 (-70675871172964) false = box12112_21_gram414_left := by decide +kernel

def box12112_21_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram414_run0 0 0 2 8 (-70675871172964) true).map Grid.toRows)
def box12112_21_gram414_right : Option (Grid 12) := box12112_21_gram414_rightRows.map Grid.ofRows
theorem box12112_21_gram414_right_eq : splitChild? row12112Orientation.signs box12112_21_gram414_run0 0 0 2 8 (-70675871172964) true = box12112_21_gram414_right := by decide +kernel

theorem box12112_21_gram415_run : box12112_21_gram414_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram414_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram414_left

def box12112_21_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram414_left 0 0 2 3 (57050201249959) false).map Grid.toRows)
def box12112_21_gram415_left : Option (Grid 12) := box12112_21_gram415_leftRows.map Grid.ofRows
theorem box12112_21_gram415_left_eq : splitChild? row12112Orientation.signs box12112_21_gram414_left 0 0 2 3 (57050201249959) false = box12112_21_gram415_left := by decide +kernel

def box12112_21_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram414_left 0 0 2 3 (57050201249959) true).map Grid.toRows)
def box12112_21_gram415_right : Option (Grid 12) := box12112_21_gram415_rightRows.map Grid.ofRows
theorem box12112_21_gram415_right_eq : splitChild? row12112Orientation.signs box12112_21_gram414_left 0 0 2 3 (57050201249959) true = box12112_21_gram415_right := by decide +kernel

def box12112_21_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram415_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_21_gram425_run0 : Option (Grid 12) := box12112_21_gram425_run0Rows.map Grid.ofRows
theorem box12112_21_gram425_run0_eq : (box12112_21_gram415_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_21_gram425_run0 := by decide +kernel

theorem box12112_21_gram425_run : box12112_21_gram415_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_21_gram425_run0 :=
  box12112_21_gram425_run0_eq

def box12112_21_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram425_run0 0 0 3 6 (-5726427362695) false).map Grid.toRows)
def box12112_21_gram425_left : Option (Grid 12) := box12112_21_gram425_leftRows.map Grid.ofRows
theorem box12112_21_gram425_left_eq : splitChild? row12112Orientation.signs box12112_21_gram425_run0 0 0 3 6 (-5726427362695) false = box12112_21_gram425_left := by decide +kernel

def box12112_21_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram425_run0 0 0 3 6 (-5726427362695) true).map Grid.toRows)
def box12112_21_gram425_right : Option (Grid 12) := box12112_21_gram425_rightRows.map Grid.ofRows
theorem box12112_21_gram425_right_eq : splitChild? row12112Orientation.signs box12112_21_gram425_run0 0 0 3 6 (-5726427362695) true = box12112_21_gram425_right := by decide +kernel

theorem box12112_21_gram540_run : box12112_21_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram0_right

def box12112_21_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram0_right 0 0 3 6 (112928075680343) false).map Grid.toRows)
def box12112_21_gram540_left : Option (Grid 12) := box12112_21_gram540_leftRows.map Grid.ofRows
theorem box12112_21_gram540_left_eq : splitChild? row12112Orientation.signs box12112_21_gram0_right 0 0 3 6 (112928075680343) false = box12112_21_gram540_left := by decide +kernel

def box12112_21_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram0_right 0 0 3 6 (112928075680343) true).map Grid.toRows)
def box12112_21_gram540_right : Option (Grid 12) := box12112_21_gram540_rightRows.map Grid.ofRows
theorem box12112_21_gram540_right_eq : splitChild? row12112Orientation.signs box12112_21_gram0_right 0 0 3 6 (112928075680343) true = box12112_21_gram540_right := by decide +kernel

def box12112_21_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram540_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
def box12112_21_gram541_run0 : Option (Grid 12) := box12112_21_gram541_run0Rows.map Grid.ofRows
theorem box12112_21_gram541_run0_eq : (box12112_21_gram540_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_21_gram541_run0 := by decide +kernel

theorem box12112_21_gram541_run : box12112_21_gram540_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_21_gram541_run0 :=
  box12112_21_gram541_run0_eq

def box12112_21_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram541_run0 0 0 2 8 (-116401140153567) false).map Grid.toRows)
def box12112_21_gram541_left : Option (Grid 12) := box12112_21_gram541_leftRows.map Grid.ofRows
theorem box12112_21_gram541_left_eq : splitChild? row12112Orientation.signs box12112_21_gram541_run0 0 0 2 8 (-116401140153567) false = box12112_21_gram541_left := by decide +kernel

def box12112_21_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram541_run0 0 0 2 8 (-116401140153567) true).map Grid.toRows)
def box12112_21_gram541_right : Option (Grid 12) := box12112_21_gram541_rightRows.map Grid.ofRows
theorem box12112_21_gram541_right_eq : splitChild? row12112Orientation.signs box12112_21_gram541_run0 0 0 2 8 (-116401140153567) true = box12112_21_gram541_right := by decide +kernel

def box12112_21_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram541_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_21_gram542_run0 : Option (Grid 12) := box12112_21_gram542_run0Rows.map Grid.ofRows
theorem box12112_21_gram542_run0_eq : (box12112_21_gram541_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_21_gram542_run0 := by decide +kernel

theorem box12112_21_gram542_run : box12112_21_gram541_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_21_gram542_run0 :=
  box12112_21_gram542_run0_eq

def box12112_21_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram542_run0 0 0 2 3 (77789176948210) false).map Grid.toRows)
def box12112_21_gram542_left : Option (Grid 12) := box12112_21_gram542_leftRows.map Grid.ofRows
theorem box12112_21_gram542_left_eq : splitChild? row12112Orientation.signs box12112_21_gram542_run0 0 0 2 3 (77789176948210) false = box12112_21_gram542_left := by decide +kernel

def box12112_21_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram542_run0 0 0 2 3 (77789176948210) true).map Grid.toRows)
def box12112_21_gram542_right : Option (Grid 12) := box12112_21_gram542_rightRows.map Grid.ofRows
theorem box12112_21_gram542_right_eq : splitChild? row12112Orientation.signs box12112_21_gram542_run0 0 0 2 3 (77789176948210) true = box12112_21_gram542_right := by decide +kernel

theorem box12112_21_gram543_run : box12112_21_gram542_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram542_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram542_left

def box12112_21_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram542_left 0 0 3 6 (65466274463128) false).map Grid.toRows)
def box12112_21_gram543_left : Option (Grid 12) := box12112_21_gram543_leftRows.map Grid.ofRows
theorem box12112_21_gram543_left_eq : splitChild? row12112Orientation.signs box12112_21_gram542_left 0 0 3 6 (65466274463128) false = box12112_21_gram543_left := by decide +kernel

def box12112_21_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram542_left 0 0 3 6 (65466274463128) true).map Grid.toRows)
def box12112_21_gram543_right : Option (Grid 12) := box12112_21_gram543_rightRows.map Grid.ofRows
theorem box12112_21_gram543_right_eq : splitChild? row12112Orientation.signs box12112_21_gram542_left 0 0 3 6 (65466274463128) true = box12112_21_gram543_right := by decide +kernel

def box12112_21_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram543_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_21_gram544_run0 : Option (Grid 12) := box12112_21_gram544_run0Rows.map Grid.ofRows
theorem box12112_21_gram544_run0_eq : (box12112_21_gram543_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_21_gram544_run0 := by decide +kernel

theorem box12112_21_gram544_run : box12112_21_gram543_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_21_gram544_run0 :=
  box12112_21_gram544_run0_eq

def box12112_21_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram544_run0 0 0 2 8 (-162126409134171) false).map Grid.toRows)
def box12112_21_gram544_left : Option (Grid 12) := box12112_21_gram544_leftRows.map Grid.ofRows
theorem box12112_21_gram544_left_eq : splitChild? row12112Orientation.signs box12112_21_gram544_run0 0 0 2 8 (-162126409134171) false = box12112_21_gram544_left := by decide +kernel

def box12112_21_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram544_run0 0 0 2 8 (-162126409134171) true).map Grid.toRows)
def box12112_21_gram544_right : Option (Grid 12) := box12112_21_gram544_rightRows.map Grid.ofRows
theorem box12112_21_gram544_right_eq : splitChild? row12112Orientation.signs box12112_21_gram544_run0 0 0 2 8 (-162126409134171) true = box12112_21_gram544_right := by decide +kernel

theorem box12112_21_gram576_run : box12112_21_gram544_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram544_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram544_right

def box12112_21_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram544_right 0 0 2 3 (51369889570285) false).map Grid.toRows)
def box12112_21_gram576_left : Option (Grid 12) := box12112_21_gram576_leftRows.map Grid.ofRows
theorem box12112_21_gram576_left_eq : splitChild? row12112Orientation.signs box12112_21_gram544_right 0 0 2 3 (51369889570285) false = box12112_21_gram576_left := by decide +kernel

def box12112_21_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram544_right 0 0 2 3 (51369889570285) true).map Grid.toRows)
def box12112_21_gram576_right : Option (Grid 12) := box12112_21_gram576_rightRows.map Grid.ofRows
theorem box12112_21_gram576_right_eq : splitChild? row12112Orientation.signs box12112_21_gram544_right 0 0 2 3 (51369889570285) true = box12112_21_gram576_right := by decide +kernel

def box12112_21_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram576_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_21_gram577_run0 : Option (Grid 12) := box12112_21_gram577_run0Rows.map Grid.ofRows
theorem box12112_21_gram577_run0_eq : (box12112_21_gram576_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_21_gram577_run0 := by decide +kernel

theorem box12112_21_gram577_run : box12112_21_gram576_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_21_gram577_run0 :=
  box12112_21_gram577_run0_eq

def box12112_21_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram577_run0 0 0 3 6 (41735373854520) false).map Grid.toRows)
def box12112_21_gram577_left : Option (Grid 12) := box12112_21_gram577_leftRows.map Grid.ofRows
theorem box12112_21_gram577_left_eq : splitChild? row12112Orientation.signs box12112_21_gram577_run0 0 0 3 6 (41735373854520) false = box12112_21_gram577_left := by decide +kernel

def box12112_21_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram577_run0 0 0 3 6 (41735373854520) true).map Grid.toRows)
def box12112_21_gram577_right : Option (Grid 12) := box12112_21_gram577_rightRows.map Grid.ofRows
theorem box12112_21_gram577_right_eq : splitChild? row12112Orientation.signs box12112_21_gram577_run0 0 0 3 6 (41735373854520) true = box12112_21_gram577_right := by decide +kernel

def box12112_21_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram576_right.bind (run row12112Orientation.signs 3 0x728365322130))).map Grid.toRows)
def box12112_21_gram628_run0 : Option (Grid 12) := box12112_21_gram628_run0Rows.map Grid.ofRows
theorem box12112_21_gram628_run0_eq : (box12112_21_gram576_right.bind (run row12112Orientation.signs 3 0x728365322130)) = box12112_21_gram628_run0 := by decide +kernel

theorem box12112_21_gram628_run : box12112_21_gram576_right.bind (run row12112Orientation.signs 3 0x728365322130) = box12112_21_gram628_run0 :=
  box12112_21_gram628_run0_eq

def box12112_21_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram628_run0 0 0 3 6 (41735373854520) false).map Grid.toRows)
def box12112_21_gram628_left : Option (Grid 12) := box12112_21_gram628_leftRows.map Grid.ofRows
theorem box12112_21_gram628_left_eq : splitChild? row12112Orientation.signs box12112_21_gram628_run0 0 0 3 6 (41735373854520) false = box12112_21_gram628_left := by decide +kernel

def box12112_21_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram628_run0 0 0 3 6 (41735373854520) true).map Grid.toRows)
def box12112_21_gram628_right : Option (Grid 12) := box12112_21_gram628_rightRows.map Grid.ofRows
theorem box12112_21_gram628_right_eq : splitChild? row12112Orientation.signs box12112_21_gram628_run0 0 0 3 6 (41735373854520) true = box12112_21_gram628_right := by decide +kernel

def box12112_21_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram543_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_21_gram685_run0 : Option (Grid 12) := box12112_21_gram685_run0Rows.map Grid.ofRows
theorem box12112_21_gram685_run0_eq : (box12112_21_gram543_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_21_gram685_run0 := by decide +kernel

theorem box12112_21_gram685_run : box12112_21_gram543_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_21_gram685_run0 :=
  box12112_21_gram685_run0_eq

def box12112_21_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram685_run0 0 0 2 8 (-162126409134171) false).map Grid.toRows)
def box12112_21_gram685_left : Option (Grid 12) := box12112_21_gram685_leftRows.map Grid.ofRows
theorem box12112_21_gram685_left_eq : splitChild? row12112Orientation.signs box12112_21_gram685_run0 0 0 2 8 (-162126409134171) false = box12112_21_gram685_left := by decide +kernel

def box12112_21_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram685_run0 0 0 2 8 (-162126409134171) true).map Grid.toRows)
def box12112_21_gram685_right : Option (Grid 12) := box12112_21_gram685_rightRows.map Grid.ofRows
theorem box12112_21_gram685_right_eq : splitChild? row12112Orientation.signs box12112_21_gram685_run0 0 0 2 8 (-162126409134171) true = box12112_21_gram685_right := by decide +kernel

def box12112_21_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram685_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_21_gram705_run0 : Option (Grid 12) := box12112_21_gram705_run0Rows.map Grid.ofRows
theorem box12112_21_gram705_run0_eq : (box12112_21_gram685_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_21_gram705_run0 := by decide +kernel

theorem box12112_21_gram705_run : box12112_21_gram685_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_21_gram705_run0 :=
  box12112_21_gram705_run0_eq

def box12112_21_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram705_run0 0 0 2 3 (51369889570285) false).map Grid.toRows)
def box12112_21_gram705_left : Option (Grid 12) := box12112_21_gram705_leftRows.map Grid.ofRows
theorem box12112_21_gram705_left_eq : splitChild? row12112Orientation.signs box12112_21_gram705_run0 0 0 2 3 (51369889570285) false = box12112_21_gram705_left := by decide +kernel

def box12112_21_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram705_run0 0 0 2 3 (51369889570285) true).map Grid.toRows)
def box12112_21_gram705_right : Option (Grid 12) := box12112_21_gram705_rightRows.map Grid.ofRows
theorem box12112_21_gram705_right_eq : splitChild? row12112Orientation.signs box12112_21_gram705_run0 0 0 2 3 (51369889570285) true = box12112_21_gram705_right := by decide +kernel

def box12112_21_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram541_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_21_gram765_run0 : Option (Grid 12) := box12112_21_gram765_run0Rows.map Grid.ofRows
theorem box12112_21_gram765_run0_eq : (box12112_21_gram541_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_21_gram765_run0 := by decide +kernel

theorem box12112_21_gram765_run : box12112_21_gram541_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_21_gram765_run0 :=
  box12112_21_gram765_run0_eq

def box12112_21_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram765_run0 0 0 2 3 (89319599567400) false).map Grid.toRows)
def box12112_21_gram765_left : Option (Grid 12) := box12112_21_gram765_leftRows.map Grid.ofRows
theorem box12112_21_gram765_left_eq : splitChild? row12112Orientation.signs box12112_21_gram765_run0 0 0 2 3 (89319599567400) false = box12112_21_gram765_left := by decide +kernel

def box12112_21_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram765_run0 0 0 2 3 (89319599567400) true).map Grid.toRows)
def box12112_21_gram765_right : Option (Grid 12) := box12112_21_gram765_rightRows.map Grid.ofRows
theorem box12112_21_gram765_right_eq : splitChild? row12112Orientation.signs box12112_21_gram765_run0 0 0 2 3 (89319599567400) true = box12112_21_gram765_right := by decide +kernel

theorem box12112_21_gram766_run : box12112_21_gram765_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram765_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram765_left

def box12112_21_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram765_left 0 0 3 6 (65466274463128) false).map Grid.toRows)
def box12112_21_gram766_left : Option (Grid 12) := box12112_21_gram766_leftRows.map Grid.ofRows
theorem box12112_21_gram766_left_eq : splitChild? row12112Orientation.signs box12112_21_gram765_left 0 0 3 6 (65466274463128) false = box12112_21_gram766_left := by decide +kernel

def box12112_21_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram765_left 0 0 3 6 (65466274463128) true).map Grid.toRows)
def box12112_21_gram766_right : Option (Grid 12) := box12112_21_gram766_rightRows.map Grid.ofRows
theorem box12112_21_gram766_right_eq : splitChild? row12112Orientation.signs box12112_21_gram765_left 0 0 3 6 (65466274463128) true = box12112_21_gram766_right := by decide +kernel

theorem box12112_21_gram910_run : box12112_21_gram540_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram540_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram540_right

def box12112_21_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram540_right 0 0 2 8 (-116401140153567) false).map Grid.toRows)
def box12112_21_gram910_left : Option (Grid 12) := box12112_21_gram910_leftRows.map Grid.ofRows
theorem box12112_21_gram910_left_eq : splitChild? row12112Orientation.signs box12112_21_gram540_right 0 0 2 8 (-116401140153567) false = box12112_21_gram910_left := by decide +kernel

def box12112_21_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram540_right 0 0 2 8 (-116401140153567) true).map Grid.toRows)
def box12112_21_gram910_right : Option (Grid 12) := box12112_21_gram910_rightRows.map Grid.ofRows
theorem box12112_21_gram910_right_eq : splitChild? row12112Orientation.signs box12112_21_gram540_right 0 0 2 8 (-116401140153567) true = box12112_21_gram910_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
