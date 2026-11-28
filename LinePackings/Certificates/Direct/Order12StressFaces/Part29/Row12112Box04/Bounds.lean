module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (204526754952379, 204711472905845)))).map Grid.toRows)
def box12112_4_start : Option (Grid 12) := box12112_4_startRows.map Grid.ofRows
theorem box12112_4_start_eq : (some (angleStart row12112Pattern row12112Cuts (204526754952379, 204711472905845))) = box12112_4_start := by decide +kernel

def box12112_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_start.bind (run row12112Orientation.signs 2 0xb3874031))).map Grid.toRows)
def box12112_4_gram0_run0 : Option (Grid 12) := box12112_4_gram0_run0Rows.map Grid.ofRows
theorem box12112_4_gram0_run0_eq : (box12112_4_start.bind (run row12112Orientation.signs 2 0xb3874031)) = box12112_4_gram0_run0 := by decide +kernel

theorem box12112_4_gram0_run : box12112_4_start.bind (run row12112Orientation.signs 2 0xb3874031) = box12112_4_gram0_run0 :=
  box12112_4_gram0_run0_eq

def box12112_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram0_run0 0 0 3 6 (11055455437898) false).map Grid.toRows)
def box12112_4_gram0_left : Option (Grid 12) := box12112_4_gram0_leftRows.map Grid.ofRows
theorem box12112_4_gram0_left_eq : splitChild? row12112Orientation.signs box12112_4_gram0_run0 0 0 3 6 (11055455437898) false = box12112_4_gram0_left := by decide +kernel

def box12112_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram0_run0 0 0 3 6 (11055455437898) true).map Grid.toRows)
def box12112_4_gram0_right : Option (Grid 12) := box12112_4_gram0_rightRows.map Grid.ofRows
theorem box12112_4_gram0_right_eq : splitChild? row12112Orientation.signs box12112_4_gram0_run0 0 0 3 6 (11055455437898) true = box12112_4_gram0_right := by decide +kernel

theorem box12112_4_gram1_run : box12112_4_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram0_left

def box12112_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram0_left 0 0 3 6 (-85772553296075) false).map Grid.toRows)
def box12112_4_gram1_left : Option (Grid 12) := box12112_4_gram1_leftRows.map Grid.ofRows
theorem box12112_4_gram1_left_eq : splitChild? row12112Orientation.signs box12112_4_gram0_left 0 0 3 6 (-85772553296075) false = box12112_4_gram1_left := by decide +kernel

def box12112_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram0_left 0 0 3 6 (-85772553296075) true).map Grid.toRows)
def box12112_4_gram1_right : Option (Grid 12) := box12112_4_gram1_rightRows.map Grid.ofRows
theorem box12112_4_gram1_right_eq : splitChild? row12112Orientation.signs box12112_4_gram0_left 0 0 3 6 (-85772553296075) true = box12112_4_gram1_right := by decide +kernel

theorem box12112_4_gram55_run : box12112_4_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram1_right

def box12112_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram1_right 0 0 2 8 (-110232501414866) false).map Grid.toRows)
def box12112_4_gram55_left : Option (Grid 12) := box12112_4_gram55_leftRows.map Grid.ofRows
theorem box12112_4_gram55_left_eq : splitChild? row12112Orientation.signs box12112_4_gram1_right 0 0 2 8 (-110232501414866) false = box12112_4_gram55_left := by decide +kernel

def box12112_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram1_right 0 0 2 8 (-110232501414866) true).map Grid.toRows)
def box12112_4_gram55_right : Option (Grid 12) := box12112_4_gram55_rightRows.map Grid.ofRows
theorem box12112_4_gram55_right_eq : splitChild? row12112Orientation.signs box12112_4_gram1_right 0 0 2 8 (-110232501414866) true = box12112_4_gram55_right := by decide +kernel

def box12112_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram55_left.bind (run row12112Orientation.signs 2 0xa2853280))).map Grid.toRows)
def box12112_4_gram56_run0 : Option (Grid 12) := box12112_4_gram56_run0Rows.map Grid.ofRows
theorem box12112_4_gram56_run0_eq : (box12112_4_gram55_left.bind (run row12112Orientation.signs 2 0xa2853280)) = box12112_4_gram56_run0 := by decide +kernel

theorem box12112_4_gram56_run : box12112_4_gram55_left.bind (run row12112Orientation.signs 2 0xa2853280) = box12112_4_gram56_run0 :=
  box12112_4_gram56_run0_eq

def box12112_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram56_run0 0 0 2 3 (77414261323248) false).map Grid.toRows)
def box12112_4_gram56_left : Option (Grid 12) := box12112_4_gram56_leftRows.map Grid.ofRows
theorem box12112_4_gram56_left_eq : splitChild? row12112Orientation.signs box12112_4_gram56_run0 0 0 2 3 (77414261323248) false = box12112_4_gram56_left := by decide +kernel

def box12112_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram56_run0 0 0 2 3 (77414261323248) true).map Grid.toRows)
def box12112_4_gram56_right : Option (Grid 12) := box12112_4_gram56_rightRows.map Grid.ofRows
theorem box12112_4_gram56_right_eq : splitChild? row12112Orientation.signs box12112_4_gram56_run0 0 0 2 3 (77414261323248) true = box12112_4_gram56_right := by decide +kernel

def box12112_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram56_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_4_gram57_run0 : Option (Grid 12) := box12112_4_gram57_run0Rows.map Grid.ofRows
theorem box12112_4_gram57_run0_eq : (box12112_4_gram56_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_4_gram57_run0 := by decide +kernel

theorem box12112_4_gram57_run : box12112_4_gram56_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_4_gram57_run0 :=
  box12112_4_gram57_run0_eq

def box12112_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram57_run0 0 0 3 6 (-37358548929089) false).map Grid.toRows)
def box12112_4_gram57_left : Option (Grid 12) := box12112_4_gram57_leftRows.map Grid.ofRows
theorem box12112_4_gram57_left_eq : splitChild? row12112Orientation.signs box12112_4_gram57_run0 0 0 3 6 (-37358548929089) false = box12112_4_gram57_left := by decide +kernel

def box12112_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram57_run0 0 0 3 6 (-37358548929089) true).map Grid.toRows)
def box12112_4_gram57_right : Option (Grid 12) := box12112_4_gram57_rightRows.map Grid.ofRows
theorem box12112_4_gram57_right_eq : splitChild? row12112Orientation.signs box12112_4_gram57_run0 0 0 3 6 (-37358548929089) true = box12112_4_gram57_right := by decide +kernel

def box12112_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram57_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_4_gram107_run0 : Option (Grid 12) := box12112_4_gram107_run0Rows.map Grid.ofRows
theorem box12112_4_gram107_run0_eq : (box12112_4_gram57_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_4_gram107_run0 := by decide +kernel

theorem box12112_4_gram107_run : box12112_4_gram57_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_4_gram107_run0 :=
  box12112_4_gram107_run0_eq

def box12112_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram107_run0 0 0 2 8 (-157471987160356) false).map Grid.toRows)
def box12112_4_gram107_left : Option (Grid 12) := box12112_4_gram107_leftRows.map Grid.ofRows
theorem box12112_4_gram107_left_eq : splitChild? row12112Orientation.signs box12112_4_gram107_run0 0 0 2 8 (-157471987160356) false = box12112_4_gram107_left := by decide +kernel

def box12112_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram107_run0 0 0 2 8 (-157471987160356) true).map Grid.toRows)
def box12112_4_gram107_right : Option (Grid 12) := box12112_4_gram107_rightRows.map Grid.ofRows
theorem box12112_4_gram107_right_eq : splitChild? row12112Orientation.signs box12112_4_gram107_run0 0 0 2 8 (-157471987160356) true = box12112_4_gram107_right := by decide +kernel

theorem box12112_4_gram139_run : box12112_4_gram107_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram107_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram107_right

def box12112_4_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram107_right 0 0 2 3 (46583895623567) false).map Grid.toRows)
def box12112_4_gram139_left : Option (Grid 12) := box12112_4_gram139_leftRows.map Grid.ofRows
theorem box12112_4_gram139_left_eq : splitChild? row12112Orientation.signs box12112_4_gram107_right 0 0 2 3 (46583895623567) false = box12112_4_gram139_left := by decide +kernel

def box12112_4_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram107_right 0 0 2 3 (46583895623567) true).map Grid.toRows)
def box12112_4_gram139_right : Option (Grid 12) := box12112_4_gram139_rightRows.map Grid.ofRows
theorem box12112_4_gram139_right_eq : splitChild? row12112Orientation.signs box12112_4_gram107_right 0 0 2 3 (46583895623567) true = box12112_4_gram139_right := by decide +kernel

theorem box12112_4_gram181_run : box12112_4_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram55_right

def box12112_4_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram55_right 0 0 2 3 (82250968029182) false).map Grid.toRows)
def box12112_4_gram181_left : Option (Grid 12) := box12112_4_gram181_leftRows.map Grid.ofRows
theorem box12112_4_gram181_left_eq : splitChild? row12112Orientation.signs box12112_4_gram55_right 0 0 2 3 (82250968029182) false = box12112_4_gram181_left := by decide +kernel

def box12112_4_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram55_right 0 0 2 3 (82250968029182) true).map Grid.toRows)
def box12112_4_gram181_right : Option (Grid 12) := box12112_4_gram181_rightRows.map Grid.ofRows
theorem box12112_4_gram181_right_eq : splitChild? row12112Orientation.signs box12112_4_gram55_right 0 0 2 3 (82250968029182) true = box12112_4_gram181_right := by decide +kernel

theorem box12112_4_gram266_run : box12112_4_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram0_right

def box12112_4_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram0_right 0 0 3 6 (107883464171871) false).map Grid.toRows)
def box12112_4_gram266_left : Option (Grid 12) := box12112_4_gram266_leftRows.map Grid.ofRows
theorem box12112_4_gram266_left_eq : splitChild? row12112Orientation.signs box12112_4_gram0_right 0 0 3 6 (107883464171871) false = box12112_4_gram266_left := by decide +kernel

def box12112_4_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram0_right 0 0 3 6 (107883464171871) true).map Grid.toRows)
def box12112_4_gram266_right : Option (Grid 12) := box12112_4_gram266_rightRows.map Grid.ofRows
theorem box12112_4_gram266_right_eq : splitChild? row12112Orientation.signs box12112_4_gram0_right 0 0 3 6 (107883464171871) true = box12112_4_gram266_right := by decide +kernel

theorem box12112_4_gram267_run : box12112_4_gram266_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram266_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram266_left

def box12112_4_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram266_left 0 0 2 8 (-110232501414866) false).map Grid.toRows)
def box12112_4_gram267_left : Option (Grid 12) := box12112_4_gram267_leftRows.map Grid.ofRows
theorem box12112_4_gram267_left_eq : splitChild? row12112Orientation.signs box12112_4_gram266_left 0 0 2 8 (-110232501414866) false = box12112_4_gram267_left := by decide +kernel

def box12112_4_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram266_left 0 0 2 8 (-110232501414866) true).map Grid.toRows)
def box12112_4_gram267_right : Option (Grid 12) := box12112_4_gram267_rightRows.map Grid.ofRows
theorem box12112_4_gram267_right_eq : splitChild? row12112Orientation.signs box12112_4_gram266_left 0 0 2 8 (-110232501414866) true = box12112_4_gram267_right := by decide +kernel

def box12112_4_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram267_left.bind (run row12112Orientation.signs 2 0xa2853280))).map Grid.toRows)
def box12112_4_gram268_run0 : Option (Grid 12) := box12112_4_gram268_run0Rows.map Grid.ofRows
theorem box12112_4_gram268_run0_eq : (box12112_4_gram267_left.bind (run row12112Orientation.signs 2 0xa2853280)) = box12112_4_gram268_run0 := by decide +kernel

theorem box12112_4_gram268_run : box12112_4_gram267_left.bind (run row12112Orientation.signs 2 0xa2853280) = box12112_4_gram268_run0 :=
  box12112_4_gram268_run0_eq

def box12112_4_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram268_run0 0 0 2 3 (77414261323248) false).map Grid.toRows)
def box12112_4_gram268_left : Option (Grid 12) := box12112_4_gram268_leftRows.map Grid.ofRows
theorem box12112_4_gram268_left_eq : splitChild? row12112Orientation.signs box12112_4_gram268_run0 0 0 2 3 (77414261323248) false = box12112_4_gram268_left := by decide +kernel

def box12112_4_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram268_run0 0 0 2 3 (77414261323248) true).map Grid.toRows)
def box12112_4_gram268_right : Option (Grid 12) := box12112_4_gram268_rightRows.map Grid.ofRows
theorem box12112_4_gram268_right_eq : splitChild? row12112Orientation.signs box12112_4_gram268_run0 0 0 2 3 (77414261323248) true = box12112_4_gram268_right := by decide +kernel

theorem box12112_4_gram269_run : box12112_4_gram268_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram268_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram268_left

def box12112_4_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram268_left 0 0 3 6 (59469459804884) false).map Grid.toRows)
def box12112_4_gram269_left : Option (Grid 12) := box12112_4_gram269_leftRows.map Grid.ofRows
theorem box12112_4_gram269_left_eq : splitChild? row12112Orientation.signs box12112_4_gram268_left 0 0 3 6 (59469459804884) false = box12112_4_gram269_left := by decide +kernel

def box12112_4_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram268_left 0 0 3 6 (59469459804884) true).map Grid.toRows)
def box12112_4_gram269_right : Option (Grid 12) := box12112_4_gram269_rightRows.map Grid.ofRows
theorem box12112_4_gram269_right_eq : splitChild? row12112Orientation.signs box12112_4_gram268_left 0 0 3 6 (59469459804884) true = box12112_4_gram269_right := by decide +kernel

def box12112_4_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram269_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_4_gram270_run0 : Option (Grid 12) := box12112_4_gram270_run0Rows.map Grid.ofRows
theorem box12112_4_gram270_run0_eq : (box12112_4_gram269_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_4_gram270_run0 := by decide +kernel

theorem box12112_4_gram270_run : box12112_4_gram269_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_4_gram270_run0 :=
  box12112_4_gram270_run0_eq

def box12112_4_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram270_run0 0 0 2 8 (-157471987160356) false).map Grid.toRows)
def box12112_4_gram270_left : Option (Grid 12) := box12112_4_gram270_leftRows.map Grid.ofRows
theorem box12112_4_gram270_left_eq : splitChild? row12112Orientation.signs box12112_4_gram270_run0 0 0 2 8 (-157471987160356) false = box12112_4_gram270_left := by decide +kernel

def box12112_4_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram270_run0 0 0 2 8 (-157471987160356) true).map Grid.toRows)
def box12112_4_gram270_right : Option (Grid 12) := box12112_4_gram270_rightRows.map Grid.ofRows
theorem box12112_4_gram270_right_eq : splitChild? row12112Orientation.signs box12112_4_gram270_run0 0 0 2 8 (-157471987160356) true = box12112_4_gram270_right := by decide +kernel

theorem box12112_4_gram432_run : box12112_4_gram266_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram266_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram266_right

def box12112_4_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram266_right 0 0 2 8 (-110232501414866) false).map Grid.toRows)
def box12112_4_gram432_left : Option (Grid 12) := box12112_4_gram432_leftRows.map Grid.ofRows
theorem box12112_4_gram432_left_eq : splitChild? row12112Orientation.signs box12112_4_gram266_right 0 0 2 8 (-110232501414866) false = box12112_4_gram432_left := by decide +kernel

def box12112_4_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram266_right 0 0 2 8 (-110232501414866) true).map Grid.toRows)
def box12112_4_gram432_right : Option (Grid 12) := box12112_4_gram432_rightRows.map Grid.ofRows
theorem box12112_4_gram432_right_eq : splitChild? row12112Orientation.signs box12112_4_gram266_right 0 0 2 8 (-110232501414866) true = box12112_4_gram432_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
