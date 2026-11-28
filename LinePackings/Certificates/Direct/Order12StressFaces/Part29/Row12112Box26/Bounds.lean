module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_26_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (208590549928640, 208775267882106)))).map Grid.toRows)
def box12112_26_start : Option (Grid 12) := box12112_26_startRows.map Grid.ofRows
theorem box12112_26_start_eq : (some (angleStart row12112Pattern row12112Cuts (208590549928640, 208775267882106))) = box12112_26_start := by decide +kernel

def box12112_26_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_26_gram0_run0 : Option (Grid 12) := box12112_26_gram0_run0Rows.map Grid.ofRows
theorem box12112_26_gram0_run0_eq : (box12112_26_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_26_gram0_run0 := by decide +kernel

theorem box12112_26_gram0_run : box12112_26_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_26_gram0_run0 :=
  box12112_26_gram0_run0_eq

def box12112_26_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram0_run0 0 0 3 6 (20107082343317) false).map Grid.toRows)
def box12112_26_gram0_left : Option (Grid 12) := box12112_26_gram0_leftRows.map Grid.ofRows
theorem box12112_26_gram0_left_eq : splitChild? row12112Orientation.signs box12112_26_gram0_run0 0 0 3 6 (20107082343317) false = box12112_26_gram0_left := by decide +kernel

def box12112_26_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram0_run0 0 0 3 6 (20107082343317) true).map Grid.toRows)
def box12112_26_gram0_right : Option (Grid 12) := box12112_26_gram0_rightRows.map Grid.ofRows
theorem box12112_26_gram0_right_eq : splitChild? row12112Orientation.signs box12112_26_gram0_run0 0 0 3 6 (20107082343317) true = box12112_26_gram0_right := by decide +kernel

theorem box12112_26_gram1_run : box12112_26_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram0_left

def box12112_26_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram0_left 0 0 3 6 (-74227010426078) false).map Grid.toRows)
def box12112_26_gram1_left : Option (Grid 12) := box12112_26_gram1_leftRows.map Grid.ofRows
theorem box12112_26_gram1_left_eq : splitChild? row12112Orientation.signs box12112_26_gram0_left 0 0 3 6 (-74227010426078) false = box12112_26_gram1_left := by decide +kernel

def box12112_26_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram0_left 0 0 3 6 (-74227010426078) true).map Grid.toRows)
def box12112_26_gram1_right : Option (Grid 12) := box12112_26_gram1_rightRows.map Grid.ofRows
theorem box12112_26_gram1_right_eq : splitChild? row12112Orientation.signs box12112_26_gram0_left 0 0 3 6 (-74227010426078) true = box12112_26_gram1_right := by decide +kernel

theorem box12112_26_gram81_run : box12112_26_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1_right

def box12112_26_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1_right 0 0 2 8 (-118228779992217) false).map Grid.toRows)
def box12112_26_gram81_left : Option (Grid 12) := box12112_26_gram81_leftRows.map Grid.ofRows
theorem box12112_26_gram81_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1_right 0 0 2 8 (-118228779992217) false = box12112_26_gram81_left := by decide +kernel

def box12112_26_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1_right 0 0 2 8 (-118228779992217) true).map Grid.toRows)
def box12112_26_gram81_right : Option (Grid 12) := box12112_26_gram81_rightRows.map Grid.ofRows
theorem box12112_26_gram81_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1_right 0 0 2 8 (-118228779992217) true = box12112_26_gram81_right := by decide +kernel

def box12112_26_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram81_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_26_gram82_run0 : Option (Grid 12) := box12112_26_gram82_run0Rows.map Grid.ofRows
theorem box12112_26_gram82_run0_eq : (box12112_26_gram81_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_26_gram82_run0 := by decide +kernel

theorem box12112_26_gram82_run : box12112_26_gram81_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_26_gram82_run0 :=
  box12112_26_gram82_run0_eq

def box12112_26_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram82_run0 0 0 2 3 (77768771277367) false).map Grid.toRows)
def box12112_26_gram82_left : Option (Grid 12) := box12112_26_gram82_leftRows.map Grid.ofRows
theorem box12112_26_gram82_left_eq : splitChild? row12112Orientation.signs box12112_26_gram82_run0 0 0 2 3 (77768771277367) false = box12112_26_gram82_left := by decide +kernel

def box12112_26_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram82_run0 0 0 2 3 (77768771277367) true).map Grid.toRows)
def box12112_26_gram82_right : Option (Grid 12) := box12112_26_gram82_rightRows.map Grid.ofRows
theorem box12112_26_gram82_right_eq : splitChild? row12112Orientation.signs box12112_26_gram82_run0 0 0 2 3 (77768771277367) true = box12112_26_gram82_right := by decide +kernel

def box12112_26_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram82_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_26_gram83_run0 : Option (Grid 12) := box12112_26_gram83_run0Rows.map Grid.ofRows
theorem box12112_26_gram83_run0_eq : (box12112_26_gram82_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_26_gram83_run0 := by decide +kernel

theorem box12112_26_gram83_run : box12112_26_gram82_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_26_gram83_run0 :=
  box12112_26_gram83_run0_eq

def box12112_26_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram83_run0 0 0 3 6 (-27059964041381) false).map Grid.toRows)
def box12112_26_gram83_left : Option (Grid 12) := box12112_26_gram83_leftRows.map Grid.ofRows
theorem box12112_26_gram83_left_eq : splitChild? row12112Orientation.signs box12112_26_gram83_run0 0 0 3 6 (-27059964041381) false = box12112_26_gram83_left := by decide +kernel

def box12112_26_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram83_run0 0 0 3 6 (-27059964041381) true).map Grid.toRows)
def box12112_26_gram83_right : Option (Grid 12) := box12112_26_gram83_rightRows.map Grid.ofRows
theorem box12112_26_gram83_right_eq : splitChild? row12112Orientation.signs box12112_26_gram83_run0 0 0 3 6 (-27059964041381) true = box12112_26_gram83_right := by decide +kernel

theorem box12112_26_gram84_run : box12112_26_gram83_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram83_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram83_left

def box12112_26_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram83_left 0 0 2 8 (-161000216733114) false).map Grid.toRows)
def box12112_26_gram84_left : Option (Grid 12) := box12112_26_gram84_leftRows.map Grid.ofRows
theorem box12112_26_gram84_left_eq : splitChild? row12112Orientation.signs box12112_26_gram83_left 0 0 2 8 (-161000216733114) false = box12112_26_gram84_left := by decide +kernel

def box12112_26_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram83_left 0 0 2 8 (-161000216733114) true).map Grid.toRows)
def box12112_26_gram84_right : Option (Grid 12) := box12112_26_gram84_rightRows.map Grid.ofRows
theorem box12112_26_gram84_right_eq : splitChild? row12112Orientation.signs box12112_26_gram83_left 0 0 2 8 (-161000216733114) true = box12112_26_gram84_right := by decide +kernel

theorem box12112_26_gram100_run : box12112_26_gram84_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram84_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram84_right

def box12112_26_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram84_right 0 0 2 3 (52725531689847) false).map Grid.toRows)
def box12112_26_gram100_left : Option (Grid 12) := box12112_26_gram100_leftRows.map Grid.ofRows
theorem box12112_26_gram100_left_eq : splitChild? row12112Orientation.signs box12112_26_gram84_right 0 0 2 3 (52725531689847) false = box12112_26_gram100_left := by decide +kernel

def box12112_26_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram84_right 0 0 2 3 (52725531689847) true).map Grid.toRows)
def box12112_26_gram100_right : Option (Grid 12) := box12112_26_gram100_rightRows.map Grid.ofRows
theorem box12112_26_gram100_right_eq : splitChild? row12112Orientation.signs box12112_26_gram84_right 0 0 2 3 (52725531689847) true = box12112_26_gram100_right := by decide +kernel

def box12112_26_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram100_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_26_gram101_run0 : Option (Grid 12) := box12112_26_gram101_run0Rows.map Grid.ofRows
theorem box12112_26_gram101_run0_eq : (box12112_26_gram100_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_26_gram101_run0 := by decide +kernel

theorem box12112_26_gram101_run : box12112_26_gram100_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_26_gram101_run0 :=
  box12112_26_gram101_run0_eq

def box12112_26_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram101_run0 0 0 3 6 (-50643487233730) false).map Grid.toRows)
def box12112_26_gram101_left : Option (Grid 12) := box12112_26_gram101_leftRows.map Grid.ofRows
theorem box12112_26_gram101_left_eq : splitChild? row12112Orientation.signs box12112_26_gram101_run0 0 0 3 6 (-50643487233730) false = box12112_26_gram101_left := by decide +kernel

def box12112_26_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram101_run0 0 0 3 6 (-50643487233730) true).map Grid.toRows)
def box12112_26_gram101_right : Option (Grid 12) := box12112_26_gram101_rightRows.map Grid.ofRows
theorem box12112_26_gram101_right_eq : splitChild? row12112Orientation.signs box12112_26_gram101_run0 0 0 3 6 (-50643487233730) true = box12112_26_gram101_right := by decide +kernel

def box12112_26_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram101_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130))).map Grid.toRows)
def box12112_26_gram121_run0 : Option (Grid 12) := box12112_26_gram121_run0Rows.map Grid.ofRows
theorem box12112_26_gram121_run0_eq : (box12112_26_gram101_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130)) = box12112_26_gram121_run0 := by decide +kernel

theorem box12112_26_gram121_run : box12112_26_gram101_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130) = box12112_26_gram121_run0 :=
  box12112_26_gram121_run0_eq

def box12112_26_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram121_run0 0 0 2 8 (-139614498362666) false).map Grid.toRows)
def box12112_26_gram121_left : Option (Grid 12) := box12112_26_gram121_leftRows.map Grid.ofRows
theorem box12112_26_gram121_left_eq : splitChild? row12112Orientation.signs box12112_26_gram121_run0 0 0 2 8 (-139614498362666) false = box12112_26_gram121_left := by decide +kernel

def box12112_26_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram121_run0 0 0 2 8 (-139614498362666) true).map Grid.toRows)
def box12112_26_gram121_right : Option (Grid 12) := box12112_26_gram121_rightRows.map Grid.ofRows
theorem box12112_26_gram121_right_eq : splitChild? row12112Orientation.signs box12112_26_gram121_run0 0 0 2 8 (-139614498362666) true = box12112_26_gram121_right := by decide +kernel

def box12112_26_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram83_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_26_gram183_run0 : Option (Grid 12) := box12112_26_gram183_run0Rows.map Grid.ofRows
theorem box12112_26_gram183_run0_eq : (box12112_26_gram83_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_26_gram183_run0 := by decide +kernel

theorem box12112_26_gram183_run : box12112_26_gram83_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_26_gram183_run0 :=
  box12112_26_gram183_run0_eq

def box12112_26_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram183_run0 0 0 2 8 (-163502023937162) false).map Grid.toRows)
def box12112_26_gram183_left : Option (Grid 12) := box12112_26_gram183_leftRows.map Grid.ofRows
theorem box12112_26_gram183_left_eq : splitChild? row12112Orientation.signs box12112_26_gram183_run0 0 0 2 8 (-163502023937162) false = box12112_26_gram183_left := by decide +kernel

def box12112_26_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram183_run0 0 0 2 8 (-163502023937162) true).map Grid.toRows)
def box12112_26_gram183_right : Option (Grid 12) := box12112_26_gram183_rightRows.map Grid.ofRows
theorem box12112_26_gram183_right_eq : splitChild? row12112Orientation.signs box12112_26_gram183_run0 0 0 2 8 (-163502023937162) true = box12112_26_gram183_right := by decide +kernel

theorem box12112_26_gram219_run : box12112_26_gram183_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram183_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram183_right

def box12112_26_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram183_right 0 0 2 3 (52725531689847) false).map Grid.toRows)
def box12112_26_gram219_left : Option (Grid 12) := box12112_26_gram219_leftRows.map Grid.ofRows
theorem box12112_26_gram219_left_eq : splitChild? row12112Orientation.signs box12112_26_gram183_right 0 0 2 3 (52725531689847) false = box12112_26_gram219_left := by decide +kernel

def box12112_26_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram183_right 0 0 2 3 (52725531689847) true).map Grid.toRows)
def box12112_26_gram219_right : Option (Grid 12) := box12112_26_gram219_rightRows.map Grid.ofRows
theorem box12112_26_gram219_right_eq : splitChild? row12112Orientation.signs box12112_26_gram183_right 0 0 2 3 (52725531689847) true = box12112_26_gram219_right := by decide +kernel

def box12112_26_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram219_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_26_gram220_run0 : Option (Grid 12) := box12112_26_gram220_run0Rows.map Grid.ofRows
theorem box12112_26_gram220_run0_eq : (box12112_26_gram219_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram220_run0 := by decide +kernel

theorem box12112_26_gram220_run : box12112_26_gram219_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram220_run0 :=
  box12112_26_gram220_run0_eq

def box12112_26_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram220_run0 0 0 3 6 (-3476440849032) false).map Grid.toRows)
def box12112_26_gram220_left : Option (Grid 12) := box12112_26_gram220_leftRows.map Grid.ofRows
theorem box12112_26_gram220_left_eq : splitChild? row12112Orientation.signs box12112_26_gram220_run0 0 0 3 6 (-3476440849032) false = box12112_26_gram220_left := by decide +kernel

def box12112_26_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram220_run0 0 0 3 6 (-3476440849032) true).map Grid.toRows)
def box12112_26_gram220_right : Option (Grid 12) := box12112_26_gram220_rightRows.map Grid.ofRows
theorem box12112_26_gram220_right_eq : splitChild? row12112Orientation.signs box12112_26_gram220_run0 0 0 3 6 (-3476440849032) true = box12112_26_gram220_right := by decide +kernel

def box12112_26_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram220_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_26_gram221_run0 : Option (Grid 12) := box12112_26_gram221_run0Rows.map Grid.ofRows
theorem box12112_26_gram221_run0_eq : (box12112_26_gram220_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_26_gram221_run0 := by decide +kernel

theorem box12112_26_gram221_run : box12112_26_gram220_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_26_gram221_run0 :=
  box12112_26_gram221_run0_eq

def box12112_26_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram221_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
def box12112_26_gram221_left : Option (Grid 12) := box12112_26_gram221_leftRows.map Grid.ofRows
theorem box12112_26_gram221_left_eq : splitChild? row12112Orientation.signs box12112_26_gram221_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram221_left := by decide +kernel

def box12112_26_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram221_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
def box12112_26_gram221_right : Option (Grid 12) := box12112_26_gram221_rightRows.map Grid.ofRows
theorem box12112_26_gram221_right_eq : splitChild? row12112Orientation.signs box12112_26_gram221_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram221_right := by decide +kernel

def box12112_26_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram220_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
def box12112_26_gram286_run0 : Option (Grid 12) := box12112_26_gram286_run0Rows.map Grid.ofRows
theorem box12112_26_gram286_run0_eq : (box12112_26_gram220_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_26_gram286_run0 := by decide +kernel

theorem box12112_26_gram286_run : box12112_26_gram220_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_26_gram286_run0 :=
  box12112_26_gram286_run0_eq

def box12112_26_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram286_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
def box12112_26_gram286_left : Option (Grid 12) := box12112_26_gram286_leftRows.map Grid.ofRows
theorem box12112_26_gram286_left_eq : splitChild? row12112Orientation.signs box12112_26_gram286_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram286_left := by decide +kernel

def box12112_26_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram286_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
def box12112_26_gram286_right : Option (Grid 12) := box12112_26_gram286_rightRows.map Grid.ofRows
theorem box12112_26_gram286_right_eq : splitChild? row12112Orientation.signs box12112_26_gram286_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram286_right := by decide +kernel

theorem box12112_26_gram381_run : box12112_26_gram81_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram81_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram81_right

def box12112_26_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram81_right 0 0 2 3 (91198870076799) false).map Grid.toRows)
def box12112_26_gram381_left : Option (Grid 12) := box12112_26_gram381_leftRows.map Grid.ofRows
theorem box12112_26_gram381_left_eq : splitChild? row12112Orientation.signs box12112_26_gram81_right 0 0 2 3 (91198870076799) false = box12112_26_gram381_left := by decide +kernel

def box12112_26_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram81_right 0 0 2 3 (91198870076799) true).map Grid.toRows)
def box12112_26_gram381_right : Option (Grid 12) := box12112_26_gram381_rightRows.map Grid.ofRows
theorem box12112_26_gram381_right_eq : splitChild? row12112Orientation.signs box12112_26_gram81_right 0 0 2 3 (91198870076799) true = box12112_26_gram381_right := by decide +kernel

def box12112_26_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram381_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_26_gram382_run0 : Option (Grid 12) := box12112_26_gram382_run0Rows.map Grid.ofRows
theorem box12112_26_gram382_run0_eq : (box12112_26_gram381_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_26_gram382_run0 := by decide +kernel

theorem box12112_26_gram382_run : box12112_26_gram381_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_26_gram382_run0 :=
  box12112_26_gram382_run0_eq

def box12112_26_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram382_run0 0 0 3 6 (-27059964041381) false).map Grid.toRows)
def box12112_26_gram382_left : Option (Grid 12) := box12112_26_gram382_leftRows.map Grid.ofRows
theorem box12112_26_gram382_left_eq : splitChild? row12112Orientation.signs box12112_26_gram382_run0 0 0 3 6 (-27059964041381) false = box12112_26_gram382_left := by decide +kernel

def box12112_26_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram382_run0 0 0 3 6 (-27059964041381) true).map Grid.toRows)
def box12112_26_gram382_right : Option (Grid 12) := box12112_26_gram382_rightRows.map Grid.ofRows
theorem box12112_26_gram382_right_eq : splitChild? row12112Orientation.signs box12112_26_gram382_run0 0 0 3 6 (-27059964041381) true = box12112_26_gram382_right := by decide +kernel

def box12112_26_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram382_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_26_gram383_run0 : Option (Grid 12) := box12112_26_gram383_run0Rows.map Grid.ofRows
theorem box12112_26_gram383_run0_eq : (box12112_26_gram382_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_26_gram383_run0 := by decide +kernel

theorem box12112_26_gram383_run : box12112_26_gram382_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_26_gram383_run0 :=
  box12112_26_gram383_run0_eq

def box12112_26_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram383_run0 0 0 2 8 (-72955536047273) false).map Grid.toRows)
def box12112_26_gram383_left : Option (Grid 12) := box12112_26_gram383_leftRows.map Grid.ofRows
theorem box12112_26_gram383_left_eq : splitChild? row12112Orientation.signs box12112_26_gram383_run0 0 0 2 8 (-72955536047273) false = box12112_26_gram383_left := by decide +kernel

def box12112_26_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram383_run0 0 0 2 8 (-72955536047273) true).map Grid.toRows)
def box12112_26_gram383_right : Option (Grid 12) := box12112_26_gram383_rightRows.map Grid.ofRows
theorem box12112_26_gram383_right_eq : splitChild? row12112Orientation.signs box12112_26_gram383_run0 0 0 2 8 (-72955536047273) true = box12112_26_gram383_right := by decide +kernel

theorem box12112_26_gram384_run : box12112_26_gram383_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram383_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram383_left

def box12112_26_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram383_left 0 0 2 3 (59440581089563) false).map Grid.toRows)
def box12112_26_gram384_left : Option (Grid 12) := box12112_26_gram384_leftRows.map Grid.ofRows
theorem box12112_26_gram384_left_eq : splitChild? row12112Orientation.signs box12112_26_gram383_left 0 0 2 3 (59440581089563) false = box12112_26_gram384_left := by decide +kernel

def box12112_26_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram383_left 0 0 2 3 (59440581089563) true).map Grid.toRows)
def box12112_26_gram384_right : Option (Grid 12) := box12112_26_gram384_rightRows.map Grid.ofRows
theorem box12112_26_gram384_right_eq : splitChild? row12112Orientation.signs box12112_26_gram383_left 0 0 2 3 (59440581089563) true = box12112_26_gram384_right := by decide +kernel

def box12112_26_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram382_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_26_gram478_run0 : Option (Grid 12) := box12112_26_gram478_run0Rows.map Grid.ofRows
theorem box12112_26_gram478_run0_eq : (box12112_26_gram382_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_26_gram478_run0 := by decide +kernel

theorem box12112_26_gram478_run : box12112_26_gram382_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_26_gram478_run0 :=
  box12112_26_gram478_run0_eq

def box12112_26_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram478_run0 0 0 2 8 (-72955536047273) false).map Grid.toRows)
def box12112_26_gram478_left : Option (Grid 12) := box12112_26_gram478_leftRows.map Grid.ofRows
theorem box12112_26_gram478_left_eq : splitChild? row12112Orientation.signs box12112_26_gram478_run0 0 0 2 8 (-72955536047273) false = box12112_26_gram478_left := by decide +kernel

def box12112_26_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram478_run0 0 0 2 8 (-72955536047273) true).map Grid.toRows)
def box12112_26_gram478_right : Option (Grid 12) := box12112_26_gram478_rightRows.map Grid.ofRows
theorem box12112_26_gram478_right_eq : splitChild? row12112Orientation.signs box12112_26_gram478_run0 0 0 2 8 (-72955536047273) true = box12112_26_gram478_right := by decide +kernel

theorem box12112_26_gram479_run : box12112_26_gram478_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram478_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram478_left

def box12112_26_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram478_left 0 0 2 3 (59440581089563) false).map Grid.toRows)
def box12112_26_gram479_left : Option (Grid 12) := box12112_26_gram479_leftRows.map Grid.ofRows
theorem box12112_26_gram479_left_eq : splitChild? row12112Orientation.signs box12112_26_gram478_left 0 0 2 3 (59440581089563) false = box12112_26_gram479_left := by decide +kernel

def box12112_26_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram478_left 0 0 2 3 (59440581089563) true).map Grid.toRows)
def box12112_26_gram479_right : Option (Grid 12) := box12112_26_gram479_rightRows.map Grid.ofRows
theorem box12112_26_gram479_right_eq : splitChild? row12112Orientation.signs box12112_26_gram478_left 0 0 2 3 (59440581089563) true = box12112_26_gram479_right := by decide +kernel

def box12112_26_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram479_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_26_gram501_run0 : Option (Grid 12) := box12112_26_gram501_run0Rows.map Grid.ofRows
theorem box12112_26_gram501_run0_eq : (box12112_26_gram479_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_26_gram501_run0 := by decide +kernel

theorem box12112_26_gram501_run : box12112_26_gram479_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_26_gram501_run0 :=
  box12112_26_gram501_run0_eq

def box12112_26_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram501_run0 0 0 3 6 (-3476440849032) false).map Grid.toRows)
def box12112_26_gram501_left : Option (Grid 12) := box12112_26_gram501_leftRows.map Grid.ofRows
theorem box12112_26_gram501_left_eq : splitChild? row12112Orientation.signs box12112_26_gram501_run0 0 0 3 6 (-3476440849032) false = box12112_26_gram501_left := by decide +kernel

def box12112_26_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram501_run0 0 0 3 6 (-3476440849032) true).map Grid.toRows)
def box12112_26_gram501_right : Option (Grid 12) := box12112_26_gram501_rightRows.map Grid.ofRows
theorem box12112_26_gram501_right_eq : splitChild? row12112Orientation.signs box12112_26_gram501_run0 0 0 3 6 (-3476440849032) true = box12112_26_gram501_right := by decide +kernel

theorem box12112_26_gram628_run : box12112_26_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram0_right

def box12112_26_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram0_right 0 0 3 6 (114441175112711) false).map Grid.toRows)
def box12112_26_gram628_left : Option (Grid 12) := box12112_26_gram628_leftRows.map Grid.ofRows
theorem box12112_26_gram628_left_eq : splitChild? row12112Orientation.signs box12112_26_gram0_right 0 0 3 6 (114441175112711) false = box12112_26_gram628_left := by decide +kernel

def box12112_26_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram0_right 0 0 3 6 (114441175112711) true).map Grid.toRows)
def box12112_26_gram628_right : Option (Grid 12) := box12112_26_gram628_rightRows.map Grid.ofRows
theorem box12112_26_gram628_right_eq : splitChild? row12112Orientation.signs box12112_26_gram0_right 0 0 3 6 (114441175112711) true = box12112_26_gram628_right := by decide +kernel

theorem box12112_26_gram629_run : box12112_26_gram628_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram628_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram628_left

def box12112_26_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram628_left 0 0 2 8 (-118228779992217) false).map Grid.toRows)
def box12112_26_gram629_left : Option (Grid 12) := box12112_26_gram629_leftRows.map Grid.ofRows
theorem box12112_26_gram629_left_eq : splitChild? row12112Orientation.signs box12112_26_gram628_left 0 0 2 8 (-118228779992217) false = box12112_26_gram629_left := by decide +kernel

def box12112_26_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram628_left 0 0 2 8 (-118228779992217) true).map Grid.toRows)
def box12112_26_gram629_right : Option (Grid 12) := box12112_26_gram629_rightRows.map Grid.ofRows
theorem box12112_26_gram629_right_eq : splitChild? row12112Orientation.signs box12112_26_gram628_left 0 0 2 8 (-118228779992217) true = box12112_26_gram629_right := by decide +kernel

def box12112_26_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram629_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_26_gram630_run0 : Option (Grid 12) := box12112_26_gram630_run0Rows.map Grid.ofRows
theorem box12112_26_gram630_run0_eq : (box12112_26_gram629_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_26_gram630_run0 := by decide +kernel

theorem box12112_26_gram630_run : box12112_26_gram629_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_26_gram630_run0 :=
  box12112_26_gram630_run0_eq

def box12112_26_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram630_run0 0 0 2 3 (77768771277367) false).map Grid.toRows)
def box12112_26_gram630_left : Option (Grid 12) := box12112_26_gram630_leftRows.map Grid.ofRows
theorem box12112_26_gram630_left_eq : splitChild? row12112Orientation.signs box12112_26_gram630_run0 0 0 2 3 (77768771277367) false = box12112_26_gram630_left := by decide +kernel

def box12112_26_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram630_run0 0 0 2 3 (77768771277367) true).map Grid.toRows)
def box12112_26_gram630_right : Option (Grid 12) := box12112_26_gram630_rightRows.map Grid.ofRows
theorem box12112_26_gram630_right_eq : splitChild? row12112Orientation.signs box12112_26_gram630_run0 0 0 2 3 (77768771277367) true = box12112_26_gram630_right := by decide +kernel

theorem box12112_26_gram631_run : box12112_26_gram630_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram630_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram630_left

def box12112_26_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram630_left 0 0 3 6 (67274128728014) false).map Grid.toRows)
def box12112_26_gram631_left : Option (Grid 12) := box12112_26_gram631_leftRows.map Grid.ofRows
theorem box12112_26_gram631_left_eq : splitChild? row12112Orientation.signs box12112_26_gram630_left 0 0 3 6 (67274128728014) false = box12112_26_gram631_left := by decide +kernel

def box12112_26_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram630_left 0 0 3 6 (67274128728014) true).map Grid.toRows)
def box12112_26_gram631_right : Option (Grid 12) := box12112_26_gram631_rightRows.map Grid.ofRows
theorem box12112_26_gram631_right_eq : splitChild? row12112Orientation.signs box12112_26_gram630_left 0 0 3 6 (67274128728014) true = box12112_26_gram631_right := by decide +kernel

def box12112_26_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram631_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_26_gram632_run0 : Option (Grid 12) := box12112_26_gram632_run0Rows.map Grid.ofRows
theorem box12112_26_gram632_run0_eq : (box12112_26_gram631_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_26_gram632_run0 := by decide +kernel

theorem box12112_26_gram632_run : box12112_26_gram631_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_26_gram632_run0 :=
  box12112_26_gram632_run0_eq

def box12112_26_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram632_run0 0 0 2 8 (-163502023937162) false).map Grid.toRows)
def box12112_26_gram632_left : Option (Grid 12) := box12112_26_gram632_leftRows.map Grid.ofRows
theorem box12112_26_gram632_left_eq : splitChild? row12112Orientation.signs box12112_26_gram632_run0 0 0 2 8 (-163502023937162) false = box12112_26_gram632_left := by decide +kernel

def box12112_26_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram632_run0 0 0 2 8 (-163502023937162) true).map Grid.toRows)
def box12112_26_gram632_right : Option (Grid 12) := box12112_26_gram632_rightRows.map Grid.ofRows
theorem box12112_26_gram632_right_eq : splitChild? row12112Orientation.signs box12112_26_gram632_run0 0 0 2 8 (-163502023937162) true = box12112_26_gram632_right := by decide +kernel

theorem box12112_26_gram664_run : box12112_26_gram632_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram632_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram632_right

def box12112_26_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram632_right 0 0 2 3 (52725531689847) false).map Grid.toRows)
def box12112_26_gram664_left : Option (Grid 12) := box12112_26_gram664_leftRows.map Grid.ofRows
theorem box12112_26_gram664_left_eq : splitChild? row12112Orientation.signs box12112_26_gram632_right 0 0 2 3 (52725531689847) false = box12112_26_gram664_left := by decide +kernel

def box12112_26_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram632_right 0 0 2 3 (52725531689847) true).map Grid.toRows)
def box12112_26_gram664_right : Option (Grid 12) := box12112_26_gram664_rightRows.map Grid.ofRows
theorem box12112_26_gram664_right_eq : splitChild? row12112Orientation.signs box12112_26_gram632_right 0 0 2 3 (52725531689847) true = box12112_26_gram664_right := by decide +kernel

def box12112_26_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram664_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_26_gram665_run0 : Option (Grid 12) := box12112_26_gram665_run0Rows.map Grid.ofRows
theorem box12112_26_gram665_run0_eq : (box12112_26_gram664_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram665_run0 := by decide +kernel

theorem box12112_26_gram665_run : box12112_26_gram664_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram665_run0 :=
  box12112_26_gram665_run0_eq

def box12112_26_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram665_run0 0 0 3 6 (43690605535665) false).map Grid.toRows)
def box12112_26_gram665_left : Option (Grid 12) := box12112_26_gram665_leftRows.map Grid.ofRows
theorem box12112_26_gram665_left_eq : splitChild? row12112Orientation.signs box12112_26_gram665_run0 0 0 3 6 (43690605535665) false = box12112_26_gram665_left := by decide +kernel

def box12112_26_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram665_run0 0 0 3 6 (43690605535665) true).map Grid.toRows)
def box12112_26_gram665_right : Option (Grid 12) := box12112_26_gram665_rightRows.map Grid.ofRows
theorem box12112_26_gram665_right_eq : splitChild? row12112Orientation.signs box12112_26_gram665_run0 0 0 3 6 (43690605535665) true = box12112_26_gram665_right := by decide +kernel

def box12112_26_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram664_right.bind (run row12112Orientation.signs 2 0x42532130))).map Grid.toRows)
def box12112_26_gram738_run0 : Option (Grid 12) := box12112_26_gram738_run0Rows.map Grid.ofRows
theorem box12112_26_gram738_run0_eq : (box12112_26_gram664_right.bind (run row12112Orientation.signs 2 0x42532130)) = box12112_26_gram738_run0 := by decide +kernel

theorem box12112_26_gram738_run : box12112_26_gram664_right.bind (run row12112Orientation.signs 2 0x42532130) = box12112_26_gram738_run0 :=
  box12112_26_gram738_run0_eq

def box12112_26_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram738_run0 0 0 3 6 (43690605535665) false).map Grid.toRows)
def box12112_26_gram738_left : Option (Grid 12) := box12112_26_gram738_leftRows.map Grid.ofRows
theorem box12112_26_gram738_left_eq : splitChild? row12112Orientation.signs box12112_26_gram738_run0 0 0 3 6 (43690605535665) false = box12112_26_gram738_left := by decide +kernel

def box12112_26_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram738_run0 0 0 3 6 (43690605535665) true).map Grid.toRows)
def box12112_26_gram738_right : Option (Grid 12) := box12112_26_gram738_rightRows.map Grid.ofRows
theorem box12112_26_gram738_right_eq : splitChild? row12112Orientation.signs box12112_26_gram738_run0 0 0 3 6 (43690605535665) true = box12112_26_gram738_right := by decide +kernel

def box12112_26_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram631_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_26_gram807_run0 : Option (Grid 12) := box12112_26_gram807_run0Rows.map Grid.ofRows
theorem box12112_26_gram807_run0_eq : (box12112_26_gram631_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_26_gram807_run0 := by decide +kernel

theorem box12112_26_gram807_run : box12112_26_gram631_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_26_gram807_run0 :=
  box12112_26_gram807_run0_eq

def box12112_26_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram807_run0 0 0 2 8 (-163502023937162) false).map Grid.toRows)
def box12112_26_gram807_left : Option (Grid 12) := box12112_26_gram807_leftRows.map Grid.ofRows
theorem box12112_26_gram807_left_eq : splitChild? row12112Orientation.signs box12112_26_gram807_run0 0 0 2 8 (-163502023937162) false = box12112_26_gram807_left := by decide +kernel

def box12112_26_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram807_run0 0 0 2 8 (-163502023937162) true).map Grid.toRows)
def box12112_26_gram807_right : Option (Grid 12) := box12112_26_gram807_rightRows.map Grid.ofRows
theorem box12112_26_gram807_right_eq : splitChild? row12112Orientation.signs box12112_26_gram807_run0 0 0 2 8 (-163502023937162) true = box12112_26_gram807_right := by decide +kernel

def box12112_26_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram807_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_26_gram829_run0 : Option (Grid 12) := box12112_26_gram829_run0Rows.map Grid.ofRows
theorem box12112_26_gram829_run0_eq : (box12112_26_gram807_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_26_gram829_run0 := by decide +kernel

theorem box12112_26_gram829_run : box12112_26_gram807_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_26_gram829_run0 :=
  box12112_26_gram829_run0_eq

def box12112_26_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram829_run0 0 0 2 3 (52725531689847) false).map Grid.toRows)
def box12112_26_gram829_left : Option (Grid 12) := box12112_26_gram829_leftRows.map Grid.ofRows
theorem box12112_26_gram829_left_eq : splitChild? row12112Orientation.signs box12112_26_gram829_run0 0 0 2 3 (52725531689847) false = box12112_26_gram829_left := by decide +kernel

def box12112_26_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram829_run0 0 0 2 3 (52725531689847) true).map Grid.toRows)
def box12112_26_gram829_right : Option (Grid 12) := box12112_26_gram829_rightRows.map Grid.ofRows
theorem box12112_26_gram829_right_eq : splitChild? row12112Orientation.signs box12112_26_gram829_run0 0 0 2 3 (52725531689847) true = box12112_26_gram829_right := by decide +kernel

def box12112_26_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram829_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_26_gram841_run0 : Option (Grid 12) := box12112_26_gram841_run0Rows.map Grid.ofRows
theorem box12112_26_gram841_run0_eq : (box12112_26_gram829_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram841_run0 := by decide +kernel

theorem box12112_26_gram841_run : box12112_26_gram829_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram841_run0 :=
  box12112_26_gram841_run0_eq

def box12112_26_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram841_run0 0 0 3 6 (90857651920362) false).map Grid.toRows)
def box12112_26_gram841_left : Option (Grid 12) := box12112_26_gram841_leftRows.map Grid.ofRows
theorem box12112_26_gram841_left_eq : splitChild? row12112Orientation.signs box12112_26_gram841_run0 0 0 3 6 (90857651920362) false = box12112_26_gram841_left := by decide +kernel

def box12112_26_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram841_run0 0 0 3 6 (90857651920362) true).map Grid.toRows)
def box12112_26_gram841_right : Option (Grid 12) := box12112_26_gram841_rightRows.map Grid.ofRows
theorem box12112_26_gram841_right_eq : splitChild? row12112Orientation.signs box12112_26_gram841_run0 0 0 3 6 (90857651920362) true = box12112_26_gram841_right := by decide +kernel

def box12112_26_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram629_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_26_gram921_run0 : Option (Grid 12) := box12112_26_gram921_run0Rows.map Grid.ofRows
theorem box12112_26_gram921_run0_eq : (box12112_26_gram629_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram921_run0 := by decide +kernel

theorem box12112_26_gram921_run : box12112_26_gram629_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram921_run0 :=
  box12112_26_gram921_run0_eq

def box12112_26_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram921_run0 0 0 2 3 (91369890962789) false).map Grid.toRows)
def box12112_26_gram921_left : Option (Grid 12) := box12112_26_gram921_leftRows.map Grid.ofRows
theorem box12112_26_gram921_left_eq : splitChild? row12112Orientation.signs box12112_26_gram921_run0 0 0 2 3 (91369890962789) false = box12112_26_gram921_left := by decide +kernel

def box12112_26_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram921_run0 0 0 2 3 (91369890962789) true).map Grid.toRows)
def box12112_26_gram921_right : Option (Grid 12) := box12112_26_gram921_rightRows.map Grid.ofRows
theorem box12112_26_gram921_right_eq : splitChild? row12112Orientation.signs box12112_26_gram921_run0 0 0 2 3 (91369890962789) true = box12112_26_gram921_right := by decide +kernel

theorem box12112_26_gram922_run : box12112_26_gram921_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram921_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram921_left

def box12112_26_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram921_left 0 0 3 6 (67274128728014) false).map Grid.toRows)
def box12112_26_gram922_left : Option (Grid 12) := box12112_26_gram922_leftRows.map Grid.ofRows
theorem box12112_26_gram922_left_eq : splitChild? row12112Orientation.signs box12112_26_gram921_left 0 0 3 6 (67274128728014) false = box12112_26_gram922_left := by decide +kernel

def box12112_26_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram921_left 0 0 3 6 (67274128728014) true).map Grid.toRows)
def box12112_26_gram922_right : Option (Grid 12) := box12112_26_gram922_rightRows.map Grid.ofRows
theorem box12112_26_gram922_right_eq : splitChild? row12112Orientation.signs box12112_26_gram921_left 0 0 3 6 (67274128728014) true = box12112_26_gram922_right := by decide +kernel

def box12112_26_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram922_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_26_gram923_run0 : Option (Grid 12) := box12112_26_gram923_run0Rows.map Grid.ofRows
theorem box12112_26_gram923_run0_eq : (box12112_26_gram922_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_26_gram923_run0 := by decide +kernel

theorem box12112_26_gram923_run : box12112_26_gram922_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_26_gram923_run0 :=
  box12112_26_gram923_run0_eq

def box12112_26_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram923_run0 0 0 2 8 (-72955536047273) false).map Grid.toRows)
def box12112_26_gram923_left : Option (Grid 12) := box12112_26_gram923_leftRows.map Grid.ofRows
theorem box12112_26_gram923_left_eq : splitChild? row12112Orientation.signs box12112_26_gram923_run0 0 0 2 8 (-72955536047273) false = box12112_26_gram923_left := by decide +kernel

def box12112_26_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram923_run0 0 0 2 8 (-72955536047273) true).map Grid.toRows)
def box12112_26_gram923_right : Option (Grid 12) := box12112_26_gram923_rightRows.map Grid.ofRows
theorem box12112_26_gram923_right_eq : splitChild? row12112Orientation.signs box12112_26_gram923_run0 0 0 2 8 (-72955536047273) true = box12112_26_gram923_right := by decide +kernel

theorem box12112_26_gram924_run : box12112_26_gram923_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram923_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram923_left

def box12112_26_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram923_left 0 0 2 3 (59526091532558) false).map Grid.toRows)
def box12112_26_gram924_left : Option (Grid 12) := box12112_26_gram924_leftRows.map Grid.ofRows
theorem box12112_26_gram924_left_eq : splitChild? row12112Orientation.signs box12112_26_gram923_left 0 0 2 3 (59526091532558) false = box12112_26_gram924_left := by decide +kernel

def box12112_26_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram923_left 0 0 2 3 (59526091532558) true).map Grid.toRows)
def box12112_26_gram924_right : Option (Grid 12) := box12112_26_gram924_rightRows.map Grid.ofRows
theorem box12112_26_gram924_right_eq : splitChild? row12112Orientation.signs box12112_26_gram923_left 0 0 2 3 (59526091532558) true = box12112_26_gram924_right := by decide +kernel

theorem box12112_26_gram930_run : box12112_26_gram924_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram924_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram924_right

def box12112_26_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram924_right 0 0 3 6 (43690605535665) false).map Grid.toRows)
def box12112_26_gram930_left : Option (Grid 12) := box12112_26_gram930_leftRows.map Grid.ofRows
theorem box12112_26_gram930_left_eq : splitChild? row12112Orientation.signs box12112_26_gram924_right 0 0 3 6 (43690605535665) false = box12112_26_gram930_left := by decide +kernel

def box12112_26_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram924_right 0 0 3 6 (43690605535665) true).map Grid.toRows)
def box12112_26_gram930_right : Option (Grid 12) := box12112_26_gram930_rightRows.map Grid.ofRows
theorem box12112_26_gram930_right_eq : splitChild? row12112Orientation.signs box12112_26_gram924_right 0 0 3 6 (43690605535665) true = box12112_26_gram930_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
