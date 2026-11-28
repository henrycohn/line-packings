module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_30_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (209329421742506, 209514139695972)))).map Grid.toRows)
def box12112_30_start : Option (Grid 12) := box12112_30_startRows.map Grid.ofRows
theorem box12112_30_start_eq : (some (angleStart row12112Pattern row12112Cuts (209329421742506, 209514139695972))) = box12112_30_start := by decide +kernel

def box12112_30_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_30_gram0_run0 : Option (Grid 12) := box12112_30_gram0_run0Rows.map Grid.ofRows
theorem box12112_30_gram0_run0_eq : (box12112_30_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_30_gram0_run0 := by decide +kernel

theorem box12112_30_gram0_run : box12112_30_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_30_gram0_run0 :=
  box12112_30_gram0_run0_eq

def box12112_30_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram0_run0 0 0 3 6 (21808555706428) false).map Grid.toRows)
def box12112_30_gram0_left : Option (Grid 12) := box12112_30_gram0_leftRows.map Grid.ofRows
theorem box12112_30_gram0_left_eq : splitChild? row12112Orientation.signs box12112_30_gram0_run0 0 0 3 6 (21808555706428) false = box12112_30_gram0_left := by decide +kernel

def box12112_30_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram0_run0 0 0 3 6 (21808555706428) true).map Grid.toRows)
def box12112_30_gram0_right : Option (Grid 12) := box12112_30_gram0_rightRows.map Grid.ofRows
theorem box12112_30_gram0_right_eq : splitChild? row12112Orientation.signs box12112_30_gram0_run0 0 0 3 6 (21808555706428) true = box12112_30_gram0_right := by decide +kernel

theorem box12112_30_gram1_run : box12112_30_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram0_left

def box12112_30_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram0_left 0 0 3 6 (-72044236288344) false).map Grid.toRows)
def box12112_30_gram1_left : Option (Grid 12) := box12112_30_gram1_leftRows.map Grid.ofRows
theorem box12112_30_gram1_left_eq : splitChild? row12112Orientation.signs box12112_30_gram0_left 0 0 3 6 (-72044236288344) false = box12112_30_gram1_left := by decide +kernel

def box12112_30_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram0_left 0 0 3 6 (-72044236288344) true).map Grid.toRows)
def box12112_30_gram1_right : Option (Grid 12) := box12112_30_gram1_rightRows.map Grid.ofRows
theorem box12112_30_gram1_right_eq : splitChild? row12112Orientation.signs box12112_30_gram0_left 0 0 3 6 (-72044236288344) true = box12112_30_gram1_right := by decide +kernel

theorem box12112_30_gram75_run : box12112_30_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1_right

def box12112_30_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1_right 0 0 2 8 (-119695255824787) false).map Grid.toRows)
def box12112_30_gram75_left : Option (Grid 12) := box12112_30_gram75_leftRows.map Grid.ofRows
theorem box12112_30_gram75_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1_right 0 0 2 8 (-119695255824787) false = box12112_30_gram75_left := by decide +kernel

def box12112_30_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1_right 0 0 2 8 (-119695255824787) true).map Grid.toRows)
def box12112_30_gram75_right : Option (Grid 12) := box12112_30_gram75_rightRows.map Grid.ofRows
theorem box12112_30_gram75_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1_right 0 0 2 8 (-119695255824787) true = box12112_30_gram75_right := by decide +kernel

def box12112_30_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram75_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_30_gram76_run0 : Option (Grid 12) := box12112_30_gram76_run0Rows.map Grid.ofRows
theorem box12112_30_gram76_run0_eq : (box12112_30_gram75_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_30_gram76_run0 := by decide +kernel

theorem box12112_30_gram76_run : box12112_30_gram75_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_30_gram76_run0 :=
  box12112_30_gram76_run0_eq

def box12112_30_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram76_run0 0 0 2 3 (77696806742608) false).map Grid.toRows)
def box12112_30_gram76_left : Option (Grid 12) := box12112_30_gram76_leftRows.map Grid.ofRows
theorem box12112_30_gram76_left_eq : splitChild? row12112Orientation.signs box12112_30_gram76_run0 0 0 2 3 (77696806742608) false = box12112_30_gram76_left := by decide +kernel

def box12112_30_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram76_run0 0 0 2 3 (77696806742608) true).map Grid.toRows)
def box12112_30_gram76_right : Option (Grid 12) := box12112_30_gram76_rightRows.map Grid.ofRows
theorem box12112_30_gram76_right_eq : splitChild? row12112Orientation.signs box12112_30_gram76_run0 0 0 2 3 (77696806742608) true = box12112_30_gram76_right := by decide +kernel

def box12112_30_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram76_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_30_gram77_run0 : Option (Grid 12) := box12112_30_gram77_run0Rows.map Grid.ofRows
theorem box12112_30_gram77_run0_eq : (box12112_30_gram76_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_30_gram77_run0 := by decide +kernel

theorem box12112_30_gram77_run : box12112_30_gram76_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_30_gram77_run0 :=
  box12112_30_gram77_run0_eq

def box12112_30_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram77_run0 0 0 3 6 (-25117840290958) false).map Grid.toRows)
def box12112_30_gram77_left : Option (Grid 12) := box12112_30_gram77_leftRows.map Grid.ofRows
theorem box12112_30_gram77_left_eq : splitChild? row12112Orientation.signs box12112_30_gram77_run0 0 0 3 6 (-25117840290958) false = box12112_30_gram77_left := by decide +kernel

def box12112_30_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram77_run0 0 0 3 6 (-25117840290958) true).map Grid.toRows)
def box12112_30_gram77_right : Option (Grid 12) := box12112_30_gram77_rightRows.map Grid.ofRows
theorem box12112_30_gram77_right_eq : splitChild? row12112Orientation.signs box12112_30_gram77_run0 0 0 3 6 (-25117840290958) true = box12112_30_gram77_right := by decide +kernel

theorem box12112_30_gram78_run : box12112_30_gram77_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram77_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram77_left

def box12112_30_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram77_left 0 0 2 8 (-159601902546084) false).map Grid.toRows)
def box12112_30_gram78_left : Option (Grid 12) := box12112_30_gram78_leftRows.map Grid.ofRows
theorem box12112_30_gram78_left_eq : splitChild? row12112Orientation.signs box12112_30_gram77_left 0 0 2 8 (-159601902546084) false = box12112_30_gram78_left := by decide +kernel

def box12112_30_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram77_left 0 0 2 8 (-159601902546084) true).map Grid.toRows)
def box12112_30_gram78_right : Option (Grid 12) := box12112_30_gram78_rightRows.map Grid.ofRows
theorem box12112_30_gram78_right_eq : splitChild? row12112Orientation.signs box12112_30_gram77_left 0 0 2 8 (-159601902546084) true = box12112_30_gram78_right := by decide +kernel

theorem box12112_30_gram96_run : box12112_30_gram78_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram78_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram78_right

def box12112_30_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram78_right 0 0 2 3 (53786589348105) false).map Grid.toRows)
def box12112_30_gram96_left : Option (Grid 12) := box12112_30_gram96_leftRows.map Grid.ofRows
theorem box12112_30_gram96_left_eq : splitChild? row12112Orientation.signs box12112_30_gram78_right 0 0 2 3 (53786589348105) false = box12112_30_gram96_left := by decide +kernel

def box12112_30_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram78_right 0 0 2 3 (53786589348105) true).map Grid.toRows)
def box12112_30_gram96_right : Option (Grid 12) := box12112_30_gram96_rightRows.map Grid.ofRows
theorem box12112_30_gram96_right_eq : splitChild? row12112Orientation.signs box12112_30_gram78_right 0 0 2 3 (53786589348105) true = box12112_30_gram96_right := by decide +kernel

def box12112_30_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram96_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_30_gram97_run0 : Option (Grid 12) := box12112_30_gram97_run0Rows.map Grid.ofRows
theorem box12112_30_gram97_run0_eq : (box12112_30_gram96_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_30_gram97_run0 := by decide +kernel

theorem box12112_30_gram97_run : box12112_30_gram96_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_30_gram97_run0 :=
  box12112_30_gram97_run0_eq

def box12112_30_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram97_run0 0 0 3 6 (-48581038289651) false).map Grid.toRows)
def box12112_30_gram97_left : Option (Grid 12) := box12112_30_gram97_leftRows.map Grid.ofRows
theorem box12112_30_gram97_left_eq : splitChild? row12112Orientation.signs box12112_30_gram97_run0 0 0 3 6 (-48581038289651) false = box12112_30_gram97_left := by decide +kernel

def box12112_30_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram97_run0 0 0 3 6 (-48581038289651) true).map Grid.toRows)
def box12112_30_gram97_right : Option (Grid 12) := box12112_30_gram97_rightRows.map Grid.ofRows
theorem box12112_30_gram97_right_eq : splitChild? row12112Orientation.signs box12112_30_gram97_run0 0 0 3 6 (-48581038289651) true = box12112_30_gram97_right := by decide +kernel

def box12112_30_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram97_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130))).map Grid.toRows)
def box12112_30_gram121_run0 : Option (Grid 12) := box12112_30_gram121_run0Rows.map Grid.ofRows
theorem box12112_30_gram121_run0_eq : (box12112_30_gram97_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130)) = box12112_30_gram121_run0 := by decide +kernel

theorem box12112_30_gram121_run : box12112_30_gram97_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130) = box12112_30_gram121_run0 :=
  box12112_30_gram121_run0_eq

def box12112_30_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram121_run0 0 0 2 8 (-139648579185436) false).map Grid.toRows)
def box12112_30_gram121_left : Option (Grid 12) := box12112_30_gram121_leftRows.map Grid.ofRows
theorem box12112_30_gram121_left_eq : splitChild? row12112Orientation.signs box12112_30_gram121_run0 0 0 2 8 (-139648579185436) false = box12112_30_gram121_left := by decide +kernel

def box12112_30_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram121_run0 0 0 2 8 (-139648579185436) true).map Grid.toRows)
def box12112_30_gram121_right : Option (Grid 12) := box12112_30_gram121_rightRows.map Grid.ofRows
theorem box12112_30_gram121_right_eq : splitChild? row12112Orientation.signs box12112_30_gram121_run0 0 0 2 8 (-139648579185436) true = box12112_30_gram121_right := by decide +kernel

theorem box12112_30_gram122_run : box12112_30_gram121_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram121_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram121_left

def box12112_30_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram121_left 0 0 2 3 (41831480650853) false).map Grid.toRows)
def box12112_30_gram122_left : Option (Grid 12) := box12112_30_gram122_leftRows.map Grid.ofRows
theorem box12112_30_gram122_left_eq : splitChild? row12112Orientation.signs box12112_30_gram121_left 0 0 2 3 (41831480650853) false = box12112_30_gram122_left := by decide +kernel

def box12112_30_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram121_left 0 0 2 3 (41831480650853) true).map Grid.toRows)
def box12112_30_gram122_right : Option (Grid 12) := box12112_30_gram122_rightRows.map Grid.ofRows
theorem box12112_30_gram122_right_eq : splitChild? row12112Orientation.signs box12112_30_gram121_left 0 0 2 3 (41831480650853) true = box12112_30_gram122_right := by decide +kernel

def box12112_30_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram122_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_30_gram123_run0 : Option (Grid 12) := box12112_30_gram123_run0Rows.map Grid.ofRows
theorem box12112_30_gram123_run0_eq : (box12112_30_gram122_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram123_run0 := by decide +kernel

theorem box12112_30_gram123_run : box12112_30_gram122_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram123_run0 :=
  box12112_30_gram123_run0_eq

def box12112_30_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram123_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
def box12112_30_gram123_left : Option (Grid 12) := box12112_30_gram123_leftRows.map Grid.ofRows
theorem box12112_30_gram123_left_eq : splitChild? row12112Orientation.signs box12112_30_gram123_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram123_left := by decide +kernel

def box12112_30_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram123_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
def box12112_30_gram123_right : Option (Grid 12) := box12112_30_gram123_rightRows.map Grid.ofRows
theorem box12112_30_gram123_right_eq : splitChild? row12112Orientation.signs box12112_30_gram123_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram123_right := by decide +kernel

def box12112_30_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram77_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
def box12112_30_gram193_run0 : Option (Grid 12) := box12112_30_gram193_run0Rows.map Grid.ofRows
theorem box12112_30_gram193_run0_eq : (box12112_30_gram77_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_30_gram193_run0 := by decide +kernel

theorem box12112_30_gram193_run : box12112_30_gram77_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_30_gram193_run0 :=
  box12112_30_gram193_run0_eq

def box12112_30_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram193_run0 0 0 2 8 (-164604697760380) false).map Grid.toRows)
def box12112_30_gram193_left : Option (Grid 12) := box12112_30_gram193_leftRows.map Grid.ofRows
theorem box12112_30_gram193_left_eq : splitChild? row12112Orientation.signs box12112_30_gram193_run0 0 0 2 8 (-164604697760380) false = box12112_30_gram193_left := by decide +kernel

def box12112_30_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram193_run0 0 0 2 8 (-164604697760380) true).map Grid.toRows)
def box12112_30_gram193_right : Option (Grid 12) := box12112_30_gram193_rightRows.map Grid.ofRows
theorem box12112_30_gram193_right_eq : splitChild? row12112Orientation.signs box12112_30_gram193_run0 0 0 2 8 (-164604697760380) true = box12112_30_gram193_right := by decide +kernel

theorem box12112_30_gram195_run : box12112_30_gram193_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram193_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram193_right

def box12112_30_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram193_right 0 0 2 3 (53786589348105) false).map Grid.toRows)
def box12112_30_gram195_left : Option (Grid 12) := box12112_30_gram195_leftRows.map Grid.ofRows
theorem box12112_30_gram195_left_eq : splitChild? row12112Orientation.signs box12112_30_gram193_right 0 0 2 3 (53786589348105) false = box12112_30_gram195_left := by decide +kernel

def box12112_30_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram193_right 0 0 2 3 (53786589348105) true).map Grid.toRows)
def box12112_30_gram195_right : Option (Grid 12) := box12112_30_gram195_rightRows.map Grid.ofRows
theorem box12112_30_gram195_right_eq : splitChild? row12112Orientation.signs box12112_30_gram193_right 0 0 2 3 (53786589348105) true = box12112_30_gram195_right := by decide +kernel

def box12112_30_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram195_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_30_gram196_run0 : Option (Grid 12) := box12112_30_gram196_run0Rows.map Grid.ofRows
theorem box12112_30_gram196_run0_eq : (box12112_30_gram195_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram196_run0 := by decide +kernel

theorem box12112_30_gram196_run : box12112_30_gram195_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram196_run0 :=
  box12112_30_gram196_run0_eq

def box12112_30_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram196_run0 0 0 3 6 (-1654642292265) false).map Grid.toRows)
def box12112_30_gram196_left : Option (Grid 12) := box12112_30_gram196_leftRows.map Grid.ofRows
theorem box12112_30_gram196_left_eq : splitChild? row12112Orientation.signs box12112_30_gram196_run0 0 0 3 6 (-1654642292265) false = box12112_30_gram196_left := by decide +kernel

def box12112_30_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram196_run0 0 0 3 6 (-1654642292265) true).map Grid.toRows)
def box12112_30_gram196_right : Option (Grid 12) := box12112_30_gram196_rightRows.map Grid.ofRows
theorem box12112_30_gram196_right_eq : splitChild? row12112Orientation.signs box12112_30_gram196_run0 0 0 3 6 (-1654642292265) true = box12112_30_gram196_right := by decide +kernel

def box12112_30_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram196_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_30_gram197_run0 : Option (Grid 12) := box12112_30_gram197_run0Rows.map Grid.ofRows
theorem box12112_30_gram197_run0_eq : (box12112_30_gram196_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_30_gram197_run0 := by decide +kernel

theorem box12112_30_gram197_run : box12112_30_gram196_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_30_gram197_run0 :=
  box12112_30_gram197_run0_eq

def box12112_30_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram197_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
def box12112_30_gram197_left : Option (Grid 12) := box12112_30_gram197_leftRows.map Grid.ofRows
theorem box12112_30_gram197_left_eq : splitChild? row12112Orientation.signs box12112_30_gram197_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram197_left := by decide +kernel

def box12112_30_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram197_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
def box12112_30_gram197_right : Option (Grid 12) := box12112_30_gram197_rightRows.map Grid.ofRows
theorem box12112_30_gram197_right_eq : splitChild? row12112Orientation.signs box12112_30_gram197_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram197_right := by decide +kernel

def box12112_30_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram197_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
def box12112_30_gram198_run0 : Option (Grid 12) := box12112_30_gram198_run0Rows.map Grid.ofRows
theorem box12112_30_gram198_run0_eq : (box12112_30_gram197_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_30_gram198_run0 := by decide +kernel

theorem box12112_30_gram198_run : box12112_30_gram197_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_30_gram198_run0 :=
  box12112_30_gram198_run0_eq

def box12112_30_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram198_run0 0 0 2 3 (41831480650853) false).map Grid.toRows)
def box12112_30_gram198_left : Option (Grid 12) := box12112_30_gram198_leftRows.map Grid.ofRows
theorem box12112_30_gram198_left_eq : splitChild? row12112Orientation.signs box12112_30_gram198_run0 0 0 2 3 (41831480650853) false = box12112_30_gram198_left := by decide +kernel

def box12112_30_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram198_run0 0 0 2 3 (41831480650853) true).map Grid.toRows)
def box12112_30_gram198_right : Option (Grid 12) := box12112_30_gram198_rightRows.map Grid.ofRows
theorem box12112_30_gram198_right_eq : splitChild? row12112Orientation.signs box12112_30_gram198_run0 0 0 2 3 (41831480650853) true = box12112_30_gram198_right := by decide +kernel

def box12112_30_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram198_left.bind (run row12112Orientation.signs 8 0x72857532728575327563763272836532))).map Grid.toRows)
def box12112_30_gram199_run0 : Option (Grid 12) := box12112_30_gram199_run0Rows.map Grid.ofRows
theorem box12112_30_gram199_run0_eq : (box12112_30_gram198_left.bind (run row12112Orientation.signs 8 0x72857532728575327563763272836532)) = box12112_30_gram199_run0 := by decide +kernel

theorem box12112_30_gram199_run : box12112_30_gram198_left.bind (run row12112Orientation.signs 8 0x72857532728575327563763272836532) = box12112_30_gram199_run0 :=
  box12112_30_gram199_run0_eq

def box12112_30_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram199_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
def box12112_30_gram199_left : Option (Grid 12) := box12112_30_gram199_leftRows.map Grid.ofRows
theorem box12112_30_gram199_left_eq : splitChild? row12112Orientation.signs box12112_30_gram199_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram199_left := by decide +kernel

def box12112_30_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram199_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
def box12112_30_gram199_right : Option (Grid 12) := box12112_30_gram199_rightRows.map Grid.ofRows
theorem box12112_30_gram199_right_eq : splitChild? row12112Orientation.signs box12112_30_gram199_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram199_right := by decide +kernel

def box12112_30_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram196_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
def box12112_30_gram272_run0 : Option (Grid 12) := box12112_30_gram272_run0Rows.map Grid.ofRows
theorem box12112_30_gram272_run0_eq : (box12112_30_gram196_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_30_gram272_run0 := by decide +kernel

theorem box12112_30_gram272_run : box12112_30_gram196_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_30_gram272_run0 :=
  box12112_30_gram272_run0_eq

def box12112_30_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram272_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
def box12112_30_gram272_left : Option (Grid 12) := box12112_30_gram272_leftRows.map Grid.ofRows
theorem box12112_30_gram272_left_eq : splitChild? row12112Orientation.signs box12112_30_gram272_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram272_left := by decide +kernel

def box12112_30_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram272_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
def box12112_30_gram272_right : Option (Grid 12) := box12112_30_gram272_rightRows.map Grid.ofRows
theorem box12112_30_gram272_right_eq : splitChild? row12112Orientation.signs box12112_30_gram272_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram272_right := by decide +kernel

theorem box12112_30_gram273_run : box12112_30_gram272_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram272_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram272_left

def box12112_30_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram272_left 0 0 2 3 (41831480650853) false).map Grid.toRows)
def box12112_30_gram273_left : Option (Grid 12) := box12112_30_gram273_leftRows.map Grid.ofRows
theorem box12112_30_gram273_left_eq : splitChild? row12112Orientation.signs box12112_30_gram272_left 0 0 2 3 (41831480650853) false = box12112_30_gram273_left := by decide +kernel

def box12112_30_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram272_left 0 0 2 3 (41831480650853) true).map Grid.toRows)
def box12112_30_gram273_right : Option (Grid 12) := box12112_30_gram273_rightRows.map Grid.ofRows
theorem box12112_30_gram273_right_eq : splitChild? row12112Orientation.signs box12112_30_gram272_left 0 0 2 3 (41831480650853) true = box12112_30_gram273_right := by decide +kernel

def box12112_30_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram195_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
def box12112_30_gram331_run0 : Option (Grid 12) := box12112_30_gram331_run0Rows.map Grid.ofRows
theorem box12112_30_gram331_run0_eq : (box12112_30_gram195_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_30_gram331_run0 := by decide +kernel

theorem box12112_30_gram331_run : box12112_30_gram195_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_30_gram331_run0 :=
  box12112_30_gram331_run0_eq

def box12112_30_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram331_run0 0 0 3 6 (-1654642292265) false).map Grid.toRows)
def box12112_30_gram331_left : Option (Grid 12) := box12112_30_gram331_leftRows.map Grid.ofRows
theorem box12112_30_gram331_left_eq : splitChild? row12112Orientation.signs box12112_30_gram331_run0 0 0 3 6 (-1654642292265) false = box12112_30_gram331_left := by decide +kernel

def box12112_30_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram331_run0 0 0 3 6 (-1654642292265) true).map Grid.toRows)
def box12112_30_gram331_right : Option (Grid 12) := box12112_30_gram331_rightRows.map Grid.ofRows
theorem box12112_30_gram331_right_eq : splitChild? row12112Orientation.signs box12112_30_gram331_run0 0 0 3 6 (-1654642292265) true = box12112_30_gram331_right := by decide +kernel

def box12112_30_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram75_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_30_gram379_run0 : Option (Grid 12) := box12112_30_gram379_run0Rows.map Grid.ofRows
theorem box12112_30_gram379_run0_eq : (box12112_30_gram75_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_30_gram379_run0 := by decide +kernel

theorem box12112_30_gram379_run : box12112_30_gram75_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_30_gram379_run0 :=
  box12112_30_gram379_run0_eq

def box12112_30_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram379_run0 0 0 2 3 (92844671821117) false).map Grid.toRows)
def box12112_30_gram379_left : Option (Grid 12) := box12112_30_gram379_leftRows.map Grid.ofRows
theorem box12112_30_gram379_left_eq : splitChild? row12112Orientation.signs box12112_30_gram379_run0 0 0 2 3 (92844671821117) false = box12112_30_gram379_left := by decide +kernel

def box12112_30_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram379_run0 0 0 2 3 (92844671821117) true).map Grid.toRows)
def box12112_30_gram379_right : Option (Grid 12) := box12112_30_gram379_rightRows.map Grid.ofRows
theorem box12112_30_gram379_right_eq : splitChild? row12112Orientation.signs box12112_30_gram379_run0 0 0 2 3 (92844671821117) true = box12112_30_gram379_right := by decide +kernel

def box12112_30_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram379_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_30_gram380_run0 : Option (Grid 12) := box12112_30_gram380_run0Rows.map Grid.ofRows
theorem box12112_30_gram380_run0_eq : (box12112_30_gram379_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_30_gram380_run0 := by decide +kernel

theorem box12112_30_gram380_run : box12112_30_gram379_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_30_gram380_run0 :=
  box12112_30_gram380_run0_eq

def box12112_30_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram380_run0 0 0 3 6 (-25117840290958) false).map Grid.toRows)
def box12112_30_gram380_left : Option (Grid 12) := box12112_30_gram380_leftRows.map Grid.ofRows
theorem box12112_30_gram380_left_eq : splitChild? row12112Orientation.signs box12112_30_gram380_run0 0 0 3 6 (-25117840290958) false = box12112_30_gram380_left := by decide +kernel

def box12112_30_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram380_run0 0 0 3 6 (-25117840290958) true).map Grid.toRows)
def box12112_30_gram380_right : Option (Grid 12) := box12112_30_gram380_rightRows.map Grid.ofRows
theorem box12112_30_gram380_right_eq : splitChild? row12112Orientation.signs box12112_30_gram380_run0 0 0 3 6 (-25117840290958) true = box12112_30_gram380_right := by decide +kernel

def box12112_30_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_30_gram381_run0 : Option (Grid 12) := box12112_30_gram381_run0Rows.map Grid.ofRows
theorem box12112_30_gram381_run0_eq : (box12112_30_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_30_gram381_run0 := by decide +kernel

theorem box12112_30_gram381_run : box12112_30_gram380_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_30_gram381_run0 :=
  box12112_30_gram381_run0_eq

def box12112_30_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram381_run0 0 0 2 8 (-74785813889195) false).map Grid.toRows)
def box12112_30_gram381_left : Option (Grid 12) := box12112_30_gram381_leftRows.map Grid.ofRows
theorem box12112_30_gram381_left_eq : splitChild? row12112Orientation.signs box12112_30_gram381_run0 0 0 2 8 (-74785813889195) false = box12112_30_gram381_left := by decide +kernel

def box12112_30_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram381_run0 0 0 2 8 (-74785813889195) true).map Grid.toRows)
def box12112_30_gram381_right : Option (Grid 12) := box12112_30_gram381_rightRows.map Grid.ofRows
theorem box12112_30_gram381_right_eq : splitChild? row12112Orientation.signs box12112_30_gram381_run0 0 0 2 8 (-74785813889195) true = box12112_30_gram381_right := by decide +kernel

theorem box12112_30_gram382_run : box12112_30_gram381_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram381_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram381_left

def box12112_30_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram381_left 0 0 2 3 (61360521887359) false).map Grid.toRows)
def box12112_30_gram382_left : Option (Grid 12) := box12112_30_gram382_leftRows.map Grid.ofRows
theorem box12112_30_gram382_left_eq : splitChild? row12112Orientation.signs box12112_30_gram381_left 0 0 2 3 (61360521887359) false = box12112_30_gram382_left := by decide +kernel

def box12112_30_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram381_left 0 0 2 3 (61360521887359) true).map Grid.toRows)
def box12112_30_gram382_right : Option (Grid 12) := box12112_30_gram382_rightRows.map Grid.ofRows
theorem box12112_30_gram382_right_eq : splitChild? row12112Orientation.signs box12112_30_gram381_left 0 0 2 3 (61360521887359) true = box12112_30_gram382_right := by decide +kernel

def box12112_30_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram382_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_30_gram383_run0 : Option (Grid 12) := box12112_30_gram383_run0Rows.map Grid.ofRows
theorem box12112_30_gram383_run0_eq : (box12112_30_gram382_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_30_gram383_run0 := by decide +kernel

theorem box12112_30_gram383_run : box12112_30_gram382_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_30_gram383_run0 :=
  box12112_30_gram383_run0_eq

def box12112_30_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram383_run0 0 0 3 6 (-48581038289651) false).map Grid.toRows)
def box12112_30_gram383_left : Option (Grid 12) := box12112_30_gram383_leftRows.map Grid.ofRows
theorem box12112_30_gram383_left_eq : splitChild? row12112Orientation.signs box12112_30_gram383_run0 0 0 3 6 (-48581038289651) false = box12112_30_gram383_left := by decide +kernel

def box12112_30_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram383_run0 0 0 3 6 (-48581038289651) true).map Grid.toRows)
def box12112_30_gram383_right : Option (Grid 12) := box12112_30_gram383_rightRows.map Grid.ofRows
theorem box12112_30_gram383_right_eq : splitChild? row12112Orientation.signs box12112_30_gram383_run0 0 0 3 6 (-48581038289651) true = box12112_30_gram383_right := by decide +kernel

def box12112_30_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram380_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
def box12112_30_gram506_run0 : Option (Grid 12) := box12112_30_gram506_run0Rows.map Grid.ofRows
theorem box12112_30_gram506_run0_eq : (box12112_30_gram380_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_30_gram506_run0 := by decide +kernel

theorem box12112_30_gram506_run : box12112_30_gram380_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_30_gram506_run0 :=
  box12112_30_gram506_run0_eq

def box12112_30_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram506_run0 0 0 2 8 (-74785813889195) false).map Grid.toRows)
def box12112_30_gram506_left : Option (Grid 12) := box12112_30_gram506_leftRows.map Grid.ofRows
theorem box12112_30_gram506_left_eq : splitChild? row12112Orientation.signs box12112_30_gram506_run0 0 0 2 8 (-74785813889195) false = box12112_30_gram506_left := by decide +kernel

def box12112_30_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram506_run0 0 0 2 8 (-74785813889195) true).map Grid.toRows)
def box12112_30_gram506_right : Option (Grid 12) := box12112_30_gram506_rightRows.map Grid.ofRows
theorem box12112_30_gram506_right_eq : splitChild? row12112Orientation.signs box12112_30_gram506_run0 0 0 2 8 (-74785813889195) true = box12112_30_gram506_right := by decide +kernel

theorem box12112_30_gram507_run : box12112_30_gram506_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram506_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram506_left

def box12112_30_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram506_left 0 0 2 3 (61360521887359) false).map Grid.toRows)
def box12112_30_gram507_left : Option (Grid 12) := box12112_30_gram507_leftRows.map Grid.ofRows
theorem box12112_30_gram507_left_eq : splitChild? row12112Orientation.signs box12112_30_gram506_left 0 0 2 3 (61360521887359) false = box12112_30_gram507_left := by decide +kernel

def box12112_30_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram506_left 0 0 2 3 (61360521887359) true).map Grid.toRows)
def box12112_30_gram507_right : Option (Grid 12) := box12112_30_gram507_rightRows.map Grid.ofRows
theorem box12112_30_gram507_right_eq : splitChild? row12112Orientation.signs box12112_30_gram506_left 0 0 2 3 (61360521887359) true = box12112_30_gram507_right := by decide +kernel

def box12112_30_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram507_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_30_gram537_run0 : Option (Grid 12) := box12112_30_gram537_run0Rows.map Grid.ofRows
theorem box12112_30_gram537_run0_eq : (box12112_30_gram507_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_30_gram537_run0 := by decide +kernel

theorem box12112_30_gram537_run : box12112_30_gram507_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_30_gram537_run0 :=
  box12112_30_gram537_run0_eq

def box12112_30_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram537_run0 0 0 3 6 (-1654642292265) false).map Grid.toRows)
def box12112_30_gram537_left : Option (Grid 12) := box12112_30_gram537_leftRows.map Grid.ofRows
theorem box12112_30_gram537_left_eq : splitChild? row12112Orientation.signs box12112_30_gram537_run0 0 0 3 6 (-1654642292265) false = box12112_30_gram537_left := by decide +kernel

def box12112_30_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram537_run0 0 0 3 6 (-1654642292265) true).map Grid.toRows)
def box12112_30_gram537_right : Option (Grid 12) := box12112_30_gram537_rightRows.map Grid.ofRows
theorem box12112_30_gram537_right_eq : splitChild? row12112Orientation.signs box12112_30_gram537_run0 0 0 3 6 (-1654642292265) true = box12112_30_gram537_right := by decide +kernel

def box12112_30_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram537_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
def box12112_30_gram593_run0 : Option (Grid 12) := box12112_30_gram593_run0Rows.map Grid.ofRows
theorem box12112_30_gram593_run0_eq : (box12112_30_gram537_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_30_gram593_run0 := by decide +kernel

theorem box12112_30_gram593_run : box12112_30_gram537_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_30_gram593_run0 :=
  box12112_30_gram593_run0_eq

def box12112_30_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram593_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
def box12112_30_gram593_left : Option (Grid 12) := box12112_30_gram593_leftRows.map Grid.ofRows
theorem box12112_30_gram593_left_eq : splitChild? row12112Orientation.signs box12112_30_gram593_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram593_left := by decide +kernel

def box12112_30_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram593_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
def box12112_30_gram593_right : Option (Grid 12) := box12112_30_gram593_rightRows.map Grid.ofRows
theorem box12112_30_gram593_right_eq : splitChild? row12112Orientation.signs box12112_30_gram593_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram593_right := by decide +kernel

theorem box12112_30_gram684_run : box12112_30_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram0_right

def box12112_30_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram0_right 0 0 3 6 (115661347701200) false).map Grid.toRows)
def box12112_30_gram684_left : Option (Grid 12) := box12112_30_gram684_leftRows.map Grid.ofRows
theorem box12112_30_gram684_left_eq : splitChild? row12112Orientation.signs box12112_30_gram0_right 0 0 3 6 (115661347701200) false = box12112_30_gram684_left := by decide +kernel

def box12112_30_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram0_right 0 0 3 6 (115661347701200) true).map Grid.toRows)
def box12112_30_gram684_right : Option (Grid 12) := box12112_30_gram684_rightRows.map Grid.ofRows
theorem box12112_30_gram684_right_eq : splitChild? row12112Orientation.signs box12112_30_gram0_right 0 0 3 6 (115661347701200) true = box12112_30_gram684_right := by decide +kernel

theorem box12112_30_gram685_run : box12112_30_gram684_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram684_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram684_left

def box12112_30_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram684_left 0 0 2 8 (-119695255824787) false).map Grid.toRows)
def box12112_30_gram685_left : Option (Grid 12) := box12112_30_gram685_leftRows.map Grid.ofRows
theorem box12112_30_gram685_left_eq : splitChild? row12112Orientation.signs box12112_30_gram684_left 0 0 2 8 (-119695255824787) false = box12112_30_gram685_left := by decide +kernel

def box12112_30_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram684_left 0 0 2 8 (-119695255824787) true).map Grid.toRows)
def box12112_30_gram685_right : Option (Grid 12) := box12112_30_gram685_rightRows.map Grid.ofRows
theorem box12112_30_gram685_right_eq : splitChild? row12112Orientation.signs box12112_30_gram684_left 0 0 2 8 (-119695255824787) true = box12112_30_gram685_right := by decide +kernel

def box12112_30_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram685_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_30_gram686_run0 : Option (Grid 12) := box12112_30_gram686_run0Rows.map Grid.ofRows
theorem box12112_30_gram686_run0_eq : (box12112_30_gram685_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_30_gram686_run0 := by decide +kernel

theorem box12112_30_gram686_run : box12112_30_gram685_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_30_gram686_run0 :=
  box12112_30_gram686_run0_eq

def box12112_30_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram686_run0 0 0 2 3 (77696806742608) false).map Grid.toRows)
def box12112_30_gram686_left : Option (Grid 12) := box12112_30_gram686_leftRows.map Grid.ofRows
theorem box12112_30_gram686_left_eq : splitChild? row12112Orientation.signs box12112_30_gram686_run0 0 0 2 3 (77696806742608) false = box12112_30_gram686_left := by decide +kernel

def box12112_30_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram686_run0 0 0 2 3 (77696806742608) true).map Grid.toRows)
def box12112_30_gram686_right : Option (Grid 12) := box12112_30_gram686_rightRows.map Grid.ofRows
theorem box12112_30_gram686_right_eq : splitChild? row12112Orientation.signs box12112_30_gram686_run0 0 0 2 3 (77696806742608) true = box12112_30_gram686_right := by decide +kernel

theorem box12112_30_gram687_run : box12112_30_gram686_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram686_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram686_left

def box12112_30_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram686_left 0 0 3 6 (68734951703814) false).map Grid.toRows)
def box12112_30_gram687_left : Option (Grid 12) := box12112_30_gram687_leftRows.map Grid.ofRows
theorem box12112_30_gram687_left_eq : splitChild? row12112Orientation.signs box12112_30_gram686_left 0 0 3 6 (68734951703814) false = box12112_30_gram687_left := by decide +kernel

def box12112_30_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram686_left 0 0 3 6 (68734951703814) true).map Grid.toRows)
def box12112_30_gram687_right : Option (Grid 12) := box12112_30_gram687_rightRows.map Grid.ofRows
theorem box12112_30_gram687_right_eq : splitChild? row12112Orientation.signs box12112_30_gram686_left 0 0 3 6 (68734951703814) true = box12112_30_gram687_right := by decide +kernel

def box12112_30_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram687_left.bind (run row12112Orientation.signs 3 0x613086736032))).map Grid.toRows)
def box12112_30_gram688_run0 : Option (Grid 12) := box12112_30_gram688_run0Rows.map Grid.ofRows
theorem box12112_30_gram688_run0_eq : (box12112_30_gram687_left.bind (run row12112Orientation.signs 3 0x613086736032)) = box12112_30_gram688_run0 := by decide +kernel

theorem box12112_30_gram688_run : box12112_30_gram687_left.bind (run row12112Orientation.signs 3 0x613086736032) = box12112_30_gram688_run0 :=
  box12112_30_gram688_run0_eq

def box12112_30_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram688_run0 0 0 2 8 (-164604697760380) false).map Grid.toRows)
def box12112_30_gram688_left : Option (Grid 12) := box12112_30_gram688_leftRows.map Grid.ofRows
theorem box12112_30_gram688_left_eq : splitChild? row12112Orientation.signs box12112_30_gram688_run0 0 0 2 8 (-164604697760380) false = box12112_30_gram688_left := by decide +kernel

def box12112_30_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram688_run0 0 0 2 8 (-164604697760380) true).map Grid.toRows)
def box12112_30_gram688_right : Option (Grid 12) := box12112_30_gram688_rightRows.map Grid.ofRows
theorem box12112_30_gram688_right_eq : splitChild? row12112Orientation.signs box12112_30_gram688_run0 0 0 2 8 (-164604697760380) true = box12112_30_gram688_right := by decide +kernel

theorem box12112_30_gram690_run : box12112_30_gram688_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram688_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram688_right

def box12112_30_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram688_right 0 0 2 3 (53786589348105) false).map Grid.toRows)
def box12112_30_gram690_left : Option (Grid 12) := box12112_30_gram690_leftRows.map Grid.ofRows
theorem box12112_30_gram690_left_eq : splitChild? row12112Orientation.signs box12112_30_gram688_right 0 0 2 3 (53786589348105) false = box12112_30_gram690_left := by decide +kernel

def box12112_30_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram688_right 0 0 2 3 (53786589348105) true).map Grid.toRows)
def box12112_30_gram690_right : Option (Grid 12) := box12112_30_gram690_rightRows.map Grid.ofRows
theorem box12112_30_gram690_right_eq : splitChild? row12112Orientation.signs box12112_30_gram688_right 0 0 2 3 (53786589348105) true = box12112_30_gram690_right := by decide +kernel

def box12112_30_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram690_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_30_gram691_run0 : Option (Grid 12) := box12112_30_gram691_run0Rows.map Grid.ofRows
theorem box12112_30_gram691_run0_eq : (box12112_30_gram690_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram691_run0 := by decide +kernel

theorem box12112_30_gram691_run : box12112_30_gram690_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram691_run0 :=
  box12112_30_gram691_run0_eq

def box12112_30_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram691_run0 0 0 3 6 (45271753705121) false).map Grid.toRows)
def box12112_30_gram691_left : Option (Grid 12) := box12112_30_gram691_leftRows.map Grid.ofRows
theorem box12112_30_gram691_left_eq : splitChild? row12112Orientation.signs box12112_30_gram691_run0 0 0 3 6 (45271753705121) false = box12112_30_gram691_left := by decide +kernel

def box12112_30_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram691_run0 0 0 3 6 (45271753705121) true).map Grid.toRows)
def box12112_30_gram691_right : Option (Grid 12) := box12112_30_gram691_rightRows.map Grid.ofRows
theorem box12112_30_gram691_right_eq : splitChild? row12112Orientation.signs box12112_30_gram691_run0 0 0 3 6 (45271753705121) true = box12112_30_gram691_right := by decide +kernel

def box12112_30_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram691_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
def box12112_30_gram692_run0 : Option (Grid 12) := box12112_30_gram692_run0Rows.map Grid.ofRows
theorem box12112_30_gram692_run0_eq : (box12112_30_gram691_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_30_gram692_run0 := by decide +kernel

theorem box12112_30_gram692_run : box12112_30_gram691_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_30_gram692_run0 :=
  box12112_30_gram692_run0_eq

def box12112_30_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram692_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
def box12112_30_gram692_left : Option (Grid 12) := box12112_30_gram692_leftRows.map Grid.ofRows
theorem box12112_30_gram692_left_eq : splitChild? row12112Orientation.signs box12112_30_gram692_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram692_left := by decide +kernel

def box12112_30_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram692_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
def box12112_30_gram692_right : Option (Grid 12) := box12112_30_gram692_rightRows.map Grid.ofRows
theorem box12112_30_gram692_right_eq : splitChild? row12112Orientation.signs box12112_30_gram692_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram692_right := by decide +kernel

def box12112_30_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram691_right.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132))).map Grid.toRows)
def box12112_30_gram741_run0 : Option (Grid 12) := box12112_30_gram741_run0Rows.map Grid.ofRows
theorem box12112_30_gram741_run0_eq : (box12112_30_gram691_right.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132)) = box12112_30_gram741_run0 := by decide +kernel

theorem box12112_30_gram741_run : box12112_30_gram691_right.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132) = box12112_30_gram741_run0 :=
  box12112_30_gram741_run0_eq

def box12112_30_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram741_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
def box12112_30_gram741_left : Option (Grid 12) := box12112_30_gram741_leftRows.map Grid.ofRows
theorem box12112_30_gram741_left_eq : splitChild? row12112Orientation.signs box12112_30_gram741_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram741_left := by decide +kernel

def box12112_30_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram741_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
def box12112_30_gram741_right : Option (Grid 12) := box12112_30_gram741_rightRows.map Grid.ofRows
theorem box12112_30_gram741_right_eq : splitChild? row12112Orientation.signs box12112_30_gram741_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram741_right := by decide +kernel

def box12112_30_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram690_right.bind (run row12112Orientation.signs 2 0x42532130))).map Grid.toRows)
def box12112_30_gram784_run0 : Option (Grid 12) := box12112_30_gram784_run0Rows.map Grid.ofRows
theorem box12112_30_gram784_run0_eq : (box12112_30_gram690_right.bind (run row12112Orientation.signs 2 0x42532130)) = box12112_30_gram784_run0 := by decide +kernel

theorem box12112_30_gram784_run : box12112_30_gram690_right.bind (run row12112Orientation.signs 2 0x42532130) = box12112_30_gram784_run0 :=
  box12112_30_gram784_run0_eq

def box12112_30_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram784_run0 0 0 3 6 (45271753705121) false).map Grid.toRows)
def box12112_30_gram784_left : Option (Grid 12) := box12112_30_gram784_leftRows.map Grid.ofRows
theorem box12112_30_gram784_left_eq : splitChild? row12112Orientation.signs box12112_30_gram784_run0 0 0 3 6 (45271753705121) false = box12112_30_gram784_left := by decide +kernel

def box12112_30_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram784_run0 0 0 3 6 (45271753705121) true).map Grid.toRows)
def box12112_30_gram784_right : Option (Grid 12) := box12112_30_gram784_rightRows.map Grid.ofRows
theorem box12112_30_gram784_right_eq : splitChild? row12112Orientation.signs box12112_30_gram784_run0 0 0 3 6 (45271753705121) true = box12112_30_gram784_right := by decide +kernel

def box12112_30_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram687_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_30_gram851_run0 : Option (Grid 12) := box12112_30_gram851_run0Rows.map Grid.ofRows
theorem box12112_30_gram851_run0_eq : (box12112_30_gram687_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_30_gram851_run0 := by decide +kernel

theorem box12112_30_gram851_run : box12112_30_gram687_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_30_gram851_run0 :=
  box12112_30_gram851_run0_eq

def box12112_30_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram851_run0 0 0 2 8 (-164604697760380) false).map Grid.toRows)
def box12112_30_gram851_left : Option (Grid 12) := box12112_30_gram851_leftRows.map Grid.ofRows
theorem box12112_30_gram851_left_eq : splitChild? row12112Orientation.signs box12112_30_gram851_run0 0 0 2 8 (-164604697760380) false = box12112_30_gram851_left := by decide +kernel

def box12112_30_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram851_run0 0 0 2 8 (-164604697760380) true).map Grid.toRows)
def box12112_30_gram851_right : Option (Grid 12) := box12112_30_gram851_rightRows.map Grid.ofRows
theorem box12112_30_gram851_right_eq : splitChild? row12112Orientation.signs box12112_30_gram851_run0 0 0 2 8 (-164604697760380) true = box12112_30_gram851_right := by decide +kernel

def box12112_30_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram851_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_30_gram853_run0 : Option (Grid 12) := box12112_30_gram853_run0Rows.map Grid.ofRows
theorem box12112_30_gram853_run0_eq : (box12112_30_gram851_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_30_gram853_run0 := by decide +kernel

theorem box12112_30_gram853_run : box12112_30_gram851_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_30_gram853_run0 :=
  box12112_30_gram853_run0_eq

def box12112_30_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram853_run0 0 0 2 3 (53786589348105) false).map Grid.toRows)
def box12112_30_gram853_left : Option (Grid 12) := box12112_30_gram853_leftRows.map Grid.ofRows
theorem box12112_30_gram853_left_eq : splitChild? row12112Orientation.signs box12112_30_gram853_run0 0 0 2 3 (53786589348105) false = box12112_30_gram853_left := by decide +kernel

def box12112_30_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram853_run0 0 0 2 3 (53786589348105) true).map Grid.toRows)
def box12112_30_gram853_right : Option (Grid 12) := box12112_30_gram853_rightRows.map Grid.ofRows
theorem box12112_30_gram853_right_eq : splitChild? row12112Orientation.signs box12112_30_gram853_run0 0 0 2 3 (53786589348105) true = box12112_30_gram853_right := by decide +kernel

def box12112_30_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram853_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_30_gram873_run0 : Option (Grid 12) := box12112_30_gram873_run0Rows.map Grid.ofRows
theorem box12112_30_gram873_run0_eq : (box12112_30_gram853_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram873_run0 := by decide +kernel

theorem box12112_30_gram873_run : box12112_30_gram853_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram873_run0 :=
  box12112_30_gram873_run0_eq

def box12112_30_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram873_run0 0 0 3 6 (92198149702507) false).map Grid.toRows)
def box12112_30_gram873_left : Option (Grid 12) := box12112_30_gram873_leftRows.map Grid.ofRows
theorem box12112_30_gram873_left_eq : splitChild? row12112Orientation.signs box12112_30_gram873_run0 0 0 3 6 (92198149702507) false = box12112_30_gram873_left := by decide +kernel

def box12112_30_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram873_run0 0 0 3 6 (92198149702507) true).map Grid.toRows)
def box12112_30_gram873_right : Option (Grid 12) := box12112_30_gram873_rightRows.map Grid.ofRows
theorem box12112_30_gram873_right_eq : splitChild? row12112Orientation.signs box12112_30_gram873_run0 0 0 3 6 (92198149702507) true = box12112_30_gram873_right := by decide +kernel

def box12112_30_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram685_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_30_gram963_run0 : Option (Grid 12) := box12112_30_gram963_run0Rows.map Grid.ofRows
theorem box12112_30_gram963_run0_eq : (box12112_30_gram685_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_30_gram963_run0 := by decide +kernel

theorem box12112_30_gram963_run : box12112_30_gram685_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_30_gram963_run0 :=
  box12112_30_gram963_run0_eq

def box12112_30_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram963_run0 0 0 2 3 (93016673321898) false).map Grid.toRows)
def box12112_30_gram963_left : Option (Grid 12) := box12112_30_gram963_leftRows.map Grid.ofRows
theorem box12112_30_gram963_left_eq : splitChild? row12112Orientation.signs box12112_30_gram963_run0 0 0 2 3 (93016673321898) false = box12112_30_gram963_left := by decide +kernel

def box12112_30_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram963_run0 0 0 2 3 (93016673321898) true).map Grid.toRows)
def box12112_30_gram963_right : Option (Grid 12) := box12112_30_gram963_rightRows.map Grid.ofRows
theorem box12112_30_gram963_right_eq : splitChild? row12112Orientation.signs box12112_30_gram963_run0 0 0 2 3 (93016673321898) true = box12112_30_gram963_right := by decide +kernel

theorem box12112_30_gram964_run : box12112_30_gram963_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram963_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram963_left

def box12112_30_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram963_left 0 0 3 6 (68734951703814) false).map Grid.toRows)
def box12112_30_gram964_left : Option (Grid 12) := box12112_30_gram964_leftRows.map Grid.ofRows
theorem box12112_30_gram964_left_eq : splitChild? row12112Orientation.signs box12112_30_gram963_left 0 0 3 6 (68734951703814) false = box12112_30_gram964_left := by decide +kernel

def box12112_30_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram963_left 0 0 3 6 (68734951703814) true).map Grid.toRows)
def box12112_30_gram964_right : Option (Grid 12) := box12112_30_gram964_rightRows.map Grid.ofRows
theorem box12112_30_gram964_right_eq : splitChild? row12112Orientation.signs box12112_30_gram963_left 0 0 3 6 (68734951703814) true = box12112_30_gram964_right := by decide +kernel

def box12112_30_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram964_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_30_gram965_run0 : Option (Grid 12) := box12112_30_gram965_run0Rows.map Grid.ofRows
theorem box12112_30_gram965_run0_eq : (box12112_30_gram964_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_30_gram965_run0 := by decide +kernel

theorem box12112_30_gram965_run : box12112_30_gram964_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_30_gram965_run0 :=
  box12112_30_gram965_run0_eq

def box12112_30_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram965_run0 0 0 2 8 (-74785813889195) false).map Grid.toRows)
def box12112_30_gram965_left : Option (Grid 12) := box12112_30_gram965_leftRows.map Grid.ofRows
theorem box12112_30_gram965_left_eq : splitChild? row12112Orientation.signs box12112_30_gram965_run0 0 0 2 8 (-74785813889195) false = box12112_30_gram965_left := by decide +kernel

def box12112_30_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram965_run0 0 0 2 8 (-74785813889195) true).map Grid.toRows)
def box12112_30_gram965_right : Option (Grid 12) := box12112_30_gram965_rightRows.map Grid.ofRows
theorem box12112_30_gram965_right_eq : splitChild? row12112Orientation.signs box12112_30_gram965_run0 0 0 2 8 (-74785813889195) true = box12112_30_gram965_right := by decide +kernel

theorem box12112_30_gram966_run : box12112_30_gram965_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram965_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram965_left

def box12112_30_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram965_left 0 0 2 3 (61446522637750) false).map Grid.toRows)
def box12112_30_gram966_left : Option (Grid 12) := box12112_30_gram966_leftRows.map Grid.ofRows
theorem box12112_30_gram966_left_eq : splitChild? row12112Orientation.signs box12112_30_gram965_left 0 0 2 3 (61446522637750) false = box12112_30_gram966_left := by decide +kernel

def box12112_30_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram965_left 0 0 2 3 (61446522637750) true).map Grid.toRows)
def box12112_30_gram966_right : Option (Grid 12) := box12112_30_gram966_rightRows.map Grid.ofRows
theorem box12112_30_gram966_right_eq : splitChild? row12112Orientation.signs box12112_30_gram965_left 0 0 2 3 (61446522637750) true = box12112_30_gram966_right := by decide +kernel

def box12112_30_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram966_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_30_gram976_run0 : Option (Grid 12) := box12112_30_gram976_run0Rows.map Grid.ofRows
theorem box12112_30_gram976_run0_eq : (box12112_30_gram966_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_30_gram976_run0 := by decide +kernel

theorem box12112_30_gram976_run : box12112_30_gram966_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_30_gram976_run0 :=
  box12112_30_gram976_run0_eq

def box12112_30_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram976_run0 0 0 3 6 (45271753705121) false).map Grid.toRows)
def box12112_30_gram976_left : Option (Grid 12) := box12112_30_gram976_leftRows.map Grid.ofRows
theorem box12112_30_gram976_left_eq : splitChild? row12112Orientation.signs box12112_30_gram976_run0 0 0 3 6 (45271753705121) false = box12112_30_gram976_left := by decide +kernel

def box12112_30_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram976_run0 0 0 3 6 (45271753705121) true).map Grid.toRows)
def box12112_30_gram976_right : Option (Grid 12) := box12112_30_gram976_rightRows.map Grid.ofRows
theorem box12112_30_gram976_right_eq : splitChild? row12112Orientation.signs box12112_30_gram976_run0 0 0 3 6 (45271753705121) true = box12112_30_gram976_right := by decide +kernel

def box12112_30_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram964_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
def box12112_30_gram1070_run0 : Option (Grid 12) := box12112_30_gram1070_run0Rows.map Grid.ofRows
theorem box12112_30_gram1070_run0_eq : (box12112_30_gram964_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_30_gram1070_run0 := by decide +kernel

theorem box12112_30_gram1070_run : box12112_30_gram964_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_30_gram1070_run0 :=
  box12112_30_gram1070_run0_eq

def box12112_30_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1070_run0 0 0 2 8 (-74785813889195) false).map Grid.toRows)
def box12112_30_gram1070_left : Option (Grid 12) := box12112_30_gram1070_leftRows.map Grid.ofRows
theorem box12112_30_gram1070_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1070_run0 0 0 2 8 (-74785813889195) false = box12112_30_gram1070_left := by decide +kernel

def box12112_30_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1070_run0 0 0 2 8 (-74785813889195) true).map Grid.toRows)
def box12112_30_gram1070_right : Option (Grid 12) := box12112_30_gram1070_rightRows.map Grid.ofRows
theorem box12112_30_gram1070_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1070_run0 0 0 2 8 (-74785813889195) true = box12112_30_gram1070_right := by decide +kernel

def box12112_30_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1070_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_30_gram1071_run0 : Option (Grid 12) := box12112_30_gram1071_run0Rows.map Grid.ofRows
theorem box12112_30_gram1071_run0_eq : (box12112_30_gram1070_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_30_gram1071_run0 := by decide +kernel

theorem box12112_30_gram1071_run : box12112_30_gram1070_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_30_gram1071_run0 :=
  box12112_30_gram1071_run0_eq

def box12112_30_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1071_run0 0 0 2 3 (61446522637750) false).map Grid.toRows)
def box12112_30_gram1071_left : Option (Grid 12) := box12112_30_gram1071_leftRows.map Grid.ofRows
theorem box12112_30_gram1071_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1071_run0 0 0 2 3 (61446522637750) false = box12112_30_gram1071_left := by decide +kernel

def box12112_30_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1071_run0 0 0 2 3 (61446522637750) true).map Grid.toRows)
def box12112_30_gram1071_right : Option (Grid 12) := box12112_30_gram1071_rightRows.map Grid.ofRows
theorem box12112_30_gram1071_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1071_run0 0 0 2 3 (61446522637750) true = box12112_30_gram1071_right := by decide +kernel

def box12112_30_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1071_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_30_gram1075_run0 : Option (Grid 12) := box12112_30_gram1075_run0Rows.map Grid.ofRows
theorem box12112_30_gram1075_run0_eq : (box12112_30_gram1071_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram1075_run0 := by decide +kernel

theorem box12112_30_gram1075_run : box12112_30_gram1071_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram1075_run0 :=
  box12112_30_gram1075_run0_eq

def box12112_30_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1075_run0 0 0 3 6 (92198149702507) false).map Grid.toRows)
def box12112_30_gram1075_left : Option (Grid 12) := box12112_30_gram1075_leftRows.map Grid.ofRows
theorem box12112_30_gram1075_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1075_run0 0 0 3 6 (92198149702507) false = box12112_30_gram1075_left := by decide +kernel

def box12112_30_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1075_run0 0 0 3 6 (92198149702507) true).map Grid.toRows)
def box12112_30_gram1075_right : Option (Grid 12) := box12112_30_gram1075_rightRows.map Grid.ofRows
theorem box12112_30_gram1075_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1075_run0 0 0 3 6 (92198149702507) true = box12112_30_gram1075_right := by decide +kernel

def box12112_30_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram684_right.bind (run row12112Orientation.signs 2 0xb3868673))).map Grid.toRows)
def box12112_30_gram1192_run0 : Option (Grid 12) := box12112_30_gram1192_run0Rows.map Grid.ofRows
theorem box12112_30_gram1192_run0_eq : (box12112_30_gram684_right.bind (run row12112Orientation.signs 2 0xb3868673)) = box12112_30_gram1192_run0 := by decide +kernel

theorem box12112_30_gram1192_run : box12112_30_gram684_right.bind (run row12112Orientation.signs 2 0xb3868673) = box12112_30_gram1192_run0 :=
  box12112_30_gram1192_run0_eq

def box12112_30_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1192_run0 0 0 2 8 (-119695255824787) false).map Grid.toRows)
def box12112_30_gram1192_left : Option (Grid 12) := box12112_30_gram1192_leftRows.map Grid.ofRows
theorem box12112_30_gram1192_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1192_run0 0 0 2 8 (-119695255824787) false = box12112_30_gram1192_left := by decide +kernel

def box12112_30_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1192_run0 0 0 2 8 (-119695255824787) true).map Grid.toRows)
def box12112_30_gram1192_right : Option (Grid 12) := box12112_30_gram1192_rightRows.map Grid.ofRows
theorem box12112_30_gram1192_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1192_run0 0 0 2 8 (-119695255824787) true = box12112_30_gram1192_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
