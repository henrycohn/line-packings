module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_31_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (209514139695972, 209698857649439)))).map Grid.toRows)
def box12112_31_start : Option (Grid 12) := box12112_31_startRows.map Grid.ofRows
theorem box12112_31_start_eq : (some (angleStart row12112Pattern row12112Cuts (209514139695972, 209698857649439))) = box12112_31_start := by decide +kernel

def box12112_31_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_31_gram0_run0 : Option (Grid 12) := box12112_31_gram0_run0Rows.map Grid.ofRows
theorem box12112_31_gram0_run0_eq : (box12112_31_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_31_gram0_run0 := by decide +kernel

theorem box12112_31_gram0_run : box12112_31_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_31_gram0_run0 :=
  box12112_31_gram0_run0_eq

def box12112_31_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram0_run0 0 0 3 6 (22236624512231) false).map Grid.toRows)
def box12112_31_gram0_left : Option (Grid 12) := box12112_31_gram0_leftRows.map Grid.ofRows
theorem box12112_31_gram0_left_eq : splitChild? row12112Orientation.signs box12112_31_gram0_run0 0 0 3 6 (22236624512231) false = box12112_31_gram0_left := by decide +kernel

def box12112_31_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram0_run0 0 0 3 6 (22236624512231) true).map Grid.toRows)
def box12112_31_gram0_right : Option (Grid 12) := box12112_31_gram0_rightRows.map Grid.ofRows
theorem box12112_31_gram0_right_eq : splitChild? row12112Orientation.signs box12112_31_gram0_run0 0 0 3 6 (22236624512231) true = box12112_31_gram0_right := by decide +kernel

theorem box12112_31_gram1_run : box12112_31_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram0_left

def box12112_31_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram0_left 0 0 3 6 (-71494492056373) false).map Grid.toRows)
def box12112_31_gram1_left : Option (Grid 12) := box12112_31_gram1_leftRows.map Grid.ofRows
theorem box12112_31_gram1_left_eq : splitChild? row12112Orientation.signs box12112_31_gram0_left 0 0 3 6 (-71494492056373) false = box12112_31_gram1_left := by decide +kernel

def box12112_31_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram0_left 0 0 3 6 (-71494492056373) true).map Grid.toRows)
def box12112_31_gram1_right : Option (Grid 12) := box12112_31_gram1_rightRows.map Grid.ofRows
theorem box12112_31_gram1_right_eq : splitChild? row12112Orientation.signs box12112_31_gram0_left 0 0 3 6 (-71494492056373) true = box12112_31_gram1_right := by decide +kernel

theorem box12112_31_gram75_run : box12112_31_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1_right

def box12112_31_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1_right 0 0 2 8 (-120062480888715) false).map Grid.toRows)
def box12112_31_gram75_left : Option (Grid 12) := box12112_31_gram75_leftRows.map Grid.ofRows
theorem box12112_31_gram75_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1_right 0 0 2 8 (-120062480888715) false = box12112_31_gram75_left := by decide +kernel

def box12112_31_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1_right 0 0 2 8 (-120062480888715) true).map Grid.toRows)
def box12112_31_gram75_right : Option (Grid 12) := box12112_31_gram75_rightRows.map Grid.ofRows
theorem box12112_31_gram75_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1_right 0 0 2 8 (-120062480888715) true = box12112_31_gram75_right := by decide +kernel

def box12112_31_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram75_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_31_gram76_run0 : Option (Grid 12) := box12112_31_gram76_run0Rows.map Grid.ofRows
theorem box12112_31_gram76_run0_eq : (box12112_31_gram75_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_31_gram76_run0 := by decide +kernel

theorem box12112_31_gram76_run : box12112_31_gram75_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_31_gram76_run0 :=
  box12112_31_gram76_run0_eq

def box12112_31_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram76_run0 0 0 2 3 (77670137520468) false).map Grid.toRows)
def box12112_31_gram76_left : Option (Grid 12) := box12112_31_gram76_leftRows.map Grid.ofRows
theorem box12112_31_gram76_left_eq : splitChild? row12112Orientation.signs box12112_31_gram76_run0 0 0 2 3 (77670137520468) false = box12112_31_gram76_left := by decide +kernel

def box12112_31_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram76_run0 0 0 2 3 (77670137520468) true).map Grid.toRows)
def box12112_31_gram76_right : Option (Grid 12) := box12112_31_gram76_rightRows.map Grid.ofRows
theorem box12112_31_gram76_right_eq : splitChild? row12112Orientation.signs box12112_31_gram76_run0 0 0 2 3 (77670137520468) true = box12112_31_gram76_right := by decide +kernel

def box12112_31_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram76_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_31_gram77_run0 : Option (Grid 12) := box12112_31_gram77_run0Rows.map Grid.ofRows
theorem box12112_31_gram77_run0_eq : (box12112_31_gram76_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_31_gram77_run0 := by decide +kernel

theorem box12112_31_gram77_run : box12112_31_gram76_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_31_gram77_run0 :=
  box12112_31_gram77_run0_eq

def box12112_31_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram77_run0 0 0 3 6 (-24628933772071) false).map Grid.toRows)
def box12112_31_gram77_left : Option (Grid 12) := box12112_31_gram77_leftRows.map Grid.ofRows
theorem box12112_31_gram77_left_eq : splitChild? row12112Orientation.signs box12112_31_gram77_run0 0 0 3 6 (-24628933772071) false = box12112_31_gram77_left := by decide +kernel

def box12112_31_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram77_run0 0 0 3 6 (-24628933772071) true).map Grid.toRows)
def box12112_31_gram77_right : Option (Grid 12) := box12112_31_gram77_rightRows.map Grid.ofRows
theorem box12112_31_gram77_right_eq : splitChild? row12112Orientation.signs box12112_31_gram77_run0 0 0 3 6 (-24628933772071) true = box12112_31_gram77_right := by decide +kernel

theorem box12112_31_gram78_run : box12112_31_gram77_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram77_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram77_left

def box12112_31_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram77_left 0 0 2 8 (-159248492585669) false).map Grid.toRows)
def box12112_31_gram78_left : Option (Grid 12) := box12112_31_gram78_leftRows.map Grid.ofRows
theorem box12112_31_gram78_left_eq : splitChild? row12112Orientation.signs box12112_31_gram77_left 0 0 2 8 (-159248492585669) false = box12112_31_gram78_left := by decide +kernel

def box12112_31_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram77_left 0 0 2 8 (-159248492585669) true).map Grid.toRows)
def box12112_31_gram78_right : Option (Grid 12) := box12112_31_gram78_rightRows.map Grid.ofRows
theorem box12112_31_gram78_right_eq : splitChild? row12112Orientation.signs box12112_31_gram77_left 0 0 2 8 (-159248492585669) true = box12112_31_gram78_right := by decide +kernel

theorem box12112_31_gram96_run : box12112_31_gram78_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram78_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram78_right

def box12112_31_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram78_right 0 0 2 3 (54048120824229) false).map Grid.toRows)
def box12112_31_gram96_left : Option (Grid 12) := box12112_31_gram96_leftRows.map Grid.ofRows
theorem box12112_31_gram96_left_eq : splitChild? row12112Orientation.signs box12112_31_gram78_right 0 0 2 3 (54048120824229) false = box12112_31_gram96_left := by decide +kernel

def box12112_31_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram78_right 0 0 2 3 (54048120824229) true).map Grid.toRows)
def box12112_31_gram96_right : Option (Grid 12) := box12112_31_gram96_rightRows.map Grid.ofRows
theorem box12112_31_gram96_right_eq : splitChild? row12112Orientation.signs box12112_31_gram78_right 0 0 2 3 (54048120824229) true = box12112_31_gram96_right := by decide +kernel

def box12112_31_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram96_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_31_gram97_run0 : Option (Grid 12) := box12112_31_gram97_run0Rows.map Grid.ofRows
theorem box12112_31_gram97_run0_eq : (box12112_31_gram96_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_31_gram97_run0 := by decide +kernel

theorem box12112_31_gram97_run : box12112_31_gram96_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_31_gram97_run0 :=
  box12112_31_gram97_run0_eq

def box12112_31_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram97_run0 0 0 3 6 (-48061712914222) false).map Grid.toRows)
def box12112_31_gram97_left : Option (Grid 12) := box12112_31_gram97_leftRows.map Grid.ofRows
theorem box12112_31_gram97_left_eq : splitChild? row12112Orientation.signs box12112_31_gram97_run0 0 0 3 6 (-48061712914222) false = box12112_31_gram97_left := by decide +kernel

def box12112_31_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram97_run0 0 0 3 6 (-48061712914222) true).map Grid.toRows)
def box12112_31_gram97_right : Option (Grid 12) := box12112_31_gram97_rightRows.map Grid.ofRows
theorem box12112_31_gram97_right_eq : splitChild? row12112Orientation.signs box12112_31_gram97_run0 0 0 3 6 (-48061712914222) true = box12112_31_gram97_right := by decide +kernel

def box12112_31_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram97_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130))).map Grid.toRows)
def box12112_31_gram123_run0 : Option (Grid 12) := box12112_31_gram123_run0Rows.map Grid.ofRows
theorem box12112_31_gram123_run0_eq : (box12112_31_gram97_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130)) = box12112_31_gram123_run0 := by decide +kernel

theorem box12112_31_gram123_run : box12112_31_gram97_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130) = box12112_31_gram123_run0 :=
  box12112_31_gram123_run0_eq

def box12112_31_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram123_run0 0 0 2 8 (-139655486737192) false).map Grid.toRows)
def box12112_31_gram123_left : Option (Grid 12) := box12112_31_gram123_leftRows.map Grid.ofRows
theorem box12112_31_gram123_left_eq : splitChild? row12112Orientation.signs box12112_31_gram123_run0 0 0 2 8 (-139655486737192) false = box12112_31_gram123_left := by decide +kernel

def box12112_31_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram123_run0 0 0 2 8 (-139655486737192) true).map Grid.toRows)
def box12112_31_gram123_right : Option (Grid 12) := box12112_31_gram123_rightRows.map Grid.ofRows
theorem box12112_31_gram123_right_eq : splitChild? row12112Orientation.signs box12112_31_gram123_run0 0 0 2 8 (-139655486737192) true = box12112_31_gram123_right := by decide +kernel

theorem box12112_31_gram124_run : box12112_31_gram123_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram123_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram123_left

def box12112_31_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram123_left 0 0 2 3 (42237112476109) false).map Grid.toRows)
def box12112_31_gram124_left : Option (Grid 12) := box12112_31_gram124_leftRows.map Grid.ofRows
theorem box12112_31_gram124_left_eq : splitChild? row12112Orientation.signs box12112_31_gram123_left 0 0 2 3 (42237112476109) false = box12112_31_gram124_left := by decide +kernel

def box12112_31_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram123_left 0 0 2 3 (42237112476109) true).map Grid.toRows)
def box12112_31_gram124_right : Option (Grid 12) := box12112_31_gram124_rightRows.map Grid.ofRows
theorem box12112_31_gram124_right_eq : splitChild? row12112Orientation.signs box12112_31_gram123_left 0 0 2 3 (42237112476109) true = box12112_31_gram124_right := by decide +kernel

def box12112_31_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram124_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_31_gram125_run0 : Option (Grid 12) := box12112_31_gram125_run0Rows.map Grid.ofRows
theorem box12112_31_gram125_run0_eq : (box12112_31_gram124_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_31_gram125_run0 := by decide +kernel

theorem box12112_31_gram125_run : box12112_31_gram124_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_31_gram125_run0 :=
  box12112_31_gram125_run0_eq

def box12112_31_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram125_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
def box12112_31_gram125_left : Option (Grid 12) := box12112_31_gram125_leftRows.map Grid.ofRows
theorem box12112_31_gram125_left_eq : splitChild? row12112Orientation.signs box12112_31_gram125_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram125_left := by decide +kernel

def box12112_31_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram125_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
def box12112_31_gram125_right : Option (Grid 12) := box12112_31_gram125_rightRows.map Grid.ofRows
theorem box12112_31_gram125_right_eq : splitChild? row12112Orientation.signs box12112_31_gram125_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram125_right := by decide +kernel

def box12112_31_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram77_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_31_gram195_run0 : Option (Grid 12) := box12112_31_gram195_run0Rows.map Grid.ofRows
theorem box12112_31_gram195_run0_eq : (box12112_31_gram77_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_31_gram195_run0 := by decide +kernel

theorem box12112_31_gram195_run : box12112_31_gram77_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_31_gram195_run0 :=
  box12112_31_gram195_run0_eq

def box12112_31_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram195_run0 0 0 2 8 (-164880669269077) false).map Grid.toRows)
def box12112_31_gram195_left : Option (Grid 12) := box12112_31_gram195_leftRows.map Grid.ofRows
theorem box12112_31_gram195_left_eq : splitChild? row12112Orientation.signs box12112_31_gram195_run0 0 0 2 8 (-164880669269077) false = box12112_31_gram195_left := by decide +kernel

def box12112_31_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram195_run0 0 0 2 8 (-164880669269077) true).map Grid.toRows)
def box12112_31_gram195_right : Option (Grid 12) := box12112_31_gram195_rightRows.map Grid.ofRows
theorem box12112_31_gram195_right_eq : splitChild? row12112Orientation.signs box12112_31_gram195_run0 0 0 2 8 (-164880669269077) true = box12112_31_gram195_right := by decide +kernel

theorem box12112_31_gram197_run : box12112_31_gram195_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram195_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram195_right

def box12112_31_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram195_right 0 0 2 3 (54048120824229) false).map Grid.toRows)
def box12112_31_gram197_left : Option (Grid 12) := box12112_31_gram197_leftRows.map Grid.ofRows
theorem box12112_31_gram197_left_eq : splitChild? row12112Orientation.signs box12112_31_gram195_right 0 0 2 3 (54048120824229) false = box12112_31_gram197_left := by decide +kernel

def box12112_31_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram195_right 0 0 2 3 (54048120824229) true).map Grid.toRows)
def box12112_31_gram197_right : Option (Grid 12) := box12112_31_gram197_rightRows.map Grid.ofRows
theorem box12112_31_gram197_right_eq : splitChild? row12112Orientation.signs box12112_31_gram195_right 0 0 2 3 (54048120824229) true = box12112_31_gram197_right := by decide +kernel

def box12112_31_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram197_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_31_gram198_run0 : Option (Grid 12) := box12112_31_gram198_run0Rows.map Grid.ofRows
theorem box12112_31_gram198_run0_eq : (box12112_31_gram197_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_31_gram198_run0 := by decide +kernel

theorem box12112_31_gram198_run : box12112_31_gram197_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_31_gram198_run0 :=
  box12112_31_gram198_run0_eq

def box12112_31_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram198_run0 0 0 3 6 (-1196154629920) false).map Grid.toRows)
def box12112_31_gram198_left : Option (Grid 12) := box12112_31_gram198_leftRows.map Grid.ofRows
theorem box12112_31_gram198_left_eq : splitChild? row12112Orientation.signs box12112_31_gram198_run0 0 0 3 6 (-1196154629920) false = box12112_31_gram198_left := by decide +kernel

def box12112_31_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram198_run0 0 0 3 6 (-1196154629920) true).map Grid.toRows)
def box12112_31_gram198_right : Option (Grid 12) := box12112_31_gram198_rightRows.map Grid.ofRows
theorem box12112_31_gram198_right_eq : splitChild? row12112Orientation.signs box12112_31_gram198_run0 0 0 3 6 (-1196154629920) true = box12112_31_gram198_right := by decide +kernel

def box12112_31_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram198_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_31_gram199_run0 : Option (Grid 12) := box12112_31_gram199_run0Rows.map Grid.ofRows
theorem box12112_31_gram199_run0_eq : (box12112_31_gram198_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_31_gram199_run0 := by decide +kernel

theorem box12112_31_gram199_run : box12112_31_gram198_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_31_gram199_run0 :=
  box12112_31_gram199_run0_eq

def box12112_31_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram199_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
def box12112_31_gram199_left : Option (Grid 12) := box12112_31_gram199_leftRows.map Grid.ofRows
theorem box12112_31_gram199_left_eq : splitChild? row12112Orientation.signs box12112_31_gram199_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram199_left := by decide +kernel

def box12112_31_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram199_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
def box12112_31_gram199_right : Option (Grid 12) := box12112_31_gram199_rightRows.map Grid.ofRows
theorem box12112_31_gram199_right_eq : splitChild? row12112Orientation.signs box12112_31_gram199_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram199_right := by decide +kernel

def box12112_31_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram199_left.bind (run row12112Orientation.signs 3 0xa28576838632))).map Grid.toRows)
def box12112_31_gram200_run0 : Option (Grid 12) := box12112_31_gram200_run0Rows.map Grid.ofRows
theorem box12112_31_gram200_run0_eq : (box12112_31_gram199_left.bind (run row12112Orientation.signs 3 0xa28576838632)) = box12112_31_gram200_run0 := by decide +kernel

theorem box12112_31_gram200_run : box12112_31_gram199_left.bind (run row12112Orientation.signs 3 0xa28576838632) = box12112_31_gram200_run0 :=
  box12112_31_gram200_run0_eq

def box12112_31_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram200_run0 0 0 2 3 (42237112476109) false).map Grid.toRows)
def box12112_31_gram200_left : Option (Grid 12) := box12112_31_gram200_leftRows.map Grid.ofRows
theorem box12112_31_gram200_left_eq : splitChild? row12112Orientation.signs box12112_31_gram200_run0 0 0 2 3 (42237112476109) false = box12112_31_gram200_left := by decide +kernel

def box12112_31_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram200_run0 0 0 2 3 (42237112476109) true).map Grid.toRows)
def box12112_31_gram200_right : Option (Grid 12) := box12112_31_gram200_rightRows.map Grid.ofRows
theorem box12112_31_gram200_right_eq : splitChild? row12112Orientation.signs box12112_31_gram200_run0 0 0 2 3 (42237112476109) true = box12112_31_gram200_right := by decide +kernel

def box12112_31_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram200_left.bind (run row12112Orientation.signs 3 0x756365322130))).map Grid.toRows)
def box12112_31_gram201_run0 : Option (Grid 12) := box12112_31_gram201_run0Rows.map Grid.ofRows
theorem box12112_31_gram201_run0_eq : (box12112_31_gram200_left.bind (run row12112Orientation.signs 3 0x756365322130)) = box12112_31_gram201_run0 := by decide +kernel

theorem box12112_31_gram201_run : box12112_31_gram200_left.bind (run row12112Orientation.signs 3 0x756365322130) = box12112_31_gram201_run0 :=
  box12112_31_gram201_run0_eq

def box12112_31_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram201_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
def box12112_31_gram201_left : Option (Grid 12) := box12112_31_gram201_leftRows.map Grid.ofRows
theorem box12112_31_gram201_left_eq : splitChild? row12112Orientation.signs box12112_31_gram201_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram201_left := by decide +kernel

def box12112_31_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram201_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
def box12112_31_gram201_right : Option (Grid 12) := box12112_31_gram201_rightRows.map Grid.ofRows
theorem box12112_31_gram201_right_eq : splitChild? row12112Orientation.signs box12112_31_gram201_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram201_right := by decide +kernel

def box12112_31_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram198_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
def box12112_31_gram292_run0 : Option (Grid 12) := box12112_31_gram292_run0Rows.map Grid.ofRows
theorem box12112_31_gram292_run0_eq : (box12112_31_gram198_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_31_gram292_run0 := by decide +kernel

theorem box12112_31_gram292_run : box12112_31_gram198_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_31_gram292_run0 :=
  box12112_31_gram292_run0_eq

def box12112_31_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram292_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
def box12112_31_gram292_left : Option (Grid 12) := box12112_31_gram292_leftRows.map Grid.ofRows
theorem box12112_31_gram292_left_eq : splitChild? row12112Orientation.signs box12112_31_gram292_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram292_left := by decide +kernel

def box12112_31_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram292_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
def box12112_31_gram292_right : Option (Grid 12) := box12112_31_gram292_rightRows.map Grid.ofRows
theorem box12112_31_gram292_right_eq : splitChild? row12112Orientation.signs box12112_31_gram292_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram292_right := by decide +kernel

def box12112_31_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram292_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
def box12112_31_gram293_run0 : Option (Grid 12) := box12112_31_gram293_run0Rows.map Grid.ofRows
theorem box12112_31_gram293_run0_eq : (box12112_31_gram292_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_31_gram293_run0 := by decide +kernel

theorem box12112_31_gram293_run : box12112_31_gram292_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_31_gram293_run0 :=
  box12112_31_gram293_run0_eq

def box12112_31_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram293_run0 0 0 2 3 (42237112476109) false).map Grid.toRows)
def box12112_31_gram293_left : Option (Grid 12) := box12112_31_gram293_leftRows.map Grid.ofRows
theorem box12112_31_gram293_left_eq : splitChild? row12112Orientation.signs box12112_31_gram293_run0 0 0 2 3 (42237112476109) false = box12112_31_gram293_left := by decide +kernel

def box12112_31_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram293_run0 0 0 2 3 (42237112476109) true).map Grid.toRows)
def box12112_31_gram293_right : Option (Grid 12) := box12112_31_gram293_rightRows.map Grid.ofRows
theorem box12112_31_gram293_right_eq : splitChild? row12112Orientation.signs box12112_31_gram293_run0 0 0 2 3 (42237112476109) true = box12112_31_gram293_right := by decide +kernel

def box12112_31_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram293_left.bind (run row12112Orientation.signs 4 0x7563763272836532))).map Grid.toRows)
def box12112_31_gram294_run0 : Option (Grid 12) := box12112_31_gram294_run0Rows.map Grid.ofRows
theorem box12112_31_gram294_run0_eq : (box12112_31_gram293_left.bind (run row12112Orientation.signs 4 0x7563763272836532)) = box12112_31_gram294_run0 := by decide +kernel

theorem box12112_31_gram294_run : box12112_31_gram293_left.bind (run row12112Orientation.signs 4 0x7563763272836532) = box12112_31_gram294_run0 :=
  box12112_31_gram294_run0_eq

def box12112_31_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram294_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
def box12112_31_gram294_left : Option (Grid 12) := box12112_31_gram294_leftRows.map Grid.ofRows
theorem box12112_31_gram294_left_eq : splitChild? row12112Orientation.signs box12112_31_gram294_run0 0 0 3 6 (10520234941155) false = box12112_31_gram294_left := by decide +kernel

def box12112_31_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram294_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
def box12112_31_gram294_right : Option (Grid 12) := box12112_31_gram294_rightRows.map Grid.ofRows
theorem box12112_31_gram294_right_eq : splitChild? row12112Orientation.signs box12112_31_gram294_run0 0 0 3 6 (10520234941155) true = box12112_31_gram294_right := by decide +kernel

def box12112_31_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram75_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_31_gram413_run0 : Option (Grid 12) := box12112_31_gram413_run0Rows.map Grid.ofRows
theorem box12112_31_gram413_run0_eq : (box12112_31_gram75_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram413_run0 := by decide +kernel

theorem box12112_31_gram413_run : box12112_31_gram75_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram413_run0 :=
  box12112_31_gram413_run0_eq

def box12112_31_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram413_run0 0 0 2 3 (93257031413944) false).map Grid.toRows)
def box12112_31_gram413_left : Option (Grid 12) := box12112_31_gram413_leftRows.map Grid.ofRows
theorem box12112_31_gram413_left_eq : splitChild? row12112Orientation.signs box12112_31_gram413_run0 0 0 2 3 (93257031413944) false = box12112_31_gram413_left := by decide +kernel

def box12112_31_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram413_run0 0 0 2 3 (93257031413944) true).map Grid.toRows)
def box12112_31_gram413_right : Option (Grid 12) := box12112_31_gram413_rightRows.map Grid.ofRows
theorem box12112_31_gram413_right_eq : splitChild? row12112Orientation.signs box12112_31_gram413_run0 0 0 2 3 (93257031413944) true = box12112_31_gram413_right := by decide +kernel

def box12112_31_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram413_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_31_gram414_run0 : Option (Grid 12) := box12112_31_gram414_run0Rows.map Grid.ofRows
theorem box12112_31_gram414_run0_eq : (box12112_31_gram413_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_31_gram414_run0 := by decide +kernel

theorem box12112_31_gram414_run : box12112_31_gram413_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_31_gram414_run0 :=
  box12112_31_gram414_run0_eq

def box12112_31_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram414_run0 0 0 3 6 (-24628933772071) false).map Grid.toRows)
def box12112_31_gram414_left : Option (Grid 12) := box12112_31_gram414_leftRows.map Grid.ofRows
theorem box12112_31_gram414_left_eq : splitChild? row12112Orientation.signs box12112_31_gram414_run0 0 0 3 6 (-24628933772071) false = box12112_31_gram414_left := by decide +kernel

def box12112_31_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram414_run0 0 0 3 6 (-24628933772071) true).map Grid.toRows)
def box12112_31_gram414_right : Option (Grid 12) := box12112_31_gram414_rightRows.map Grid.ofRows
theorem box12112_31_gram414_right_eq : splitChild? row12112Orientation.signs box12112_31_gram414_run0 0 0 3 6 (-24628933772071) true = box12112_31_gram414_right := by decide +kernel

def box12112_31_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram414_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_31_gram415_run0 : Option (Grid 12) := box12112_31_gram415_run0Rows.map Grid.ofRows
theorem box12112_31_gram415_run0_eq : (box12112_31_gram414_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_31_gram415_run0 := by decide +kernel

theorem box12112_31_gram415_run : box12112_31_gram414_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_31_gram415_run0 :=
  box12112_31_gram415_run0_eq

def box12112_31_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram415_run0 0 0 2 8 (-75244292508353) false).map Grid.toRows)
def box12112_31_gram415_left : Option (Grid 12) := box12112_31_gram415_leftRows.map Grid.ofRows
theorem box12112_31_gram415_left_eq : splitChild? row12112Orientation.signs box12112_31_gram415_run0 0 0 2 8 (-75244292508353) false = box12112_31_gram415_left := by decide +kernel

def box12112_31_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram415_run0 0 0 2 8 (-75244292508353) true).map Grid.toRows)
def box12112_31_gram415_right : Option (Grid 12) := box12112_31_gram415_rightRows.map Grid.ofRows
theorem box12112_31_gram415_right_eq : splitChild? row12112Orientation.signs box12112_31_gram415_run0 0 0 2 8 (-75244292508353) true = box12112_31_gram415_right := by decide +kernel

theorem box12112_31_gram416_run : box12112_31_gram415_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram415_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram415_left

def box12112_31_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram415_left 0 0 2 3 (61841567770967) false).map Grid.toRows)
def box12112_31_gram416_left : Option (Grid 12) := box12112_31_gram416_leftRows.map Grid.ofRows
theorem box12112_31_gram416_left_eq : splitChild? row12112Orientation.signs box12112_31_gram415_left 0 0 2 3 (61841567770967) false = box12112_31_gram416_left := by decide +kernel

def box12112_31_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram415_left 0 0 2 3 (61841567770967) true).map Grid.toRows)
def box12112_31_gram416_right : Option (Grid 12) := box12112_31_gram416_rightRows.map Grid.ofRows
theorem box12112_31_gram416_right_eq : splitChild? row12112Orientation.signs box12112_31_gram415_left 0 0 2 3 (61841567770967) true = box12112_31_gram416_right := by decide +kernel

def box12112_31_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram416_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_31_gram417_run0 : Option (Grid 12) := box12112_31_gram417_run0Rows.map Grid.ofRows
theorem box12112_31_gram417_run0_eq : (box12112_31_gram416_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_31_gram417_run0 := by decide +kernel

theorem box12112_31_gram417_run : box12112_31_gram416_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_31_gram417_run0 :=
  box12112_31_gram417_run0_eq

def box12112_31_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram417_run0 0 0 3 6 (-48061712914222) false).map Grid.toRows)
def box12112_31_gram417_left : Option (Grid 12) := box12112_31_gram417_leftRows.map Grid.ofRows
theorem box12112_31_gram417_left_eq : splitChild? row12112Orientation.signs box12112_31_gram417_run0 0 0 3 6 (-48061712914222) false = box12112_31_gram417_left := by decide +kernel

def box12112_31_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram417_run0 0 0 3 6 (-48061712914222) true).map Grid.toRows)
def box12112_31_gram417_right : Option (Grid 12) := box12112_31_gram417_rightRows.map Grid.ofRows
theorem box12112_31_gram417_right_eq : splitChild? row12112Orientation.signs box12112_31_gram417_run0 0 0 3 6 (-48061712914222) true = box12112_31_gram417_right := by decide +kernel

def box12112_31_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram414_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_31_gram548_run0 : Option (Grid 12) := box12112_31_gram548_run0Rows.map Grid.ofRows
theorem box12112_31_gram548_run0_eq : (box12112_31_gram414_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_31_gram548_run0 := by decide +kernel

theorem box12112_31_gram548_run : box12112_31_gram414_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_31_gram548_run0 :=
  box12112_31_gram548_run0_eq

def box12112_31_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram548_run0 0 0 2 8 (-75244292508353) false).map Grid.toRows)
def box12112_31_gram548_left : Option (Grid 12) := box12112_31_gram548_leftRows.map Grid.ofRows
theorem box12112_31_gram548_left_eq : splitChild? row12112Orientation.signs box12112_31_gram548_run0 0 0 2 8 (-75244292508353) false = box12112_31_gram548_left := by decide +kernel

def box12112_31_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram548_run0 0 0 2 8 (-75244292508353) true).map Grid.toRows)
def box12112_31_gram548_right : Option (Grid 12) := box12112_31_gram548_rightRows.map Grid.ofRows
theorem box12112_31_gram548_right_eq : splitChild? row12112Orientation.signs box12112_31_gram548_run0 0 0 2 8 (-75244292508353) true = box12112_31_gram548_right := by decide +kernel

theorem box12112_31_gram549_run : box12112_31_gram548_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram548_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram548_left

def box12112_31_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram548_left 0 0 2 3 (61841567770967) false).map Grid.toRows)
def box12112_31_gram549_left : Option (Grid 12) := box12112_31_gram549_leftRows.map Grid.ofRows
theorem box12112_31_gram549_left_eq : splitChild? row12112Orientation.signs box12112_31_gram548_left 0 0 2 3 (61841567770967) false = box12112_31_gram549_left := by decide +kernel

def box12112_31_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram548_left 0 0 2 3 (61841567770967) true).map Grid.toRows)
def box12112_31_gram549_right : Option (Grid 12) := box12112_31_gram549_rightRows.map Grid.ofRows
theorem box12112_31_gram549_right_eq : splitChild? row12112Orientation.signs box12112_31_gram548_left 0 0 2 3 (61841567770967) true = box12112_31_gram549_right := by decide +kernel

def box12112_31_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram549_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_31_gram579_run0 : Option (Grid 12) := box12112_31_gram579_run0Rows.map Grid.ofRows
theorem box12112_31_gram579_run0_eq : (box12112_31_gram549_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_31_gram579_run0 := by decide +kernel

theorem box12112_31_gram579_run : box12112_31_gram549_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_31_gram579_run0 :=
  box12112_31_gram579_run0_eq

def box12112_31_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram579_run0 0 0 3 6 (-1196154629920) false).map Grid.toRows)
def box12112_31_gram579_left : Option (Grid 12) := box12112_31_gram579_leftRows.map Grid.ofRows
theorem box12112_31_gram579_left_eq : splitChild? row12112Orientation.signs box12112_31_gram579_run0 0 0 3 6 (-1196154629920) false = box12112_31_gram579_left := by decide +kernel

def box12112_31_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram579_run0 0 0 3 6 (-1196154629920) true).map Grid.toRows)
def box12112_31_gram579_right : Option (Grid 12) := box12112_31_gram579_rightRows.map Grid.ofRows
theorem box12112_31_gram579_right_eq : splitChild? row12112Orientation.signs box12112_31_gram579_run0 0 0 3 6 (-1196154629920) true = box12112_31_gram579_right := by decide +kernel

theorem box12112_31_gram637_run : box12112_31_gram579_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram579_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram579_right

def box12112_31_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram579_right 0 0 2 8 (-97653386698534) false).map Grid.toRows)
def box12112_31_gram637_left : Option (Grid 12) := box12112_31_gram637_leftRows.map Grid.ofRows
theorem box12112_31_gram637_left_eq : splitChild? row12112Orientation.signs box12112_31_gram579_right 0 0 2 8 (-97653386698534) false = box12112_31_gram637_left := by decide +kernel

def box12112_31_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram579_right 0 0 2 8 (-97653386698534) true).map Grid.toRows)
def box12112_31_gram637_right : Option (Grid 12) := box12112_31_gram637_rightRows.map Grid.ofRows
theorem box12112_31_gram637_right_eq : splitChild? row12112Orientation.signs box12112_31_gram579_right 0 0 2 8 (-97653386698534) true = box12112_31_gram637_right := by decide +kernel

theorem box12112_31_gram738_run : box12112_31_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram0_right

def box12112_31_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram0_right 0 0 3 6 (115967741080835) false).map Grid.toRows)
def box12112_31_gram738_left : Option (Grid 12) := box12112_31_gram738_leftRows.map Grid.ofRows
theorem box12112_31_gram738_left_eq : splitChild? row12112Orientation.signs box12112_31_gram0_right 0 0 3 6 (115967741080835) false = box12112_31_gram738_left := by decide +kernel

def box12112_31_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram0_right 0 0 3 6 (115967741080835) true).map Grid.toRows)
def box12112_31_gram738_right : Option (Grid 12) := box12112_31_gram738_rightRows.map Grid.ofRows
theorem box12112_31_gram738_right_eq : splitChild? row12112Orientation.signs box12112_31_gram0_right 0 0 3 6 (115967741080835) true = box12112_31_gram738_right := by decide +kernel

theorem box12112_31_gram739_run : box12112_31_gram738_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram738_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram738_left

def box12112_31_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram738_left 0 0 2 8 (-120062480888715) false).map Grid.toRows)
def box12112_31_gram739_left : Option (Grid 12) := box12112_31_gram739_leftRows.map Grid.ofRows
theorem box12112_31_gram739_left_eq : splitChild? row12112Orientation.signs box12112_31_gram738_left 0 0 2 8 (-120062480888715) false = box12112_31_gram739_left := by decide +kernel

def box12112_31_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram738_left 0 0 2 8 (-120062480888715) true).map Grid.toRows)
def box12112_31_gram739_right : Option (Grid 12) := box12112_31_gram739_rightRows.map Grid.ofRows
theorem box12112_31_gram739_right_eq : splitChild? row12112Orientation.signs box12112_31_gram738_left 0 0 2 8 (-120062480888715) true = box12112_31_gram739_right := by decide +kernel

def box12112_31_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram739_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_31_gram740_run0 : Option (Grid 12) := box12112_31_gram740_run0Rows.map Grid.ofRows
theorem box12112_31_gram740_run0_eq : (box12112_31_gram739_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_31_gram740_run0 := by decide +kernel

theorem box12112_31_gram740_run : box12112_31_gram739_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_31_gram740_run0 :=
  box12112_31_gram740_run0_eq

def box12112_31_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram740_run0 0 0 2 3 (77670137520468) false).map Grid.toRows)
def box12112_31_gram740_left : Option (Grid 12) := box12112_31_gram740_leftRows.map Grid.ofRows
theorem box12112_31_gram740_left_eq : splitChild? row12112Orientation.signs box12112_31_gram740_run0 0 0 2 3 (77670137520468) false = box12112_31_gram740_left := by decide +kernel

def box12112_31_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram740_run0 0 0 2 3 (77670137520468) true).map Grid.toRows)
def box12112_31_gram740_right : Option (Grid 12) := box12112_31_gram740_rightRows.map Grid.ofRows
theorem box12112_31_gram740_right_eq : splitChild? row12112Orientation.signs box12112_31_gram740_run0 0 0 2 3 (77670137520468) true = box12112_31_gram740_right := by decide +kernel

theorem box12112_31_gram741_run : box12112_31_gram740_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram740_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram740_left

def box12112_31_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram740_left 0 0 3 6 (69102182796533) false).map Grid.toRows)
def box12112_31_gram741_left : Option (Grid 12) := box12112_31_gram741_leftRows.map Grid.ofRows
theorem box12112_31_gram741_left_eq : splitChild? row12112Orientation.signs box12112_31_gram740_left 0 0 3 6 (69102182796533) false = box12112_31_gram741_left := by decide +kernel

def box12112_31_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram740_left 0 0 3 6 (69102182796533) true).map Grid.toRows)
def box12112_31_gram741_right : Option (Grid 12) := box12112_31_gram741_rightRows.map Grid.ofRows
theorem box12112_31_gram741_right_eq : splitChild? row12112Orientation.signs box12112_31_gram740_left 0 0 3 6 (69102182796533) true = box12112_31_gram741_right := by decide +kernel

def box12112_31_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram741_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_31_gram742_run0 : Option (Grid 12) := box12112_31_gram742_run0Rows.map Grid.ofRows
theorem box12112_31_gram742_run0_eq : (box12112_31_gram741_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_31_gram742_run0 := by decide +kernel

theorem box12112_31_gram742_run : box12112_31_gram741_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_31_gram742_run0 :=
  box12112_31_gram742_run0_eq

def box12112_31_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram742_run0 0 0 2 8 (-164880669269077) false).map Grid.toRows)
def box12112_31_gram742_left : Option (Grid 12) := box12112_31_gram742_leftRows.map Grid.ofRows
theorem box12112_31_gram742_left_eq : splitChild? row12112Orientation.signs box12112_31_gram742_run0 0 0 2 8 (-164880669269077) false = box12112_31_gram742_left := by decide +kernel

def box12112_31_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram742_run0 0 0 2 8 (-164880669269077) true).map Grid.toRows)
def box12112_31_gram742_right : Option (Grid 12) := box12112_31_gram742_rightRows.map Grid.ofRows
theorem box12112_31_gram742_right_eq : splitChild? row12112Orientation.signs box12112_31_gram742_run0 0 0 2 8 (-164880669269077) true = box12112_31_gram742_right := by decide +kernel

theorem box12112_31_gram744_run : box12112_31_gram742_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram742_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram742_right

def box12112_31_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram742_right 0 0 2 3 (54048120824229) false).map Grid.toRows)
def box12112_31_gram744_left : Option (Grid 12) := box12112_31_gram744_leftRows.map Grid.ofRows
theorem box12112_31_gram744_left_eq : splitChild? row12112Orientation.signs box12112_31_gram742_right 0 0 2 3 (54048120824229) false = box12112_31_gram744_left := by decide +kernel

def box12112_31_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram742_right 0 0 2 3 (54048120824229) true).map Grid.toRows)
def box12112_31_gram744_right : Option (Grid 12) := box12112_31_gram744_rightRows.map Grid.ofRows
theorem box12112_31_gram744_right_eq : splitChild? row12112Orientation.signs box12112_31_gram742_right 0 0 2 3 (54048120824229) true = box12112_31_gram744_right := by decide +kernel

def box12112_31_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram744_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_31_gram745_run0 : Option (Grid 12) := box12112_31_gram745_run0Rows.map Grid.ofRows
theorem box12112_31_gram745_run0_eq : (box12112_31_gram744_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_31_gram745_run0 := by decide +kernel

theorem box12112_31_gram745_run : box12112_31_gram744_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_31_gram745_run0 :=
  box12112_31_gram745_run0_eq

def box12112_31_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram745_run0 0 0 3 6 (45669403654382) false).map Grid.toRows)
def box12112_31_gram745_left : Option (Grid 12) := box12112_31_gram745_leftRows.map Grid.ofRows
theorem box12112_31_gram745_left_eq : splitChild? row12112Orientation.signs box12112_31_gram745_run0 0 0 3 6 (45669403654382) false = box12112_31_gram745_left := by decide +kernel

def box12112_31_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram745_run0 0 0 3 6 (45669403654382) true).map Grid.toRows)
def box12112_31_gram745_right : Option (Grid 12) := box12112_31_gram745_rightRows.map Grid.ofRows
theorem box12112_31_gram745_right_eq : splitChild? row12112Orientation.signs box12112_31_gram745_run0 0 0 3 6 (45669403654382) true = box12112_31_gram745_right := by decide +kernel

def box12112_31_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram745_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
def box12112_31_gram746_run0 : Option (Grid 12) := box12112_31_gram746_run0Rows.map Grid.ofRows
theorem box12112_31_gram746_run0_eq : (box12112_31_gram745_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_31_gram746_run0 := by decide +kernel

theorem box12112_31_gram746_run : box12112_31_gram745_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_31_gram746_run0 :=
  box12112_31_gram746_run0_eq

def box12112_31_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram746_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
def box12112_31_gram746_left : Option (Grid 12) := box12112_31_gram746_leftRows.map Grid.ofRows
theorem box12112_31_gram746_left_eq : splitChild? row12112Orientation.signs box12112_31_gram746_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram746_left := by decide +kernel

def box12112_31_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram746_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
def box12112_31_gram746_right : Option (Grid 12) := box12112_31_gram746_rightRows.map Grid.ofRows
theorem box12112_31_gram746_right_eq : splitChild? row12112Orientation.signs box12112_31_gram746_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram746_right := by decide +kernel

def box12112_31_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram746_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
def box12112_31_gram747_run0 : Option (Grid 12) := box12112_31_gram747_run0Rows.map Grid.ofRows
theorem box12112_31_gram747_run0_eq : (box12112_31_gram746_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_31_gram747_run0 := by decide +kernel

theorem box12112_31_gram747_run : box12112_31_gram746_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_31_gram747_run0 :=
  box12112_31_gram747_run0_eq

def box12112_31_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram747_run0 0 0 2 3 (42237112476109) false).map Grid.toRows)
def box12112_31_gram747_left : Option (Grid 12) := box12112_31_gram747_leftRows.map Grid.ofRows
theorem box12112_31_gram747_left_eq : splitChild? row12112Orientation.signs box12112_31_gram747_run0 0 0 2 3 (42237112476109) false = box12112_31_gram747_left := by decide +kernel

def box12112_31_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram747_run0 0 0 2 3 (42237112476109) true).map Grid.toRows)
def box12112_31_gram747_right : Option (Grid 12) := box12112_31_gram747_rightRows.map Grid.ofRows
theorem box12112_31_gram747_right_eq : splitChild? row12112Orientation.signs box12112_31_gram747_run0 0 0 2 3 (42237112476109) true = box12112_31_gram747_right := by decide +kernel

def box12112_31_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram745_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132))).map Grid.toRows)
def box12112_31_gram803_run0 : Option (Grid 12) := box12112_31_gram803_run0Rows.map Grid.ofRows
theorem box12112_31_gram803_run0_eq : (box12112_31_gram745_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132)) = box12112_31_gram803_run0 := by decide +kernel

theorem box12112_31_gram803_run : box12112_31_gram745_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132) = box12112_31_gram803_run0 :=
  box12112_31_gram803_run0_eq

def box12112_31_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram803_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
def box12112_31_gram803_left : Option (Grid 12) := box12112_31_gram803_leftRows.map Grid.ofRows
theorem box12112_31_gram803_left_eq : splitChild? row12112Orientation.signs box12112_31_gram803_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram803_left := by decide +kernel

def box12112_31_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram803_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
def box12112_31_gram803_right : Option (Grid 12) := box12112_31_gram803_rightRows.map Grid.ofRows
theorem box12112_31_gram803_right_eq : splitChild? row12112Orientation.signs box12112_31_gram803_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram803_right := by decide +kernel

def box12112_31_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram744_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_31_gram856_run0 : Option (Grid 12) := box12112_31_gram856_run0Rows.map Grid.ofRows
theorem box12112_31_gram856_run0_eq : (box12112_31_gram744_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_31_gram856_run0 := by decide +kernel

theorem box12112_31_gram856_run : box12112_31_gram744_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_31_gram856_run0 :=
  box12112_31_gram856_run0_eq

def box12112_31_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram856_run0 0 0 3 6 (45669403654382) false).map Grid.toRows)
def box12112_31_gram856_left : Option (Grid 12) := box12112_31_gram856_leftRows.map Grid.ofRows
theorem box12112_31_gram856_left_eq : splitChild? row12112Orientation.signs box12112_31_gram856_run0 0 0 3 6 (45669403654382) false = box12112_31_gram856_left := by decide +kernel

def box12112_31_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram856_run0 0 0 3 6 (45669403654382) true).map Grid.toRows)
def box12112_31_gram856_right : Option (Grid 12) := box12112_31_gram856_rightRows.map Grid.ofRows
theorem box12112_31_gram856_right_eq : splitChild? row12112Orientation.signs box12112_31_gram856_run0 0 0 3 6 (45669403654382) true = box12112_31_gram856_right := by decide +kernel

def box12112_31_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram741_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_31_gram925_run0 : Option (Grid 12) := box12112_31_gram925_run0Rows.map Grid.ofRows
theorem box12112_31_gram925_run0_eq : (box12112_31_gram741_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_31_gram925_run0 := by decide +kernel

theorem box12112_31_gram925_run : box12112_31_gram741_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_31_gram925_run0 :=
  box12112_31_gram925_run0_eq

def box12112_31_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram925_run0 0 0 2 8 (-164880669269077) false).map Grid.toRows)
def box12112_31_gram925_left : Option (Grid 12) := box12112_31_gram925_leftRows.map Grid.ofRows
theorem box12112_31_gram925_left_eq : splitChild? row12112Orientation.signs box12112_31_gram925_run0 0 0 2 8 (-164880669269077) false = box12112_31_gram925_left := by decide +kernel

def box12112_31_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram925_run0 0 0 2 8 (-164880669269077) true).map Grid.toRows)
def box12112_31_gram925_right : Option (Grid 12) := box12112_31_gram925_rightRows.map Grid.ofRows
theorem box12112_31_gram925_right_eq : splitChild? row12112Orientation.signs box12112_31_gram925_run0 0 0 2 8 (-164880669269077) true = box12112_31_gram925_right := by decide +kernel

def box12112_31_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram925_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_31_gram927_run0 : Option (Grid 12) := box12112_31_gram927_run0Rows.map Grid.ofRows
theorem box12112_31_gram927_run0_eq : (box12112_31_gram925_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_31_gram927_run0 := by decide +kernel

theorem box12112_31_gram927_run : box12112_31_gram925_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_31_gram927_run0 :=
  box12112_31_gram927_run0_eq

def box12112_31_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram927_run0 0 0 2 3 (54048120824229) false).map Grid.toRows)
def box12112_31_gram927_left : Option (Grid 12) := box12112_31_gram927_leftRows.map Grid.ofRows
theorem box12112_31_gram927_left_eq : splitChild? row12112Orientation.signs box12112_31_gram927_run0 0 0 2 3 (54048120824229) false = box12112_31_gram927_left := by decide +kernel

def box12112_31_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram927_run0 0 0 2 3 (54048120824229) true).map Grid.toRows)
def box12112_31_gram927_right : Option (Grid 12) := box12112_31_gram927_rightRows.map Grid.ofRows
theorem box12112_31_gram927_right_eq : splitChild? row12112Orientation.signs box12112_31_gram927_run0 0 0 2 3 (54048120824229) true = box12112_31_gram927_right := by decide +kernel

def box12112_31_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram927_right.bind (run row12112Orientation.signs 2 0x42532130))).map Grid.toRows)
def box12112_31_gram949_run0 : Option (Grid 12) := box12112_31_gram949_run0Rows.map Grid.ofRows
theorem box12112_31_gram949_run0_eq : (box12112_31_gram927_right.bind (run row12112Orientation.signs 2 0x42532130)) = box12112_31_gram949_run0 := by decide +kernel

theorem box12112_31_gram949_run : box12112_31_gram927_right.bind (run row12112Orientation.signs 2 0x42532130) = box12112_31_gram949_run0 :=
  box12112_31_gram949_run0_eq

def box12112_31_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram949_run0 0 0 3 6 (92534961938684) false).map Grid.toRows)
def box12112_31_gram949_left : Option (Grid 12) := box12112_31_gram949_leftRows.map Grid.ofRows
theorem box12112_31_gram949_left_eq : splitChild? row12112Orientation.signs box12112_31_gram949_run0 0 0 3 6 (92534961938684) false = box12112_31_gram949_left := by decide +kernel

def box12112_31_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram949_run0 0 0 3 6 (92534961938684) true).map Grid.toRows)
def box12112_31_gram949_right : Option (Grid 12) := box12112_31_gram949_rightRows.map Grid.ofRows
theorem box12112_31_gram949_right_eq : splitChild? row12112Orientation.signs box12112_31_gram949_run0 0 0 3 6 (92534961938684) true = box12112_31_gram949_right := by decide +kernel

def box12112_31_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram739_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_31_gram1039_run0 : Option (Grid 12) := box12112_31_gram1039_run0Rows.map Grid.ofRows
theorem box12112_31_gram1039_run0_eq : (box12112_31_gram739_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram1039_run0 := by decide +kernel

theorem box12112_31_gram1039_run : box12112_31_gram739_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram1039_run0 :=
  box12112_31_gram1039_run0_eq

def box12112_31_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1039_run0 0 0 2 3 (93429278530312) false).map Grid.toRows)
def box12112_31_gram1039_left : Option (Grid 12) := box12112_31_gram1039_leftRows.map Grid.ofRows
theorem box12112_31_gram1039_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1039_run0 0 0 2 3 (93429278530312) false = box12112_31_gram1039_left := by decide +kernel

def box12112_31_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1039_run0 0 0 2 3 (93429278530312) true).map Grid.toRows)
def box12112_31_gram1039_right : Option (Grid 12) := box12112_31_gram1039_rightRows.map Grid.ofRows
theorem box12112_31_gram1039_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1039_run0 0 0 2 3 (93429278530312) true = box12112_31_gram1039_right := by decide +kernel

theorem box12112_31_gram1040_run : box12112_31_gram1039_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1039_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1039_left

def box12112_31_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1039_left 0 0 3 6 (69102182796533) false).map Grid.toRows)
def box12112_31_gram1040_left : Option (Grid 12) := box12112_31_gram1040_leftRows.map Grid.ofRows
theorem box12112_31_gram1040_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1039_left 0 0 3 6 (69102182796533) false = box12112_31_gram1040_left := by decide +kernel

def box12112_31_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1039_left 0 0 3 6 (69102182796533) true).map Grid.toRows)
def box12112_31_gram1040_right : Option (Grid 12) := box12112_31_gram1040_rightRows.map Grid.ofRows
theorem box12112_31_gram1040_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1039_left 0 0 3 6 (69102182796533) true = box12112_31_gram1040_right := by decide +kernel

def box12112_31_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1040_left.bind (run row12112Orientation.signs 3 0x613086736032))).map Grid.toRows)
def box12112_31_gram1041_run0 : Option (Grid 12) := box12112_31_gram1041_run0Rows.map Grid.ofRows
theorem box12112_31_gram1041_run0_eq : (box12112_31_gram1040_left.bind (run row12112Orientation.signs 3 0x613086736032)) = box12112_31_gram1041_run0 := by decide +kernel

theorem box12112_31_gram1041_run : box12112_31_gram1040_left.bind (run row12112Orientation.signs 3 0x613086736032) = box12112_31_gram1041_run0 :=
  box12112_31_gram1041_run0_eq

def box12112_31_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1041_run0 0 0 2 8 (-75244292508353) false).map Grid.toRows)
def box12112_31_gram1041_left : Option (Grid 12) := box12112_31_gram1041_leftRows.map Grid.ofRows
theorem box12112_31_gram1041_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1041_run0 0 0 2 8 (-75244292508353) false = box12112_31_gram1041_left := by decide +kernel

def box12112_31_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1041_run0 0 0 2 8 (-75244292508353) true).map Grid.toRows)
def box12112_31_gram1041_right : Option (Grid 12) := box12112_31_gram1041_rightRows.map Grid.ofRows
theorem box12112_31_gram1041_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1041_run0 0 0 2 8 (-75244292508353) true = box12112_31_gram1041_right := by decide +kernel

def box12112_31_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1041_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_31_gram1042_run0 : Option (Grid 12) := box12112_31_gram1042_run0Rows.map Grid.ofRows
theorem box12112_31_gram1042_run0_eq : (box12112_31_gram1041_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_31_gram1042_run0 := by decide +kernel

theorem box12112_31_gram1042_run : box12112_31_gram1041_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_31_gram1042_run0 :=
  box12112_31_gram1042_run0_eq

def box12112_31_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1042_run0 0 0 2 3 (61927691329151) false).map Grid.toRows)
def box12112_31_gram1042_left : Option (Grid 12) := box12112_31_gram1042_leftRows.map Grid.ofRows
theorem box12112_31_gram1042_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1042_run0 0 0 2 3 (61927691329151) false = box12112_31_gram1042_left := by decide +kernel

def box12112_31_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1042_run0 0 0 2 3 (61927691329151) true).map Grid.toRows)
def box12112_31_gram1042_right : Option (Grid 12) := box12112_31_gram1042_rightRows.map Grid.ofRows
theorem box12112_31_gram1042_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1042_run0 0 0 2 3 (61927691329151) true = box12112_31_gram1042_right := by decide +kernel

def box12112_31_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1042_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_31_gram1052_run0 : Option (Grid 12) := box12112_31_gram1052_run0Rows.map Grid.ofRows
theorem box12112_31_gram1052_run0_eq : (box12112_31_gram1042_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_31_gram1052_run0 := by decide +kernel

theorem box12112_31_gram1052_run : box12112_31_gram1042_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_31_gram1052_run0 :=
  box12112_31_gram1052_run0_eq

def box12112_31_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1052_run0 0 0 3 6 (45669403654382) false).map Grid.toRows)
def box12112_31_gram1052_left : Option (Grid 12) := box12112_31_gram1052_leftRows.map Grid.ofRows
theorem box12112_31_gram1052_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1052_run0 0 0 3 6 (45669403654382) false = box12112_31_gram1052_left := by decide +kernel

def box12112_31_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1052_run0 0 0 3 6 (45669403654382) true).map Grid.toRows)
def box12112_31_gram1052_right : Option (Grid 12) := box12112_31_gram1052_rightRows.map Grid.ofRows
theorem box12112_31_gram1052_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1052_run0 0 0 3 6 (45669403654382) true = box12112_31_gram1052_right := by decide +kernel

def box12112_31_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1052_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
def box12112_31_gram1053_run0 : Option (Grid 12) := box12112_31_gram1053_run0Rows.map Grid.ofRows
theorem box12112_31_gram1053_run0_eq : (box12112_31_gram1052_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_31_gram1053_run0 := by decide +kernel

theorem box12112_31_gram1053_run : box12112_31_gram1052_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_31_gram1053_run0 :=
  box12112_31_gram1053_run0_eq

def box12112_31_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1053_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
def box12112_31_gram1053_left : Option (Grid 12) := box12112_31_gram1053_leftRows.map Grid.ofRows
theorem box12112_31_gram1053_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1053_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1053_left := by decide +kernel

def box12112_31_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1053_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
def box12112_31_gram1053_right : Option (Grid 12) := box12112_31_gram1053_rightRows.map Grid.ofRows
theorem box12112_31_gram1053_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1053_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1053_right := by decide +kernel

def box12112_31_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1040_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
def box12112_31_gram1164_run0 : Option (Grid 12) := box12112_31_gram1164_run0Rows.map Grid.ofRows
theorem box12112_31_gram1164_run0_eq : (box12112_31_gram1040_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_31_gram1164_run0 := by decide +kernel

theorem box12112_31_gram1164_run : box12112_31_gram1040_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_31_gram1164_run0 :=
  box12112_31_gram1164_run0_eq

def box12112_31_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1164_run0 0 0 2 8 (-75244292508353) false).map Grid.toRows)
def box12112_31_gram1164_left : Option (Grid 12) := box12112_31_gram1164_leftRows.map Grid.ofRows
theorem box12112_31_gram1164_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1164_run0 0 0 2 8 (-75244292508353) false = box12112_31_gram1164_left := by decide +kernel

def box12112_31_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1164_run0 0 0 2 8 (-75244292508353) true).map Grid.toRows)
def box12112_31_gram1164_right : Option (Grid 12) := box12112_31_gram1164_rightRows.map Grid.ofRows
theorem box12112_31_gram1164_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1164_run0 0 0 2 8 (-75244292508353) true = box12112_31_gram1164_right := by decide +kernel

def box12112_31_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1164_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_31_gram1165_run0 : Option (Grid 12) := box12112_31_gram1165_run0Rows.map Grid.ofRows
theorem box12112_31_gram1165_run0_eq : (box12112_31_gram1164_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_31_gram1165_run0 := by decide +kernel

theorem box12112_31_gram1165_run : box12112_31_gram1164_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_31_gram1165_run0 :=
  box12112_31_gram1165_run0_eq

def box12112_31_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1165_run0 0 0 2 3 (61927691329151) false).map Grid.toRows)
def box12112_31_gram1165_left : Option (Grid 12) := box12112_31_gram1165_leftRows.map Grid.ofRows
theorem box12112_31_gram1165_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1165_run0 0 0 2 3 (61927691329151) false = box12112_31_gram1165_left := by decide +kernel

def box12112_31_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1165_run0 0 0 2 3 (61927691329151) true).map Grid.toRows)
def box12112_31_gram1165_right : Option (Grid 12) := box12112_31_gram1165_rightRows.map Grid.ofRows
theorem box12112_31_gram1165_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1165_run0 0 0 2 3 (61927691329151) true = box12112_31_gram1165_right := by decide +kernel

def box12112_31_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1165_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_31_gram1169_run0 : Option (Grid 12) := box12112_31_gram1169_run0Rows.map Grid.ofRows
theorem box12112_31_gram1169_run0_eq : (box12112_31_gram1165_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_31_gram1169_run0 := by decide +kernel

theorem box12112_31_gram1169_run : box12112_31_gram1165_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_31_gram1169_run0 :=
  box12112_31_gram1169_run0_eq

def box12112_31_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1169_run0 0 0 3 6 (92534961938684) false).map Grid.toRows)
def box12112_31_gram1169_left : Option (Grid 12) := box12112_31_gram1169_leftRows.map Grid.ofRows
theorem box12112_31_gram1169_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1169_run0 0 0 3 6 (92534961938684) false = box12112_31_gram1169_left := by decide +kernel

def box12112_31_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1169_run0 0 0 3 6 (92534961938684) true).map Grid.toRows)
def box12112_31_gram1169_right : Option (Grid 12) := box12112_31_gram1169_rightRows.map Grid.ofRows
theorem box12112_31_gram1169_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1169_run0 0 0 3 6 (92534961938684) true = box12112_31_gram1169_right := by decide +kernel

theorem box12112_31_gram1288_run : box12112_31_gram738_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram738_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram738_right

def box12112_31_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram738_right 0 0 2 8 (-120062480888715) false).map Grid.toRows)
def box12112_31_gram1288_left : Option (Grid 12) := box12112_31_gram1288_leftRows.map Grid.ofRows
theorem box12112_31_gram1288_left_eq : splitChild? row12112Orientation.signs box12112_31_gram738_right 0 0 2 8 (-120062480888715) false = box12112_31_gram1288_left := by decide +kernel

def box12112_31_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram738_right 0 0 2 8 (-120062480888715) true).map Grid.toRows)
def box12112_31_gram1288_right : Option (Grid 12) := box12112_31_gram1288_rightRows.map Grid.ofRows
theorem box12112_31_gram1288_right_eq : splitChild? row12112Orientation.signs box12112_31_gram738_right 0 0 2 8 (-120062480888715) true = box12112_31_gram1288_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
