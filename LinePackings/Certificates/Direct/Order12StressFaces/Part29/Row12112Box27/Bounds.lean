module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_27_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (208775267882106, 208959985835573)))).map Grid.toRows)
def box12112_27_start : Option (Grid 12) := box12112_27_startRows.map Grid.ofRows
theorem box12112_27_start_eq : (some (angleStart row12112Pattern row12112Cuts (208775267882106, 208959985835573))) = box12112_27_start := by decide +kernel

def box12112_27_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_27_gram0_run0 : Option (Grid 12) := box12112_27_gram0_run0Rows.map Grid.ofRows
theorem box12112_27_gram0_run0_eq : (box12112_27_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_27_gram0_run0 := by decide +kernel

theorem box12112_27_gram0_run : box12112_27_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_27_gram0_run0 :=
  box12112_27_gram0_run0_eq

def box12112_27_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram0_run0 0 0 3 6 (20530832313836) false).map Grid.toRows)
def box12112_27_gram0_left : Option (Grid 12) := box12112_27_gram0_leftRows.map Grid.ofRows
theorem box12112_27_gram0_left_eq : splitChild? row12112Orientation.signs box12112_27_gram0_run0 0 0 3 6 (20530832313836) false = box12112_27_gram0_left := by decide +kernel

def box12112_27_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram0_run0 0 0 3 6 (20530832313836) true).map Grid.toRows)
def box12112_27_gram0_right : Option (Grid 12) := box12112_27_gram0_rightRows.map Grid.ofRows
theorem box12112_27_gram0_right_eq : splitChild? row12112Orientation.signs box12112_27_gram0_run0 0 0 3 6 (20530832313836) true = box12112_27_gram0_right := by decide +kernel

theorem box12112_27_gram1_run : box12112_27_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram0_left

def box12112_27_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram0_left 0 0 3 6 (-73683744447032) false).map Grid.toRows)
def box12112_27_gram1_left : Option (Grid 12) := box12112_27_gram1_leftRows.map Grid.ofRows
theorem box12112_27_gram1_left_eq : splitChild? row12112Orientation.signs box12112_27_gram0_left 0 0 3 6 (-73683744447032) false = box12112_27_gram1_left := by decide +kernel

def box12112_27_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram0_left 0 0 3 6 (-73683744447032) true).map Grid.toRows)
def box12112_27_gram1_right : Option (Grid 12) := box12112_27_gram1_rightRows.map Grid.ofRows
theorem box12112_27_gram1_right_eq : splitChild? row12112Orientation.signs box12112_27_gram0_left 0 0 3 6 (-73683744447032) true = box12112_27_gram1_right := by decide +kernel

theorem box12112_27_gram73_run : box12112_27_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1_right

def box12112_27_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1_right 0 0 2 8 (-118595035286889) false).map Grid.toRows)
def box12112_27_gram73_left : Option (Grid 12) := box12112_27_gram73_leftRows.map Grid.ofRows
theorem box12112_27_gram73_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1_right 0 0 2 8 (-118595035286889) false = box12112_27_gram73_left := by decide +kernel

def box12112_27_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1_right 0 0 2 8 (-118595035286889) true).map Grid.toRows)
def box12112_27_gram73_right : Option (Grid 12) := box12112_27_gram73_rightRows.map Grid.ofRows
theorem box12112_27_gram73_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1_right 0 0 2 8 (-118595035286889) true = box12112_27_gram73_right := by decide +kernel

def box12112_27_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram73_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_27_gram74_run0 : Option (Grid 12) := box12112_27_gram74_run0Rows.map Grid.ofRows
theorem box12112_27_gram74_run0_eq : (box12112_27_gram73_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_27_gram74_run0 := by decide +kernel

theorem box12112_27_gram74_run : box12112_27_gram73_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_27_gram74_run0 :=
  box12112_27_gram74_run0_eq

def box12112_27_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram74_run0 0 0 2 3 (77755739981108) false).map Grid.toRows)
def box12112_27_gram74_left : Option (Grid 12) := box12112_27_gram74_leftRows.map Grid.ofRows
theorem box12112_27_gram74_left_eq : splitChild? row12112Orientation.signs box12112_27_gram74_run0 0 0 2 3 (77755739981108) false = box12112_27_gram74_left := by decide +kernel

def box12112_27_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram74_run0 0 0 2 3 (77755739981108) true).map Grid.toRows)
def box12112_27_gram74_right : Option (Grid 12) := box12112_27_gram74_rightRows.map Grid.ofRows
theorem box12112_27_gram74_right_eq : splitChild? row12112Orientation.signs box12112_27_gram74_run0 0 0 2 3 (77755739981108) true = box12112_27_gram74_right := by decide +kernel

def box12112_27_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram74_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_27_gram75_run0 : Option (Grid 12) := box12112_27_gram75_run0Rows.map Grid.ofRows
theorem box12112_27_gram75_run0_eq : (box12112_27_gram74_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_27_gram75_run0 := by decide +kernel

theorem box12112_27_gram75_run : box12112_27_gram74_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_27_gram75_run0 :=
  box12112_27_gram75_run0_eq

def box12112_27_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram75_run0 0 0 3 6 (-26576456066598) false).map Grid.toRows)
def box12112_27_gram75_left : Option (Grid 12) := box12112_27_gram75_leftRows.map Grid.ofRows
theorem box12112_27_gram75_left_eq : splitChild? row12112Orientation.signs box12112_27_gram75_run0 0 0 3 6 (-26576456066598) false = box12112_27_gram75_left := by decide +kernel

def box12112_27_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram75_run0 0 0 3 6 (-26576456066598) true).map Grid.toRows)
def box12112_27_gram75_right : Option (Grid 12) := box12112_27_gram75_rightRows.map Grid.ofRows
theorem box12112_27_gram75_right_eq : splitChild? row12112Orientation.signs box12112_27_gram75_run0 0 0 3 6 (-26576456066598) true = box12112_27_gram75_right := by decide +kernel

theorem box12112_27_gram76_run : box12112_27_gram75_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram75_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram75_left

def box12112_27_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram75_left 0 0 2 8 (-160652895312846) false).map Grid.toRows)
def box12112_27_gram76_left : Option (Grid 12) := box12112_27_gram76_leftRows.map Grid.ofRows
theorem box12112_27_gram76_left_eq : splitChild? row12112Orientation.signs box12112_27_gram75_left 0 0 2 8 (-160652895312846) false = box12112_27_gram76_left := by decide +kernel

def box12112_27_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram75_left 0 0 2 8 (-160652895312846) true).map Grid.toRows)
def box12112_27_gram76_right : Option (Grid 12) := box12112_27_gram76_rightRows.map Grid.ofRows
theorem box12112_27_gram76_right_eq : splitChild? row12112Orientation.signs box12112_27_gram75_left 0 0 2 8 (-160652895312846) true = box12112_27_gram76_right := by decide +kernel

theorem box12112_27_gram92_run : box12112_27_gram76_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram76_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram76_right

def box12112_27_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram76_right 0 0 2 3 (52992912359656) false).map Grid.toRows)
def box12112_27_gram92_left : Option (Grid 12) := box12112_27_gram92_leftRows.map Grid.ofRows
theorem box12112_27_gram92_left_eq : splitChild? row12112Orientation.signs box12112_27_gram76_right 0 0 2 3 (52992912359656) false = box12112_27_gram92_left := by decide +kernel

def box12112_27_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram76_right 0 0 2 3 (52992912359656) true).map Grid.toRows)
def box12112_27_gram92_right : Option (Grid 12) := box12112_27_gram92_rightRows.map Grid.ofRows
theorem box12112_27_gram92_right_eq : splitChild? row12112Orientation.signs box12112_27_gram76_right 0 0 2 3 (52992912359656) true = box12112_27_gram92_right := by decide +kernel

def box12112_27_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram92_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_27_gram93_run0 : Option (Grid 12) := box12112_27_gram93_run0Rows.map Grid.ofRows
theorem box12112_27_gram93_run0_eq : (box12112_27_gram92_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_27_gram93_run0 := by decide +kernel

theorem box12112_27_gram93_run : box12112_27_gram92_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_27_gram93_run0 :=
  box12112_27_gram93_run0_eq

def box12112_27_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram93_run0 0 0 3 6 (-50130100256815) false).map Grid.toRows)
def box12112_27_gram93_left : Option (Grid 12) := box12112_27_gram93_leftRows.map Grid.ofRows
theorem box12112_27_gram93_left_eq : splitChild? row12112Orientation.signs box12112_27_gram93_run0 0 0 3 6 (-50130100256815) false = box12112_27_gram93_left := by decide +kernel

def box12112_27_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram93_run0 0 0 3 6 (-50130100256815) true).map Grid.toRows)
def box12112_27_gram93_right : Option (Grid 12) := box12112_27_gram93_rightRows.map Grid.ofRows
theorem box12112_27_gram93_right_eq : splitChild? row12112Orientation.signs box12112_27_gram93_run0 0 0 3 6 (-50130100256815) true = box12112_27_gram93_right := by decide +kernel

def box12112_27_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram93_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130))).map Grid.toRows)
def box12112_27_gram113_run0 : Option (Grid 12) := box12112_27_gram113_run0Rows.map Grid.ofRows
theorem box12112_27_gram113_run0_eq : (box12112_27_gram93_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130)) = box12112_27_gram113_run0 := by decide +kernel

theorem box12112_27_gram113_run : box12112_27_gram93_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130) = box12112_27_gram113_run0 :=
  box12112_27_gram113_run0_eq

def box12112_27_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram113_run0 0 0 2 8 (-139623965299868) false).map Grid.toRows)
def box12112_27_gram113_left : Option (Grid 12) := box12112_27_gram113_leftRows.map Grid.ofRows
theorem box12112_27_gram113_left_eq : splitChild? row12112Orientation.signs box12112_27_gram113_run0 0 0 2 8 (-139623965299868) false = box12112_27_gram113_left := by decide +kernel

def box12112_27_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram113_run0 0 0 2 8 (-139623965299868) true).map Grid.toRows)
def box12112_27_gram113_right : Option (Grid 12) := box12112_27_gram113_rightRows.map Grid.ofRows
theorem box12112_27_gram113_right_eq : splitChild? row12112Orientation.signs box12112_27_gram113_run0 0 0 2 8 (-139623965299868) true = box12112_27_gram113_right := by decide +kernel

def box12112_27_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram75_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_27_gram177_run0 : Option (Grid 12) := box12112_27_gram177_run0Rows.map Grid.ofRows
theorem box12112_27_gram177_run0_eq : (box12112_27_gram75_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_27_gram177_run0 := by decide +kernel

theorem box12112_27_gram177_run : box12112_27_gram75_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_27_gram177_run0 :=
  box12112_27_gram177_run0_eq

def box12112_27_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram177_run0 0 0 2 8 (-163777510561231) false).map Grid.toRows)
def box12112_27_gram177_left : Option (Grid 12) := box12112_27_gram177_leftRows.map Grid.ofRows
theorem box12112_27_gram177_left_eq : splitChild? row12112Orientation.signs box12112_27_gram177_run0 0 0 2 8 (-163777510561231) false = box12112_27_gram177_left := by decide +kernel

def box12112_27_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram177_run0 0 0 2 8 (-163777510561231) true).map Grid.toRows)
def box12112_27_gram177_right : Option (Grid 12) := box12112_27_gram177_rightRows.map Grid.ofRows
theorem box12112_27_gram177_right_eq : splitChild? row12112Orientation.signs box12112_27_gram177_run0 0 0 2 8 (-163777510561231) true = box12112_27_gram177_right := by decide +kernel

theorem box12112_27_gram209_run : box12112_27_gram177_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram177_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram177_right

def box12112_27_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram177_right 0 0 2 3 (52992912359656) false).map Grid.toRows)
def box12112_27_gram209_left : Option (Grid 12) := box12112_27_gram209_leftRows.map Grid.ofRows
theorem box12112_27_gram209_left_eq : splitChild? row12112Orientation.signs box12112_27_gram177_right 0 0 2 3 (52992912359656) false = box12112_27_gram209_left := by decide +kernel

def box12112_27_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram177_right 0 0 2 3 (52992912359656) true).map Grid.toRows)
def box12112_27_gram209_right : Option (Grid 12) := box12112_27_gram209_rightRows.map Grid.ofRows
theorem box12112_27_gram209_right_eq : splitChild? row12112Orientation.signs box12112_27_gram177_right 0 0 2 3 (52992912359656) true = box12112_27_gram209_right := by decide +kernel

def box12112_27_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram209_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_27_gram210_run0 : Option (Grid 12) := box12112_27_gram210_run0Rows.map Grid.ofRows
theorem box12112_27_gram210_run0_eq : (box12112_27_gram209_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_27_gram210_run0 := by decide +kernel

theorem box12112_27_gram210_run : box12112_27_gram209_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_27_gram210_run0 :=
  box12112_27_gram210_run0_eq

def box12112_27_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram210_run0 0 0 3 6 (-3022811876381) false).map Grid.toRows)
def box12112_27_gram210_left : Option (Grid 12) := box12112_27_gram210_leftRows.map Grid.ofRows
theorem box12112_27_gram210_left_eq : splitChild? row12112Orientation.signs box12112_27_gram210_run0 0 0 3 6 (-3022811876381) false = box12112_27_gram210_left := by decide +kernel

def box12112_27_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram210_run0 0 0 3 6 (-3022811876381) true).map Grid.toRows)
def box12112_27_gram210_right : Option (Grid 12) := box12112_27_gram210_rightRows.map Grid.ofRows
theorem box12112_27_gram210_right_eq : splitChild? row12112Orientation.signs box12112_27_gram210_run0 0 0 3 6 (-3022811876381) true = box12112_27_gram210_right := by decide +kernel

def box12112_27_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram210_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_27_gram211_run0 : Option (Grid 12) := box12112_27_gram211_run0Rows.map Grid.ofRows
theorem box12112_27_gram211_run0_eq : (box12112_27_gram210_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_27_gram211_run0 := by decide +kernel

theorem box12112_27_gram211_run : box12112_27_gram210_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_27_gram211_run0 :=
  box12112_27_gram211_run0_eq

def box12112_27_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram211_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
def box12112_27_gram211_left : Option (Grid 12) := box12112_27_gram211_leftRows.map Grid.ofRows
theorem box12112_27_gram211_left_eq : splitChild? row12112Orientation.signs box12112_27_gram211_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram211_left := by decide +kernel

def box12112_27_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram211_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
def box12112_27_gram211_right : Option (Grid 12) := box12112_27_gram211_rightRows.map Grid.ofRows
theorem box12112_27_gram211_right_eq : splitChild? row12112Orientation.signs box12112_27_gram211_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram211_right := by decide +kernel

def box12112_27_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram211_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
def box12112_27_gram212_run0 : Option (Grid 12) := box12112_27_gram212_run0Rows.map Grid.ofRows
theorem box12112_27_gram212_run0_eq : (box12112_27_gram211_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_27_gram212_run0 := by decide +kernel

theorem box12112_27_gram212_run : box12112_27_gram211_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_27_gram212_run0 :=
  box12112_27_gram212_run0_eq

def box12112_27_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram212_run0 0 0 2 3 (40611498548930) false).map Grid.toRows)
def box12112_27_gram212_left : Option (Grid 12) := box12112_27_gram212_leftRows.map Grid.ofRows
theorem box12112_27_gram212_left_eq : splitChild? row12112Orientation.signs box12112_27_gram212_run0 0 0 2 3 (40611498548930) false = box12112_27_gram212_left := by decide +kernel

def box12112_27_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram212_run0 0 0 2 3 (40611498548930) true).map Grid.toRows)
def box12112_27_gram212_right : Option (Grid 12) := box12112_27_gram212_rightRows.map Grid.ofRows
theorem box12112_27_gram212_right_eq : splitChild? row12112Orientation.signs box12112_27_gram212_run0 0 0 2 3 (40611498548930) true = box12112_27_gram212_right := by decide +kernel

def box12112_27_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram212_left.bind (run row12112Orientation.signs 5 0x76838652863265322130))).map Grid.toRows)
def box12112_27_gram213_run0 : Option (Grid 12) := box12112_27_gram213_run0Rows.map Grid.ofRows
theorem box12112_27_gram213_run0_eq : (box12112_27_gram212_left.bind (run row12112Orientation.signs 5 0x76838652863265322130)) = box12112_27_gram213_run0 := by decide +kernel

theorem box12112_27_gram213_run : box12112_27_gram212_left.bind (run row12112Orientation.signs 5 0x76838652863265322130) = box12112_27_gram213_run0 :=
  box12112_27_gram213_run0_eq

def box12112_27_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram213_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
def box12112_27_gram213_left : Option (Grid 12) := box12112_27_gram213_leftRows.map Grid.ofRows
theorem box12112_27_gram213_left_eq : splitChild? row12112Orientation.signs box12112_27_gram213_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram213_left := by decide +kernel

def box12112_27_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram213_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
def box12112_27_gram213_right : Option (Grid 12) := box12112_27_gram213_rightRows.map Grid.ofRows
theorem box12112_27_gram213_right_eq : splitChild? row12112Orientation.signs box12112_27_gram213_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram213_right := by decide +kernel

def box12112_27_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram210_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
def box12112_27_gram278_run0 : Option (Grid 12) := box12112_27_gram278_run0Rows.map Grid.ofRows
theorem box12112_27_gram278_run0_eq : (box12112_27_gram210_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_27_gram278_run0 := by decide +kernel

theorem box12112_27_gram278_run : box12112_27_gram210_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_27_gram278_run0 :=
  box12112_27_gram278_run0_eq

def box12112_27_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram278_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
def box12112_27_gram278_left : Option (Grid 12) := box12112_27_gram278_leftRows.map Grid.ofRows
theorem box12112_27_gram278_left_eq : splitChild? row12112Orientation.signs box12112_27_gram278_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram278_left := by decide +kernel

def box12112_27_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram278_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
def box12112_27_gram278_right : Option (Grid 12) := box12112_27_gram278_rightRows.map Grid.ofRows
theorem box12112_27_gram278_right_eq : splitChild? row12112Orientation.signs box12112_27_gram278_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram278_right := by decide +kernel

def box12112_27_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram73_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_27_gram373_run0 : Option (Grid 12) := box12112_27_gram373_run0Rows.map Grid.ofRows
theorem box12112_27_gram373_run0_eq : (box12112_27_gram73_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram373_run0 := by decide +kernel

theorem box12112_27_gram373_run : box12112_27_gram73_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram373_run0 :=
  box12112_27_gram373_run0_eq

def box12112_27_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram373_run0 0 0 2 3 (91609775018819) false).map Grid.toRows)
def box12112_27_gram373_left : Option (Grid 12) := box12112_27_gram373_leftRows.map Grid.ofRows
theorem box12112_27_gram373_left_eq : splitChild? row12112Orientation.signs box12112_27_gram373_run0 0 0 2 3 (91609775018819) false = box12112_27_gram373_left := by decide +kernel

def box12112_27_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram373_run0 0 0 2 3 (91609775018819) true).map Grid.toRows)
def box12112_27_gram373_right : Option (Grid 12) := box12112_27_gram373_rightRows.map Grid.ofRows
theorem box12112_27_gram373_right_eq : splitChild? row12112Orientation.signs box12112_27_gram373_run0 0 0 2 3 (91609775018819) true = box12112_27_gram373_right := by decide +kernel

def box12112_27_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram373_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_27_gram374_run0 : Option (Grid 12) := box12112_27_gram374_run0Rows.map Grid.ofRows
theorem box12112_27_gram374_run0_eq : (box12112_27_gram373_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_27_gram374_run0 := by decide +kernel

theorem box12112_27_gram374_run : box12112_27_gram373_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_27_gram374_run0 :=
  box12112_27_gram374_run0_eq

def box12112_27_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram374_run0 0 0 3 6 (-26576456066598) false).map Grid.toRows)
def box12112_27_gram374_left : Option (Grid 12) := box12112_27_gram374_leftRows.map Grid.ofRows
theorem box12112_27_gram374_left_eq : splitChild? row12112Orientation.signs box12112_27_gram374_run0 0 0 3 6 (-26576456066598) false = box12112_27_gram374_left := by decide +kernel

def box12112_27_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram374_run0 0 0 3 6 (-26576456066598) true).map Grid.toRows)
def box12112_27_gram374_right : Option (Grid 12) := box12112_27_gram374_rightRows.map Grid.ofRows
theorem box12112_27_gram374_right_eq : splitChild? row12112Orientation.signs box12112_27_gram374_run0 0 0 3 6 (-26576456066598) true = box12112_27_gram374_right := by decide +kernel

def box12112_27_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram374_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_27_gram375_run0 : Option (Grid 12) := box12112_27_gram375_run0Rows.map Grid.ofRows
theorem box12112_27_gram375_run0_eq : (box12112_27_gram374_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_27_gram375_run0 := by decide +kernel

theorem box12112_27_gram375_run : box12112_27_gram374_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_27_gram375_run0 :=
  box12112_27_gram375_run0_eq

def box12112_27_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram375_run0 0 0 2 8 (-73412560012547) false).map Grid.toRows)
def box12112_27_gram375_left : Option (Grid 12) := box12112_27_gram375_leftRows.map Grid.ofRows
theorem box12112_27_gram375_left_eq : splitChild? row12112Orientation.signs box12112_27_gram375_run0 0 0 2 8 (-73412560012547) false = box12112_27_gram375_left := by decide +kernel

def box12112_27_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram375_run0 0 0 2 8 (-73412560012547) true).map Grid.toRows)
def box12112_27_gram375_right : Option (Grid 12) := box12112_27_gram375_rightRows.map Grid.ofRows
theorem box12112_27_gram375_right_eq : splitChild? row12112Orientation.signs box12112_27_gram375_run0 0 0 2 8 (-73412560012547) true = box12112_27_gram375_right := by decide +kernel

theorem box12112_27_gram376_run : box12112_27_gram375_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram375_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram375_left

def box12112_27_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram375_left 0 0 2 3 (59919929878511) false).map Grid.toRows)
def box12112_27_gram376_left : Option (Grid 12) := box12112_27_gram376_leftRows.map Grid.ofRows
theorem box12112_27_gram376_left_eq : splitChild? row12112Orientation.signs box12112_27_gram375_left 0 0 2 3 (59919929878511) false = box12112_27_gram376_left := by decide +kernel

def box12112_27_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram375_left 0 0 2 3 (59919929878511) true).map Grid.toRows)
def box12112_27_gram376_right : Option (Grid 12) := box12112_27_gram376_rightRows.map Grid.ofRows
theorem box12112_27_gram376_right_eq : splitChild? row12112Orientation.signs box12112_27_gram375_left 0 0 2 3 (59919929878511) true = box12112_27_gram376_right := by decide +kernel

def box12112_27_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram374_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_27_gram474_run0 : Option (Grid 12) := box12112_27_gram474_run0Rows.map Grid.ofRows
theorem box12112_27_gram474_run0_eq : (box12112_27_gram374_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_27_gram474_run0 := by decide +kernel

theorem box12112_27_gram474_run : box12112_27_gram374_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_27_gram474_run0 :=
  box12112_27_gram474_run0_eq

def box12112_27_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram474_run0 0 0 2 8 (-73412560012547) false).map Grid.toRows)
def box12112_27_gram474_left : Option (Grid 12) := box12112_27_gram474_leftRows.map Grid.ofRows
theorem box12112_27_gram474_left_eq : splitChild? row12112Orientation.signs box12112_27_gram474_run0 0 0 2 8 (-73412560012547) false = box12112_27_gram474_left := by decide +kernel

def box12112_27_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram474_run0 0 0 2 8 (-73412560012547) true).map Grid.toRows)
def box12112_27_gram474_right : Option (Grid 12) := box12112_27_gram474_rightRows.map Grid.ofRows
theorem box12112_27_gram474_right_eq : splitChild? row12112Orientation.signs box12112_27_gram474_run0 0 0 2 8 (-73412560012547) true = box12112_27_gram474_right := by decide +kernel

theorem box12112_27_gram475_run : box12112_27_gram474_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram474_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram474_left

def box12112_27_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram474_left 0 0 2 3 (59919929878511) false).map Grid.toRows)
def box12112_27_gram475_left : Option (Grid 12) := box12112_27_gram475_leftRows.map Grid.ofRows
theorem box12112_27_gram475_left_eq : splitChild? row12112Orientation.signs box12112_27_gram474_left 0 0 2 3 (59919929878511) false = box12112_27_gram475_left := by decide +kernel

def box12112_27_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram474_left 0 0 2 3 (59919929878511) true).map Grid.toRows)
def box12112_27_gram475_right : Option (Grid 12) := box12112_27_gram475_rightRows.map Grid.ofRows
theorem box12112_27_gram475_right_eq : splitChild? row12112Orientation.signs box12112_27_gram474_left 0 0 2 3 (59919929878511) true = box12112_27_gram475_right := by decide +kernel

def box12112_27_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram475_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_27_gram497_run0 : Option (Grid 12) := box12112_27_gram497_run0Rows.map Grid.ofRows
theorem box12112_27_gram497_run0_eq : (box12112_27_gram475_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_27_gram497_run0 := by decide +kernel

theorem box12112_27_gram497_run : box12112_27_gram475_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_27_gram497_run0 :=
  box12112_27_gram497_run0_eq

def box12112_27_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram497_run0 0 0 3 6 (-3022811876381) false).map Grid.toRows)
def box12112_27_gram497_left : Option (Grid 12) := box12112_27_gram497_leftRows.map Grid.ofRows
theorem box12112_27_gram497_left_eq : splitChild? row12112Orientation.signs box12112_27_gram497_run0 0 0 3 6 (-3022811876381) false = box12112_27_gram497_left := by decide +kernel

def box12112_27_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram497_run0 0 0 3 6 (-3022811876381) true).map Grid.toRows)
def box12112_27_gram497_right : Option (Grid 12) := box12112_27_gram497_rightRows.map Grid.ofRows
theorem box12112_27_gram497_right_eq : splitChild? row12112Orientation.signs box12112_27_gram497_run0 0 0 3 6 (-3022811876381) true = box12112_27_gram497_right := by decide +kernel

theorem box12112_27_gram626_run : box12112_27_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram0_right

def box12112_27_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram0_right 0 0 3 6 (114745409074704) false).map Grid.toRows)
def box12112_27_gram626_left : Option (Grid 12) := box12112_27_gram626_leftRows.map Grid.ofRows
theorem box12112_27_gram626_left_eq : splitChild? row12112Orientation.signs box12112_27_gram0_right 0 0 3 6 (114745409074704) false = box12112_27_gram626_left := by decide +kernel

def box12112_27_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram0_right 0 0 3 6 (114745409074704) true).map Grid.toRows)
def box12112_27_gram626_right : Option (Grid 12) := box12112_27_gram626_rightRows.map Grid.ofRows
theorem box12112_27_gram626_right_eq : splitChild? row12112Orientation.signs box12112_27_gram0_right 0 0 3 6 (114745409074704) true = box12112_27_gram626_right := by decide +kernel

theorem box12112_27_gram627_run : box12112_27_gram626_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram626_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram626_left

def box12112_27_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram626_left 0 0 2 8 (-118595035286889) false).map Grid.toRows)
def box12112_27_gram627_left : Option (Grid 12) := box12112_27_gram627_leftRows.map Grid.ofRows
theorem box12112_27_gram627_left_eq : splitChild? row12112Orientation.signs box12112_27_gram626_left 0 0 2 8 (-118595035286889) false = box12112_27_gram627_left := by decide +kernel

def box12112_27_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram626_left 0 0 2 8 (-118595035286889) true).map Grid.toRows)
def box12112_27_gram627_right : Option (Grid 12) := box12112_27_gram627_rightRows.map Grid.ofRows
theorem box12112_27_gram627_right_eq : splitChild? row12112Orientation.signs box12112_27_gram626_left 0 0 2 8 (-118595035286889) true = box12112_27_gram627_right := by decide +kernel

def box12112_27_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram627_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_27_gram628_run0 : Option (Grid 12) := box12112_27_gram628_run0Rows.map Grid.ofRows
theorem box12112_27_gram628_run0_eq : (box12112_27_gram627_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_27_gram628_run0 := by decide +kernel

theorem box12112_27_gram628_run : box12112_27_gram627_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_27_gram628_run0 :=
  box12112_27_gram628_run0_eq

def box12112_27_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram628_run0 0 0 2 3 (77755739981108) false).map Grid.toRows)
def box12112_27_gram628_left : Option (Grid 12) := box12112_27_gram628_leftRows.map Grid.ofRows
theorem box12112_27_gram628_left_eq : splitChild? row12112Orientation.signs box12112_27_gram628_run0 0 0 2 3 (77755739981108) false = box12112_27_gram628_left := by decide +kernel

def box12112_27_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram628_run0 0 0 2 3 (77755739981108) true).map Grid.toRows)
def box12112_27_gram628_right : Option (Grid 12) := box12112_27_gram628_rightRows.map Grid.ofRows
theorem box12112_27_gram628_right_eq : splitChild? row12112Orientation.signs box12112_27_gram628_run0 0 0 2 3 (77755739981108) true = box12112_27_gram628_right := by decide +kernel

theorem box12112_27_gram629_run : box12112_27_gram628_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram628_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram628_left

def box12112_27_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram628_left 0 0 3 6 (67638120694270) false).map Grid.toRows)
def box12112_27_gram629_left : Option (Grid 12) := box12112_27_gram629_leftRows.map Grid.ofRows
theorem box12112_27_gram629_left_eq : splitChild? row12112Orientation.signs box12112_27_gram628_left 0 0 3 6 (67638120694270) false = box12112_27_gram629_left := by decide +kernel

def box12112_27_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram628_left 0 0 3 6 (67638120694270) true).map Grid.toRows)
def box12112_27_gram629_right : Option (Grid 12) := box12112_27_gram629_rightRows.map Grid.ofRows
theorem box12112_27_gram629_right_eq : splitChild? row12112Orientation.signs box12112_27_gram628_left 0 0 3 6 (67638120694270) true = box12112_27_gram629_right := by decide +kernel

def box12112_27_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram629_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_27_gram630_run0 : Option (Grid 12) := box12112_27_gram630_run0Rows.map Grid.ofRows
theorem box12112_27_gram630_run0_eq : (box12112_27_gram629_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_27_gram630_run0 := by decide +kernel

theorem box12112_27_gram630_run : box12112_27_gram629_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_27_gram630_run0 :=
  box12112_27_gram630_run0_eq

def box12112_27_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram630_run0 0 0 2 8 (-163777510561231) false).map Grid.toRows)
def box12112_27_gram630_left : Option (Grid 12) := box12112_27_gram630_leftRows.map Grid.ofRows
theorem box12112_27_gram630_left_eq : splitChild? row12112Orientation.signs box12112_27_gram630_run0 0 0 2 8 (-163777510561231) false = box12112_27_gram630_left := by decide +kernel

def box12112_27_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram630_run0 0 0 2 8 (-163777510561231) true).map Grid.toRows)
def box12112_27_gram630_right : Option (Grid 12) := box12112_27_gram630_rightRows.map Grid.ofRows
theorem box12112_27_gram630_right_eq : splitChild? row12112Orientation.signs box12112_27_gram630_run0 0 0 2 8 (-163777510561231) true = box12112_27_gram630_right := by decide +kernel

theorem box12112_27_gram660_run : box12112_27_gram630_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram630_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram630_right

def box12112_27_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram630_right 0 0 2 3 (52992912359656) false).map Grid.toRows)
def box12112_27_gram660_left : Option (Grid 12) := box12112_27_gram660_leftRows.map Grid.ofRows
theorem box12112_27_gram660_left_eq : splitChild? row12112Orientation.signs box12112_27_gram630_right 0 0 2 3 (52992912359656) false = box12112_27_gram660_left := by decide +kernel

def box12112_27_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram630_right 0 0 2 3 (52992912359656) true).map Grid.toRows)
def box12112_27_gram660_right : Option (Grid 12) := box12112_27_gram660_rightRows.map Grid.ofRows
theorem box12112_27_gram660_right_eq : splitChild? row12112Orientation.signs box12112_27_gram630_right 0 0 2 3 (52992912359656) true = box12112_27_gram660_right := by decide +kernel

def box12112_27_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram660_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_27_gram661_run0 : Option (Grid 12) := box12112_27_gram661_run0Rows.map Grid.ofRows
theorem box12112_27_gram661_run0_eq : (box12112_27_gram660_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_27_gram661_run0 := by decide +kernel

theorem box12112_27_gram661_run : box12112_27_gram660_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_27_gram661_run0 :=
  box12112_27_gram661_run0_eq

def box12112_27_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram661_run0 0 0 3 6 (44084476504053) false).map Grid.toRows)
def box12112_27_gram661_left : Option (Grid 12) := box12112_27_gram661_leftRows.map Grid.ofRows
theorem box12112_27_gram661_left_eq : splitChild? row12112Orientation.signs box12112_27_gram661_run0 0 0 3 6 (44084476504053) false = box12112_27_gram661_left := by decide +kernel

def box12112_27_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram661_run0 0 0 3 6 (44084476504053) true).map Grid.toRows)
def box12112_27_gram661_right : Option (Grid 12) := box12112_27_gram661_rightRows.map Grid.ofRows
theorem box12112_27_gram661_right_eq : splitChild? row12112Orientation.signs box12112_27_gram661_run0 0 0 3 6 (44084476504053) true = box12112_27_gram661_right := by decide +kernel

def box12112_27_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram660_right.bind (run row12112Orientation.signs 3 0x728342532130))).map Grid.toRows)
def box12112_27_gram736_run0 : Option (Grid 12) := box12112_27_gram736_run0Rows.map Grid.ofRows
theorem box12112_27_gram736_run0_eq : (box12112_27_gram660_right.bind (run row12112Orientation.signs 3 0x728342532130)) = box12112_27_gram736_run0 := by decide +kernel

theorem box12112_27_gram736_run : box12112_27_gram660_right.bind (run row12112Orientation.signs 3 0x728342532130) = box12112_27_gram736_run0 :=
  box12112_27_gram736_run0_eq

def box12112_27_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram736_run0 0 0 3 6 (44084476504053) false).map Grid.toRows)
def box12112_27_gram736_left : Option (Grid 12) := box12112_27_gram736_leftRows.map Grid.ofRows
theorem box12112_27_gram736_left_eq : splitChild? row12112Orientation.signs box12112_27_gram736_run0 0 0 3 6 (44084476504053) false = box12112_27_gram736_left := by decide +kernel

def box12112_27_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram736_run0 0 0 3 6 (44084476504053) true).map Grid.toRows)
def box12112_27_gram736_right : Option (Grid 12) := box12112_27_gram736_rightRows.map Grid.ofRows
theorem box12112_27_gram736_right_eq : splitChild? row12112Orientation.signs box12112_27_gram736_run0 0 0 3 6 (44084476504053) true = box12112_27_gram736_right := by decide +kernel

def box12112_27_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram629_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_27_gram807_run0 : Option (Grid 12) := box12112_27_gram807_run0Rows.map Grid.ofRows
theorem box12112_27_gram807_run0_eq : (box12112_27_gram629_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_27_gram807_run0 := by decide +kernel

theorem box12112_27_gram807_run : box12112_27_gram629_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_27_gram807_run0 :=
  box12112_27_gram807_run0_eq

def box12112_27_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram807_run0 0 0 2 8 (-163777510561231) false).map Grid.toRows)
def box12112_27_gram807_left : Option (Grid 12) := box12112_27_gram807_leftRows.map Grid.ofRows
theorem box12112_27_gram807_left_eq : splitChild? row12112Orientation.signs box12112_27_gram807_run0 0 0 2 8 (-163777510561231) false = box12112_27_gram807_left := by decide +kernel

def box12112_27_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram807_run0 0 0 2 8 (-163777510561231) true).map Grid.toRows)
def box12112_27_gram807_right : Option (Grid 12) := box12112_27_gram807_rightRows.map Grid.ofRows
theorem box12112_27_gram807_right_eq : splitChild? row12112Orientation.signs box12112_27_gram807_run0 0 0 2 8 (-163777510561231) true = box12112_27_gram807_right := by decide +kernel

def box12112_27_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram807_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_27_gram827_run0 : Option (Grid 12) := box12112_27_gram827_run0Rows.map Grid.ofRows
theorem box12112_27_gram827_run0_eq : (box12112_27_gram807_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_27_gram827_run0 := by decide +kernel

theorem box12112_27_gram827_run : box12112_27_gram807_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_27_gram827_run0 :=
  box12112_27_gram827_run0_eq

def box12112_27_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram827_run0 0 0 2 3 (52992912359656) false).map Grid.toRows)
def box12112_27_gram827_left : Option (Grid 12) := box12112_27_gram827_leftRows.map Grid.ofRows
theorem box12112_27_gram827_left_eq : splitChild? row12112Orientation.signs box12112_27_gram827_run0 0 0 2 3 (52992912359656) false = box12112_27_gram827_left := by decide +kernel

def box12112_27_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram827_run0 0 0 2 3 (52992912359656) true).map Grid.toRows)
def box12112_27_gram827_right : Option (Grid 12) := box12112_27_gram827_rightRows.map Grid.ofRows
theorem box12112_27_gram827_right_eq : splitChild? row12112Orientation.signs box12112_27_gram827_run0 0 0 2 3 (52992912359656) true = box12112_27_gram827_right := by decide +kernel

def box12112_27_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram627_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_27_gram921_run0 : Option (Grid 12) := box12112_27_gram921_run0Rows.map Grid.ofRows
theorem box12112_27_gram921_run0_eq : (box12112_27_gram627_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram921_run0 := by decide +kernel

theorem box12112_27_gram921_run : box12112_27_gram627_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram921_run0 :=
  box12112_27_gram921_run0_eq

def box12112_27_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram921_run0 0 0 2 3 (91781040781771) false).map Grid.toRows)
def box12112_27_gram921_left : Option (Grid 12) := box12112_27_gram921_leftRows.map Grid.ofRows
theorem box12112_27_gram921_left_eq : splitChild? row12112Orientation.signs box12112_27_gram921_run0 0 0 2 3 (91781040781771) false = box12112_27_gram921_left := by decide +kernel

def box12112_27_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram921_run0 0 0 2 3 (91781040781771) true).map Grid.toRows)
def box12112_27_gram921_right : Option (Grid 12) := box12112_27_gram921_rightRows.map Grid.ofRows
theorem box12112_27_gram921_right_eq : splitChild? row12112Orientation.signs box12112_27_gram921_run0 0 0 2 3 (91781040781771) true = box12112_27_gram921_right := by decide +kernel

theorem box12112_27_gram922_run : box12112_27_gram921_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram921_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram921_left

def box12112_27_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram921_left 0 0 3 6 (67638120694270) false).map Grid.toRows)
def box12112_27_gram922_left : Option (Grid 12) := box12112_27_gram922_leftRows.map Grid.ofRows
theorem box12112_27_gram922_left_eq : splitChild? row12112Orientation.signs box12112_27_gram921_left 0 0 3 6 (67638120694270) false = box12112_27_gram922_left := by decide +kernel

def box12112_27_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram921_left 0 0 3 6 (67638120694270) true).map Grid.toRows)
def box12112_27_gram922_right : Option (Grid 12) := box12112_27_gram922_rightRows.map Grid.ofRows
theorem box12112_27_gram922_right_eq : splitChild? row12112Orientation.signs box12112_27_gram921_left 0 0 3 6 (67638120694270) true = box12112_27_gram922_right := by decide +kernel

def box12112_27_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram922_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_27_gram923_run0 : Option (Grid 12) := box12112_27_gram923_run0Rows.map Grid.ofRows
theorem box12112_27_gram923_run0_eq : (box12112_27_gram922_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_27_gram923_run0 := by decide +kernel

theorem box12112_27_gram923_run : box12112_27_gram922_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_27_gram923_run0 :=
  box12112_27_gram923_run0_eq

def box12112_27_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram923_run0 0 0 2 8 (-73412560012547) false).map Grid.toRows)
def box12112_27_gram923_left : Option (Grid 12) := box12112_27_gram923_leftRows.map Grid.ofRows
theorem box12112_27_gram923_left_eq : splitChild? row12112Orientation.signs box12112_27_gram923_run0 0 0 2 8 (-73412560012547) false = box12112_27_gram923_left := by decide +kernel

def box12112_27_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram923_run0 0 0 2 8 (-73412560012547) true).map Grid.toRows)
def box12112_27_gram923_right : Option (Grid 12) := box12112_27_gram923_rightRows.map Grid.ofRows
theorem box12112_27_gram923_right_eq : splitChild? row12112Orientation.signs box12112_27_gram923_run0 0 0 2 8 (-73412560012547) true = box12112_27_gram923_right := by decide +kernel

theorem box12112_27_gram924_run : box12112_27_gram923_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram923_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram923_left

def box12112_27_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram923_left 0 0 2 3 (60005562759987) false).map Grid.toRows)
def box12112_27_gram924_left : Option (Grid 12) := box12112_27_gram924_leftRows.map Grid.ofRows
theorem box12112_27_gram924_left_eq : splitChild? row12112Orientation.signs box12112_27_gram923_left 0 0 2 3 (60005562759987) false = box12112_27_gram924_left := by decide +kernel

def box12112_27_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram923_left 0 0 2 3 (60005562759987) true).map Grid.toRows)
def box12112_27_gram924_right : Option (Grid 12) := box12112_27_gram924_rightRows.map Grid.ofRows
theorem box12112_27_gram924_right_eq : splitChild? row12112Orientation.signs box12112_27_gram923_left 0 0 2 3 (60005562759987) true = box12112_27_gram924_right := by decide +kernel

theorem box12112_27_gram930_run : box12112_27_gram924_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram924_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram924_right

def box12112_27_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram924_right 0 0 3 6 (44084476504053) false).map Grid.toRows)
def box12112_27_gram930_left : Option (Grid 12) := box12112_27_gram930_leftRows.map Grid.ofRows
theorem box12112_27_gram930_left_eq : splitChild? row12112Orientation.signs box12112_27_gram924_right 0 0 3 6 (44084476504053) false = box12112_27_gram930_left := by decide +kernel

def box12112_27_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram924_right 0 0 3 6 (44084476504053) true).map Grid.toRows)
def box12112_27_gram930_right : Option (Grid 12) := box12112_27_gram930_rightRows.map Grid.ofRows
theorem box12112_27_gram930_right_eq : splitChild? row12112Orientation.signs box12112_27_gram924_right 0 0 3 6 (44084476504053) true = box12112_27_gram930_right := by decide +kernel

theorem box12112_27_gram1108_run : box12112_27_gram626_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram626_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram626_right

def box12112_27_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram626_right 0 0 2 8 (-118595035286889) false).map Grid.toRows)
def box12112_27_gram1108_left : Option (Grid 12) := box12112_27_gram1108_leftRows.map Grid.ofRows
theorem box12112_27_gram1108_left_eq : splitChild? row12112Orientation.signs box12112_27_gram626_right 0 0 2 8 (-118595035286889) false = box12112_27_gram1108_left := by decide +kernel

def box12112_27_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram626_right 0 0 2 8 (-118595035286889) true).map Grid.toRows)
def box12112_27_gram1108_right : Option (Grid 12) := box12112_27_gram1108_rightRows.map Grid.ofRows
theorem box12112_27_gram1108_right_eq : splitChild? row12112Orientation.signs box12112_27_gram626_right 0 0 2 8 (-118595035286889) true = box12112_27_gram1108_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
