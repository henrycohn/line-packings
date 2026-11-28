module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_28_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (208959985835573, 209144703789039)))).map Grid.toRows)
def box12112_28_start : Option (Grid 12) := box12112_28_startRows.map Grid.ofRows
theorem box12112_28_start_eq : (some (angleStart row12112Pattern row12112Cuts (208959985835573, 209144703789039))) = box12112_28_start := by decide +kernel

def box12112_28_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_28_gram0_run0 : Option (Grid 12) := box12112_28_gram0_run0Rows.map Grid.ofRows
theorem box12112_28_gram0_run0_eq : (box12112_28_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_28_gram0_run0 := by decide +kernel

theorem box12112_28_gram0_run : box12112_28_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_28_gram0_run0 :=
  box12112_28_gram0_run0_eq

def box12112_28_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram0_run0 0 0 3 6 (20955660561612) false).map Grid.toRows)
def box12112_28_gram0_left : Option (Grid 12) := box12112_28_gram0_leftRows.map Grid.ofRows
theorem box12112_28_gram0_left_eq : splitChild? row12112Orientation.signs box12112_28_gram0_run0 0 0 3 6 (20955660561612) false = box12112_28_gram0_left := by decide +kernel

def box12112_28_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram0_run0 0 0 3 6 (20955660561612) true).map Grid.toRows)
def box12112_28_gram0_right : Option (Grid 12) := box12112_28_gram0_rightRows.map Grid.ofRows
theorem box12112_28_gram0_right_eq : splitChild? row12112Orientation.signs box12112_28_gram0_run0 0 0 3 6 (20955660561612) true = box12112_28_gram0_right := by decide +kernel

theorem box12112_28_gram1_run : box12112_28_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram0_left

def box12112_28_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram0_left 0 0 3 6 (-73138861052102) false).map Grid.toRows)
def box12112_28_gram1_left : Option (Grid 12) := box12112_28_gram1_leftRows.map Grid.ofRows
theorem box12112_28_gram1_left_eq : splitChild? row12112Orientation.signs box12112_28_gram0_left 0 0 3 6 (-73138861052102) false = box12112_28_gram1_left := by decide +kernel

def box12112_28_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram0_left 0 0 3 6 (-73138861052102) true).map Grid.toRows)
def box12112_28_gram1_right : Option (Grid 12) := box12112_28_gram1_rightRows.map Grid.ofRows
theorem box12112_28_gram1_right_eq : splitChild? row12112Orientation.signs box12112_28_gram0_left 0 0 3 6 (-73138861052102) true = box12112_28_gram1_right := by decide +kernel

theorem box12112_28_gram75_run : box12112_28_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1_right

def box12112_28_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1_right 0 0 2 8 (-118961533023875) false).map Grid.toRows)
def box12112_28_gram75_left : Option (Grid 12) := box12112_28_gram75_leftRows.map Grid.ofRows
theorem box12112_28_gram75_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1_right 0 0 2 8 (-118961533023875) false = box12112_28_gram75_left := by decide +kernel

def box12112_28_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1_right 0 0 2 8 (-118961533023875) true).map Grid.toRows)
def box12112_28_gram75_right : Option (Grid 12) := box12112_28_gram75_rightRows.map Grid.ofRows
theorem box12112_28_gram75_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1_right 0 0 2 8 (-118961533023875) true = box12112_28_gram75_right := by decide +kernel

def box12112_28_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram75_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_28_gram76_run0 : Option (Grid 12) := box12112_28_gram76_run0Rows.map Grid.ofRows
theorem box12112_28_gram76_run0_eq : (box12112_28_gram75_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_28_gram76_run0 := by decide +kernel

theorem box12112_28_gram76_run : box12112_28_gram75_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_28_gram76_run0 :=
  box12112_28_gram76_run0_eq

def box12112_28_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram76_run0 0 0 2 3 (77739480956680) false).map Grid.toRows)
def box12112_28_gram76_left : Option (Grid 12) := box12112_28_gram76_leftRows.map Grid.ofRows
theorem box12112_28_gram76_left_eq : splitChild? row12112Orientation.signs box12112_28_gram76_run0 0 0 2 3 (77739480956680) false = box12112_28_gram76_left := by decide +kernel

def box12112_28_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram76_run0 0 0 2 3 (77739480956680) true).map Grid.toRows)
def box12112_28_gram76_right : Option (Grid 12) := box12112_28_gram76_rightRows.map Grid.ofRows
theorem box12112_28_gram76_right_eq : splitChild? row12112Orientation.signs box12112_28_gram76_run0 0 0 2 3 (77739480956680) true = box12112_28_gram76_right := by decide +kernel

def box12112_28_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram76_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_28_gram77_run0 : Option (Grid 12) := box12112_28_gram77_run0Rows.map Grid.ofRows
theorem box12112_28_gram77_run0_eq : (box12112_28_gram76_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_28_gram77_run0 := by decide +kernel

theorem box12112_28_gram77_run : box12112_28_gram76_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_28_gram77_run0 :=
  box12112_28_gram77_run0_eq

def box12112_28_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram77_run0 0 0 3 6 (-26091600245245) false).map Grid.toRows)
def box12112_28_gram77_left : Option (Grid 12) := box12112_28_gram77_leftRows.map Grid.ofRows
theorem box12112_28_gram77_left_eq : splitChild? row12112Orientation.signs box12112_28_gram77_run0 0 0 3 6 (-26091600245245) false = box12112_28_gram77_left := by decide +kernel

def box12112_28_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram77_run0 0 0 3 6 (-26091600245245) true).map Grid.toRows)
def box12112_28_gram77_right : Option (Grid 12) := box12112_28_gram77_rightRows.map Grid.ofRows
theorem box12112_28_gram77_right_eq : splitChild? row12112Orientation.signs box12112_28_gram77_run0 0 0 3 6 (-26091600245245) true = box12112_28_gram77_right := by decide +kernel

theorem box12112_28_gram78_run : box12112_28_gram77_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram77_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram77_left

def box12112_28_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram77_left 0 0 2 8 (-160304082424767) false).map Grid.toRows)
def box12112_28_gram78_left : Option (Grid 12) := box12112_28_gram78_leftRows.map Grid.ofRows
theorem box12112_28_gram78_left_eq : splitChild? row12112Orientation.signs box12112_28_gram77_left 0 0 2 8 (-160304082424767) false = box12112_28_gram78_left := by decide +kernel

def box12112_28_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram77_left 0 0 2 8 (-160304082424767) true).map Grid.toRows)
def box12112_28_gram78_right : Option (Grid 12) := box12112_28_gram78_rightRows.map Grid.ofRows
theorem box12112_28_gram78_right_eq : splitChild? row12112Orientation.signs box12112_28_gram77_left 0 0 2 8 (-160304082424767) true = box12112_28_gram78_right := by decide +kernel

theorem box12112_28_gram94_run : box12112_28_gram78_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram78_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram78_right

def box12112_28_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram78_right 0 0 2 3 (53258921607695) false).map Grid.toRows)
def box12112_28_gram94_left : Option (Grid 12) := box12112_28_gram94_leftRows.map Grid.ofRows
theorem box12112_28_gram94_left_eq : splitChild? row12112Orientation.signs box12112_28_gram78_right 0 0 2 3 (53258921607695) false = box12112_28_gram94_left := by decide +kernel

def box12112_28_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram78_right 0 0 2 3 (53258921607695) true).map Grid.toRows)
def box12112_28_gram94_right : Option (Grid 12) := box12112_28_gram94_rightRows.map Grid.ofRows
theorem box12112_28_gram94_right_eq : splitChild? row12112Orientation.signs box12112_28_gram78_right 0 0 2 3 (53258921607695) true = box12112_28_gram94_right := by decide +kernel

def box12112_28_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram94_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_28_gram95_run0 : Option (Grid 12) := box12112_28_gram95_run0Rows.map Grid.ofRows
theorem box12112_28_gram95_run0_eq : (box12112_28_gram94_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_28_gram95_run0 := by decide +kernel

theorem box12112_28_gram95_run : box12112_28_gram94_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_28_gram95_run0 :=
  box12112_28_gram95_run0_eq

def box12112_28_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram95_run0 0 0 3 6 (-49615230648674) false).map Grid.toRows)
def box12112_28_gram95_left : Option (Grid 12) := box12112_28_gram95_leftRows.map Grid.ofRows
theorem box12112_28_gram95_left_eq : splitChild? row12112Orientation.signs box12112_28_gram95_run0 0 0 3 6 (-49615230648674) false = box12112_28_gram95_left := by decide +kernel

def box12112_28_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram95_run0 0 0 3 6 (-49615230648674) true).map Grid.toRows)
def box12112_28_gram95_right : Option (Grid 12) := box12112_28_gram95_rightRows.map Grid.ofRows
theorem box12112_28_gram95_right_eq : splitChild? row12112Orientation.signs box12112_28_gram95_run0 0 0 3 6 (-49615230648674) true = box12112_28_gram95_right := by decide +kernel

def box12112_28_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram95_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130))).map Grid.toRows)
def box12112_28_gram117_run0 : Option (Grid 12) := box12112_28_gram117_run0Rows.map Grid.ofRows
theorem box12112_28_gram117_run0_eq : (box12112_28_gram95_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130)) = box12112_28_gram117_run0 := by decide +kernel

theorem box12112_28_gram117_run : box12112_28_gram95_right.bind (run row12112Orientation.signs 7 0x8673726351635162653261326130) = box12112_28_gram117_run0 :=
  box12112_28_gram117_run0_eq

def box12112_28_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram117_run0 0 0 2 8 (-139632807724321) false).map Grid.toRows)
def box12112_28_gram117_left : Option (Grid 12) := box12112_28_gram117_leftRows.map Grid.ofRows
theorem box12112_28_gram117_left_eq : splitChild? row12112Orientation.signs box12112_28_gram117_run0 0 0 2 8 (-139632807724321) false = box12112_28_gram117_left := by decide +kernel

def box12112_28_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram117_run0 0 0 2 8 (-139632807724321) true).map Grid.toRows)
def box12112_28_gram117_right : Option (Grid 12) := box12112_28_gram117_rightRows.map Grid.ofRows
theorem box12112_28_gram117_right_eq : splitChild? row12112Orientation.signs box12112_28_gram117_run0 0 0 2 8 (-139632807724321) true = box12112_28_gram117_right := by decide +kernel

def box12112_28_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram77_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_28_gram183_run0 : Option (Grid 12) := box12112_28_gram183_run0Rows.map Grid.ofRows
theorem box12112_28_gram183_run0_eq : (box12112_28_gram77_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_28_gram183_run0 := by decide +kernel

theorem box12112_28_gram183_run : box12112_28_gram77_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_28_gram183_run0 :=
  box12112_28_gram183_run0_eq

def box12112_28_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram183_run0 0 0 2 8 (-164053118406457) false).map Grid.toRows)
def box12112_28_gram183_left : Option (Grid 12) := box12112_28_gram183_leftRows.map Grid.ofRows
theorem box12112_28_gram183_left_eq : splitChild? row12112Orientation.signs box12112_28_gram183_run0 0 0 2 8 (-164053118406457) false = box12112_28_gram183_left := by decide +kernel

def box12112_28_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram183_run0 0 0 2 8 (-164053118406457) true).map Grid.toRows)
def box12112_28_gram183_right : Option (Grid 12) := box12112_28_gram183_rightRows.map Grid.ofRows
theorem box12112_28_gram183_right_eq : splitChild? row12112Orientation.signs box12112_28_gram183_run0 0 0 2 8 (-164053118406457) true = box12112_28_gram183_right := by decide +kernel

theorem box12112_28_gram211_run : box12112_28_gram183_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram183_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram183_right

def box12112_28_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram183_right 0 0 2 3 (53258921607695) false).map Grid.toRows)
def box12112_28_gram211_left : Option (Grid 12) := box12112_28_gram211_leftRows.map Grid.ofRows
theorem box12112_28_gram211_left_eq : splitChild? row12112Orientation.signs box12112_28_gram183_right 0 0 2 3 (53258921607695) false = box12112_28_gram211_left := by decide +kernel

def box12112_28_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram183_right 0 0 2 3 (53258921607695) true).map Grid.toRows)
def box12112_28_gram211_right : Option (Grid 12) := box12112_28_gram211_rightRows.map Grid.ofRows
theorem box12112_28_gram211_right_eq : splitChild? row12112Orientation.signs box12112_28_gram183_right 0 0 2 3 (53258921607695) true = box12112_28_gram211_right := by decide +kernel

def box12112_28_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram211_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_28_gram212_run0 : Option (Grid 12) := box12112_28_gram212_run0Rows.map Grid.ofRows
theorem box12112_28_gram212_run0_eq : (box12112_28_gram211_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_28_gram212_run0 := by decide +kernel

theorem box12112_28_gram212_run : box12112_28_gram211_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_28_gram212_run0 :=
  box12112_28_gram212_run0_eq

def box12112_28_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram212_run0 0 0 3 6 (-2567969841817) false).map Grid.toRows)
def box12112_28_gram212_left : Option (Grid 12) := box12112_28_gram212_leftRows.map Grid.ofRows
theorem box12112_28_gram212_left_eq : splitChild? row12112Orientation.signs box12112_28_gram212_run0 0 0 3 6 (-2567969841817) false = box12112_28_gram212_left := by decide +kernel

def box12112_28_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram212_run0 0 0 3 6 (-2567969841817) true).map Grid.toRows)
def box12112_28_gram212_right : Option (Grid 12) := box12112_28_gram212_rightRows.map Grid.ofRows
theorem box12112_28_gram212_right_eq : splitChild? row12112Orientation.signs box12112_28_gram212_run0 0 0 3 6 (-2567969841817) true = box12112_28_gram212_right := by decide +kernel

def box12112_28_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram212_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_28_gram213_run0 : Option (Grid 12) := box12112_28_gram213_run0Rows.map Grid.ofRows
theorem box12112_28_gram213_run0_eq : (box12112_28_gram212_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_28_gram213_run0 := by decide +kernel

theorem box12112_28_gram213_run : box12112_28_gram212_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_28_gram213_run0 :=
  box12112_28_gram213_run0_eq

def box12112_28_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram213_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
def box12112_28_gram213_left : Option (Grid 12) := box12112_28_gram213_leftRows.map Grid.ofRows
theorem box12112_28_gram213_left_eq : splitChild? row12112Orientation.signs box12112_28_gram213_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram213_left := by decide +kernel

def box12112_28_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram213_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
def box12112_28_gram213_right : Option (Grid 12) := box12112_28_gram213_rightRows.map Grid.ofRows
theorem box12112_28_gram213_right_eq : splitChild? row12112Orientation.signs box12112_28_gram213_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram213_right := by decide +kernel

theorem box12112_28_gram214_run : box12112_28_gram213_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram213_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram213_left

def box12112_28_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram213_left 0 0 2 3 (41018641933202) false).map Grid.toRows)
def box12112_28_gram214_left : Option (Grid 12) := box12112_28_gram214_leftRows.map Grid.ofRows
theorem box12112_28_gram214_left_eq : splitChild? row12112Orientation.signs box12112_28_gram213_left 0 0 2 3 (41018641933202) false = box12112_28_gram214_left := by decide +kernel

def box12112_28_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram213_left 0 0 2 3 (41018641933202) true).map Grid.toRows)
def box12112_28_gram214_right : Option (Grid 12) := box12112_28_gram214_rightRows.map Grid.ofRows
theorem box12112_28_gram214_right_eq : splitChild? row12112Orientation.signs box12112_28_gram213_left 0 0 2 3 (41018641933202) true = box12112_28_gram214_right := by decide +kernel

def box12112_28_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram212_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
def box12112_28_gram278_run0 : Option (Grid 12) := box12112_28_gram278_run0Rows.map Grid.ofRows
theorem box12112_28_gram278_run0_eq : (box12112_28_gram212_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_28_gram278_run0 := by decide +kernel

theorem box12112_28_gram278_run : box12112_28_gram212_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_28_gram278_run0 :=
  box12112_28_gram278_run0_eq

def box12112_28_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram278_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
def box12112_28_gram278_left : Option (Grid 12) := box12112_28_gram278_leftRows.map Grid.ofRows
theorem box12112_28_gram278_left_eq : splitChild? row12112Orientation.signs box12112_28_gram278_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram278_left := by decide +kernel

def box12112_28_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram278_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
def box12112_28_gram278_right : Option (Grid 12) := box12112_28_gram278_rightRows.map Grid.ofRows
theorem box12112_28_gram278_right_eq : splitChild? row12112Orientation.signs box12112_28_gram278_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram278_right := by decide +kernel

def box12112_28_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram75_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_28_gram377_run0 : Option (Grid 12) := box12112_28_gram377_run0Rows.map Grid.ofRows
theorem box12112_28_gram377_run0_eq : (box12112_28_gram75_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram377_run0 := by decide +kernel

theorem box12112_28_gram377_run : box12112_28_gram75_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram377_run0 :=
  box12112_28_gram377_run0_eq

def box12112_28_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram377_run0 0 0 2 3 (92021043623549) false).map Grid.toRows)
def box12112_28_gram377_left : Option (Grid 12) := box12112_28_gram377_leftRows.map Grid.ofRows
theorem box12112_28_gram377_left_eq : splitChild? row12112Orientation.signs box12112_28_gram377_run0 0 0 2 3 (92021043623549) false = box12112_28_gram377_left := by decide +kernel

def box12112_28_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram377_run0 0 0 2 3 (92021043623549) true).map Grid.toRows)
def box12112_28_gram377_right : Option (Grid 12) := box12112_28_gram377_rightRows.map Grid.ofRows
theorem box12112_28_gram377_right_eq : splitChild? row12112Orientation.signs box12112_28_gram377_run0 0 0 2 3 (92021043623549) true = box12112_28_gram377_right := by decide +kernel

def box12112_28_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram377_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_28_gram378_run0 : Option (Grid 12) := box12112_28_gram378_run0Rows.map Grid.ofRows
theorem box12112_28_gram378_run0_eq : (box12112_28_gram377_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_28_gram378_run0 := by decide +kernel

theorem box12112_28_gram378_run : box12112_28_gram377_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_28_gram378_run0 :=
  box12112_28_gram378_run0_eq

def box12112_28_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram378_run0 0 0 3 6 (-26091600245245) false).map Grid.toRows)
def box12112_28_gram378_left : Option (Grid 12) := box12112_28_gram378_leftRows.map Grid.ofRows
theorem box12112_28_gram378_left_eq : splitChild? row12112Orientation.signs box12112_28_gram378_run0 0 0 3 6 (-26091600245245) false = box12112_28_gram378_left := by decide +kernel

def box12112_28_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram378_run0 0 0 3 6 (-26091600245245) true).map Grid.toRows)
def box12112_28_gram378_right : Option (Grid 12) := box12112_28_gram378_rightRows.map Grid.ofRows
theorem box12112_28_gram378_right_eq : splitChild? row12112Orientation.signs box12112_28_gram378_run0 0 0 3 6 (-26091600245245) true = box12112_28_gram378_right := by decide +kernel

def box12112_28_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram378_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_28_gram379_run0 : Option (Grid 12) := box12112_28_gram379_run0Rows.map Grid.ofRows
theorem box12112_28_gram379_run0_eq : (box12112_28_gram378_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_28_gram379_run0 := by decide +kernel

theorem box12112_28_gram379_run : box12112_28_gram378_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_28_gram379_run0 :=
  box12112_28_gram379_run0_eq

def box12112_28_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram379_run0 0 0 2 8 (-73869947641293) false).map Grid.toRows)
def box12112_28_gram379_left : Option (Grid 12) := box12112_28_gram379_leftRows.map Grid.ofRows
theorem box12112_28_gram379_left_eq : splitChild? row12112Orientation.signs box12112_28_gram379_run0 0 0 2 8 (-73869947641293) false = box12112_28_gram379_left := by decide +kernel

def box12112_28_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram379_run0 0 0 2 8 (-73869947641293) true).map Grid.toRows)
def box12112_28_gram379_right : Option (Grid 12) := box12112_28_gram379_rightRows.map Grid.ofRows
theorem box12112_28_gram379_right_eq : splitChild? row12112Orientation.signs box12112_28_gram379_run0 0 0 2 8 (-73869947641293) true = box12112_28_gram379_right := by decide +kernel

theorem box12112_28_gram380_run : box12112_28_gram379_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram379_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram379_left

def box12112_28_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram379_left 0 0 2 3 (60399702941129) false).map Grid.toRows)
def box12112_28_gram380_left : Option (Grid 12) := box12112_28_gram380_leftRows.map Grid.ofRows
theorem box12112_28_gram380_left_eq : splitChild? row12112Orientation.signs box12112_28_gram379_left 0 0 2 3 (60399702941129) false = box12112_28_gram380_left := by decide +kernel

def box12112_28_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram379_left 0 0 2 3 (60399702941129) true).map Grid.toRows)
def box12112_28_gram380_right : Option (Grid 12) := box12112_28_gram380_rightRows.map Grid.ofRows
theorem box12112_28_gram380_right_eq : splitChild? row12112Orientation.signs box12112_28_gram379_left 0 0 2 3 (60399702941129) true = box12112_28_gram380_right := by decide +kernel

def box12112_28_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram380_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_28_gram381_run0 : Option (Grid 12) := box12112_28_gram381_run0Rows.map Grid.ofRows
theorem box12112_28_gram381_run0_eq : (box12112_28_gram380_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_28_gram381_run0 := by decide +kernel

theorem box12112_28_gram381_run : box12112_28_gram380_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_28_gram381_run0 :=
  box12112_28_gram381_run0_eq

def box12112_28_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram381_run0 0 0 3 6 (-49615230648674) false).map Grid.toRows)
def box12112_28_gram381_left : Option (Grid 12) := box12112_28_gram381_leftRows.map Grid.ofRows
theorem box12112_28_gram381_left_eq : splitChild? row12112Orientation.signs box12112_28_gram381_run0 0 0 3 6 (-49615230648674) false = box12112_28_gram381_left := by decide +kernel

def box12112_28_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram381_run0 0 0 3 6 (-49615230648674) true).map Grid.toRows)
def box12112_28_gram381_right : Option (Grid 12) := box12112_28_gram381_rightRows.map Grid.ofRows
theorem box12112_28_gram381_right_eq : splitChild? row12112Orientation.signs box12112_28_gram381_run0 0 0 3 6 (-49615230648674) true = box12112_28_gram381_right := by decide +kernel

def box12112_28_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram378_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
def box12112_28_gram488_run0 : Option (Grid 12) := box12112_28_gram488_run0Rows.map Grid.ofRows
theorem box12112_28_gram488_run0_eq : (box12112_28_gram378_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_28_gram488_run0 := by decide +kernel

theorem box12112_28_gram488_run : box12112_28_gram378_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_28_gram488_run0 :=
  box12112_28_gram488_run0_eq

def box12112_28_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram488_run0 0 0 2 8 (-73869947641293) false).map Grid.toRows)
def box12112_28_gram488_left : Option (Grid 12) := box12112_28_gram488_leftRows.map Grid.ofRows
theorem box12112_28_gram488_left_eq : splitChild? row12112Orientation.signs box12112_28_gram488_run0 0 0 2 8 (-73869947641293) false = box12112_28_gram488_left := by decide +kernel

def box12112_28_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram488_run0 0 0 2 8 (-73869947641293) true).map Grid.toRows)
def box12112_28_gram488_right : Option (Grid 12) := box12112_28_gram488_rightRows.map Grid.ofRows
theorem box12112_28_gram488_right_eq : splitChild? row12112Orientation.signs box12112_28_gram488_run0 0 0 2 8 (-73869947641293) true = box12112_28_gram488_right := by decide +kernel

theorem box12112_28_gram489_run : box12112_28_gram488_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram488_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram488_left

def box12112_28_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram488_left 0 0 2 3 (60399702941129) false).map Grid.toRows)
def box12112_28_gram489_left : Option (Grid 12) := box12112_28_gram489_leftRows.map Grid.ofRows
theorem box12112_28_gram489_left_eq : splitChild? row12112Orientation.signs box12112_28_gram488_left 0 0 2 3 (60399702941129) false = box12112_28_gram489_left := by decide +kernel

def box12112_28_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram488_left 0 0 2 3 (60399702941129) true).map Grid.toRows)
def box12112_28_gram489_right : Option (Grid 12) := box12112_28_gram489_rightRows.map Grid.ofRows
theorem box12112_28_gram489_right_eq : splitChild? row12112Orientation.signs box12112_28_gram488_left 0 0 2 3 (60399702941129) true = box12112_28_gram489_right := by decide +kernel

theorem box12112_28_gram513_run : box12112_28_gram489_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram489_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram489_right

def box12112_28_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram489_right 0 0 3 6 (-2567969841817) false).map Grid.toRows)
def box12112_28_gram513_left : Option (Grid 12) := box12112_28_gram513_leftRows.map Grid.ofRows
theorem box12112_28_gram513_left_eq : splitChild? row12112Orientation.signs box12112_28_gram489_right 0 0 3 6 (-2567969841817) false = box12112_28_gram513_left := by decide +kernel

def box12112_28_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram489_right 0 0 3 6 (-2567969841817) true).map Grid.toRows)
def box12112_28_gram513_right : Option (Grid 12) := box12112_28_gram513_rightRows.map Grid.ofRows
theorem box12112_28_gram513_right_eq : splitChild? row12112Orientation.signs box12112_28_gram489_right 0 0 3 6 (-2567969841817) true = box12112_28_gram513_right := by decide +kernel

def box12112_28_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram513_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
def box12112_28_gram561_run0 : Option (Grid 12) := box12112_28_gram561_run0Rows.map Grid.ofRows
theorem box12112_28_gram561_run0_eq : (box12112_28_gram513_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_28_gram561_run0 := by decide +kernel

theorem box12112_28_gram561_run : box12112_28_gram513_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_28_gram561_run0 :=
  box12112_28_gram561_run0_eq

def box12112_28_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram561_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
def box12112_28_gram561_left : Option (Grid 12) := box12112_28_gram561_leftRows.map Grid.ofRows
theorem box12112_28_gram561_left_eq : splitChild? row12112Orientation.signs box12112_28_gram561_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram561_left := by decide +kernel

def box12112_28_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram561_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
def box12112_28_gram561_right : Option (Grid 12) := box12112_28_gram561_rightRows.map Grid.ofRows
theorem box12112_28_gram561_right_eq : splitChild? row12112Orientation.signs box12112_28_gram561_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram561_right := by decide +kernel

theorem box12112_28_gram654_run : box12112_28_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram0_right

def box12112_28_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram0_right 0 0 3 6 (115050182175325) false).map Grid.toRows)
def box12112_28_gram654_left : Option (Grid 12) := box12112_28_gram654_leftRows.map Grid.ofRows
theorem box12112_28_gram654_left_eq : splitChild? row12112Orientation.signs box12112_28_gram0_right 0 0 3 6 (115050182175325) false = box12112_28_gram654_left := by decide +kernel

def box12112_28_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram0_right 0 0 3 6 (115050182175325) true).map Grid.toRows)
def box12112_28_gram654_right : Option (Grid 12) := box12112_28_gram654_rightRows.map Grid.ofRows
theorem box12112_28_gram654_right_eq : splitChild? row12112Orientation.signs box12112_28_gram0_right 0 0 3 6 (115050182175325) true = box12112_28_gram654_right := by decide +kernel

theorem box12112_28_gram655_run : box12112_28_gram654_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram654_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram654_left

def box12112_28_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram654_left 0 0 2 8 (-118961533023875) false).map Grid.toRows)
def box12112_28_gram655_left : Option (Grid 12) := box12112_28_gram655_leftRows.map Grid.ofRows
theorem box12112_28_gram655_left_eq : splitChild? row12112Orientation.signs box12112_28_gram654_left 0 0 2 8 (-118961533023875) false = box12112_28_gram655_left := by decide +kernel

def box12112_28_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram654_left 0 0 2 8 (-118961533023875) true).map Grid.toRows)
def box12112_28_gram655_right : Option (Grid 12) := box12112_28_gram655_rightRows.map Grid.ofRows
theorem box12112_28_gram655_right_eq : splitChild? row12112Orientation.signs box12112_28_gram654_left 0 0 2 8 (-118961533023875) true = box12112_28_gram655_right := by decide +kernel

def box12112_28_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram655_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_28_gram656_run0 : Option (Grid 12) := box12112_28_gram656_run0Rows.map Grid.ofRows
theorem box12112_28_gram656_run0_eq : (box12112_28_gram655_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_28_gram656_run0 := by decide +kernel

theorem box12112_28_gram656_run : box12112_28_gram655_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_28_gram656_run0 :=
  box12112_28_gram656_run0_eq

def box12112_28_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram656_run0 0 0 2 3 (77739480956680) false).map Grid.toRows)
def box12112_28_gram656_left : Option (Grid 12) := box12112_28_gram656_leftRows.map Grid.ofRows
theorem box12112_28_gram656_left_eq : splitChild? row12112Orientation.signs box12112_28_gram656_run0 0 0 2 3 (77739480956680) false = box12112_28_gram656_left := by decide +kernel

def box12112_28_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram656_run0 0 0 2 3 (77739480956680) true).map Grid.toRows)
def box12112_28_gram656_right : Option (Grid 12) := box12112_28_gram656_rightRows.map Grid.ofRows
theorem box12112_28_gram656_right_eq : splitChild? row12112Orientation.signs box12112_28_gram656_run0 0 0 2 3 (77739480956680) true = box12112_28_gram656_right := by decide +kernel

theorem box12112_28_gram657_run : box12112_28_gram656_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram656_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram656_left

def box12112_28_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram656_left 0 0 3 6 (68002921368468) false).map Grid.toRows)
def box12112_28_gram657_left : Option (Grid 12) := box12112_28_gram657_leftRows.map Grid.ofRows
theorem box12112_28_gram657_left_eq : splitChild? row12112Orientation.signs box12112_28_gram656_left 0 0 3 6 (68002921368468) false = box12112_28_gram657_left := by decide +kernel

def box12112_28_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram656_left 0 0 3 6 (68002921368468) true).map Grid.toRows)
def box12112_28_gram657_right : Option (Grid 12) := box12112_28_gram657_rightRows.map Grid.ofRows
theorem box12112_28_gram657_right_eq : splitChild? row12112Orientation.signs box12112_28_gram656_left 0 0 3 6 (68002921368468) true = box12112_28_gram657_right := by decide +kernel

def box12112_28_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram657_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_28_gram658_run0 : Option (Grid 12) := box12112_28_gram658_run0Rows.map Grid.ofRows
theorem box12112_28_gram658_run0_eq : (box12112_28_gram657_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_28_gram658_run0 := by decide +kernel

theorem box12112_28_gram658_run : box12112_28_gram657_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_28_gram658_run0 :=
  box12112_28_gram658_run0_eq

def box12112_28_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram658_run0 0 0 2 8 (-164053118406457) false).map Grid.toRows)
def box12112_28_gram658_left : Option (Grid 12) := box12112_28_gram658_leftRows.map Grid.ofRows
theorem box12112_28_gram658_left_eq : splitChild? row12112Orientation.signs box12112_28_gram658_run0 0 0 2 8 (-164053118406457) false = box12112_28_gram658_left := by decide +kernel

def box12112_28_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram658_run0 0 0 2 8 (-164053118406457) true).map Grid.toRows)
def box12112_28_gram658_right : Option (Grid 12) := box12112_28_gram658_rightRows.map Grid.ofRows
theorem box12112_28_gram658_right_eq : splitChild? row12112Orientation.signs box12112_28_gram658_run0 0 0 2 8 (-164053118406457) true = box12112_28_gram658_right := by decide +kernel

theorem box12112_28_gram682_run : box12112_28_gram658_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram658_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram658_right

def box12112_28_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram658_right 0 0 2 3 (53258921607695) false).map Grid.toRows)
def box12112_28_gram682_left : Option (Grid 12) := box12112_28_gram682_leftRows.map Grid.ofRows
theorem box12112_28_gram682_left_eq : splitChild? row12112Orientation.signs box12112_28_gram658_right 0 0 2 3 (53258921607695) false = box12112_28_gram682_left := by decide +kernel

def box12112_28_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram658_right 0 0 2 3 (53258921607695) true).map Grid.toRows)
def box12112_28_gram682_right : Option (Grid 12) := box12112_28_gram682_rightRows.map Grid.ofRows
theorem box12112_28_gram682_right_eq : splitChild? row12112Orientation.signs box12112_28_gram658_right 0 0 2 3 (53258921607695) true = box12112_28_gram682_right := by decide +kernel

def box12112_28_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram682_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_28_gram683_run0 : Option (Grid 12) := box12112_28_gram683_run0Rows.map Grid.ofRows
theorem box12112_28_gram683_run0_eq : (box12112_28_gram682_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_28_gram683_run0 := by decide +kernel

theorem box12112_28_gram683_run : box12112_28_gram682_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_28_gram683_run0 :=
  box12112_28_gram683_run0_eq

def box12112_28_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram683_run0 0 0 3 6 (44479290965040) false).map Grid.toRows)
def box12112_28_gram683_left : Option (Grid 12) := box12112_28_gram683_leftRows.map Grid.ofRows
theorem box12112_28_gram683_left_eq : splitChild? row12112Orientation.signs box12112_28_gram683_run0 0 0 3 6 (44479290965040) false = box12112_28_gram683_left := by decide +kernel

def box12112_28_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram683_run0 0 0 3 6 (44479290965040) true).map Grid.toRows)
def box12112_28_gram683_right : Option (Grid 12) := box12112_28_gram683_rightRows.map Grid.ofRows
theorem box12112_28_gram683_right_eq : splitChild? row12112Orientation.signs box12112_28_gram683_run0 0 0 3 6 (44479290965040) true = box12112_28_gram683_right := by decide +kernel

def box12112_28_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram682_right.bind (run row12112Orientation.signs 2 0x42532130))).map Grid.toRows)
def box12112_28_gram764_run0 : Option (Grid 12) := box12112_28_gram764_run0Rows.map Grid.ofRows
theorem box12112_28_gram764_run0_eq : (box12112_28_gram682_right.bind (run row12112Orientation.signs 2 0x42532130)) = box12112_28_gram764_run0 := by decide +kernel

theorem box12112_28_gram764_run : box12112_28_gram682_right.bind (run row12112Orientation.signs 2 0x42532130) = box12112_28_gram764_run0 :=
  box12112_28_gram764_run0_eq

def box12112_28_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram764_run0 0 0 3 6 (44479290965040) false).map Grid.toRows)
def box12112_28_gram764_left : Option (Grid 12) := box12112_28_gram764_leftRows.map Grid.ofRows
theorem box12112_28_gram764_left_eq : splitChild? row12112Orientation.signs box12112_28_gram764_run0 0 0 3 6 (44479290965040) false = box12112_28_gram764_left := by decide +kernel

def box12112_28_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram764_run0 0 0 3 6 (44479290965040) true).map Grid.toRows)
def box12112_28_gram764_right : Option (Grid 12) := box12112_28_gram764_rightRows.map Grid.ofRows
theorem box12112_28_gram764_right_eq : splitChild? row12112Orientation.signs box12112_28_gram764_run0 0 0 3 6 (44479290965040) true = box12112_28_gram764_right := by decide +kernel

def box12112_28_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram657_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_28_gram835_run0 : Option (Grid 12) := box12112_28_gram835_run0Rows.map Grid.ofRows
theorem box12112_28_gram835_run0_eq : (box12112_28_gram657_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_28_gram835_run0 := by decide +kernel

theorem box12112_28_gram835_run : box12112_28_gram657_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_28_gram835_run0 :=
  box12112_28_gram835_run0_eq

def box12112_28_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram835_run0 0 0 2 8 (-164053118406457) false).map Grid.toRows)
def box12112_28_gram835_left : Option (Grid 12) := box12112_28_gram835_leftRows.map Grid.ofRows
theorem box12112_28_gram835_left_eq : splitChild? row12112Orientation.signs box12112_28_gram835_run0 0 0 2 8 (-164053118406457) false = box12112_28_gram835_left := by decide +kernel

def box12112_28_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram835_run0 0 0 2 8 (-164053118406457) true).map Grid.toRows)
def box12112_28_gram835_right : Option (Grid 12) := box12112_28_gram835_rightRows.map Grid.ofRows
theorem box12112_28_gram835_right_eq : splitChild? row12112Orientation.signs box12112_28_gram835_run0 0 0 2 8 (-164053118406457) true = box12112_28_gram835_right := by decide +kernel

def box12112_28_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram835_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_28_gram855_run0 : Option (Grid 12) := box12112_28_gram855_run0Rows.map Grid.ofRows
theorem box12112_28_gram855_run0_eq : (box12112_28_gram835_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_28_gram855_run0 := by decide +kernel

theorem box12112_28_gram855_run : box12112_28_gram835_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_28_gram855_run0 :=
  box12112_28_gram855_run0_eq

def box12112_28_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram855_run0 0 0 2 3 (53258921607695) false).map Grid.toRows)
def box12112_28_gram855_left : Option (Grid 12) := box12112_28_gram855_leftRows.map Grid.ofRows
theorem box12112_28_gram855_left_eq : splitChild? row12112Orientation.signs box12112_28_gram855_run0 0 0 2 3 (53258921607695) false = box12112_28_gram855_left := by decide +kernel

def box12112_28_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram855_run0 0 0 2 3 (53258921607695) true).map Grid.toRows)
def box12112_28_gram855_right : Option (Grid 12) := box12112_28_gram855_rightRows.map Grid.ofRows
theorem box12112_28_gram855_right_eq : splitChild? row12112Orientation.signs box12112_28_gram855_run0 0 0 2 3 (53258921607695) true = box12112_28_gram855_right := by decide +kernel

def box12112_28_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram855_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_28_gram867_run0 : Option (Grid 12) := box12112_28_gram867_run0Rows.map Grid.ofRows
theorem box12112_28_gram867_run0_eq : (box12112_28_gram855_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_28_gram867_run0 := by decide +kernel

theorem box12112_28_gram867_run : box12112_28_gram855_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_28_gram867_run0 :=
  box12112_28_gram867_run0_eq

def box12112_28_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram867_run0 0 0 3 6 (91526551771896) false).map Grid.toRows)
def box12112_28_gram867_left : Option (Grid 12) := box12112_28_gram867_leftRows.map Grid.ofRows
theorem box12112_28_gram867_left_eq : splitChild? row12112Orientation.signs box12112_28_gram867_run0 0 0 3 6 (91526551771896) false = box12112_28_gram867_left := by decide +kernel

def box12112_28_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram867_run0 0 0 3 6 (91526551771896) true).map Grid.toRows)
def box12112_28_gram867_right : Option (Grid 12) := box12112_28_gram867_rightRows.map Grid.ofRows
theorem box12112_28_gram867_right_eq : splitChild? row12112Orientation.signs box12112_28_gram867_run0 0 0 3 6 (91526551771896) true = box12112_28_gram867_right := by decide +kernel

def box12112_28_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram655_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_28_gram949_run0 : Option (Grid 12) := box12112_28_gram949_run0Rows.map Grid.ofRows
theorem box12112_28_gram949_run0_eq : (box12112_28_gram655_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram949_run0 := by decide +kernel

theorem box12112_28_gram949_run : box12112_28_gram655_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram949_run0 :=
  box12112_28_gram949_run0_eq

def box12112_28_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram949_run0 0 0 2 3 (92192554447821) false).map Grid.toRows)
def box12112_28_gram949_left : Option (Grid 12) := box12112_28_gram949_leftRows.map Grid.ofRows
theorem box12112_28_gram949_left_eq : splitChild? row12112Orientation.signs box12112_28_gram949_run0 0 0 2 3 (92192554447821) false = box12112_28_gram949_left := by decide +kernel

def box12112_28_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram949_run0 0 0 2 3 (92192554447821) true).map Grid.toRows)
def box12112_28_gram949_right : Option (Grid 12) := box12112_28_gram949_rightRows.map Grid.ofRows
theorem box12112_28_gram949_right_eq : splitChild? row12112Orientation.signs box12112_28_gram949_run0 0 0 2 3 (92192554447821) true = box12112_28_gram949_right := by decide +kernel

theorem box12112_28_gram950_run : box12112_28_gram949_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram949_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram949_left

def box12112_28_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram949_left 0 0 3 6 (68002921368468) false).map Grid.toRows)
def box12112_28_gram950_left : Option (Grid 12) := box12112_28_gram950_leftRows.map Grid.ofRows
theorem box12112_28_gram950_left_eq : splitChild? row12112Orientation.signs box12112_28_gram949_left 0 0 3 6 (68002921368468) false = box12112_28_gram950_left := by decide +kernel

def box12112_28_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram949_left 0 0 3 6 (68002921368468) true).map Grid.toRows)
def box12112_28_gram950_right : Option (Grid 12) := box12112_28_gram950_rightRows.map Grid.ofRows
theorem box12112_28_gram950_right_eq : splitChild? row12112Orientation.signs box12112_28_gram949_left 0 0 3 6 (68002921368468) true = box12112_28_gram950_right := by decide +kernel

def box12112_28_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram950_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_28_gram951_run0 : Option (Grid 12) := box12112_28_gram951_run0Rows.map Grid.ofRows
theorem box12112_28_gram951_run0_eq : (box12112_28_gram950_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_28_gram951_run0 := by decide +kernel

theorem box12112_28_gram951_run : box12112_28_gram950_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_28_gram951_run0 :=
  box12112_28_gram951_run0_eq

def box12112_28_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram951_run0 0 0 2 8 (-73869947641293) false).map Grid.toRows)
def box12112_28_gram951_left : Option (Grid 12) := box12112_28_gram951_leftRows.map Grid.ofRows
theorem box12112_28_gram951_left_eq : splitChild? row12112Orientation.signs box12112_28_gram951_run0 0 0 2 8 (-73869947641293) false = box12112_28_gram951_left := by decide +kernel

def box12112_28_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram951_run0 0 0 2 8 (-73869947641293) true).map Grid.toRows)
def box12112_28_gram951_right : Option (Grid 12) := box12112_28_gram951_rightRows.map Grid.ofRows
theorem box12112_28_gram951_right_eq : splitChild? row12112Orientation.signs box12112_28_gram951_run0 0 0 2 8 (-73869947641293) true = box12112_28_gram951_right := by decide +kernel

theorem box12112_28_gram952_run : box12112_28_gram951_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram951_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram951_left

def box12112_28_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram951_left 0 0 2 3 (60485458353265) false).map Grid.toRows)
def box12112_28_gram952_left : Option (Grid 12) := box12112_28_gram952_leftRows.map Grid.ofRows
theorem box12112_28_gram952_left_eq : splitChild? row12112Orientation.signs box12112_28_gram951_left 0 0 2 3 (60485458353265) false = box12112_28_gram952_left := by decide +kernel

def box12112_28_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram951_left 0 0 2 3 (60485458353265) true).map Grid.toRows)
def box12112_28_gram952_right : Option (Grid 12) := box12112_28_gram952_rightRows.map Grid.ofRows
theorem box12112_28_gram952_right_eq : splitChild? row12112Orientation.signs box12112_28_gram951_left 0 0 2 3 (60485458353265) true = box12112_28_gram952_right := by decide +kernel

theorem box12112_28_gram960_run : box12112_28_gram952_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram952_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram952_right

def box12112_28_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram952_right 0 0 3 6 (44479290965040) false).map Grid.toRows)
def box12112_28_gram960_left : Option (Grid 12) := box12112_28_gram960_leftRows.map Grid.ofRows
theorem box12112_28_gram960_left_eq : splitChild? row12112Orientation.signs box12112_28_gram952_right 0 0 3 6 (44479290965040) false = box12112_28_gram960_left := by decide +kernel

def box12112_28_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram952_right 0 0 3 6 (44479290965040) true).map Grid.toRows)
def box12112_28_gram960_right : Option (Grid 12) := box12112_28_gram960_rightRows.map Grid.ofRows
theorem box12112_28_gram960_right_eq : splitChild? row12112Orientation.signs box12112_28_gram952_right 0 0 3 6 (44479290965040) true = box12112_28_gram960_right := by decide +kernel

def box12112_28_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram950_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
def box12112_28_gram1048_run0 : Option (Grid 12) := box12112_28_gram1048_run0Rows.map Grid.ofRows
theorem box12112_28_gram1048_run0_eq : (box12112_28_gram950_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_28_gram1048_run0 := by decide +kernel

theorem box12112_28_gram1048_run : box12112_28_gram950_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_28_gram1048_run0 :=
  box12112_28_gram1048_run0_eq

def box12112_28_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1048_run0 0 0 2 8 (-73869947641293) false).map Grid.toRows)
def box12112_28_gram1048_left : Option (Grid 12) := box12112_28_gram1048_leftRows.map Grid.ofRows
theorem box12112_28_gram1048_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1048_run0 0 0 2 8 (-73869947641293) false = box12112_28_gram1048_left := by decide +kernel

def box12112_28_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1048_run0 0 0 2 8 (-73869947641293) true).map Grid.toRows)
def box12112_28_gram1048_right : Option (Grid 12) := box12112_28_gram1048_rightRows.map Grid.ofRows
theorem box12112_28_gram1048_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1048_run0 0 0 2 8 (-73869947641293) true = box12112_28_gram1048_right := by decide +kernel

theorem box12112_28_gram1148_run : box12112_28_gram654_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram654_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram654_right

def box12112_28_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram654_right 0 0 2 8 (-118961533023875) false).map Grid.toRows)
def box12112_28_gram1148_left : Option (Grid 12) := box12112_28_gram1148_leftRows.map Grid.ofRows
theorem box12112_28_gram1148_left_eq : splitChild? row12112Orientation.signs box12112_28_gram654_right 0 0 2 8 (-118961533023875) false = box12112_28_gram1148_left := by decide +kernel

def box12112_28_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram654_right 0 0 2 8 (-118961533023875) true).map Grid.toRows)
def box12112_28_gram1148_right : Option (Grid 12) := box12112_28_gram1148_rightRows.map Grid.ofRows
theorem box12112_28_gram1148_right_eq : splitChild? row12112Orientation.signs box12112_28_gram654_right 0 0 2 8 (-118961533023875) true = box12112_28_gram1148_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
