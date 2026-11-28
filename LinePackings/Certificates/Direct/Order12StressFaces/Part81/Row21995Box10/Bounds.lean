module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box21995_10_start : Option (Grid 12) := box21995_10_startRows.map Grid.ofRows
theorem box21995_10_start_eq : (some (angleStart row21995Pattern row21995Cuts (207482242207841, 207851678114774))) = box21995_10_start := by decide +kernel

def box21995_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_start.bind (run row21995Orientation.signs 8 0x80515021213032107185215321303210))).map Grid.toRows)
def box21995_10_gram0_run0 : Option (Grid 12) := box21995_10_gram0_run0Rows.map Grid.ofRows
theorem box21995_10_gram0_run0_eq : (box21995_10_start.bind (run row21995Orientation.signs 8 0x80515021213032107185215321303210)) = box21995_10_gram0_run0 := by decide +kernel

theorem box21995_10_gram0_run : box21995_10_start.bind (run row21995Orientation.signs 8 0x80515021213032107185215321303210) = box21995_10_gram0_run0 :=
  box21995_10_gram0_run0_eq

def box21995_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram0_run0 0 0 1 11 (114965182942012) false).map Grid.toRows)
def box21995_10_gram0_left : Option (Grid 12) := box21995_10_gram0_leftRows.map Grid.ofRows
theorem box21995_10_gram0_left_eq : splitChild? row21995Orientation.signs box21995_10_gram0_run0 0 0 1 11 (114965182942012) false = box21995_10_gram0_left := by decide +kernel

def box21995_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram0_run0 0 0 1 11 (114965182942012) true).map Grid.toRows)
def box21995_10_gram0_right : Option (Grid 12) := box21995_10_gram0_rightRows.map Grid.ofRows
theorem box21995_10_gram0_right_eq : splitChild? row21995Orientation.signs box21995_10_gram0_run0 0 0 1 11 (114965182942012) true = box21995_10_gram0_right := by decide +kernel

def box21995_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram0_left.bind (run row21995Orientation.signs 12 0x502121303210215321303210215321303210215332102153))).map Grid.toRows)
def box21995_10_gram1_run0 : Option (Grid 12) := box21995_10_gram1_run0Rows.map Grid.ofRows
theorem box21995_10_gram1_run0_eq : (box21995_10_gram0_left.bind (run row21995Orientation.signs 12 0x502121303210215321303210215321303210215332102153)) = box21995_10_gram1_run0 := by decide +kernel

theorem box21995_10_gram1_run : box21995_10_gram0_left.bind (run row21995Orientation.signs 12 0x502121303210215321303210215321303210215332102153) = box21995_10_gram1_run0 :=
  box21995_10_gram1_run0_eq

def box21995_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram1_run0 0 0 1 11 (69685450903131) false).map Grid.toRows)
def box21995_10_gram1_left : Option (Grid 12) := box21995_10_gram1_leftRows.map Grid.ofRows
theorem box21995_10_gram1_left_eq : splitChild? row21995Orientation.signs box21995_10_gram1_run0 0 0 1 11 (69685450903131) false = box21995_10_gram1_left := by decide +kernel

def box21995_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram1_run0 0 0 1 11 (69685450903131) true).map Grid.toRows)
def box21995_10_gram1_right : Option (Grid 12) := box21995_10_gram1_rightRows.map Grid.ofRows
theorem box21995_10_gram1_right_eq : splitChild? row21995Orientation.signs box21995_10_gram1_run0 0 0 1 11 (69685450903131) true = box21995_10_gram1_right := by decide +kernel

theorem box21995_10_gram2_run : box21995_10_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram1_left

def box21995_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram1_left 0 0 0 5 (164877039078830) false).map Grid.toRows)
def box21995_10_gram2_left : Option (Grid 12) := box21995_10_gram2_leftRows.map Grid.ofRows
theorem box21995_10_gram2_left_eq : splitChild? row21995Orientation.signs box21995_10_gram1_left 0 0 0 5 (164877039078830) false = box21995_10_gram2_left := by decide +kernel

def box21995_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram1_left 0 0 0 5 (164877039078830) true).map Grid.toRows)
def box21995_10_gram2_right : Option (Grid 12) := box21995_10_gram2_rightRows.map Grid.ofRows
theorem box21995_10_gram2_right_eq : splitChild? row21995Orientation.signs box21995_10_gram1_left 0 0 0 5 (164877039078830) true = box21995_10_gram2_right := by decide +kernel

def box21995_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram2_right.bind (run row21995Orientation.signs 2 0x70327385))).map Grid.toRows)
def box21995_10_gram4_run0 : Option (Grid 12) := box21995_10_gram4_run0Rows.map Grid.ofRows
theorem box21995_10_gram4_run0_eq : (box21995_10_gram2_right.bind (run row21995Orientation.signs 2 0x70327385)) = box21995_10_gram4_run0 := by decide +kernel

theorem box21995_10_gram4_run : box21995_10_gram2_right.bind (run row21995Orientation.signs 2 0x70327385) = box21995_10_gram4_run0 :=
  box21995_10_gram4_run0_eq

def box21995_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram4_run0 0 0 1 11 (47045584883690) false).map Grid.toRows)
def box21995_10_gram4_left : Option (Grid 12) := box21995_10_gram4_leftRows.map Grid.ofRows
theorem box21995_10_gram4_left_eq : splitChild? row21995Orientation.signs box21995_10_gram4_run0 0 0 1 11 (47045584883690) false = box21995_10_gram4_left := by decide +kernel

def box21995_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram4_run0 0 0 1 11 (47045584883690) true).map Grid.toRows)
def box21995_10_gram4_right : Option (Grid 12) := box21995_10_gram4_rightRows.map Grid.ofRows
theorem box21995_10_gram4_right_eq : splitChild? row21995Orientation.signs box21995_10_gram4_run0 0 0 1 11 (47045584883690) true = box21995_10_gram4_right := by decide +kernel

theorem box21995_10_gram33_run : box21995_10_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram1_right

def box21995_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram1_right 0 0 0 5 (164877039078830) false).map Grid.toRows)
def box21995_10_gram33_left : Option (Grid 12) := box21995_10_gram33_leftRows.map Grid.ofRows
theorem box21995_10_gram33_left_eq : splitChild? row21995Orientation.signs box21995_10_gram1_right 0 0 0 5 (164877039078830) false = box21995_10_gram33_left := by decide +kernel

def box21995_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram1_right 0 0 0 5 (164877039078830) true).map Grid.toRows)
def box21995_10_gram33_right : Option (Grid 12) := box21995_10_gram33_rightRows.map Grid.ofRows
theorem box21995_10_gram33_right_eq : splitChild? row21995Orientation.signs box21995_10_gram1_right 0 0 0 5 (164877039078830) true = box21995_10_gram33_right := by decide +kernel

theorem box21995_10_gram35_run : box21995_10_gram33_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram33_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram33_right

def box21995_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram33_right 0 0 1 11 (92325316922571) false).map Grid.toRows)
def box21995_10_gram35_left : Option (Grid 12) := box21995_10_gram35_leftRows.map Grid.ofRows
theorem box21995_10_gram35_left_eq : splitChild? row21995Orientation.signs box21995_10_gram33_right 0 0 1 11 (92325316922571) false = box21995_10_gram35_left := by decide +kernel

def box21995_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram33_right 0 0 1 11 (92325316922571) true).map Grid.toRows)
def box21995_10_gram35_right : Option (Grid 12) := box21995_10_gram35_rightRows.map Grid.ofRows
theorem box21995_10_gram35_right_eq : splitChild? row21995Orientation.signs box21995_10_gram33_right 0 0 1 11 (92325316922571) true = box21995_10_gram35_right := by decide +kernel

theorem box21995_10_gram36_run : box21995_10_gram35_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram35_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram35_left

def box21995_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram35_left 0 0 0 5 (186364358596802) false).map Grid.toRows)
def box21995_10_gram36_left : Option (Grid 12) := box21995_10_gram36_leftRows.map Grid.ofRows
theorem box21995_10_gram36_left_eq : splitChild? row21995Orientation.signs box21995_10_gram35_left 0 0 0 5 (186364358596802) false = box21995_10_gram36_left := by decide +kernel

def box21995_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram35_left 0 0 0 5 (186364358596802) true).map Grid.toRows)
def box21995_10_gram36_right : Option (Grid 12) := box21995_10_gram36_rightRows.map Grid.ofRows
theorem box21995_10_gram36_right_eq : splitChild? row21995Orientation.signs box21995_10_gram35_left 0 0 0 5 (186364358596802) true = box21995_10_gram36_right := by decide +kernel

def box21995_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram36_left.bind (run row21995Orientation.signs 5 0x73857032325021505310))).map Grid.toRows)
def box21995_10_gram37_run0 : Option (Grid 12) := box21995_10_gram37_run0Rows.map Grid.ofRows
theorem box21995_10_gram37_run0_eq : (box21995_10_gram36_left.bind (run row21995Orientation.signs 5 0x73857032325021505310)) = box21995_10_gram37_run0 := by decide +kernel

theorem box21995_10_gram37_run : box21995_10_gram36_left.bind (run row21995Orientation.signs 5 0x73857032325021505310) = box21995_10_gram37_run0 :=
  box21995_10_gram37_run0_eq

def box21995_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram37_run0 0 0 1 11 (81005383912851) false).map Grid.toRows)
def box21995_10_gram37_left : Option (Grid 12) := box21995_10_gram37_leftRows.map Grid.ofRows
theorem box21995_10_gram37_left_eq : splitChild? row21995Orientation.signs box21995_10_gram37_run0 0 0 1 11 (81005383912851) false = box21995_10_gram37_left := by decide +kernel

def box21995_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram37_run0 0 0 1 11 (81005383912851) true).map Grid.toRows)
def box21995_10_gram37_right : Option (Grid 12) := box21995_10_gram37_rightRows.map Grid.ofRows
theorem box21995_10_gram37_right_eq : splitChild? row21995Orientation.signs box21995_10_gram37_run0 0 0 1 11 (81005383912851) true = box21995_10_gram37_right := by decide +kernel

theorem box21995_10_gram60_run : box21995_10_gram36_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram36_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram36_right

def box21995_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram36_right 0 0 1 11 (81005383912851) false).map Grid.toRows)
def box21995_10_gram60_left : Option (Grid 12) := box21995_10_gram60_leftRows.map Grid.ofRows
theorem box21995_10_gram60_left_eq : splitChild? row21995Orientation.signs box21995_10_gram36_right 0 0 1 11 (81005383912851) false = box21995_10_gram60_left := by decide +kernel

def box21995_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram36_right 0 0 1 11 (81005383912851) true).map Grid.toRows)
def box21995_10_gram60_right : Option (Grid 12) := box21995_10_gram60_rightRows.map Grid.ofRows
theorem box21995_10_gram60_right_eq : splitChild? row21995Orientation.signs box21995_10_gram36_right 0 0 1 11 (81005383912851) true = box21995_10_gram60_right := by decide +kernel

theorem box21995_10_gram87_run : box21995_10_gram35_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram35_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram35_right

def box21995_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram35_right 0 0 0 5 (186364358596802) false).map Grid.toRows)
def box21995_10_gram87_left : Option (Grid 12) := box21995_10_gram87_leftRows.map Grid.ofRows
theorem box21995_10_gram87_left_eq : splitChild? row21995Orientation.signs box21995_10_gram35_right 0 0 0 5 (186364358596802) false = box21995_10_gram87_left := by decide +kernel

def box21995_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram35_right 0 0 0 5 (186364358596802) true).map Grid.toRows)
def box21995_10_gram87_right : Option (Grid 12) := box21995_10_gram87_rightRows.map Grid.ofRows
theorem box21995_10_gram87_right_eq : splitChild? row21995Orientation.signs box21995_10_gram35_right 0 0 0 5 (186364358596802) true = box21995_10_gram87_right := by decide +kernel

def box21995_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram87_left.bind (run row21995Orientation.signs 1 0x7032))).map Grid.toRows)
def box21995_10_gram88_run0 : Option (Grid 12) := box21995_10_gram88_run0Rows.map Grid.ofRows
theorem box21995_10_gram88_run0_eq : (box21995_10_gram87_left.bind (run row21995Orientation.signs 1 0x7032)) = box21995_10_gram88_run0 := by decide +kernel

theorem box21995_10_gram88_run : box21995_10_gram87_left.bind (run row21995Orientation.signs 1 0x7032) = box21995_10_gram88_run0 :=
  box21995_10_gram88_run0_eq

def box21995_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram88_run0 0 0 1 11 (103645249932291) false).map Grid.toRows)
def box21995_10_gram88_left : Option (Grid 12) := box21995_10_gram88_leftRows.map Grid.ofRows
theorem box21995_10_gram88_left_eq : splitChild? row21995Orientation.signs box21995_10_gram88_run0 0 0 1 11 (103645249932291) false = box21995_10_gram88_left := by decide +kernel

def box21995_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram88_run0 0 0 1 11 (103645249932291) true).map Grid.toRows)
def box21995_10_gram88_right : Option (Grid 12) := box21995_10_gram88_rightRows.map Grid.ofRows
theorem box21995_10_gram88_right_eq : splitChild? row21995Orientation.signs box21995_10_gram88_run0 0 0 1 11 (103645249932291) true = box21995_10_gram88_right := by decide +kernel

theorem box21995_10_gram89_run : box21995_10_gram88_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram88_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram88_left

def box21995_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram88_left 0 0 0 5 (175620698837816) false).map Grid.toRows)
def box21995_10_gram89_left : Option (Grid 12) := box21995_10_gram89_leftRows.map Grid.ofRows
theorem box21995_10_gram89_left_eq : splitChild? row21995Orientation.signs box21995_10_gram88_left 0 0 0 5 (175620698837816) false = box21995_10_gram89_left := by decide +kernel

def box21995_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram88_left 0 0 0 5 (175620698837816) true).map Grid.toRows)
def box21995_10_gram89_right : Option (Grid 12) := box21995_10_gram89_rightRows.map Grid.ofRows
theorem box21995_10_gram89_right_eq : splitChild? row21995Orientation.signs box21995_10_gram88_left 0 0 0 5 (175620698837816) true = box21995_10_gram89_right := by decide +kernel

theorem box21995_10_gram110_run : box21995_10_gram88_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram88_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram88_right

def box21995_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram88_right 0 0 0 5 (175620698837816) false).map Grid.toRows)
def box21995_10_gram110_left : Option (Grid 12) := box21995_10_gram110_leftRows.map Grid.ofRows
theorem box21995_10_gram110_left_eq : splitChild? row21995Orientation.signs box21995_10_gram88_right 0 0 0 5 (175620698837816) false = box21995_10_gram110_left := by decide +kernel

def box21995_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram88_right 0 0 0 5 (175620698837816) true).map Grid.toRows)
def box21995_10_gram110_right : Option (Grid 12) := box21995_10_gram110_rightRows.map Grid.ofRows
theorem box21995_10_gram110_right_eq : splitChild? row21995Orientation.signs box21995_10_gram88_right 0 0 0 5 (175620698837816) true = box21995_10_gram110_right := by decide +kernel

theorem box21995_10_gram131_run : box21995_10_gram87_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram87_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram87_right

def box21995_10_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram87_right 0 0 1 11 (103645249932291) false).map Grid.toRows)
def box21995_10_gram131_left : Option (Grid 12) := box21995_10_gram131_leftRows.map Grid.ofRows
theorem box21995_10_gram131_left_eq : splitChild? row21995Orientation.signs box21995_10_gram87_right 0 0 1 11 (103645249932291) false = box21995_10_gram131_left := by decide +kernel

def box21995_10_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram87_right 0 0 1 11 (103645249932291) true).map Grid.toRows)
def box21995_10_gram131_right : Option (Grid 12) := box21995_10_gram131_rightRows.map Grid.ofRows
theorem box21995_10_gram131_right_eq : splitChild? row21995Orientation.signs box21995_10_gram87_right 0 0 1 11 (103645249932291) true = box21995_10_gram131_right := by decide +kernel

theorem box21995_10_gram132_run : box21995_10_gram131_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram131_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram131_left

def box21995_10_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram131_left 0 0 0 5 (197108018355788) false).map Grid.toRows)
def box21995_10_gram132_left : Option (Grid 12) := box21995_10_gram132_leftRows.map Grid.ofRows
theorem box21995_10_gram132_left_eq : splitChild? row21995Orientation.signs box21995_10_gram131_left 0 0 0 5 (197108018355788) false = box21995_10_gram132_left := by decide +kernel

def box21995_10_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram131_left 0 0 0 5 (197108018355788) true).map Grid.toRows)
def box21995_10_gram132_right : Option (Grid 12) := box21995_10_gram132_rightRows.map Grid.ofRows
theorem box21995_10_gram132_right_eq : splitChild? row21995Orientation.signs box21995_10_gram131_left 0 0 0 5 (197108018355788) true = box21995_10_gram132_right := by decide +kernel

theorem box21995_10_gram157_run : box21995_10_gram131_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram131_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram131_right

def box21995_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram131_right 0 0 0 5 (197108018355788) false).map Grid.toRows)
def box21995_10_gram157_left : Option (Grid 12) := box21995_10_gram157_leftRows.map Grid.ofRows
theorem box21995_10_gram157_left_eq : splitChild? row21995Orientation.signs box21995_10_gram131_right 0 0 0 5 (197108018355788) false = box21995_10_gram157_left := by decide +kernel

def box21995_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram131_right 0 0 0 5 (197108018355788) true).map Grid.toRows)
def box21995_10_gram157_right : Option (Grid 12) := box21995_10_gram157_rightRows.map Grid.ofRows
theorem box21995_10_gram157_right_eq : splitChild? row21995Orientation.signs box21995_10_gram131_right 0 0 0 5 (197108018355788) true = box21995_10_gram157_right := by decide +kernel

def box21995_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram0_right.bind (run row21995Orientation.signs 13 0x50212130321021532130321021532130321021533210215398b1))).map Grid.toRows)
def box21995_10_gram186_run0 : Option (Grid 12) := box21995_10_gram186_run0Rows.map Grid.ofRows
theorem box21995_10_gram186_run0_eq : (box21995_10_gram0_right.bind (run row21995Orientation.signs 13 0x50212130321021532130321021532130321021533210215398b1)) = box21995_10_gram186_run0 := by decide +kernel

theorem box21995_10_gram186_run : box21995_10_gram0_right.bind (run row21995Orientation.signs 13 0x50212130321021532130321021532130321021533210215398b1) = box21995_10_gram186_run0 :=
  box21995_10_gram186_run0_eq

def box21995_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram186_run0 0 0 1 11 (160244914980893) false).map Grid.toRows)
def box21995_10_gram186_left : Option (Grid 12) := box21995_10_gram186_leftRows.map Grid.ofRows
theorem box21995_10_gram186_left_eq : splitChild? row21995Orientation.signs box21995_10_gram186_run0 0 0 1 11 (160244914980893) false = box21995_10_gram186_left := by decide +kernel

def box21995_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram186_run0 0 0 1 11 (160244914980893) true).map Grid.toRows)
def box21995_10_gram186_right : Option (Grid 12) := box21995_10_gram186_rightRows.map Grid.ofRows
theorem box21995_10_gram186_right_eq : splitChild? row21995Orientation.signs box21995_10_gram186_run0 0 0 1 11 (160244914980893) true = box21995_10_gram186_right := by decide +kernel

theorem box21995_10_gram187_run : box21995_10_gram186_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram186_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram186_left

def box21995_10_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram186_left 0 0 0 5 (164877039078830) false).map Grid.toRows)
def box21995_10_gram187_left : Option (Grid 12) := box21995_10_gram187_leftRows.map Grid.ofRows
theorem box21995_10_gram187_left_eq : splitChild? row21995Orientation.signs box21995_10_gram186_left 0 0 0 5 (164877039078830) false = box21995_10_gram187_left := by decide +kernel

def box21995_10_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram186_left 0 0 0 5 (164877039078830) true).map Grid.toRows)
def box21995_10_gram187_right : Option (Grid 12) := box21995_10_gram187_rightRows.map Grid.ofRows
theorem box21995_10_gram187_right_eq : splitChild? row21995Orientation.signs box21995_10_gram186_left 0 0 0 5 (164877039078830) true = box21995_10_gram187_right := by decide +kernel

theorem box21995_10_gram189_run : box21995_10_gram187_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram187_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram187_right

def box21995_10_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram187_right 0 0 1 11 (137605048961452) false).map Grid.toRows)
def box21995_10_gram189_left : Option (Grid 12) := box21995_10_gram189_leftRows.map Grid.ofRows
theorem box21995_10_gram189_left_eq : splitChild? row21995Orientation.signs box21995_10_gram187_right 0 0 1 11 (137605048961452) false = box21995_10_gram189_left := by decide +kernel

def box21995_10_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram187_right 0 0 1 11 (137605048961452) true).map Grid.toRows)
def box21995_10_gram189_right : Option (Grid 12) := box21995_10_gram189_rightRows.map Grid.ofRows
theorem box21995_10_gram189_right_eq : splitChild? row21995Orientation.signs box21995_10_gram187_right 0 0 1 11 (137605048961452) true = box21995_10_gram189_right := by decide +kernel

theorem box21995_10_gram190_run : box21995_10_gram189_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram189_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram189_left

def box21995_10_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram189_left 0 0 0 5 (186364358596802) false).map Grid.toRows)
def box21995_10_gram190_left : Option (Grid 12) := box21995_10_gram190_leftRows.map Grid.ofRows
theorem box21995_10_gram190_left_eq : splitChild? row21995Orientation.signs box21995_10_gram189_left 0 0 0 5 (186364358596802) false = box21995_10_gram190_left := by decide +kernel

def box21995_10_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram189_left 0 0 0 5 (186364358596802) true).map Grid.toRows)
def box21995_10_gram190_right : Option (Grid 12) := box21995_10_gram190_rightRows.map Grid.ofRows
theorem box21995_10_gram190_right_eq : splitChild? row21995Orientation.signs box21995_10_gram189_left 0 0 0 5 (186364358596802) true = box21995_10_gram190_right := by decide +kernel

theorem box21995_10_gram212_run : box21995_10_gram190_right.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram190_right :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram190_right

def box21995_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram190_right 0 0 1 11 (126285115951732) false).map Grid.toRows)
def box21995_10_gram212_left : Option (Grid 12) := box21995_10_gram212_leftRows.map Grid.ofRows
theorem box21995_10_gram212_left_eq : splitChild? row21995Orientation.signs box21995_10_gram190_right 0 0 1 11 (126285115951732) false = box21995_10_gram212_left := by decide +kernel

def box21995_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram190_right 0 0 1 11 (126285115951732) true).map Grid.toRows)
def box21995_10_gram212_right : Option (Grid 12) := box21995_10_gram212_rightRows.map Grid.ofRows
theorem box21995_10_gram212_right_eq : splitChild? row21995Orientation.signs box21995_10_gram190_right 0 0 1 11 (126285115951732) true = box21995_10_gram212_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
