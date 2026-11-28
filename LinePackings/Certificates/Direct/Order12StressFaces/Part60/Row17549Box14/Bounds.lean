module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17549_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box17549_14_start : Option (Grid 12) := box17549_14_startRows.map Grid.ofRows
theorem box17549_14_start_eq : (some (angleStart row17549Pattern row17549Cuts (208959985835573, 209329421742506))) = box17549_14_start := by decide +kernel

def box17549_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_start.bind (run row17549Orientation.signs 1 0x97a5))).map Grid.toRows)
def box17549_14_gram0_run0 : Option (Grid 12) := box17549_14_gram0_run0Rows.map Grid.ofRows
theorem box17549_14_gram0_run0_eq : (box17549_14_start.bind (run row17549Orientation.signs 1 0x97a5)) = box17549_14_gram0_run0 := by decide +kernel

theorem box17549_14_gram0_run : box17549_14_start.bind (run row17549Orientation.signs 1 0x97a5) = box17549_14_gram0_run0 :=
  box17549_14_gram0_run0_eq

def box17549_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram0_run0 0 0 1 5 (121023470286590) false).map Grid.toRows)
def box17549_14_gram0_left : Option (Grid 12) := box17549_14_gram0_leftRows.map Grid.ofRows
theorem box17549_14_gram0_left_eq : splitChild? row17549Orientation.signs box17549_14_gram0_run0 0 0 1 5 (121023470286590) false = box17549_14_gram0_left := by decide +kernel

def box17549_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram0_run0 0 0 1 5 (121023470286590) true).map Grid.toRows)
def box17549_14_gram0_right : Option (Grid 12) := box17549_14_gram0_rightRows.map Grid.ofRows
theorem box17549_14_gram0_right_eq : splitChild? row17549Orientation.signs box17549_14_gram0_run0 0 0 1 5 (121023470286590) true = box17549_14_gram0_right := by decide +kernel

def box17549_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram0_right.bind (run row17549Orientation.signs 1 0x4265))).map Grid.toRows)
def box17549_14_gram4_run0 : Option (Grid 12) := box17549_14_gram4_run0Rows.map Grid.ofRows
theorem box17549_14_gram4_run0_eq : (box17549_14_gram0_right.bind (run row17549Orientation.signs 1 0x4265)) = box17549_14_gram4_run0 := by decide +kernel

theorem box17549_14_gram4_run : box17549_14_gram0_right.bind (run row17549Orientation.signs 1 0x4265) = box17549_14_gram4_run0 :=
  box17549_14_gram4_run0_eq

def box17549_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram4_run0 0 0 1 2 (92434832834617) false).map Grid.toRows)
def box17549_14_gram4_left : Option (Grid 12) := box17549_14_gram4_leftRows.map Grid.ofRows
theorem box17549_14_gram4_left_eq : splitChild? row17549Orientation.signs box17549_14_gram4_run0 0 0 1 2 (92434832834617) false = box17549_14_gram4_left := by decide +kernel

def box17549_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram4_run0 0 0 1 2 (92434832834617) true).map Grid.toRows)
def box17549_14_gram4_right : Option (Grid 12) := box17549_14_gram4_rightRows.map Grid.ofRows
theorem box17549_14_gram4_right_eq : splitChild? row17549Orientation.signs box17549_14_gram4_run0 0 0 1 2 (92434832834617) true = box17549_14_gram4_right := by decide +kernel

def box17549_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram4_left.bind (run row17549Orientation.signs 2 0x40313210))).map Grid.toRows)
def box17549_14_gram5_run0 : Option (Grid 12) := box17549_14_gram5_run0Rows.map Grid.ofRows
theorem box17549_14_gram5_run0_eq : (box17549_14_gram4_left.bind (run row17549Orientation.signs 2 0x40313210)) = box17549_14_gram5_run0 := by decide +kernel

theorem box17549_14_gram5_run : box17549_14_gram4_left.bind (run row17549Orientation.signs 2 0x40313210) = box17549_14_gram5_run0 :=
  box17549_14_gram5_run0_eq

def box17549_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram5_run0 0 0 1 5 (165176446014548) false).map Grid.toRows)
def box17549_14_gram5_left : Option (Grid 12) := box17549_14_gram5_leftRows.map Grid.ofRows
theorem box17549_14_gram5_left_eq : splitChild? row17549Orientation.signs box17549_14_gram5_run0 0 0 1 5 (165176446014548) false = box17549_14_gram5_left := by decide +kernel

def box17549_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram5_run0 0 0 1 5 (165176446014548) true).map Grid.toRows)
def box17549_14_gram5_right : Option (Grid 12) := box17549_14_gram5_rightRows.map Grid.ofRows
theorem box17549_14_gram5_right_eq : splitChild? row17549Orientation.signs box17549_14_gram5_run0 0 0 1 5 (165176446014548) true = box17549_14_gram5_right := by decide +kernel

def box17549_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram5_left.bind (run row17549Orientation.signs 1 0x5310))).map Grid.toRows)
def box17549_14_gram6_run0 : Option (Grid 12) := box17549_14_gram6_run0Rows.map Grid.ofRows
theorem box17549_14_gram6_run0_eq : (box17549_14_gram5_left.bind (run row17549Orientation.signs 1 0x5310)) = box17549_14_gram6_run0 := by decide +kernel

theorem box17549_14_gram6_run : box17549_14_gram5_left.bind (run row17549Orientation.signs 1 0x5310) = box17549_14_gram6_run0 :=
  box17549_14_gram6_run0_eq

def box17549_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram6_run0 0 0 1 2 (60606597546663) false).map Grid.toRows)
def box17549_14_gram6_left : Option (Grid 12) := box17549_14_gram6_leftRows.map Grid.ofRows
theorem box17549_14_gram6_left_eq : splitChild? row17549Orientation.signs box17549_14_gram6_run0 0 0 1 2 (60606597546663) false = box17549_14_gram6_left := by decide +kernel

def box17549_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram6_run0 0 0 1 2 (60606597546663) true).map Grid.toRows)
def box17549_14_gram6_right : Option (Grid 12) := box17549_14_gram6_rightRows.map Grid.ofRows
theorem box17549_14_gram6_right_eq : splitChild? row17549Orientation.signs box17549_14_gram6_run0 0 0 1 2 (60606597546663) true = box17549_14_gram6_right := by decide +kernel

theorem box17549_14_gram21_run : box17549_14_gram5_right.bind (run row17549Orientation.signs 0 0x0) = box17549_14_gram5_right :=
  run_from_zero row17549Orientation.signs 0 box17549_14_gram5_right

def box17549_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram5_right 0 0 1 2 (62101928959683) false).map Grid.toRows)
def box17549_14_gram21_left : Option (Grid 12) := box17549_14_gram21_leftRows.map Grid.ofRows
theorem box17549_14_gram21_left_eq : splitChild? row17549Orientation.signs box17549_14_gram5_right 0 0 1 2 (62101928959683) false = box17549_14_gram21_left := by decide +kernel

def box17549_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram5_right 0 0 1 2 (62101928959683) true).map Grid.toRows)
def box17549_14_gram21_right : Option (Grid 12) := box17549_14_gram21_rightRows.map Grid.ofRows
theorem box17549_14_gram21_right_eq : splitChild? row17549Orientation.signs box17549_14_gram5_right 0 0 1 2 (62101928959683) true = box17549_14_gram21_right := by decide +kernel

def box17549_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram21_right.bind (run row17549Orientation.signs 1 0x3210))).map Grid.toRows)
def box17549_14_gram29_run0 : Option (Grid 12) := box17549_14_gram29_run0Rows.map Grid.ofRows
theorem box17549_14_gram29_run0_eq : (box17549_14_gram21_right.bind (run row17549Orientation.signs 1 0x3210)) = box17549_14_gram29_run0 := by decide +kernel

theorem box17549_14_gram29_run : box17549_14_gram21_right.bind (run row17549Orientation.signs 1 0x3210) = box17549_14_gram29_run0 :=
  box17549_14_gram29_run0_eq

def box17549_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram29_run0 0 0 1 5 (187252933878527) false).map Grid.toRows)
def box17549_14_gram29_left : Option (Grid 12) := box17549_14_gram29_leftRows.map Grid.ofRows
theorem box17549_14_gram29_left_eq : splitChild? row17549Orientation.signs box17549_14_gram29_run0 0 0 1 5 (187252933878527) false = box17549_14_gram29_left := by decide +kernel

def box17549_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram29_run0 0 0 1 5 (187252933878527) true).map Grid.toRows)
def box17549_14_gram29_right : Option (Grid 12) := box17549_14_gram29_rightRows.map Grid.ofRows
theorem box17549_14_gram29_right_eq : splitChild? row17549Orientation.signs box17549_14_gram29_run0 0 0 1 5 (187252933878527) true = box17549_14_gram29_right := by decide +kernel

def box17549_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram29_right.bind (run row17549Orientation.signs 5 0x42534321531042515021))).map Grid.toRows)
def box17549_14_gram43_run0 : Option (Grid 12) := box17549_14_gram43_run0Rows.map Grid.ofRows
theorem box17549_14_gram43_run0_eq : (box17549_14_gram29_right.bind (run row17549Orientation.signs 5 0x42534321531042515021)) = box17549_14_gram43_run0 := by decide +kernel

theorem box17549_14_gram43_run : box17549_14_gram29_right.bind (run row17549Orientation.signs 5 0x42534321531042515021) = box17549_14_gram43_run0 :=
  box17549_14_gram43_run0_eq

def box17549_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram43_run0 0 0 1 2 (77268380897150) false).map Grid.toRows)
def box17549_14_gram43_left : Option (Grid 12) := box17549_14_gram43_leftRows.map Grid.ofRows
theorem box17549_14_gram43_left_eq : splitChild? row17549Orientation.signs box17549_14_gram43_run0 0 0 1 2 (77268380897150) false = box17549_14_gram43_left := by decide +kernel

def box17549_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram43_run0 0 0 1 2 (77268380897150) true).map Grid.toRows)
def box17549_14_gram43_right : Option (Grid 12) := box17549_14_gram43_rightRows.map Grid.ofRows
theorem box17549_14_gram43_right_eq : splitChild? row17549Orientation.signs box17549_14_gram43_run0 0 0 1 2 (77268380897150) true = box17549_14_gram43_right := by decide +kernel

def box17549_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram4_right.bind (run row17549Orientation.signs 25 0x8231732171203210432121303210703221303210213032104265645221303210426564b221303210426564b2213053203210))).map Grid.toRows)
def box17549_14_gram54_run0 : Option (Grid 12) := box17549_14_gram54_run0Rows.map Grid.ofRows
theorem box17549_14_gram54_run0_eq : (box17549_14_gram4_right.bind (run row17549Orientation.signs 25 0x8231732171203210432121303210703221303210213032104265645221303210426564b221303210426564b2213053203210)) = box17549_14_gram54_run0 := by decide +kernel

theorem box17549_14_gram54_run : box17549_14_gram4_right.bind (run row17549Orientation.signs 25 0x8231732171203210432121303210703221303210213032104265645221303210426564b221303210426564b2213053203210) = box17549_14_gram54_run0 :=
  box17549_14_gram54_run0_eq

def box17549_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram54_run0 0 0 1 5 (169821923997105) false).map Grid.toRows)
def box17549_14_gram54_left : Option (Grid 12) := box17549_14_gram54_leftRows.map Grid.ofRows
theorem box17549_14_gram54_left_eq : splitChild? row17549Orientation.signs box17549_14_gram54_run0 0 0 1 5 (169821923997105) false = box17549_14_gram54_left := by decide +kernel

def box17549_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_14_gram54_run0 0 0 1 5 (169821923997105) true).map Grid.toRows)
def box17549_14_gram54_right : Option (Grid 12) := box17549_14_gram54_rightRows.map Grid.ofRows
theorem box17549_14_gram54_right_eq : splitChild? row17549Orientation.signs box17549_14_gram54_run0 0 0 1 5 (169821923997105) true = box17549_14_gram54_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
