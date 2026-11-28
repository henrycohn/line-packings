module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box20987_14_start : Option (Grid 12) := box20987_14_startRows.map Grid.ofRows
theorem box20987_14_start_eq : (some (angleStart row20987Pattern row20987Cuts (208959985835573, 209329421742506))) = box20987_14_start := by decide +kernel

def box20987_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_start.bind (run row20987Orientation.signs 6 0xb475b2738531634054206310))).map Grid.toRows)
def box20987_14_gram0_run0 : Option (Grid 12) := box20987_14_gram0_run0Rows.map Grid.ofRows
theorem box20987_14_gram0_run0_eq : (box20987_14_start.bind (run row20987Orientation.signs 6 0xb475b2738531634054206310)) = box20987_14_gram0_run0 := by decide +kernel

theorem box20987_14_gram0_run : box20987_14_start.bind (run row20987Orientation.signs 6 0xb475b2738531634054206310) = box20987_14_gram0_run0 :=
  box20987_14_gram0_run0_eq

def box20987_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram0_run0 0 0 0 11 (75997326026145) false).map Grid.toRows)
def box20987_14_gram0_left : Option (Grid 12) := box20987_14_gram0_leftRows.map Grid.ofRows
theorem box20987_14_gram0_left_eq : splitChild? row20987Orientation.signs box20987_14_gram0_run0 0 0 0 11 (75997326026145) false = box20987_14_gram0_left := by decide +kernel

def box20987_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram0_run0 0 0 0 11 (75997326026145) true).map Grid.toRows)
def box20987_14_gram0_right : Option (Grid 12) := box20987_14_gram0_rightRows.map Grid.ofRows
theorem box20987_14_gram0_right_eq : splitChild? row20987Orientation.signs box20987_14_gram0_run0 0 0 0 11 (75997326026145) true = box20987_14_gram0_right := by decide +kernel

theorem box20987_14_gram18_run : box20987_14_gram0_right.bind (run row20987Orientation.signs 0 0x0) = box20987_14_gram0_right :=
  run_from_zero row20987Orientation.signs 0 box20987_14_gram0_right

def box20987_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram0_right 0 0 0 11 (142663373884325) false).map Grid.toRows)
def box20987_14_gram18_left : Option (Grid 12) := box20987_14_gram18_leftRows.map Grid.ofRows
theorem box20987_14_gram18_left_eq : splitChild? row20987Orientation.signs box20987_14_gram0_right 0 0 0 11 (142663373884325) false = box20987_14_gram18_left := by decide +kernel

def box20987_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram0_right 0 0 0 11 (142663373884325) true).map Grid.toRows)
def box20987_14_gram18_right : Option (Grid 12) := box20987_14_gram18_rightRows.map Grid.ofRows
theorem box20987_14_gram18_right_eq : splitChild? row20987Orientation.signs box20987_14_gram0_right 0 0 0 11 (142663373884325) true = box20987_14_gram18_right := by decide +kernel

theorem box20987_14_gram19_run : box20987_14_gram18_left.bind (run row20987Orientation.signs 0 0x0) = box20987_14_gram18_left :=
  run_from_zero row20987Orientation.signs 0 box20987_14_gram18_left

def box20987_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram18_left 0 0 0 7 (80763580617739) false).map Grid.toRows)
def box20987_14_gram19_left : Option (Grid 12) := box20987_14_gram19_leftRows.map Grid.ofRows
theorem box20987_14_gram19_left_eq : splitChild? row20987Orientation.signs box20987_14_gram18_left 0 0 0 7 (80763580617739) false = box20987_14_gram19_left := by decide +kernel

def box20987_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram18_left 0 0 0 7 (80763580617739) true).map Grid.toRows)
def box20987_14_gram19_right : Option (Grid 12) := box20987_14_gram19_rightRows.map Grid.ofRows
theorem box20987_14_gram19_right_eq : splitChild? row20987Orientation.signs box20987_14_gram18_left 0 0 0 7 (80763580617739) true = box20987_14_gram19_right := by decide +kernel

def box20987_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram19_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
def box20987_14_gram21_run0 : Option (Grid 12) := box20987_14_gram21_run0Rows.map Grid.ofRows
theorem box20987_14_gram21_run0_eq : (box20987_14_gram19_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_14_gram21_run0 := by decide +kernel

theorem box20987_14_gram21_run : box20987_14_gram19_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_14_gram21_run0 :=
  box20987_14_gram21_run0_eq

def box20987_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram21_run0 0 0 0 11 (109330349955235) false).map Grid.toRows)
def box20987_14_gram21_left : Option (Grid 12) := box20987_14_gram21_leftRows.map Grid.ofRows
theorem box20987_14_gram21_left_eq : splitChild? row20987Orientation.signs box20987_14_gram21_run0 0 0 0 11 (109330349955235) false = box20987_14_gram21_left := by decide +kernel

def box20987_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram21_run0 0 0 0 11 (109330349955235) true).map Grid.toRows)
def box20987_14_gram21_right : Option (Grid 12) := box20987_14_gram21_rightRows.map Grid.ofRows
theorem box20987_14_gram21_right_eq : splitChild? row20987Orientation.signs box20987_14_gram21_run0 0 0 0 11 (109330349955235) true = box20987_14_gram21_right := by decide +kernel

theorem box20987_14_gram33_run : box20987_14_gram21_right.bind (run row20987Orientation.signs 0 0x0) = box20987_14_gram21_right :=
  run_from_zero row20987Orientation.signs 0 box20987_14_gram21_right

def box20987_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram21_right 0 0 0 7 (104786611511271) false).map Grid.toRows)
def box20987_14_gram33_left : Option (Grid 12) := box20987_14_gram33_leftRows.map Grid.ofRows
theorem box20987_14_gram33_left_eq : splitChild? row20987Orientation.signs box20987_14_gram21_right 0 0 0 7 (104786611511271) false = box20987_14_gram33_left := by decide +kernel

def box20987_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram21_right 0 0 0 7 (104786611511271) true).map Grid.toRows)
def box20987_14_gram33_right : Option (Grid 12) := box20987_14_gram33_rightRows.map Grid.ofRows
theorem box20987_14_gram33_right_eq : splitChild? row20987Orientation.signs box20987_14_gram21_right 0 0 0 7 (104786611511271) true = box20987_14_gram33_right := by decide +kernel

def box20987_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram18_right.bind (run row20987Orientation.signs 1 0xb640))).map Grid.toRows)
def box20987_14_gram48_run0 : Option (Grid 12) := box20987_14_gram48_run0Rows.map Grid.ofRows
theorem box20987_14_gram48_run0_eq : (box20987_14_gram18_right.bind (run row20987Orientation.signs 1 0xb640)) = box20987_14_gram48_run0 := by decide +kernel

theorem box20987_14_gram48_run : box20987_14_gram18_right.bind (run row20987Orientation.signs 1 0xb640) = box20987_14_gram48_run0 :=
  box20987_14_gram48_run0_eq

def box20987_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram48_run0 0 0 0 7 (80763580617739) false).map Grid.toRows)
def box20987_14_gram48_left : Option (Grid 12) := box20987_14_gram48_leftRows.map Grid.ofRows
theorem box20987_14_gram48_left_eq : splitChild? row20987Orientation.signs box20987_14_gram48_run0 0 0 0 7 (80763580617739) false = box20987_14_gram48_left := by decide +kernel

def box20987_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram48_run0 0 0 0 7 (80763580617739) true).map Grid.toRows)
def box20987_14_gram48_right : Option (Grid 12) := box20987_14_gram48_rightRows.map Grid.ofRows
theorem box20987_14_gram48_right_eq : splitChild? row20987Orientation.signs box20987_14_gram48_run0 0 0 0 7 (80763580617739) true = box20987_14_gram48_right := by decide +kernel

def box20987_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram48_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
def box20987_14_gram50_run0 : Option (Grid 12) := box20987_14_gram50_run0Rows.map Grid.ofRows
theorem box20987_14_gram50_run0_eq : (box20987_14_gram48_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_14_gram50_run0 := by decide +kernel

theorem box20987_14_gram50_run : box20987_14_gram48_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_14_gram50_run0 :=
  box20987_14_gram50_run0_eq

def box20987_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram50_run0 0 0 0 11 (175996397813415) false).map Grid.toRows)
def box20987_14_gram50_left : Option (Grid 12) := box20987_14_gram50_leftRows.map Grid.ofRows
theorem box20987_14_gram50_left_eq : splitChild? row20987Orientation.signs box20987_14_gram50_run0 0 0 0 11 (175996397813415) false = box20987_14_gram50_left := by decide +kernel

def box20987_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram50_run0 0 0 0 11 (175996397813415) true).map Grid.toRows)
def box20987_14_gram50_right : Option (Grid 12) := box20987_14_gram50_rightRows.map Grid.ofRows
theorem box20987_14_gram50_right_eq : splitChild? row20987Orientation.signs box20987_14_gram50_run0 0 0 0 11 (175996397813415) true = box20987_14_gram50_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
