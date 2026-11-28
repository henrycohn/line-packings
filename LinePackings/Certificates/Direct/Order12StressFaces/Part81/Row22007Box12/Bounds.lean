module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22007_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box22007_12_start : Option (Grid 12) := box22007_12_startRows.map Grid.ofRows
theorem box22007_12_start_eq : (some (angleStart row22007Pattern row22007Cuts (208221114021707, 208590549928640))) = box22007_12_start := by decide +kernel

def box22007_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_start.bind (run row22007Orientation.signs 8 0x21532130321021538531946021303210))).map Grid.toRows)
def box22007_12_gram0_run0 : Option (Grid 12) := box22007_12_gram0_run0Rows.map Grid.ofRows
theorem box22007_12_gram0_run0_eq : (box22007_12_start.bind (run row22007Orientation.signs 8 0x21532130321021538531946021303210)) = box22007_12_gram0_run0 := by decide +kernel

theorem box22007_12_gram0_run : box22007_12_start.bind (run row22007Orientation.signs 8 0x21532130321021538531946021303210) = box22007_12_gram0_run0 :=
  box22007_12_gram0_run0_eq

def box22007_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram0_run0 0 0 0 7 (128994386216568) false).map Grid.toRows)
def box22007_12_gram0_left : Option (Grid 12) := box22007_12_gram0_leftRows.map Grid.ofRows
theorem box22007_12_gram0_left_eq : splitChild? row22007Orientation.signs box22007_12_gram0_run0 0 0 0 7 (128994386216568) false = box22007_12_gram0_left := by decide +kernel

def box22007_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram0_run0 0 0 0 7 (128994386216568) true).map Grid.toRows)
def box22007_12_gram0_right : Option (Grid 12) := box22007_12_gram0_rightRows.map Grid.ofRows
theorem box22007_12_gram0_right_eq : splitChild? row22007Orientation.signs box22007_12_gram0_run0 0 0 0 7 (128994386216568) true = box22007_12_gram0_right := by decide +kernel

def box22007_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram0_right.bind (run row22007Orientation.signs 3 0x215321303210))).map Grid.toRows)
def box22007_12_gram2_run0 : Option (Grid 12) := box22007_12_gram2_run0Rows.map Grid.ofRows
theorem box22007_12_gram2_run0_eq : (box22007_12_gram0_right.bind (run row22007Orientation.signs 3 0x215321303210)) = box22007_12_gram2_run0 := by decide +kernel

theorem box22007_12_gram2_run : box22007_12_gram0_right.bind (run row22007Orientation.signs 3 0x215321303210) = box22007_12_gram2_run0 :=
  box22007_12_gram2_run0_eq

def box22007_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram2_run0 0 0 0 7 (168792468072604) false).map Grid.toRows)
def box22007_12_gram2_left : Option (Grid 12) := box22007_12_gram2_leftRows.map Grid.ofRows
theorem box22007_12_gram2_left_eq : splitChild? row22007Orientation.signs box22007_12_gram2_run0 0 0 0 7 (168792468072604) false = box22007_12_gram2_left := by decide +kernel

def box22007_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram2_run0 0 0 0 7 (168792468072604) true).map Grid.toRows)
def box22007_12_gram2_right : Option (Grid 12) := box22007_12_gram2_rightRows.map Grid.ofRows
theorem box22007_12_gram2_right_eq : splitChild? row22007Orientation.signs box22007_12_gram2_run0 0 0 0 7 (168792468072604) true = box22007_12_gram2_right := by decide +kernel

theorem box22007_12_gram20_run : box22007_12_gram2_right.bind (run row22007Orientation.signs 0 0x0) = box22007_12_gram2_right :=
  run_from_zero row22007Orientation.signs 0 box22007_12_gram2_right

def box22007_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram2_right 0 0 1 2 (85844007696719) false).map Grid.toRows)
def box22007_12_gram20_left : Option (Grid 12) := box22007_12_gram20_leftRows.map Grid.ofRows
theorem box22007_12_gram20_left_eq : splitChild? row22007Orientation.signs box22007_12_gram2_right 0 0 1 2 (85844007696719) false = box22007_12_gram20_left := by decide +kernel

def box22007_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram2_right 0 0 1 2 (85844007696719) true).map Grid.toRows)
def box22007_12_gram20_right : Option (Grid 12) := box22007_12_gram20_rightRows.map Grid.ofRows
theorem box22007_12_gram20_right_eq : splitChild? row22007Orientation.signs box22007_12_gram2_right 0 0 1 2 (85844007696719) true = box22007_12_gram20_right := by decide +kernel

def box22007_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram20_left.bind (run row22007Orientation.signs 13 0x2153532132102153532132102153654254323251532143213210))).map Grid.toRows)
def box22007_12_gram21_run0 : Option (Grid 12) := box22007_12_gram21_run0Rows.map Grid.ofRows
theorem box22007_12_gram21_run0_eq : (box22007_12_gram20_left.bind (run row22007Orientation.signs 13 0x2153532132102153532132102153654254323251532143213210)) = box22007_12_gram21_run0 := by decide +kernel

theorem box22007_12_gram21_run : box22007_12_gram20_left.bind (run row22007Orientation.signs 13 0x2153532132102153532132102153654254323251532143213210) = box22007_12_gram21_run0 :=
  box22007_12_gram21_run0_eq

def box22007_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram21_run0 0 0 0 7 (188691509000622) false).map Grid.toRows)
def box22007_12_gram21_left : Option (Grid 12) := box22007_12_gram21_leftRows.map Grid.ofRows
theorem box22007_12_gram21_left_eq : splitChild? row22007Orientation.signs box22007_12_gram21_run0 0 0 0 7 (188691509000622) false = box22007_12_gram21_left := by decide +kernel

def box22007_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram21_run0 0 0 0 7 (188691509000622) true).map Grid.toRows)
def box22007_12_gram21_right : Option (Grid 12) := box22007_12_gram21_rightRows.map Grid.ofRows
theorem box22007_12_gram21_right_eq : splitChild? row22007Orientation.signs box22007_12_gram21_run0 0 0 0 7 (188691509000622) true = box22007_12_gram21_right := by decide +kernel

def box22007_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram21_right.bind (run row22007Orientation.signs 4 0x8632827174207120))).map Grid.toRows)
def box22007_12_gram35_run0 : Option (Grid 12) := box22007_12_gram35_run0Rows.map Grid.ofRows
theorem box22007_12_gram35_run0_eq : (box22007_12_gram21_right.bind (run row22007Orientation.signs 4 0x8632827174207120)) = box22007_12_gram35_run0 := by decide +kernel

theorem box22007_12_gram35_run : box22007_12_gram21_right.bind (run row22007Orientation.signs 4 0x8632827174207120) = box22007_12_gram35_run0 :=
  box22007_12_gram35_run0_eq

def box22007_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram35_run0 0 0 1 2 (70784755453705) false).map Grid.toRows)
def box22007_12_gram35_left : Option (Grid 12) := box22007_12_gram35_leftRows.map Grid.ofRows
theorem box22007_12_gram35_left_eq : splitChild? row22007Orientation.signs box22007_12_gram35_run0 0 0 1 2 (70784755453705) false = box22007_12_gram35_left := by decide +kernel

def box22007_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram35_run0 0 0 1 2 (70784755453705) true).map Grid.toRows)
def box22007_12_gram35_right : Option (Grid 12) := box22007_12_gram35_rightRows.map Grid.ofRows
theorem box22007_12_gram35_right_eq : splitChild? row22007Orientation.signs box22007_12_gram35_run0 0 0 1 2 (70784755453705) true = box22007_12_gram35_right := by decide +kernel

def box22007_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram35_right.bind (run row22007Orientation.signs 2 0x50213210))).map Grid.toRows)
def box22007_12_gram37_run0 : Option (Grid 12) := box22007_12_gram37_run0Rows.map Grid.ofRows
theorem box22007_12_gram37_run0_eq : (box22007_12_gram35_right.bind (run row22007Orientation.signs 2 0x50213210)) = box22007_12_gram37_run0 := by decide +kernel

theorem box22007_12_gram37_run : box22007_12_gram35_right.bind (run row22007Orientation.signs 2 0x50213210) = box22007_12_gram37_run0 :=
  box22007_12_gram37_run0_eq

def box22007_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram37_run0 0 0 0 7 (198641029464631) false).map Grid.toRows)
def box22007_12_gram37_left : Option (Grid 12) := box22007_12_gram37_leftRows.map Grid.ofRows
theorem box22007_12_gram37_left_eq : splitChild? row22007Orientation.signs box22007_12_gram37_run0 0 0 0 7 (198641029464631) false = box22007_12_gram37_left := by decide +kernel

def box22007_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram37_run0 0 0 0 7 (198641029464631) true).map Grid.toRows)
def box22007_12_gram37_right : Option (Grid 12) := box22007_12_gram37_rightRows.map Grid.ofRows
theorem box22007_12_gram37_right_eq : splitChild? row22007Orientation.signs box22007_12_gram37_run0 0 0 0 7 (198641029464631) true = box22007_12_gram37_right := by decide +kernel

def box22007_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_12_gram20_right.bind (run row22007Orientation.signs 5 0x65425432432121303210))).map Grid.toRows)
def box22007_12_gram46_run0 : Option (Grid 12) := box22007_12_gram46_run0Rows.map Grid.ofRows
theorem box22007_12_gram46_run0_eq : (box22007_12_gram20_right.bind (run row22007Orientation.signs 5 0x65425432432121303210)) = box22007_12_gram46_run0 := by decide +kernel

theorem box22007_12_gram46_run : box22007_12_gram20_right.bind (run row22007Orientation.signs 5 0x65425432432121303210) = box22007_12_gram46_run0 :=
  box22007_12_gram46_run0_eq

def box22007_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram46_run0 0 0 0 7 (188691509000622) false).map Grid.toRows)
def box22007_12_gram46_left : Option (Grid 12) := box22007_12_gram46_leftRows.map Grid.ofRows
theorem box22007_12_gram46_left_eq : splitChild? row22007Orientation.signs box22007_12_gram46_run0 0 0 0 7 (188691509000622) false = box22007_12_gram46_left := by decide +kernel

def box22007_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_12_gram46_run0 0 0 0 7 (188691509000622) true).map Grid.toRows)
def box22007_12_gram46_right : Option (Grid 12) := box22007_12_gram46_rightRows.map Grid.ofRows
theorem box22007_12_gram46_right_eq : splitChild? row22007Orientation.signs box22007_12_gram46_run0 0 0 0 7 (188691509000622) true = box22007_12_gram46_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
