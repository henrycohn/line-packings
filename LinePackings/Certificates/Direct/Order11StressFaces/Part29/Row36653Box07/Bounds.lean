module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (197226789392319, 197656654458315)))).map Grid.toRows)
def box36653_7_start : Option (Grid 11) := box36653_7_startRows.map Grid.ofRows
theorem box36653_7_start_eq : (some (angleStart row36653Pattern row36653Cuts (197226789392319, 197656654458315))) = box36653_7_start := by decide +kernel

def box36653_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_start.bind (run row36653Orientation.signs 3 0x3260603254a1))).map Grid.toRows)
def box36653_7_gram0_run0 : Option (Grid 11) := box36653_7_gram0_run0Rows.map Grid.ofRows
theorem box36653_7_gram0_run0_eq : (box36653_7_start.bind (run row36653Orientation.signs 3 0x3260603254a1)) = box36653_7_gram0_run0 := by decide +kernel

theorem box36653_7_gram0_run : box36653_7_start.bind (run row36653Orientation.signs 3 0x3260603254a1) = box36653_7_gram0_run0 :=
  box36653_7_gram0_run0_eq

def box36653_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram0_run0 0 0 0 5 (96285739566504) false).map Grid.toRows)
def box36653_7_gram0_left : Option (Grid 11) := box36653_7_gram0_leftRows.map Grid.ofRows
theorem box36653_7_gram0_left_eq : splitChild? row36653Orientation.signs box36653_7_gram0_run0 0 0 0 5 (96285739566504) false = box36653_7_gram0_left := by decide +kernel

def box36653_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram0_run0 0 0 0 5 (96285739566504) true).map Grid.toRows)
def box36653_7_gram0_right : Option (Grid 11) := box36653_7_gram0_rightRows.map Grid.ofRows
theorem box36653_7_gram0_right_eq : splitChild? row36653Orientation.signs box36653_7_gram0_run0 0 0 0 5 (96285739566504) true = box36653_7_gram0_right := by decide +kernel

def box36653_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram0_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
def box36653_7_gram1_run0 : Option (Grid 11) := box36653_7_gram1_run0Rows.map Grid.ofRows
theorem box36653_7_gram1_run0_eq : (box36653_7_gram0_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_7_gram1_run0 := by decide +kernel

theorem box36653_7_gram1_run : box36653_7_gram0_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_7_gram1_run0 :=
  box36653_7_gram1_run0_eq

def box36653_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram1_run0 0 0 0 8 (96285739566504) false).map Grid.toRows)
def box36653_7_gram1_left : Option (Grid 11) := box36653_7_gram1_leftRows.map Grid.ofRows
theorem box36653_7_gram1_left_eq : splitChild? row36653Orientation.signs box36653_7_gram1_run0 0 0 0 8 (96285739566504) false = box36653_7_gram1_left := by decide +kernel

def box36653_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram1_run0 0 0 0 8 (96285739566504) true).map Grid.toRows)
def box36653_7_gram1_right : Option (Grid 11) := box36653_7_gram1_rightRows.map Grid.ofRows
theorem box36653_7_gram1_right_eq : splitChild? row36653Orientation.signs box36653_7_gram1_run0 0 0 0 8 (96285739566504) true = box36653_7_gram1_right := by decide +kernel

def box36653_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_7_gram118_run0 : Option (Grid 11) := box36653_7_gram118_run0Rows.map Grid.ofRows
theorem box36653_7_gram118_run0_eq : (box36653_7_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_7_gram118_run0 := by decide +kernel

theorem box36653_7_gram118_run : box36653_7_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_7_gram118_run0 :=
  box36653_7_gram118_run0_eq

def box36653_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram118_run0 0 0 0 8 (96285739566504) false).map Grid.toRows)
def box36653_7_gram118_left : Option (Grid 11) := box36653_7_gram118_leftRows.map Grid.ofRows
theorem box36653_7_gram118_left_eq : splitChild? row36653Orientation.signs box36653_7_gram118_run0 0 0 0 8 (96285739566504) false = box36653_7_gram118_left := by decide +kernel

def box36653_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram118_run0 0 0 0 8 (96285739566504) true).map Grid.toRows)
def box36653_7_gram118_right : Option (Grid 11) := box36653_7_gram118_rightRows.map Grid.ofRows
theorem box36653_7_gram118_right_eq : splitChild? row36653Orientation.signs box36653_7_gram118_run0 0 0 0 8 (96285739566504) true = box36653_7_gram118_right := by decide +kernel

theorem box36653_7_gram119_run : box36653_7_gram118_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram118_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram118_left

def box36653_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram118_left 0 0 5 8 (-96285739566505) false).map Grid.toRows)
def box36653_7_gram119_left : Option (Grid 11) := box36653_7_gram119_leftRows.map Grid.ofRows
theorem box36653_7_gram119_left_eq : splitChild? row36653Orientation.signs box36653_7_gram118_left 0 0 5 8 (-96285739566505) false = box36653_7_gram119_left := by decide +kernel

def box36653_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram118_left 0 0 5 8 (-96285739566505) true).map Grid.toRows)
def box36653_7_gram119_right : Option (Grid 11) := box36653_7_gram119_rightRows.map Grid.ofRows
theorem box36653_7_gram119_right_eq : splitChild? row36653Orientation.signs box36653_7_gram118_left 0 0 5 8 (-96285739566505) true = box36653_7_gram119_right := by decide +kernel

theorem box36653_7_gram120_run : box36653_7_gram119_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram119_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram119_left

def box36653_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram119_left 0 0 0 5 (146971197012409) false).map Grid.toRows)
def box36653_7_gram120_left : Option (Grid 11) := box36653_7_gram120_leftRows.map Grid.ofRows
theorem box36653_7_gram120_left_eq : splitChild? row36653Orientation.signs box36653_7_gram119_left 0 0 0 5 (146971197012409) false = box36653_7_gram120_left := by decide +kernel

def box36653_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram119_left 0 0 0 5 (146971197012409) true).map Grid.toRows)
def box36653_7_gram120_right : Option (Grid 11) := box36653_7_gram120_rightRows.map Grid.ofRows
theorem box36653_7_gram120_right_eq : splitChild? row36653Orientation.signs box36653_7_gram119_left 0 0 0 5 (146971197012409) true = box36653_7_gram120_right := by decide +kernel

theorem box36653_7_gram158_run : box36653_7_gram120_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram120_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram120_right

def box36653_7_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram120_right 0 0 0 8 (45600282120599) false).map Grid.toRows)
def box36653_7_gram158_left : Option (Grid 11) := box36653_7_gram158_leftRows.map Grid.ofRows
theorem box36653_7_gram158_left_eq : splitChild? row36653Orientation.signs box36653_7_gram120_right 0 0 0 8 (45600282120599) false = box36653_7_gram158_left := by decide +kernel

def box36653_7_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram120_right 0 0 0 8 (45600282120599) true).map Grid.toRows)
def box36653_7_gram158_right : Option (Grid 11) := box36653_7_gram158_rightRows.map Grid.ofRows
theorem box36653_7_gram158_right_eq : splitChild? row36653Orientation.signs box36653_7_gram120_right 0 0 0 8 (45600282120599) true = box36653_7_gram158_right := by decide +kernel

theorem box36653_7_gram227_run : box36653_7_gram119_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram119_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram119_right

def box36653_7_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram119_right 0 0 0 5 (146971197012409) false).map Grid.toRows)
def box36653_7_gram227_left : Option (Grid 11) := box36653_7_gram227_leftRows.map Grid.ofRows
theorem box36653_7_gram227_left_eq : splitChild? row36653Orientation.signs box36653_7_gram119_right 0 0 0 5 (146971197012409) false = box36653_7_gram227_left := by decide +kernel

def box36653_7_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram119_right 0 0 0 5 (146971197012409) true).map Grid.toRows)
def box36653_7_gram227_right : Option (Grid 11) := box36653_7_gram227_rightRows.map Grid.ofRows
theorem box36653_7_gram227_right_eq : splitChild? row36653Orientation.signs box36653_7_gram119_right 0 0 0 5 (146971197012409) true = box36653_7_gram227_right := by decide +kernel

theorem box36653_7_gram304_run : box36653_7_gram118_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram118_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram118_right

def box36653_7_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram118_right 0 0 5 8 (-96285739566505) false).map Grid.toRows)
def box36653_7_gram304_left : Option (Grid 11) := box36653_7_gram304_leftRows.map Grid.ofRows
theorem box36653_7_gram304_left_eq : splitChild? row36653Orientation.signs box36653_7_gram118_right 0 0 5 8 (-96285739566505) false = box36653_7_gram304_left := by decide +kernel

def box36653_7_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram118_right 0 0 5 8 (-96285739566505) true).map Grid.toRows)
def box36653_7_gram304_right : Option (Grid 11) := box36653_7_gram304_rightRows.map Grid.ofRows
theorem box36653_7_gram304_right_eq : splitChild? row36653Orientation.signs box36653_7_gram118_right 0 0 5 8 (-96285739566505) true = box36653_7_gram304_right := by decide +kernel

theorem box36653_7_gram364_run : box36653_7_gram304_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram304_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram304_right

def box36653_7_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram304_right 0 0 0 5 (146971197012409) false).map Grid.toRows)
def box36653_7_gram364_left : Option (Grid 11) := box36653_7_gram364_leftRows.map Grid.ofRows
theorem box36653_7_gram364_left_eq : splitChild? row36653Orientation.signs box36653_7_gram304_right 0 0 0 5 (146971197012409) false = box36653_7_gram364_left := by decide +kernel

def box36653_7_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram304_right 0 0 0 5 (146971197012409) true).map Grid.toRows)
def box36653_7_gram364_right : Option (Grid 11) := box36653_7_gram364_rightRows.map Grid.ofRows
theorem box36653_7_gram364_right_eq : splitChild? row36653Orientation.signs box36653_7_gram304_right 0 0 0 5 (146971197012409) true = box36653_7_gram364_right := by decide +kernel

def box36653_7_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram364_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_7_gram412_run0 : Option (Grid 11) := box36653_7_gram412_run0Rows.map Grid.ofRows
theorem box36653_7_gram412_run0_eq : (box36653_7_gram364_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_7_gram412_run0 := by decide +kernel

theorem box36653_7_gram412_run : box36653_7_gram364_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_7_gram412_run0 :=
  box36653_7_gram412_run0_eq

def box36653_7_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram412_run0 0 0 0 8 (146971197012409) false).map Grid.toRows)
def box36653_7_gram412_left : Option (Grid 11) := box36653_7_gram412_leftRows.map Grid.ofRows
theorem box36653_7_gram412_left_eq : splitChild? row36653Orientation.signs box36653_7_gram412_run0 0 0 0 8 (146971197012409) false = box36653_7_gram412_left := by decide +kernel

def box36653_7_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram412_run0 0 0 0 8 (146971197012409) true).map Grid.toRows)
def box36653_7_gram412_right : Option (Grid 11) := box36653_7_gram412_rightRows.map Grid.ofRows
theorem box36653_7_gram412_right_eq : splitChild? row36653Orientation.signs box36653_7_gram412_run0 0 0 0 8 (146971197012409) true = box36653_7_gram412_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
