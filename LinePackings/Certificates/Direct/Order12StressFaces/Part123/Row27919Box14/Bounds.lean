module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27919_14_start : Option (Grid 12) := box27919_14_startRows.map Grid.ofRows
theorem box27919_14_start_eq : (some (angleStart row27919Pattern row27919Cuts (208959985835573, 209329421742506))) = box27919_14_start := by decide +kernel

def box27919_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_start.bind (run row27919Orientation.signs 2 0x92b5b152))).map Grid.toRows)
def box27919_14_gram0_run0 : Option (Grid 12) := box27919_14_gram0_run0Rows.map Grid.ofRows
theorem box27919_14_gram0_run0_eq : (box27919_14_start.bind (run row27919Orientation.signs 2 0x92b5b152)) = box27919_14_gram0_run0 := by decide +kernel

theorem box27919_14_gram0_run : box27919_14_start.bind (run row27919Orientation.signs 2 0x92b5b152) = box27919_14_gram0_run0 :=
  box27919_14_gram0_run0_eq

def box27919_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram0_run0 0 0 3 7 (117591395678205) false).map Grid.toRows)
def box27919_14_gram0_left : Option (Grid 12) := box27919_14_gram0_leftRows.map Grid.ofRows
theorem box27919_14_gram0_left_eq : splitChild? row27919Orientation.signs box27919_14_gram0_run0 0 0 3 7 (117591395678205) false = box27919_14_gram0_left := by decide +kernel

def box27919_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram0_run0 0 0 3 7 (117591395678205) true).map Grid.toRows)
def box27919_14_gram0_right : Option (Grid 12) := box27919_14_gram0_rightRows.map Grid.ofRows
theorem box27919_14_gram0_right_eq : splitChild? row27919Orientation.signs box27919_14_gram0_run0 0 0 3 7 (117591395678205) true = box27919_14_gram0_right := by decide +kernel

theorem box27919_14_gram1_run : box27919_14_gram0_left.bind (run row27919Orientation.signs 0 0x0) = box27919_14_gram0_left :=
  run_from_zero row27919Orientation.signs 0 box27919_14_gram0_left

def box27919_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram0_left 0 0 1 7 (-114810394951943) false).map Grid.toRows)
def box27919_14_gram1_left : Option (Grid 12) := box27919_14_gram1_leftRows.map Grid.ofRows
theorem box27919_14_gram1_left_eq : splitChild? row27919Orientation.signs box27919_14_gram0_left 0 0 1 7 (-114810394951943) false = box27919_14_gram1_left := by decide +kernel

def box27919_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram0_left 0 0 1 7 (-114810394951943) true).map Grid.toRows)
def box27919_14_gram1_right : Option (Grid 12) := box27919_14_gram1_rightRows.map Grid.ofRows
theorem box27919_14_gram1_right_eq : splitChild? row27919Orientation.signs box27919_14_gram0_left 0 0 1 7 (-114810394951943) true = box27919_14_gram1_right := by decide +kernel

theorem box27919_14_gram9_run : box27919_14_gram1_right.bind (run row27919Orientation.signs 0 0x0) = box27919_14_gram1_right :=
  run_from_zero row27919Orientation.signs 0 box27919_14_gram1_right

def box27919_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram1_right 0 0 3 7 (73184878968457) false).map Grid.toRows)
def box27919_14_gram9_left : Option (Grid 12) := box27919_14_gram9_leftRows.map Grid.ofRows
theorem box27919_14_gram9_left_eq : splitChild? row27919Orientation.signs box27919_14_gram1_right 0 0 3 7 (73184878968457) false = box27919_14_gram9_left := by decide +kernel

def box27919_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram1_right 0 0 3 7 (73184878968457) true).map Grid.toRows)
def box27919_14_gram9_right : Option (Grid 12) := box27919_14_gram9_rightRows.map Grid.ofRows
theorem box27919_14_gram9_right_eq : splitChild? row27919Orientation.signs box27919_14_gram1_right 0 0 3 7 (73184878968457) true = box27919_14_gram9_right := by decide +kernel

theorem box27919_14_gram10_run : box27919_14_gram9_left.bind (run row27919Orientation.signs 0 0x0) = box27919_14_gram9_left :=
  run_from_zero row27919Orientation.signs 0 box27919_14_gram9_left

def box27919_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram9_left 0 0 1 7 (-71794378605327) false).map Grid.toRows)
def box27919_14_gram10_left : Option (Grid 12) := box27919_14_gram10_leftRows.map Grid.ofRows
theorem box27919_14_gram10_left_eq : splitChild? row27919Orientation.signs box27919_14_gram9_left 0 0 1 7 (-71794378605327) false = box27919_14_gram10_left := by decide +kernel

def box27919_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram9_left 0 0 1 7 (-71794378605327) true).map Grid.toRows)
def box27919_14_gram10_right : Option (Grid 12) := box27919_14_gram10_rightRows.map Grid.ofRows
theorem box27919_14_gram10_right_eq : splitChild? row27919Orientation.signs box27919_14_gram9_left 0 0 1 7 (-71794378605327) true = box27919_14_gram10_right := by decide +kernel

theorem box27919_14_gram11_run : box27919_14_gram10_left.bind (run row27919Orientation.signs 0 0x0) = box27919_14_gram10_left :=
  run_from_zero row27919Orientation.signs 0 box27919_14_gram10_left

def box27919_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram10_left 0 0 3 7 (50981620613583) false).map Grid.toRows)
def box27919_14_gram11_left : Option (Grid 12) := box27919_14_gram11_leftRows.map Grid.ofRows
theorem box27919_14_gram11_left_eq : splitChild? row27919Orientation.signs box27919_14_gram10_left 0 0 3 7 (50981620613583) false = box27919_14_gram11_left := by decide +kernel

def box27919_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram10_left 0 0 3 7 (50981620613583) true).map Grid.toRows)
def box27919_14_gram11_right : Option (Grid 12) := box27919_14_gram11_rightRows.map Grid.ofRows
theorem box27919_14_gram11_right_eq : splitChild? row27919Orientation.signs box27919_14_gram10_left 0 0 3 7 (50981620613583) true = box27919_14_gram11_right := by decide +kernel

def box27919_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram11_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_14_gram12_run0 : Option (Grid 12) := box27919_14_gram12_run0Rows.map Grid.ofRows
theorem box27919_14_gram12_run0_eq : (box27919_14_gram11_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_14_gram12_run0 := by decide +kernel

theorem box27919_14_gram12_run : box27919_14_gram11_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_14_gram12_run0 :=
  box27919_14_gram12_run0_eq

def box27919_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram12_run0 0 0 1 7 (-93302386778635) false).map Grid.toRows)
def box27919_14_gram12_left : Option (Grid 12) := box27919_14_gram12_leftRows.map Grid.ofRows
theorem box27919_14_gram12_left_eq : splitChild? row27919Orientation.signs box27919_14_gram12_run0 0 0 1 7 (-93302386778635) false = box27919_14_gram12_left := by decide +kernel

def box27919_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram12_run0 0 0 1 7 (-93302386778635) true).map Grid.toRows)
def box27919_14_gram12_right : Option (Grid 12) := box27919_14_gram12_rightRows.map Grid.ofRows
theorem box27919_14_gram12_right_eq : splitChild? row27919Orientation.signs box27919_14_gram12_run0 0 0 1 7 (-93302386778635) true = box27919_14_gram12_right := by decide +kernel

def box27919_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram12_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
def box27919_14_gram28_run0 : Option (Grid 12) := box27919_14_gram28_run0Rows.map Grid.ofRows
theorem box27919_14_gram28_run0_eq : (box27919_14_gram12_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_14_gram28_run0 := by decide +kernel

theorem box27919_14_gram28_run : box27919_14_gram12_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_14_gram28_run0 :=
  box27919_14_gram28_run0_eq

def box27919_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram28_run0 0 0 3 7 (39879991436146) false).map Grid.toRows)
def box27919_14_gram28_left : Option (Grid 12) := box27919_14_gram28_leftRows.map Grid.ofRows
theorem box27919_14_gram28_left_eq : splitChild? row27919Orientation.signs box27919_14_gram28_run0 0 0 3 7 (39879991436146) false = box27919_14_gram28_left := by decide +kernel

def box27919_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram28_run0 0 0 3 7 (39879991436146) true).map Grid.toRows)
def box27919_14_gram28_right : Option (Grid 12) := box27919_14_gram28_rightRows.map Grid.ofRows
theorem box27919_14_gram28_right_eq : splitChild? row27919Orientation.signs box27919_14_gram28_run0 0 0 3 7 (39879991436146) true = box27919_14_gram28_right := by decide +kernel

def box27919_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram28_right.bind (run row27919Orientation.signs 5 0x85b28273327081737031))).map Grid.toRows)
def box27919_14_gram38_run0 : Option (Grid 12) := box27919_14_gram38_run0Rows.map Grid.ofRows
theorem box27919_14_gram38_run0_eq : (box27919_14_gram28_right.bind (run row27919Orientation.signs 5 0x85b28273327081737031)) = box27919_14_gram38_run0 := by decide +kernel

theorem box27919_14_gram38_run : box27919_14_gram28_right.bind (run row27919Orientation.signs 5 0x85b28273327081737031) = box27919_14_gram38_run0 :=
  box27919_14_gram38_run0_eq

def box27919_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram38_run0 0 0 1 7 (-82548382691981) false).map Grid.toRows)
def box27919_14_gram38_left : Option (Grid 12) := box27919_14_gram38_leftRows.map Grid.ofRows
theorem box27919_14_gram38_left_eq : splitChild? row27919Orientation.signs box27919_14_gram38_run0 0 0 1 7 (-82548382691981) false = box27919_14_gram38_left := by decide +kernel

def box27919_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram38_run0 0 0 1 7 (-82548382691981) true).map Grid.toRows)
def box27919_14_gram38_right : Option (Grid 12) := box27919_14_gram38_rightRows.map Grid.ofRows
theorem box27919_14_gram38_right_eq : splitChild? row27919Orientation.signs box27919_14_gram38_run0 0 0 1 7 (-82548382691981) true = box27919_14_gram38_right := by decide +kernel

theorem box27919_14_gram53_run : box27919_14_gram11_right.bind (run row27919Orientation.signs 0 0x0) = box27919_14_gram11_right :=
  run_from_zero row27919Orientation.signs 0 box27919_14_gram11_right

def box27919_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram11_right 0 0 1 7 (-93302386778635) false).map Grid.toRows)
def box27919_14_gram53_left : Option (Grid 12) := box27919_14_gram53_leftRows.map Grid.ofRows
theorem box27919_14_gram53_left_eq : splitChild? row27919Orientation.signs box27919_14_gram11_right 0 0 1 7 (-93302386778635) false = box27919_14_gram53_left := by decide +kernel

def box27919_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram11_right 0 0 1 7 (-93302386778635) true).map Grid.toRows)
def box27919_14_gram53_right : Option (Grid 12) := box27919_14_gram53_rightRows.map Grid.ofRows
theorem box27919_14_gram53_right_eq : splitChild? row27919Orientation.signs box27919_14_gram11_right 0 0 1 7 (-93302386778635) true = box27919_14_gram53_right := by decide +kernel

def box27919_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram53_left.bind (run row27919Orientation.signs 9 0x4350502121303210b17585b2b78182713271))).map Grid.toRows)
def box27919_14_gram54_run0 : Option (Grid 12) := box27919_14_gram54_run0Rows.map Grid.ofRows
theorem box27919_14_gram54_run0_eq : (box27919_14_gram53_left.bind (run row27919Orientation.signs 9 0x4350502121303210b17585b2b78182713271)) = box27919_14_gram54_run0 := by decide +kernel

theorem box27919_14_gram54_run : box27919_14_gram53_left.bind (run row27919Orientation.signs 9 0x4350502121303210b17585b2b78182713271) = box27919_14_gram54_run0 :=
  box27919_14_gram54_run0_eq

def box27919_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram54_run0 0 0 3 7 (62083249791020) false).map Grid.toRows)
def box27919_14_gram54_left : Option (Grid 12) := box27919_14_gram54_leftRows.map Grid.ofRows
theorem box27919_14_gram54_left_eq : splitChild? row27919Orientation.signs box27919_14_gram54_run0 0 0 3 7 (62083249791020) false = box27919_14_gram54_left := by decide +kernel

def box27919_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram54_run0 0 0 3 7 (62083249791020) true).map Grid.toRows)
def box27919_14_gram54_right : Option (Grid 12) := box27919_14_gram54_rightRows.map Grid.ofRows
theorem box27919_14_gram54_right_eq : splitChild? row27919Orientation.signs box27919_14_gram54_run0 0 0 3 7 (62083249791020) true = box27919_14_gram54_right := by decide +kernel

def box27919_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram54_right.bind (run row27919Orientation.signs 7 0x3210978321303210213032103271))).map Grid.toRows)
def box27919_14_gram70_run0 : Option (Grid 12) := box27919_14_gram70_run0Rows.map Grid.ofRows
theorem box27919_14_gram70_run0_eq : (box27919_14_gram54_right.bind (run row27919Orientation.signs 7 0x3210978321303210213032103271)) = box27919_14_gram70_run0 := by decide +kernel

theorem box27919_14_gram70_run : box27919_14_gram54_right.bind (run row27919Orientation.signs 7 0x3210978321303210213032103271) = box27919_14_gram70_run0 :=
  box27919_14_gram70_run0_eq

def box27919_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram70_run0 0 0 1 7 (-104056390865289) false).map Grid.toRows)
def box27919_14_gram70_left : Option (Grid 12) := box27919_14_gram70_leftRows.map Grid.ofRows
theorem box27919_14_gram70_left_eq : splitChild? row27919Orientation.signs box27919_14_gram70_run0 0 0 1 7 (-104056390865289) false = box27919_14_gram70_left := by decide +kernel

def box27919_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram70_run0 0 0 1 7 (-104056390865289) true).map Grid.toRows)
def box27919_14_gram70_right : Option (Grid 12) := box27919_14_gram70_rightRows.map Grid.ofRows
theorem box27919_14_gram70_right_eq : splitChild? row27919Orientation.signs box27919_14_gram70_run0 0 0 1 7 (-104056390865289) true = box27919_14_gram70_right := by decide +kernel

def box27919_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram53_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
def box27919_14_gram85_run0 : Option (Grid 12) := box27919_14_gram85_run0Rows.map Grid.ofRows
theorem box27919_14_gram85_run0_eq : (box27919_14_gram53_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_14_gram85_run0 := by decide +kernel

theorem box27919_14_gram85_run : box27919_14_gram53_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_14_gram85_run0 :=
  box27919_14_gram85_run0_eq

def box27919_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram85_run0 0 0 3 7 (62083249791020) false).map Grid.toRows)
def box27919_14_gram85_left : Option (Grid 12) := box27919_14_gram85_leftRows.map Grid.ofRows
theorem box27919_14_gram85_left_eq : splitChild? row27919Orientation.signs box27919_14_gram85_run0 0 0 3 7 (62083249791020) false = box27919_14_gram85_left := by decide +kernel

def box27919_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram85_run0 0 0 3 7 (62083249791020) true).map Grid.toRows)
def box27919_14_gram85_right : Option (Grid 12) := box27919_14_gram85_rightRows.map Grid.ofRows
theorem box27919_14_gram85_right_eq : splitChild? row27919Orientation.signs box27919_14_gram85_run0 0 0 3 7 (62083249791020) true = box27919_14_gram85_right := by decide +kernel

def box27919_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram85_left.bind (run row27919Orientation.signs 3 0x978385418173))).map Grid.toRows)
def box27919_14_gram86_run0 : Option (Grid 12) := box27919_14_gram86_run0Rows.map Grid.ofRows
theorem box27919_14_gram86_run0_eq : (box27919_14_gram85_left.bind (run row27919Orientation.signs 3 0x978385418173)) = box27919_14_gram86_run0 := by decide +kernel

theorem box27919_14_gram86_run : box27919_14_gram85_left.bind (run row27919Orientation.signs 3 0x978385418173) = box27919_14_gram86_run0 :=
  box27919_14_gram86_run0_eq

def box27919_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram86_run0 0 0 1 7 (-82548382691981) false).map Grid.toRows)
def box27919_14_gram86_left : Option (Grid 12) := box27919_14_gram86_leftRows.map Grid.ofRows
theorem box27919_14_gram86_left_eq : splitChild? row27919Orientation.signs box27919_14_gram86_run0 0 0 1 7 (-82548382691981) false = box27919_14_gram86_left := by decide +kernel

def box27919_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram86_run0 0 0 1 7 (-82548382691981) true).map Grid.toRows)
def box27919_14_gram86_right : Option (Grid 12) := box27919_14_gram86_rightRows.map Grid.ofRows
theorem box27919_14_gram86_right_eq : splitChild? row27919Orientation.signs box27919_14_gram86_run0 0 0 1 7 (-82548382691981) true = box27919_14_gram86_right := by decide +kernel

def box27919_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram85_right.bind (run row27919Orientation.signs 3 0x854197838173))).map Grid.toRows)
def box27919_14_gram105_run0 : Option (Grid 12) := box27919_14_gram105_run0Rows.map Grid.ofRows
theorem box27919_14_gram105_run0_eq : (box27919_14_gram85_right.bind (run row27919Orientation.signs 3 0x854197838173)) = box27919_14_gram105_run0 := by decide +kernel

theorem box27919_14_gram105_run : box27919_14_gram85_right.bind (run row27919Orientation.signs 3 0x854197838173) = box27919_14_gram105_run0 :=
  box27919_14_gram105_run0_eq

def box27919_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram105_run0 0 0 1 7 (-82548382691981) false).map Grid.toRows)
def box27919_14_gram105_left : Option (Grid 12) := box27919_14_gram105_leftRows.map Grid.ofRows
theorem box27919_14_gram105_left_eq : splitChild? row27919Orientation.signs box27919_14_gram105_run0 0 0 1 7 (-82548382691981) false = box27919_14_gram105_left := by decide +kernel

def box27919_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram105_run0 0 0 1 7 (-82548382691981) true).map Grid.toRows)
def box27919_14_gram105_right : Option (Grid 12) := box27919_14_gram105_rightRows.map Grid.ofRows
theorem box27919_14_gram105_right_eq : splitChild? row27919Orientation.signs box27919_14_gram105_run0 0 0 1 7 (-82548382691981) true = box27919_14_gram105_right := by decide +kernel

theorem box27919_14_gram125_run : box27919_14_gram9_right.bind (run row27919Orientation.signs 0 0x0) = box27919_14_gram9_right :=
  run_from_zero row27919Orientation.signs 0 box27919_14_gram9_right

def box27919_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram9_right 0 0 1 7 (-71794378605327) false).map Grid.toRows)
def box27919_14_gram125_left : Option (Grid 12) := box27919_14_gram125_leftRows.map Grid.ofRows
theorem box27919_14_gram125_left_eq : splitChild? row27919Orientation.signs box27919_14_gram9_right 0 0 1 7 (-71794378605327) false = box27919_14_gram125_left := by decide +kernel

def box27919_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram9_right 0 0 1 7 (-71794378605327) true).map Grid.toRows)
def box27919_14_gram125_right : Option (Grid 12) := box27919_14_gram125_rightRows.map Grid.ofRows
theorem box27919_14_gram125_right_eq : splitChild? row27919Orientation.signs box27919_14_gram9_right 0 0 1 7 (-71794378605327) true = box27919_14_gram125_right := by decide +kernel

def box27919_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram125_left.bind (run row27919Orientation.signs 3 0x85b282713271))).map Grid.toRows)
def box27919_14_gram126_run0 : Option (Grid 12) := box27919_14_gram126_run0Rows.map Grid.ofRows
theorem box27919_14_gram126_run0_eq : (box27919_14_gram125_left.bind (run row27919Orientation.signs 3 0x85b282713271)) = box27919_14_gram126_run0 := by decide +kernel

theorem box27919_14_gram126_run : box27919_14_gram125_left.bind (run row27919Orientation.signs 3 0x85b282713271) = box27919_14_gram126_run0 :=
  box27919_14_gram126_run0_eq

def box27919_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram126_run0 0 0 3 7 (95388137323331) false).map Grid.toRows)
def box27919_14_gram126_left : Option (Grid 12) := box27919_14_gram126_leftRows.map Grid.ofRows
theorem box27919_14_gram126_left_eq : splitChild? row27919Orientation.signs box27919_14_gram126_run0 0 0 3 7 (95388137323331) false = box27919_14_gram126_left := by decide +kernel

def box27919_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram126_run0 0 0 3 7 (95388137323331) true).map Grid.toRows)
def box27919_14_gram126_right : Option (Grid 12) := box27919_14_gram126_rightRows.map Grid.ofRows
theorem box27919_14_gram126_right_eq : splitChild? row27919Orientation.signs box27919_14_gram126_run0 0 0 3 7 (95388137323331) true = box27919_14_gram126_right := by decide +kernel

theorem box27919_14_gram127_run : box27919_14_gram126_left.bind (run row27919Orientation.signs 0 0x0) = box27919_14_gram126_left :=
  run_from_zero row27919Orientation.signs 0 box27919_14_gram126_left

def box27919_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram126_left 0 0 1 7 (-93302386778635) false).map Grid.toRows)
def box27919_14_gram127_left : Option (Grid 12) := box27919_14_gram127_leftRows.map Grid.ofRows
theorem box27919_14_gram127_left_eq : splitChild? row27919Orientation.signs box27919_14_gram126_left 0 0 1 7 (-93302386778635) false = box27919_14_gram127_left := by decide +kernel

def box27919_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram126_left 0 0 1 7 (-93302386778635) true).map Grid.toRows)
def box27919_14_gram127_right : Option (Grid 12) := box27919_14_gram127_rightRows.map Grid.ofRows
theorem box27919_14_gram127_right_eq : splitChild? row27919Orientation.signs box27919_14_gram126_left 0 0 1 7 (-93302386778635) true = box27919_14_gram127_right := by decide +kernel

def box27919_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram127_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
def box27919_14_gram139_run0 : Option (Grid 12) := box27919_14_gram139_run0Rows.map Grid.ofRows
theorem box27919_14_gram139_run0_eq : (box27919_14_gram127_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_14_gram139_run0 := by decide +kernel

theorem box27919_14_gram139_run : box27919_14_gram127_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_14_gram139_run0 :=
  box27919_14_gram139_run0_eq

def box27919_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram139_run0 0 0 3 7 (84286508145894) false).map Grid.toRows)
def box27919_14_gram139_left : Option (Grid 12) := box27919_14_gram139_leftRows.map Grid.ofRows
theorem box27919_14_gram139_left_eq : splitChild? row27919Orientation.signs box27919_14_gram139_run0 0 0 3 7 (84286508145894) false = box27919_14_gram139_left := by decide +kernel

def box27919_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_14_gram139_run0 0 0 3 7 (84286508145894) true).map Grid.toRows)
def box27919_14_gram139_right : Option (Grid 12) := box27919_14_gram139_rightRows.map Grid.ofRows
theorem box27919_14_gram139_right_eq : splitChild? row27919Orientation.signs box27919_14_gram139_run0 0 0 3 7 (84286508145894) true = box27919_14_gram139_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
