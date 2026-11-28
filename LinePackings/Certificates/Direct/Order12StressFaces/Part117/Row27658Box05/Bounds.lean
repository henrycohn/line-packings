module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box27658_5_start : Option (Grid 12) := box27658_5_startRows.map Grid.ofRows
theorem box27658_5_start_eq : (some (angleStart row27658Pattern row27658Cuts (205635062673177, 206004498580110))) = box27658_5_start := by decide +kernel

def box27658_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_start.bind (run row27658Orientation.signs 8 0x3210b1849563a1526152502143902150))).map Grid.toRows)
def box27658_5_gram0_run0 : Option (Grid 12) := box27658_5_gram0_run0Rows.map Grid.ofRows
theorem box27658_5_gram0_run0_eq : (box27658_5_start.bind (run row27658Orientation.signs 8 0x3210b1849563a1526152502143902150)) = box27658_5_gram0_run0 := by decide +kernel

theorem box27658_5_gram0_run : box27658_5_start.bind (run row27658Orientation.signs 8 0x3210b1849563a1526152502143902150) = box27658_5_gram0_run0 :=
  box27658_5_gram0_run0_eq

def box27658_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
def box27658_5_gram0_left : Option (Grid 12) := box27658_5_gram0_leftRows.map Grid.ofRows
theorem box27658_5_gram0_left_eq : splitChild? row27658Orientation.signs box27658_5_gram0_run0 0 0 0 7 (112494026408898) false = box27658_5_gram0_left := by decide +kernel

def box27658_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
def box27658_5_gram0_right : Option (Grid 12) := box27658_5_gram0_rightRows.map Grid.ofRows
theorem box27658_5_gram0_right_eq : splitChild? row27658Orientation.signs box27658_5_gram0_run0 0 0 0 7 (112494026408898) true = box27658_5_gram0_right := by decide +kernel

theorem box27658_5_gram1_run : box27658_5_gram0_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram0_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram0_left

def box27658_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram0_left 0 0 1 7 (-103536750626720) false).map Grid.toRows)
def box27658_5_gram1_left : Option (Grid 12) := box27658_5_gram1_leftRows.map Grid.ofRows
theorem box27658_5_gram1_left_eq : splitChild? row27658Orientation.signs box27658_5_gram0_left 0 0 1 7 (-103536750626720) false = box27658_5_gram1_left := by decide +kernel

def box27658_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram0_left 0 0 1 7 (-103536750626720) true).map Grid.toRows)
def box27658_5_gram1_right : Option (Grid 12) := box27658_5_gram1_rightRows.map Grid.ofRows
theorem box27658_5_gram1_right_eq : splitChild? row27658Orientation.signs box27658_5_gram0_left 0 0 1 7 (-103536750626720) true = box27658_5_gram1_right := by decide +kernel

def box27658_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram1_left.bind (run row27658Orientation.signs 1 0x8271))).map Grid.toRows)
def box27658_5_gram2_run0 : Option (Grid 12) := box27658_5_gram2_run0Rows.map Grid.ofRows
theorem box27658_5_gram2_run0_eq : (box27658_5_gram1_left.bind (run row27658Orientation.signs 1 0x8271)) = box27658_5_gram2_run0 := by decide +kernel

theorem box27658_5_gram2_run : box27658_5_gram1_left.bind (run row27658Orientation.signs 1 0x8271) = box27658_5_gram2_run0 :=
  box27658_5_gram2_run0_eq

def box27658_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram2_run0 0 0 0 7 (65738790323292) false).map Grid.toRows)
def box27658_5_gram2_left : Option (Grid 12) := box27658_5_gram2_leftRows.map Grid.ofRows
theorem box27658_5_gram2_left_eq : splitChild? row27658Orientation.signs box27658_5_gram2_run0 0 0 0 7 (65738790323292) false = box27658_5_gram2_left := by decide +kernel

def box27658_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram2_run0 0 0 0 7 (65738790323292) true).map Grid.toRows)
def box27658_5_gram2_right : Option (Grid 12) := box27658_5_gram2_rightRows.map Grid.ofRows
theorem box27658_5_gram2_right_eq : splitChild? row27658Orientation.signs box27658_5_gram2_run0 0 0 0 7 (65738790323292) true = box27658_5_gram2_right := by decide +kernel

def box27658_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram2_left.bind (run row27658Orientation.signs 7 0x7653321021303210213032707130))).map Grid.toRows)
def box27658_5_gram3_run0 : Option (Grid 12) := box27658_5_gram3_run0Rows.map Grid.ofRows
theorem box27658_5_gram3_run0_eq : (box27658_5_gram2_left.bind (run row27658Orientation.signs 7 0x7653321021303210213032707130)) = box27658_5_gram3_run0 := by decide +kernel

theorem box27658_5_gram3_run : box27658_5_gram2_left.bind (run row27658Orientation.signs 7 0x7653321021303210213032707130) = box27658_5_gram3_run0 :=
  box27658_5_gram3_run0_eq

def box27658_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram3_run0 0 0 1 7 (-138512305581273) false).map Grid.toRows)
def box27658_5_gram3_left : Option (Grid 12) := box27658_5_gram3_leftRows.map Grid.ofRows
theorem box27658_5_gram3_left_eq : splitChild? row27658Orientation.signs box27658_5_gram3_run0 0 0 1 7 (-138512305581273) false = box27658_5_gram3_left := by decide +kernel

def box27658_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram3_run0 0 0 1 7 (-138512305581273) true).map Grid.toRows)
def box27658_5_gram3_right : Option (Grid 12) := box27658_5_gram3_rightRows.map Grid.ofRows
theorem box27658_5_gram3_right_eq : splitChild? row27658Orientation.signs box27658_5_gram3_run0 0 0 1 7 (-138512305581273) true = box27658_5_gram3_right := by decide +kernel

def box27658_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram2_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_5_gram24_run0 : Option (Grid 12) := box27658_5_gram24_run0Rows.map Grid.ofRows
theorem box27658_5_gram24_run0_eq : (box27658_5_gram2_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_5_gram24_run0 := by decide +kernel

theorem box27658_5_gram24_run : box27658_5_gram2_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_5_gram24_run0 :=
  box27658_5_gram24_run0_eq

def box27658_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram24_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
def box27658_5_gram24_left : Option (Grid 12) := box27658_5_gram24_leftRows.map Grid.ofRows
theorem box27658_5_gram24_left_eq : splitChild? row27658Orientation.signs box27658_5_gram24_run0 0 0 0 7 (89116408366095) false = box27658_5_gram24_left := by decide +kernel

def box27658_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram24_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
def box27658_5_gram24_right : Option (Grid 12) := box27658_5_gram24_rightRows.map Grid.ofRows
theorem box27658_5_gram24_right_eq : splitChild? row27658Orientation.signs box27658_5_gram24_run0 0 0 0 7 (89116408366095) true = box27658_5_gram24_right := by decide +kernel

def box27658_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram24_left.bind (run row27658Orientation.signs 1 0x7130))).map Grid.toRows)
def box27658_5_gram25_run0 : Option (Grid 12) := box27658_5_gram25_run0Rows.map Grid.ofRows
theorem box27658_5_gram25_run0_eq : (box27658_5_gram24_left.bind (run row27658Orientation.signs 1 0x7130)) = box27658_5_gram25_run0 := by decide +kernel

theorem box27658_5_gram25_run : box27658_5_gram24_left.bind (run row27658Orientation.signs 1 0x7130) = box27658_5_gram25_run0 :=
  box27658_5_gram25_run0_eq

def box27658_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram25_run0 0 0 1 7 (-122859257110136) false).map Grid.toRows)
def box27658_5_gram25_left : Option (Grid 12) := box27658_5_gram25_leftRows.map Grid.ofRows
theorem box27658_5_gram25_left_eq : splitChild? row27658Orientation.signs box27658_5_gram25_run0 0 0 1 7 (-122859257110136) false = box27658_5_gram25_left := by decide +kernel

def box27658_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram25_run0 0 0 1 7 (-122859257110136) true).map Grid.toRows)
def box27658_5_gram25_right : Option (Grid 12) := box27658_5_gram25_rightRows.map Grid.ofRows
theorem box27658_5_gram25_right_eq : splitChild? row27658Orientation.signs box27658_5_gram25_run0 0 0 1 7 (-122859257110136) true = box27658_5_gram25_right := by decide +kernel

theorem box27658_5_gram57_run : box27658_5_gram1_right.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram1_right :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram1_right

def box27658_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram1_right 0 0 0 7 (65738790323292) false).map Grid.toRows)
def box27658_5_gram57_left : Option (Grid 12) := box27658_5_gram57_leftRows.map Grid.ofRows
theorem box27658_5_gram57_left_eq : splitChild? row27658Orientation.signs box27658_5_gram1_right 0 0 0 7 (65738790323292) false = box27658_5_gram57_left := by decide +kernel

def box27658_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram1_right 0 0 0 7 (65738790323292) true).map Grid.toRows)
def box27658_5_gram57_right : Option (Grid 12) := box27658_5_gram57_rightRows.map Grid.ofRows
theorem box27658_5_gram57_right_eq : splitChild? row27658Orientation.signs box27658_5_gram1_right 0 0 0 7 (65738790323292) true = box27658_5_gram57_right := by decide +kernel

theorem box27658_5_gram59_run : box27658_5_gram57_right.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram57_right :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram57_right

def box27658_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram57_right 0 0 1 7 (-61260152432203) false).map Grid.toRows)
def box27658_5_gram59_left : Option (Grid 12) := box27658_5_gram59_leftRows.map Grid.ofRows
theorem box27658_5_gram59_left_eq : splitChild? row27658Orientation.signs box27658_5_gram57_right 0 0 1 7 (-61260152432203) false = box27658_5_gram59_left := by decide +kernel

def box27658_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram57_right 0 0 1 7 (-61260152432203) true).map Grid.toRows)
def box27658_5_gram59_right : Option (Grid 12) := box27658_5_gram59_rightRows.map Grid.ofRows
theorem box27658_5_gram59_right_eq : splitChild? row27658Orientation.signs box27658_5_gram57_right 0 0 1 7 (-61260152432203) true = box27658_5_gram59_right := by decide +kernel

def box27658_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram59_left.bind (run row27658Orientation.signs 2 0x95405471))).map Grid.toRows)
def box27658_5_gram60_run0 : Option (Grid 12) := box27658_5_gram60_run0Rows.map Grid.ofRows
theorem box27658_5_gram60_run0_eq : (box27658_5_gram59_left.bind (run row27658Orientation.signs 2 0x95405471)) = box27658_5_gram60_run0 := by decide +kernel

theorem box27658_5_gram60_run : box27658_5_gram59_left.bind (run row27658Orientation.signs 2 0x95405471) = box27658_5_gram60_run0 :=
  box27658_5_gram60_run0_eq

def box27658_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram60_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
def box27658_5_gram60_left : Option (Grid 12) := box27658_5_gram60_leftRows.map Grid.ofRows
theorem box27658_5_gram60_left_eq : splitChild? row27658Orientation.signs box27658_5_gram60_run0 0 0 0 7 (89116408366095) false = box27658_5_gram60_left := by decide +kernel

def box27658_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram60_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
def box27658_5_gram60_right : Option (Grid 12) := box27658_5_gram60_rightRows.map Grid.ofRows
theorem box27658_5_gram60_right_eq : splitChild? row27658Orientation.signs box27658_5_gram60_run0 0 0 0 7 (89116408366095) true = box27658_5_gram60_right := by decide +kernel

theorem box27658_5_gram70_run : box27658_5_gram60_right.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram60_right :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram60_right

def box27658_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram60_right 0 0 1 7 (-82398451529462) false).map Grid.toRows)
def box27658_5_gram70_left : Option (Grid 12) := box27658_5_gram70_leftRows.map Grid.ofRows
theorem box27658_5_gram70_left_eq : splitChild? row27658Orientation.signs box27658_5_gram60_right 0 0 1 7 (-82398451529462) false = box27658_5_gram70_left := by decide +kernel

def box27658_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram60_right 0 0 1 7 (-82398451529462) true).map Grid.toRows)
def box27658_5_gram70_right : Option (Grid 12) := box27658_5_gram70_rightRows.map Grid.ofRows
theorem box27658_5_gram70_right_eq : splitChild? row27658Orientation.signs box27658_5_gram60_right 0 0 1 7 (-82398451529462) true = box27658_5_gram70_right := by decide +kernel

theorem box27658_5_gram106_run : box27658_5_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram0_right

def box27658_5_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram0_right 0 0 1 7 (-76875330906065) false).map Grid.toRows)
def box27658_5_gram106_left : Option (Grid 12) := box27658_5_gram106_leftRows.map Grid.ofRows
theorem box27658_5_gram106_left_eq : splitChild? row27658Orientation.signs box27658_5_gram0_right 0 0 1 7 (-76875330906065) false = box27658_5_gram106_left := by decide +kernel

def box27658_5_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram0_right 0 0 1 7 (-76875330906065) true).map Grid.toRows)
def box27658_5_gram106_right : Option (Grid 12) := box27658_5_gram106_rightRows.map Grid.ofRows
theorem box27658_5_gram106_right_eq : splitChild? row27658Orientation.signs box27658_5_gram0_right 0 0 1 7 (-76875330906065) true = box27658_5_gram106_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
