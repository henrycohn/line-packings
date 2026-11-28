module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box11663_12_start : Option (Grid 12) := box11663_12_startRows.map Grid.ofRows
theorem box11663_12_start_eq : (some (angleStart row11663Pattern row11663Cuts (208221114021707, 208590549928640))) = box11663_12_start := by decide +kernel

def box11663_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_start.bind (run row11663Orientation.signs 10 0xa49595a4b4a984a974a9a495b063603240313260))).map Grid.toRows)
def box11663_12_gram0_run0 : Option (Grid 12) := box11663_12_gram0_run0Rows.map Grid.ofRows
theorem box11663_12_gram0_run0_eq : (box11663_12_start.bind (run row11663Orientation.signs 10 0xa49595a4b4a984a974a9a495b063603240313260)) = box11663_12_gram0_run0 := by decide +kernel

theorem box11663_12_gram0_run : box11663_12_start.bind (run row11663Orientation.signs 10 0xa49595a4b4a984a974a9a495b063603240313260) = box11663_12_gram0_run0 :=
  box11663_12_gram0_run0_eq

def box11663_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram0_run0 0 0 0 11 (69002299237205) false).map Grid.toRows)
def box11663_12_gram0_left : Option (Grid 12) := box11663_12_gram0_leftRows.map Grid.ofRows
theorem box11663_12_gram0_left_eq : splitChild? row11663Orientation.signs box11663_12_gram0_run0 0 0 0 11 (69002299237205) false = box11663_12_gram0_left := by decide +kernel

def box11663_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram0_run0 0 0 0 11 (69002299237205) true).map Grid.toRows)
def box11663_12_gram0_right : Option (Grid 12) := box11663_12_gram0_rightRows.map Grid.ofRows
theorem box11663_12_gram0_right_eq : splitChild? row11663Orientation.signs box11663_12_gram0_run0 0 0 0 11 (69002299237205) true = box11663_12_gram0_right := by decide +kernel

theorem box11663_12_gram28_run : box11663_12_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram0_right

def box11663_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram0_right 0 0 3 11 (117589355706549) false).map Grid.toRows)
def box11663_12_gram28_left : Option (Grid 12) := box11663_12_gram28_leftRows.map Grid.ofRows
theorem box11663_12_gram28_left_eq : splitChild? row11663Orientation.signs box11663_12_gram0_right 0 0 3 11 (117589355706549) false = box11663_12_gram28_left := by decide +kernel

def box11663_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram0_right 0 0 3 11 (117589355706549) true).map Grid.toRows)
def box11663_12_gram28_right : Option (Grid 12) := box11663_12_gram28_rightRows.map Grid.ofRows
theorem box11663_12_gram28_right_eq : splitChild? row11663Orientation.signs box11663_12_gram0_right 0 0 3 11 (117589355706549) true = box11663_12_gram28_right := by decide +kernel

theorem box11663_12_gram29_run : box11663_12_gram28_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram28_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram28_left

def box11663_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram28_left 0 0 8 11 (-115134239152676) false).map Grid.toRows)
def box11663_12_gram29_left : Option (Grid 12) := box11663_12_gram29_leftRows.map Grid.ofRows
theorem box11663_12_gram29_left_eq : splitChild? row11663Orientation.signs box11663_12_gram28_left 0 0 8 11 (-115134239152676) false = box11663_12_gram29_left := by decide +kernel

def box11663_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram28_left 0 0 8 11 (-115134239152676) true).map Grid.toRows)
def box11663_12_gram29_right : Option (Grid 12) := box11663_12_gram29_rightRows.map Grid.ofRows
theorem box11663_12_gram29_right_eq : splitChild? row11663Orientation.signs box11663_12_gram28_left 0 0 8 11 (-115134239152676) true = box11663_12_gram29_right := by decide +kernel

theorem box11663_12_gram53_run : box11663_12_gram29_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram29_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram29_right

def box11663_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram29_right 0 0 0 11 (138796424582922) false).map Grid.toRows)
def box11663_12_gram53_left : Option (Grid 12) := box11663_12_gram53_leftRows.map Grid.ofRows
theorem box11663_12_gram53_left_eq : splitChild? row11663Orientation.signs box11663_12_gram29_right 0 0 0 11 (138796424582922) false = box11663_12_gram53_left := by decide +kernel

def box11663_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram29_right 0 0 0 11 (138796424582922) true).map Grid.toRows)
def box11663_12_gram53_right : Option (Grid 12) := box11663_12_gram53_rightRows.map Grid.ofRows
theorem box11663_12_gram53_right_eq : splitChild? row11663Orientation.signs box11663_12_gram29_right 0 0 0 11 (138796424582922) true = box11663_12_gram53_right := by decide +kernel

theorem box11663_12_gram54_run : box11663_12_gram53_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram53_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram53_left

def box11663_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram53_left 0 0 3 11 (72088758595503) false).map Grid.toRows)
def box11663_12_gram54_left : Option (Grid 12) := box11663_12_gram54_leftRows.map Grid.ofRows
theorem box11663_12_gram54_left_eq : splitChild? row11663Orientation.signs box11663_12_gram53_left 0 0 3 11 (72088758595503) false = box11663_12_gram54_left := by decide +kernel

def box11663_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram53_left 0 0 3 11 (72088758595503) true).map Grid.toRows)
def box11663_12_gram54_right : Option (Grid 12) := box11663_12_gram54_rightRows.map Grid.ofRows
theorem box11663_12_gram54_right_eq : splitChild? row11663Orientation.signs box11663_12_gram53_left 0 0 3 11 (72088758595503) true = box11663_12_gram54_right := by decide +kernel

theorem box11663_12_gram70_run : box11663_12_gram54_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram54_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram54_right

def box11663_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram54_right 0 0 8 11 (-70861200318567) false).map Grid.toRows)
def box11663_12_gram70_left : Option (Grid 12) := box11663_12_gram70_leftRows.map Grid.ofRows
theorem box11663_12_gram70_left_eq : splitChild? row11663Orientation.signs box11663_12_gram54_right 0 0 8 11 (-70861200318567) false = box11663_12_gram70_left := by decide +kernel

def box11663_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram54_right 0 0 8 11 (-70861200318567) true).map Grid.toRows)
def box11663_12_gram70_right : Option (Grid 12) := box11663_12_gram70_rightRows.map Grid.ofRows
theorem box11663_12_gram70_right_eq : splitChild? row11663Orientation.signs box11663_12_gram54_right 0 0 8 11 (-70861200318567) true = box11663_12_gram70_right := by decide +kernel

def box11663_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram70_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
def box11663_12_gram71_run0 : Option (Grid 12) := box11663_12_gram71_run0Rows.map Grid.ofRows
theorem box11663_12_gram71_run0_eq : (box11663_12_gram70_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_12_gram71_run0 := by decide +kernel

theorem box11663_12_gram71_run : box11663_12_gram70_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_12_gram71_run0 :=
  box11663_12_gram71_run0_eq

def box11663_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram71_run0 0 0 0 11 (103899361910063) false).map Grid.toRows)
def box11663_12_gram71_left : Option (Grid 12) := box11663_12_gram71_leftRows.map Grid.ofRows
theorem box11663_12_gram71_left_eq : splitChild? row11663Orientation.signs box11663_12_gram71_run0 0 0 0 11 (103899361910063) false = box11663_12_gram71_left := by decide +kernel

def box11663_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram71_run0 0 0 0 11 (103899361910063) true).map Grid.toRows)
def box11663_12_gram71_right : Option (Grid 12) := box11663_12_gram71_rightRows.map Grid.ofRows
theorem box11663_12_gram71_right_eq : splitChild? row11663Orientation.signs box11663_12_gram71_run0 0 0 0 11 (103899361910063) true = box11663_12_gram71_right := by decide +kernel

def box11663_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram71_right.bind (run row11663Orientation.signs 3 0x90b6603232b0))).map Grid.toRows)
def box11663_12_gram83_run0 : Option (Grid 12) := box11663_12_gram83_run0Rows.map Grid.ofRows
theorem box11663_12_gram83_run0_eq : (box11663_12_gram71_right.bind (run row11663Orientation.signs 3 0x90b6603232b0)) = box11663_12_gram83_run0 := by decide +kernel

theorem box11663_12_gram83_run : box11663_12_gram71_right.bind (run row11663Orientation.signs 3 0x90b6603232b0) = box11663_12_gram83_run0 :=
  box11663_12_gram83_run0_eq

def box11663_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram83_run0 0 0 3 11 (94839057151026) false).map Grid.toRows)
def box11663_12_gram83_left : Option (Grid 12) := box11663_12_gram83_leftRows.map Grid.ofRows
theorem box11663_12_gram83_left_eq : splitChild? row11663Orientation.signs box11663_12_gram83_run0 0 0 3 11 (94839057151026) false = box11663_12_gram83_left := by decide +kernel

def box11663_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram83_run0 0 0 3 11 (94839057151026) true).map Grid.toRows)
def box11663_12_gram83_right : Option (Grid 12) := box11663_12_gram83_rightRows.map Grid.ofRows
theorem box11663_12_gram83_right_eq : splitChild? row11663Orientation.signs box11663_12_gram83_run0 0 0 3 11 (94839057151026) true = box11663_12_gram83_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
