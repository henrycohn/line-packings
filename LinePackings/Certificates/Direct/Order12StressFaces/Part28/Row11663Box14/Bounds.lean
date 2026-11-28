module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box11663_14_start : Option (Grid 12) := box11663_14_startRows.map Grid.ofRows
theorem box11663_14_start_eq : (some (angleStart row11663Pattern row11663Cuts (208959985835573, 209329421742506))) = box11663_14_start := by decide +kernel

def box11663_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_start.bind (run row11663Orientation.signs 12 0xa49595a460323260b5a9b4a984a9a495b063603240313260))).map Grid.toRows)
def box11663_14_gram0_run0 : Option (Grid 12) := box11663_14_gram0_run0Rows.map Grid.ofRows
theorem box11663_14_gram0_run0_eq : (box11663_14_start.bind (run row11663Orientation.signs 12 0xa49595a460323260b5a9b4a984a9a495b063603240313260)) = box11663_14_gram0_run0 := by decide +kernel

theorem box11663_14_gram0_run : box11663_14_start.bind (run row11663Orientation.signs 12 0xa49595a460323260b5a9b4a984a9a495b063603240313260) = box11663_14_gram0_run0 :=
  box11663_14_gram0_run0_eq

def box11663_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram0_run0 0 0 0 11 (73124469683986) false).map Grid.toRows)
def box11663_14_gram0_left : Option (Grid 12) := box11663_14_gram0_leftRows.map Grid.ofRows
theorem box11663_14_gram0_left_eq : splitChild? row11663Orientation.signs box11663_14_gram0_run0 0 0 0 11 (73124469683986) false = box11663_14_gram0_left := by decide +kernel

def box11663_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram0_run0 0 0 0 11 (73124469683986) true).map Grid.toRows)
def box11663_14_gram0_right : Option (Grid 12) := box11663_14_gram0_rightRows.map Grid.ofRows
theorem box11663_14_gram0_right_eq : splitChild? row11663Orientation.signs box11663_14_gram0_run0 0 0 0 11 (73124469683986) true = box11663_14_gram0_right := by decide +kernel

theorem box11663_14_gram28_run : box11663_14_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram0_right

def box11663_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram0_right 0 0 3 11 (119053892000608) false).map Grid.toRows)
def box11663_14_gram28_left : Option (Grid 12) := box11663_14_gram28_leftRows.map Grid.ofRows
theorem box11663_14_gram28_left_eq : splitChild? row11663Orientation.signs box11663_14_gram0_right 0 0 3 11 (119053892000608) false = box11663_14_gram28_left := by decide +kernel

def box11663_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram0_right 0 0 3 11 (119053892000608) true).map Grid.toRows)
def box11663_14_gram28_right : Option (Grid 12) := box11663_14_gram28_rightRows.map Grid.ofRows
theorem box11663_14_gram28_right_eq : splitChild? row11663Orientation.signs box11663_14_gram0_right 0 0 3 11 (119053892000608) true = box11663_14_gram28_right := by decide +kernel

theorem box11663_14_gram29_run : box11663_14_gram28_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram28_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram28_left

def box11663_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram28_left 0 0 8 11 (-115280204358798) false).map Grid.toRows)
def box11663_14_gram29_left : Option (Grid 12) := box11663_14_gram29_leftRows.map Grid.ofRows
theorem box11663_14_gram29_left_eq : splitChild? row11663Orientation.signs box11663_14_gram28_left 0 0 8 11 (-115280204358798) false = box11663_14_gram29_left := by decide +kernel

def box11663_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram28_left 0 0 8 11 (-115280204358798) true).map Grid.toRows)
def box11663_14_gram29_right : Option (Grid 12) := box11663_14_gram29_rightRows.map Grid.ofRows
theorem box11663_14_gram29_right_eq : splitChild? row11663Orientation.signs box11663_14_gram28_left 0 0 8 11 (-115280204358798) true = box11663_14_gram29_right := by decide +kernel

theorem box11663_14_gram55_run : box11663_14_gram29_right.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram29_right :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram29_right

def box11663_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram29_right 0 0 0 11 (141226945713246) false).map Grid.toRows)
def box11663_14_gram55_left : Option (Grid 12) := box11663_14_gram55_leftRows.map Grid.ofRows
theorem box11663_14_gram55_left_eq : splitChild? row11663Orientation.signs box11663_14_gram29_right 0 0 0 11 (141226945713246) false = box11663_14_gram55_left := by decide +kernel

def box11663_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram29_right 0 0 0 11 (141226945713246) true).map Grid.toRows)
def box11663_14_gram55_right : Option (Grid 12) := box11663_14_gram55_rightRows.map Grid.ofRows
theorem box11663_14_gram55_right_eq : splitChild? row11663Orientation.signs box11663_14_gram29_right 0 0 0 11 (141226945713246) true = box11663_14_gram55_right := by decide +kernel

theorem box11663_14_gram56_run : box11663_14_gram55_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram55_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram55_left

def box11663_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram55_left 0 0 3 11 (73916127129659) false).map Grid.toRows)
def box11663_14_gram56_left : Option (Grid 12) := box11663_14_gram56_leftRows.map Grid.ofRows
theorem box11663_14_gram56_left_eq : splitChild? row11663Orientation.signs box11663_14_gram55_left 0 0 3 11 (73916127129659) false = box11663_14_gram56_left := by decide +kernel

def box11663_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram55_left 0 0 3 11 (73916127129659) true).map Grid.toRows)
def box11663_14_gram56_right : Option (Grid 12) := box11663_14_gram56_rightRows.map Grid.ofRows
theorem box11663_14_gram56_right_eq : splitChild? row11663Orientation.signs box11663_14_gram55_left 0 0 3 11 (73916127129659) true = box11663_14_gram56_right := by decide +kernel

theorem box11663_14_gram82_run : box11663_14_gram56_right.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram56_right :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram56_right

def box11663_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram56_right 0 0 8 11 (-72029283308754) false).map Grid.toRows)
def box11663_14_gram82_left : Option (Grid 12) := box11663_14_gram82_leftRows.map Grid.ofRows
theorem box11663_14_gram82_left_eq : splitChild? row11663Orientation.signs box11663_14_gram56_right 0 0 8 11 (-72029283308754) false = box11663_14_gram82_left := by decide +kernel

def box11663_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram56_right 0 0 8 11 (-72029283308754) true).map Grid.toRows)
def box11663_14_gram82_right : Option (Grid 12) := box11663_14_gram82_rightRows.map Grid.ofRows
theorem box11663_14_gram82_right_eq : splitChild? row11663Orientation.signs box11663_14_gram56_right 0 0 8 11 (-72029283308754) true = box11663_14_gram82_right := by decide +kernel

def box11663_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram82_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
def box11663_14_gram83_run0 : Option (Grid 12) := box11663_14_gram83_run0Rows.map Grid.ofRows
theorem box11663_14_gram83_run0_eq : (box11663_14_gram82_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_14_gram83_run0 := by decide +kernel

theorem box11663_14_gram83_run : box11663_14_gram82_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_14_gram83_run0 :=
  box11663_14_gram83_run0_eq

def box11663_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram83_run0 0 0 0 11 (107175707698616) false).map Grid.toRows)
def box11663_14_gram83_left : Option (Grid 12) := box11663_14_gram83_leftRows.map Grid.ofRows
theorem box11663_14_gram83_left_eq : splitChild? row11663Orientation.signs box11663_14_gram83_run0 0 0 0 11 (107175707698616) false = box11663_14_gram83_left := by decide +kernel

def box11663_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram83_run0 0 0 0 11 (107175707698616) true).map Grid.toRows)
def box11663_14_gram83_right : Option (Grid 12) := box11663_14_gram83_rightRows.map Grid.ofRows
theorem box11663_14_gram83_right_eq : splitChild? row11663Orientation.signs box11663_14_gram83_run0 0 0 0 11 (107175707698616) true = box11663_14_gram83_right := by decide +kernel

def box11663_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram83_right.bind (run row11663Orientation.signs 3 0x90b6603232b0))).map Grid.toRows)
def box11663_14_gram95_run0 : Option (Grid 12) := box11663_14_gram95_run0Rows.map Grid.ofRows
theorem box11663_14_gram95_run0_eq : (box11663_14_gram83_right.bind (run row11663Orientation.signs 3 0x90b6603232b0)) = box11663_14_gram95_run0 := by decide +kernel

theorem box11663_14_gram95_run : box11663_14_gram83_right.bind (run row11663Orientation.signs 3 0x90b6603232b0) = box11663_14_gram95_run0 :=
  box11663_14_gram95_run0_eq

def box11663_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram95_run0 0 0 3 11 (96485009565133) false).map Grid.toRows)
def box11663_14_gram95_left : Option (Grid 12) := box11663_14_gram95_leftRows.map Grid.ofRows
theorem box11663_14_gram95_left_eq : splitChild? row11663Orientation.signs box11663_14_gram95_run0 0 0 3 11 (96485009565133) false = box11663_14_gram95_left := by decide +kernel

def box11663_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram95_run0 0 0 3 11 (96485009565133) true).map Grid.toRows)
def box11663_14_gram95_right : Option (Grid 12) := box11663_14_gram95_rightRows.map Grid.ofRows
theorem box11663_14_gram95_right_eq : splitChild? row11663Orientation.signs box11663_14_gram95_run0 0 0 3 11 (96485009565133) true = box11663_14_gram95_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
