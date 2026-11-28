module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box11663_9_start : Option (Grid 12) := box11663_9_startRows.map Grid.ofRows
theorem box11663_9_start_eq : (some (angleStart row11663Pattern row11663Cuts (207112806300908, 207482242207841))) = box11663_9_start := by decide +kernel

def box11663_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_start.bind (run row11663Orientation.signs 11 0x3260b4a984a9a49595a47263b0637063603290414031))).map Grid.toRows)
def box11663_9_gram0_run0 : Option (Grid 12) := box11663_9_gram0_run0Rows.map Grid.ofRows
theorem box11663_9_gram0_run0_eq : (box11663_9_start.bind (run row11663Orientation.signs 11 0x3260b4a984a9a49595a47263b0637063603290414031)) = box11663_9_gram0_run0 := by decide +kernel

theorem box11663_9_gram0_run : box11663_9_start.bind (run row11663Orientation.signs 11 0x3260b4a984a9a49595a47263b0637063603290414031) = box11663_9_gram0_run0 :=
  box11663_9_gram0_run0_eq

def box11663_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram0_run0 0 0 0 11 (63055486524495) false).map Grid.toRows)
def box11663_9_gram0_left : Option (Grid 12) := box11663_9_gram0_leftRows.map Grid.ofRows
theorem box11663_9_gram0_left_eq : splitChild? row11663Orientation.signs box11663_9_gram0_run0 0 0 0 11 (63055486524495) false = box11663_9_gram0_left := by decide +kernel

def box11663_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram0_run0 0 0 0 11 (63055486524495) true).map Grid.toRows)
def box11663_9_gram0_right : Option (Grid 12) := box11663_9_gram0_rightRows.map Grid.ofRows
theorem box11663_9_gram0_right_eq : splitChild? row11663Orientation.signs box11663_9_gram0_run0 0 0 0 11 (63055486524495) true = box11663_9_gram0_right := by decide +kernel

theorem box11663_9_gram28_run : box11663_9_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram0_right

def box11663_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram0_right 0 0 3 11 (115399824534877) false).map Grid.toRows)
def box11663_9_gram28_left : Option (Grid 12) := box11663_9_gram28_leftRows.map Grid.ofRows
theorem box11663_9_gram28_left_eq : splitChild? row11663Orientation.signs box11663_9_gram0_right 0 0 3 11 (115399824534877) false = box11663_9_gram28_left := by decide +kernel

def box11663_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram0_right 0 0 3 11 (115399824534877) true).map Grid.toRows)
def box11663_9_gram28_right : Option (Grid 12) := box11663_9_gram28_rightRows.map Grid.ofRows
theorem box11663_9_gram28_right_eq : splitChild? row11663Orientation.signs box11663_9_gram0_right 0 0 3 11 (115399824534877) true = box11663_9_gram28_right := by decide +kernel

theorem box11663_9_gram29_run : box11663_9_gram28_left.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram28_left :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram28_left

def box11663_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram28_left 0 0 8 11 (-114872357371954) false).map Grid.toRows)
def box11663_9_gram29_left : Option (Grid 12) := box11663_9_gram29_leftRows.map Grid.ofRows
theorem box11663_9_gram29_left_eq : splitChild? row11663Orientation.signs box11663_9_gram28_left 0 0 8 11 (-114872357371954) false = box11663_9_gram29_left := by decide +kernel

def box11663_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram28_left 0 0 8 11 (-114872357371954) true).map Grid.toRows)
def box11663_9_gram29_right : Option (Grid 12) := box11663_9_gram29_rightRows.map Grid.ofRows
theorem box11663_9_gram29_right_eq : splitChild? row11663Orientation.signs box11663_9_gram28_left 0 0 8 11 (-114872357371954) true = box11663_9_gram29_right := by decide +kernel

theorem box11663_9_gram47_run : box11663_9_gram29_right.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram29_right :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram29_right

def box11663_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram29_right 0 0 0 11 (135268864366168) false).map Grid.toRows)
def box11663_9_gram47_left : Option (Grid 12) := box11663_9_gram47_leftRows.map Grid.ofRows
theorem box11663_9_gram47_left_eq : splitChild? row11663Orientation.signs box11663_9_gram29_right 0 0 0 11 (135268864366168) false = box11663_9_gram47_left := by decide +kernel

def box11663_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram29_right 0 0 0 11 (135268864366168) true).map Grid.toRows)
def box11663_9_gram47_right : Option (Grid 12) := box11663_9_gram47_rightRows.map Grid.ofRows
theorem box11663_9_gram47_right_eq : splitChild? row11663Orientation.signs box11663_9_gram29_right 0 0 0 11 (135268864366168) true = box11663_9_gram47_right := by decide +kernel

theorem box11663_9_gram48_run : box11663_9_gram47_left.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram47_left :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram47_left

def box11663_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram47_left 0 0 3 11 (69358615698395) false).map Grid.toRows)
def box11663_9_gram48_left : Option (Grid 12) := box11663_9_gram48_leftRows.map Grid.ofRows
theorem box11663_9_gram48_left_eq : splitChild? row11663Orientation.signs box11663_9_gram47_left 0 0 3 11 (69358615698395) false = box11663_9_gram48_left := by decide +kernel

def box11663_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram47_left 0 0 3 11 (69358615698395) true).map Grid.toRows)
def box11663_9_gram48_right : Option (Grid 12) := box11663_9_gram48_rightRows.map Grid.ofRows
theorem box11663_9_gram48_right_eq : splitChild? row11663Orientation.signs box11663_9_gram47_left 0 0 3 11 (69358615698395) true = box11663_9_gram48_right := by decide +kernel

theorem box11663_9_gram64_run : box11663_9_gram48_right.bind (run row11663Orientation.signs 0 0x0) = box11663_9_gram48_right :=
  run_from_zero row11663Orientation.signs 0 box11663_9_gram48_right

def box11663_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram48_right 0 0 8 11 (-69094882116934) false).map Grid.toRows)
def box11663_9_gram64_left : Option (Grid 12) := box11663_9_gram64_leftRows.map Grid.ofRows
theorem box11663_9_gram64_left_eq : splitChild? row11663Orientation.signs box11663_9_gram48_right 0 0 8 11 (-69094882116934) false = box11663_9_gram64_left := by decide +kernel

def box11663_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram48_right 0 0 8 11 (-69094882116934) true).map Grid.toRows)
def box11663_9_gram64_right : Option (Grid 12) := box11663_9_gram64_rightRows.map Grid.ofRows
theorem box11663_9_gram64_right_eq : splitChild? row11663Orientation.signs box11663_9_gram48_right 0 0 8 11 (-69094882116934) true = box11663_9_gram64_right := by decide +kernel

def box11663_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram64_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
def box11663_9_gram65_run0 : Option (Grid 12) := box11663_9_gram65_run0Rows.map Grid.ofRows
theorem box11663_9_gram65_run0_eq : (box11663_9_gram64_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_9_gram65_run0 := by decide +kernel

theorem box11663_9_gram65_run : box11663_9_gram64_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_9_gram65_run0 :=
  box11663_9_gram65_run0_eq

def box11663_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram65_run0 0 0 0 11 (99162175445331) false).map Grid.toRows)
def box11663_9_gram65_left : Option (Grid 12) := box11663_9_gram65_leftRows.map Grid.ofRows
theorem box11663_9_gram65_left_eq : splitChild? row11663Orientation.signs box11663_9_gram65_run0 0 0 0 11 (99162175445331) false = box11663_9_gram65_left := by decide +kernel

def box11663_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram65_run0 0 0 0 11 (99162175445331) true).map Grid.toRows)
def box11663_9_gram65_right : Option (Grid 12) := box11663_9_gram65_rightRows.map Grid.ofRows
theorem box11663_9_gram65_right_eq : splitChild? row11663Orientation.signs box11663_9_gram65_run0 0 0 0 11 (99162175445331) true = box11663_9_gram65_right := by decide +kernel

def box11663_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_9_gram65_right.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
def box11663_9_gram75_run0 : Option (Grid 12) := box11663_9_gram75_run0Rows.map Grid.ofRows
theorem box11663_9_gram75_run0_eq : (box11663_9_gram65_right.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_9_gram75_run0 := by decide +kernel

theorem box11663_9_gram75_run : box11663_9_gram65_right.bind (run row11663Orientation.signs 1 0x90b6) = box11663_9_gram75_run0 :=
  box11663_9_gram75_run0_eq

def box11663_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram75_run0 0 0 3 11 (92379220116636) false).map Grid.toRows)
def box11663_9_gram75_left : Option (Grid 12) := box11663_9_gram75_leftRows.map Grid.ofRows
theorem box11663_9_gram75_left_eq : splitChild? row11663Orientation.signs box11663_9_gram75_run0 0 0 3 11 (92379220116636) false = box11663_9_gram75_left := by decide +kernel

def box11663_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_9_gram75_run0 0 0 3 11 (92379220116636) true).map Grid.toRows)
def box11663_9_gram75_right : Option (Grid 12) := box11663_9_gram75_rightRows.map Grid.ofRows
theorem box11663_9_gram75_right_eq : splitChild? row11663Orientation.signs box11663_9_gram75_run0 0 0 3 11 (92379220116636) true = box11663_9_gram75_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
