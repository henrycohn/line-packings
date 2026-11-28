module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box11663_13_start : Option (Grid 12) := box11663_13_startRows.map Grid.ofRows
theorem box11663_13_start_eq : (some (angleStart row11663Pattern row11663Cuts (208590549928640, 208959985835573))) = box11663_13_start := by decide +kernel

def box11663_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_start.bind (run row11663Orientation.signs 8 0xa49595a43260b4a984a9b06360324031))).map Grid.toRows)
def box11663_13_gram0_run0 : Option (Grid 12) := box11663_13_gram0_run0Rows.map Grid.ofRows
theorem box11663_13_gram0_run0_eq : (box11663_13_start.bind (run row11663Orientation.signs 8 0xa49595a43260b4a984a9b06360324031)) = box11663_13_gram0_run0 := by decide +kernel

theorem box11663_13_gram0_run : box11663_13_start.bind (run row11663Orientation.signs 8 0xa49595a43260b4a984a9b06360324031) = box11663_13_gram0_run0 :=
  box11663_13_gram0_run0_eq

def box11663_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram0_run0 0 0 0 11 (71047258992863) false).map Grid.toRows)
def box11663_13_gram0_left : Option (Grid 12) := box11663_13_gram0_leftRows.map Grid.ofRows
theorem box11663_13_gram0_left_eq : splitChild? row11663Orientation.signs box11663_13_gram0_run0 0 0 0 11 (71047258992863) false = box11663_13_gram0_left := by decide +kernel

def box11663_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram0_run0 0 0 0 11 (71047258992863) true).map Grid.toRows)
def box11663_13_gram0_right : Option (Grid 12) := box11663_13_gram0_rightRows.map Grid.ofRows
theorem box11663_13_gram0_right_eq : splitChild? row11663Orientation.signs box11663_13_gram0_run0 0 0 0 11 (71047258992863) true = box11663_13_gram0_right := by decide +kernel

theorem box11663_13_gram28_run : box11663_13_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram0_right

def box11663_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram0_right 0 0 3 11 (118321138968950) false).map Grid.toRows)
def box11663_13_gram28_left : Option (Grid 12) := box11663_13_gram28_leftRows.map Grid.ofRows
theorem box11663_13_gram28_left_eq : splitChild? row11663Orientation.signs box11663_13_gram0_right 0 0 3 11 (118321138968950) false = box11663_13_gram28_left := by decide +kernel

def box11663_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram0_right 0 0 3 11 (118321138968950) true).map Grid.toRows)
def box11663_13_gram28_right : Option (Grid 12) := box11663_13_gram28_rightRows.map Grid.ofRows
theorem box11663_13_gram28_right_eq : splitChild? row11663Orientation.signs box11663_13_gram0_right 0 0 3 11 (118321138968950) true = box11663_13_gram28_right := by decide +kernel

theorem box11663_13_gram29_run : box11663_13_gram28_left.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram28_left :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram28_left

def box11663_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram28_left 0 0 8 11 (-115210183657350) false).map Grid.toRows)
def box11663_13_gram29_left : Option (Grid 12) := box11663_13_gram29_leftRows.map Grid.ofRows
theorem box11663_13_gram29_left_eq : splitChild? row11663Orientation.signs box11663_13_gram28_left 0 0 8 11 (-115210183657350) false = box11663_13_gram29_left := by decide +kernel

def box11663_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram28_left 0 0 8 11 (-115210183657350) true).map Grid.toRows)
def box11663_13_gram29_right : Option (Grid 12) := box11663_13_gram29_rightRows.map Grid.ofRows
theorem box11663_13_gram29_right_eq : splitChild? row11663Orientation.signs box11663_13_gram28_left 0 0 8 11 (-115210183657350) true = box11663_13_gram29_right := by decide +kernel

theorem box11663_13_gram51_run : box11663_13_gram29_right.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram29_right :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram29_right

def box11663_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram29_right 0 0 0 11 (140003622414218) false).map Grid.toRows)
def box11663_13_gram51_left : Option (Grid 12) := box11663_13_gram51_leftRows.map Grid.ofRows
theorem box11663_13_gram51_left_eq : splitChild? row11663Orientation.signs box11663_13_gram29_right 0 0 0 11 (140003622414218) false = box11663_13_gram51_left := by decide +kernel

def box11663_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram29_right 0 0 0 11 (140003622414218) true).map Grid.toRows)
def box11663_13_gram51_right : Option (Grid 12) := box11663_13_gram51_rightRows.map Grid.ofRows
theorem box11663_13_gram51_right_eq : splitChild? row11663Orientation.signs box11663_13_gram29_right 0 0 0 11 (140003622414218) true = box11663_13_gram51_right := by decide +kernel

theorem box11663_13_gram52_run : box11663_13_gram51_left.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram51_left :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram51_left

def box11663_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram51_left 0 0 3 11 (73001715535639) false).map Grid.toRows)
def box11663_13_gram52_left : Option (Grid 12) := box11663_13_gram52_leftRows.map Grid.ofRows
theorem box11663_13_gram52_left_eq : splitChild? row11663Orientation.signs box11663_13_gram51_left 0 0 3 11 (73001715535639) false = box11663_13_gram52_left := by decide +kernel

def box11663_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram51_left 0 0 3 11 (73001715535639) true).map Grid.toRows)
def box11663_13_gram52_right : Option (Grid 12) := box11663_13_gram52_rightRows.map Grid.ofRows
theorem box11663_13_gram52_right_eq : splitChild? row11663Orientation.signs box11663_13_gram51_left 0 0 3 11 (73001715535639) true = box11663_13_gram52_right := by decide +kernel

theorem box11663_13_gram72_run : box11663_13_gram52_right.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram52_right :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram52_right

def box11663_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram52_right 0 0 8 11 (-71446237879839) false).map Grid.toRows)
def box11663_13_gram72_left : Option (Grid 12) := box11663_13_gram72_leftRows.map Grid.ofRows
theorem box11663_13_gram72_left_eq : splitChild? row11663Orientation.signs box11663_13_gram52_right 0 0 8 11 (-71446237879839) false = box11663_13_gram72_left := by decide +kernel

def box11663_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram52_right 0 0 8 11 (-71446237879839) true).map Grid.toRows)
def box11663_13_gram72_right : Option (Grid 12) := box11663_13_gram72_rightRows.map Grid.ofRows
theorem box11663_13_gram72_right_eq : splitChild? row11663Orientation.signs box11663_13_gram52_right 0 0 8 11 (-71446237879839) true = box11663_13_gram72_right := by decide +kernel

def box11663_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram72_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
def box11663_13_gram73_run0 : Option (Grid 12) := box11663_13_gram73_run0Rows.map Grid.ofRows
theorem box11663_13_gram73_run0_eq : (box11663_13_gram72_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_13_gram73_run0 := by decide +kernel

theorem box11663_13_gram73_run : box11663_13_gram72_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_13_gram73_run0 :=
  box11663_13_gram73_run0_eq

def box11663_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram73_run0 0 0 0 11 (105525440703540) false).map Grid.toRows)
def box11663_13_gram73_left : Option (Grid 12) := box11663_13_gram73_leftRows.map Grid.ofRows
theorem box11663_13_gram73_left_eq : splitChild? row11663Orientation.signs box11663_13_gram73_run0 0 0 0 11 (105525440703540) false = box11663_13_gram73_left := by decide +kernel

def box11663_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram73_run0 0 0 0 11 (105525440703540) true).map Grid.toRows)
def box11663_13_gram73_right : Option (Grid 12) := box11663_13_gram73_rightRows.map Grid.ofRows
theorem box11663_13_gram73_right_eq : splitChild? row11663Orientation.signs box11663_13_gram73_run0 0 0 0 11 (105525440703540) true = box11663_13_gram73_right := by decide +kernel

def box11663_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram73_right.bind (run row11663Orientation.signs 3 0x90b6603232b0))).map Grid.toRows)
def box11663_13_gram85_run0 : Option (Grid 12) := box11663_13_gram85_run0Rows.map Grid.ofRows
theorem box11663_13_gram85_run0_eq : (box11663_13_gram73_right.bind (run row11663Orientation.signs 3 0x90b6603232b0)) = box11663_13_gram85_run0 := by decide +kernel

theorem box11663_13_gram85_run : box11663_13_gram73_right.bind (run row11663Orientation.signs 3 0x90b6603232b0) = box11663_13_gram85_run0 :=
  box11663_13_gram85_run0_eq

def box11663_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram85_run0 0 0 3 11 (95661427252294) false).map Grid.toRows)
def box11663_13_gram85_left : Option (Grid 12) := box11663_13_gram85_leftRows.map Grid.ofRows
theorem box11663_13_gram85_left_eq : splitChild? row11663Orientation.signs box11663_13_gram85_run0 0 0 3 11 (95661427252294) false = box11663_13_gram85_left := by decide +kernel

def box11663_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram85_run0 0 0 3 11 (95661427252294) true).map Grid.toRows)
def box11663_13_gram85_right : Option (Grid 12) := box11663_13_gram85_rightRows.map Grid.ofRows
theorem box11663_13_gram85_right_eq : splitChild? row11663Orientation.signs box11663_13_gram85_run0 0 0 3 11 (95661427252294) true = box11663_13_gram85_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
