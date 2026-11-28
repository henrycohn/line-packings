module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19921_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box19921_14_start : Option (Grid 12) := box19921_14_startRows.map Grid.ofRows
theorem box19921_14_start_eq : (some (angleStart row19921Pattern row19921Cuts (208959985835573, 209329421742506))) = box19921_14_start := by decide +kernel

def box19921_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_start.bind (run row19921Orientation.signs 17 0xb3a7a3b7b3a7b265435142517051502121303210b3a8215365b25471437121303210))).map Grid.toRows)
def box19921_14_gram0_run0 : Option (Grid 12) := box19921_14_gram0_run0Rows.map Grid.ofRows
theorem box19921_14_gram0_run0_eq : (box19921_14_start.bind (run row19921Orientation.signs 17 0xb3a7a3b7b3a7b265435142517051502121303210b3a8215365b25471437121303210)) = box19921_14_gram0_run0 := by decide +kernel

theorem box19921_14_gram0_run : box19921_14_start.bind (run row19921Orientation.signs 17 0xb3a7a3b7b3a7b265435142517051502121303210b3a8215365b25471437121303210) = box19921_14_gram0_run0 :=
  box19921_14_gram0_run0_eq

def box19921_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram0_run0 0 0 1 11 (115280204358797) false).map Grid.toRows)
def box19921_14_gram0_left : Option (Grid 12) := box19921_14_gram0_leftRows.map Grid.ofRows
theorem box19921_14_gram0_left_eq : splitChild? row19921Orientation.signs box19921_14_gram0_run0 0 0 1 11 (115280204358797) false = box19921_14_gram0_left := by decide +kernel

def box19921_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram0_run0 0 0 1 11 (115280204358797) true).map Grid.toRows)
def box19921_14_gram0_right : Option (Grid 12) := box19921_14_gram0_rightRows.map Grid.ofRows
theorem box19921_14_gram0_right_eq : splitChild? row19921Orientation.signs box19921_14_gram0_run0 0 0 1 11 (115280204358797) true = box19921_14_gram0_right := by decide +kernel

def box19921_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram0_left.bind (run row19921Orientation.signs 11 0x50212130321021533210615221303210215332102153))).map Grid.toRows)
def box19921_14_gram1_run0 : Option (Grid 12) := box19921_14_gram1_run0Rows.map Grid.ofRows
theorem box19921_14_gram1_run0_eq : (box19921_14_gram0_left.bind (run row19921Orientation.signs 11 0x50212130321021533210615221303210215332102153)) = box19921_14_gram1_run0 := by decide +kernel

theorem box19921_14_gram1_run : box19921_14_gram0_left.bind (run row19921Orientation.signs 11 0x50212130321021533210615221303210215332102153) = box19921_14_gram1_run0 :=
  box19921_14_gram1_run0_eq

def box19921_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram1_run0 0 0 1 11 (72029283308753) false).map Grid.toRows)
def box19921_14_gram1_left : Option (Grid 12) := box19921_14_gram1_leftRows.map Grid.ofRows
theorem box19921_14_gram1_left_eq : splitChild? row19921Orientation.signs box19921_14_gram1_run0 0 0 1 11 (72029283308753) false = box19921_14_gram1_left := by decide +kernel

def box19921_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram1_run0 0 0 1 11 (72029283308753) true).map Grid.toRows)
def box19921_14_gram1_right : Option (Grid 12) := box19921_14_gram1_rightRows.map Grid.ofRows
theorem box19921_14_gram1_right_eq : splitChild? row19921Orientation.signs box19921_14_gram1_run0 0 0 1 11 (72029283308753) true = box19921_14_gram1_right := by decide +kernel

theorem box19921_14_gram3_run : box19921_14_gram1_right.bind (run row19921Orientation.signs 0 0x0) = box19921_14_gram1_right :=
  run_from_zero row19921Orientation.signs 0 box19921_14_gram1_right

def box19921_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram1_right 0 0 3 11 (-88572228130114) false).map Grid.toRows)
def box19921_14_gram3_left : Option (Grid 12) := box19921_14_gram3_leftRows.map Grid.ofRows
theorem box19921_14_gram3_left_eq : splitChild? row19921Orientation.signs box19921_14_gram1_right 0 0 3 11 (-88572228130114) false = box19921_14_gram3_left := by decide +kernel

def box19921_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram1_right 0 0 3 11 (-88572228130114) true).map Grid.toRows)
def box19921_14_gram3_right : Option (Grid 12) := box19921_14_gram3_rightRows.map Grid.ofRows
theorem box19921_14_gram3_right_eq : splitChild? row19921Orientation.signs box19921_14_gram1_right 0 0 3 11 (-88572228130114) true = box19921_14_gram3_right := by decide +kernel

def box19921_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram3_left.bind (run row19921Orientation.signs 11 0x87b3a5b3b3a7b073a3b7b3a7a532a3b7b3a772a3a3b7))).map Grid.toRows)
def box19921_14_gram4_run0 : Option (Grid 12) := box19921_14_gram4_run0Rows.map Grid.ofRows
theorem box19921_14_gram4_run0_eq : (box19921_14_gram3_left.bind (run row19921Orientation.signs 11 0x87b3a5b3b3a7b073a3b7b3a7a532a3b7b3a772a3a3b7)) = box19921_14_gram4_run0 := by decide +kernel

theorem box19921_14_gram4_run : box19921_14_gram3_left.bind (run row19921Orientation.signs 11 0x87b3a5b3b3a7b073a3b7b3a7a532a3b7b3a772a3a3b7) = box19921_14_gram4_run0 :=
  box19921_14_gram4_run0_eq

def box19921_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram4_run0 0 0 1 11 (93654743833775) false).map Grid.toRows)
def box19921_14_gram4_left : Option (Grid 12) := box19921_14_gram4_leftRows.map Grid.ofRows
theorem box19921_14_gram4_left_eq : splitChild? row19921Orientation.signs box19921_14_gram4_run0 0 0 1 11 (93654743833775) false = box19921_14_gram4_left := by decide +kernel

def box19921_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram4_run0 0 0 1 11 (93654743833775) true).map Grid.toRows)
def box19921_14_gram4_right : Option (Grid 12) := box19921_14_gram4_rightRows.map Grid.ofRows
theorem box19921_14_gram4_right_eq : splitChild? row19921Orientation.signs box19921_14_gram4_run0 0 0 1 11 (93654743833775) true = box19921_14_gram4_right := by decide +kernel

theorem box19921_14_gram14_run : box19921_14_gram4_right.bind (run row19921Orientation.signs 0 0x0) = box19921_14_gram4_right :=
  run_from_zero row19921Orientation.signs 0 box19921_14_gram4_right

def box19921_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram4_right 0 0 1 11 (104467474096286) false).map Grid.toRows)
def box19921_14_gram14_left : Option (Grid 12) := box19921_14_gram14_leftRows.map Grid.ofRows
theorem box19921_14_gram14_left_eq : splitChild? row19921Orientation.signs box19921_14_gram4_right 0 0 1 11 (104467474096286) false = box19921_14_gram14_left := by decide +kernel

def box19921_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram4_right 0 0 1 11 (104467474096286) true).map Grid.toRows)
def box19921_14_gram14_right : Option (Grid 12) := box19921_14_gram14_rightRows.map Grid.ofRows
theorem box19921_14_gram14_right_eq : splitChild? row19921Orientation.signs box19921_14_gram4_right 0 0 1 11 (104467474096286) true = box19921_14_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
