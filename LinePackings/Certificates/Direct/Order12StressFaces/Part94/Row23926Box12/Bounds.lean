module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23926_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box23926_12_start : Option (Grid 12) := box23926_12_startRows.map Grid.ofRows
theorem box23926_12_start_eq : (some (angleStart row23926Pattern row23926Cuts (208959985835573, 209329421742506))) = box23926_12_start := by decide +kernel

def box23926_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_12_start.bind (run row23926Orientation.signs 9 0x502121303210b1522130321042b621602130))).map Grid.toRows)
def box23926_12_gram0_run0 : Option (Grid 12) := box23926_12_gram0_run0Rows.map Grid.ofRows
theorem box23926_12_gram0_run0_eq : (box23926_12_start.bind (run row23926Orientation.signs 9 0x502121303210b1522130321042b621602130)) = box23926_12_gram0_run0 := by decide +kernel

theorem box23926_12_gram0_run : box23926_12_start.bind (run row23926Orientation.signs 9 0x502121303210b1522130321042b621602130) = box23926_12_gram0_run0 :=
  box23926_12_gram0_run0_eq

def box23926_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_12_gram0_run0 0 0 0 5 (170471532078080) false).map Grid.toRows)
def box23926_12_gram0_left : Option (Grid 12) := box23926_12_gram0_leftRows.map Grid.ofRows
theorem box23926_12_gram0_left_eq : splitChild? row23926Orientation.signs box23926_12_gram0_run0 0 0 0 5 (170471532078080) false = box23926_12_gram0_left := by decide +kernel

def box23926_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_12_gram0_run0 0 0 0 5 (170471532078080) true).map Grid.toRows)
def box23926_12_gram0_right : Option (Grid 12) := box23926_12_gram0_rightRows.map Grid.ofRows
theorem box23926_12_gram0_right_eq : splitChild? row23926Orientation.signs box23926_12_gram0_run0 0 0 0 5 (170471532078080) true = box23926_12_gram0_right := by decide +kernel

def box23926_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_12_gram0_right.bind (run row23926Orientation.signs 1 0xb051))).map Grid.toRows)
def box23926_12_gram2_run0 : Option (Grid 12) := box23926_12_gram2_run0Rows.map Grid.ofRows
theorem box23926_12_gram2_run0_eq : (box23926_12_gram0_right.bind (run row23926Orientation.signs 1 0xb051)) = box23926_12_gram2_run0 := by decide +kernel

theorem box23926_12_gram2_run : box23926_12_gram0_right.bind (run row23926Orientation.signs 1 0xb051) = box23926_12_gram2_run0 :=
  box23926_12_gram2_run0_eq

def box23926_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_12_gram2_run0 0 0 0 5 (189900476910293) false).map Grid.toRows)
def box23926_12_gram2_left : Option (Grid 12) := box23926_12_gram2_leftRows.map Grid.ofRows
theorem box23926_12_gram2_left_eq : splitChild? row23926Orientation.signs box23926_12_gram2_run0 0 0 0 5 (189900476910293) false = box23926_12_gram2_left := by decide +kernel

def box23926_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_12_gram2_run0 0 0 0 5 (189900476910293) true).map Grid.toRows)
def box23926_12_gram2_right : Option (Grid 12) := box23926_12_gram2_rightRows.map Grid.ofRows
theorem box23926_12_gram2_right_eq : splitChild? row23926Orientation.signs box23926_12_gram2_run0 0 0 0 5 (189900476910293) true = box23926_12_gram2_right := by decide +kernel

def box23926_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_12_gram2_right.bind (run row23926Orientation.signs 3 0x406154606052))).map Grid.toRows)
def box23926_12_gram8_run0 : Option (Grid 12) := box23926_12_gram8_run0Rows.map Grid.ofRows
theorem box23926_12_gram8_run0_eq : (box23926_12_gram2_right.bind (run row23926Orientation.signs 3 0x406154606052)) = box23926_12_gram8_run0 := by decide +kernel

theorem box23926_12_gram8_run : box23926_12_gram2_right.bind (run row23926Orientation.signs 3 0x406154606052) = box23926_12_gram8_run0 :=
  box23926_12_gram8_run0_eq

def box23926_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_12_gram8_run0 0 0 0 5 (199614949326399) false).map Grid.toRows)
def box23926_12_gram8_left : Option (Grid 12) := box23926_12_gram8_leftRows.map Grid.ofRows
theorem box23926_12_gram8_left_eq : splitChild? row23926Orientation.signs box23926_12_gram8_run0 0 0 0 5 (199614949326399) false = box23926_12_gram8_left := by decide +kernel

def box23926_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_12_gram8_run0 0 0 0 5 (199614949326399) true).map Grid.toRows)
def box23926_12_gram8_right : Option (Grid 12) := box23926_12_gram8_rightRows.map Grid.ofRows
theorem box23926_12_gram8_right_eq : splitChild? row23926Orientation.signs box23926_12_gram8_run0 0 0 0 5 (199614949326399) true = box23926_12_gram8_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
