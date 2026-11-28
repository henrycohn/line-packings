module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17479_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box17479_13_start : Option (Grid 12) := box17479_13_startRows.map Grid.ofRows
theorem box17479_13_start_eq : (some (angleStart row17479Pattern row17479Cuts (208590549928640, 208959985835573))) = box17479_13_start := by decide +kernel

def box17479_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_start.bind (run row17479Orientation.signs 2 0x40314253))).map Grid.toRows)
def box17479_13_gram0_run0 : Option (Grid 12) := box17479_13_gram0_run0Rows.map Grid.ofRows
theorem box17479_13_gram0_run0_eq : (box17479_13_start.bind (run row17479Orientation.signs 2 0x40314253)) = box17479_13_gram0_run0 := by decide +kernel

theorem box17479_13_gram0_run : box17479_13_start.bind (run row17479Orientation.signs 2 0x40314253) = box17479_13_gram0_run0 :=
  box17479_13_gram0_run0_eq

def box17479_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram0_run0 0 0 1 5 (120321873988820) false).map Grid.toRows)
def box17479_13_gram0_left : Option (Grid 12) := box17479_13_gram0_leftRows.map Grid.ofRows
theorem box17479_13_gram0_left_eq : splitChild? row17479Orientation.signs box17479_13_gram0_run0 0 0 1 5 (120321873988820) false = box17479_13_gram0_left := by decide +kernel

def box17479_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram0_run0 0 0 1 5 (120321873988820) true).map Grid.toRows)
def box17479_13_gram0_right : Option (Grid 12) := box17479_13_gram0_rightRows.map Grid.ofRows
theorem box17479_13_gram0_right_eq : splitChild? row17479Orientation.signs box17479_13_gram0_run0 0 0 1 5 (120321873988820) true = box17479_13_gram0_right := by decide +kernel

def box17479_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram0_left.bind (run row17479Orientation.signs 1 0xa154))).map Grid.toRows)
def box17479_13_gram1_run0 : Option (Grid 12) := box17479_13_gram1_run0Rows.map Grid.ofRows
theorem box17479_13_gram1_run0_eq : (box17479_13_gram0_left.bind (run row17479Orientation.signs 1 0xa154)) = box17479_13_gram1_run0 := by decide +kernel

theorem box17479_13_gram1_run : box17479_13_gram0_left.bind (run row17479Orientation.signs 1 0xa154) = box17479_13_gram1_run0 :=
  box17479_13_gram1_run0_eq

def box17479_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram1_run0 0 0 0 5 (115808682528918) false).map Grid.toRows)
def box17479_13_gram1_left : Option (Grid 12) := box17479_13_gram1_leftRows.map Grid.ofRows
theorem box17479_13_gram1_left_eq : splitChild? row17479Orientation.signs box17479_13_gram1_run0 0 0 0 5 (115808682528918) false = box17479_13_gram1_left := by decide +kernel

def box17479_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram1_run0 0 0 0 5 (115808682528918) true).map Grid.toRows)
def box17479_13_gram1_right : Option (Grid 12) := box17479_13_gram1_rightRows.map Grid.ofRows
theorem box17479_13_gram1_right_eq : splitChild? row17479Orientation.signs box17479_13_gram1_run0 0 0 0 5 (115808682528918) true = box17479_13_gram1_right := by decide +kernel

def box17479_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram1_left.bind (run row17479Orientation.signs 1 0xa052))).map Grid.toRows)
def box17479_13_gram2_run0 : Option (Grid 12) := box17479_13_gram2_run0Rows.map Grid.ofRows
theorem box17479_13_gram2_run0_eq : (box17479_13_gram1_left.bind (run row17479Orientation.signs 1 0xa052)) = box17479_13_gram2_run0 := by decide +kernel

theorem box17479_13_gram2_run : box17479_13_gram1_left.bind (run row17479Orientation.signs 1 0xa052) = box17479_13_gram2_run0 :=
  box17479_13_gram2_run0_eq

def box17479_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram2_run0 0 0 1 5 (76002818065444) false).map Grid.toRows)
def box17479_13_gram2_left : Option (Grid 12) := box17479_13_gram2_leftRows.map Grid.ofRows
theorem box17479_13_gram2_left_eq : splitChild? row17479Orientation.signs box17479_13_gram2_run0 0 0 1 5 (76002818065444) false = box17479_13_gram2_left := by decide +kernel

def box17479_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_13_gram2_run0 0 0 1 5 (76002818065444) true).map Grid.toRows)
def box17479_13_gram2_right : Option (Grid 12) := box17479_13_gram2_rightRows.map Grid.ofRows
theorem box17479_13_gram2_right_eq : splitChild? row17479Orientation.signs box17479_13_gram2_run0 0 0 1 5 (76002818065444) true = box17479_13_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
