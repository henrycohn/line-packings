module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box29424_10_start : Option (Grid 12) := box29424_10_startRows.map Grid.ofRows
theorem box29424_10_start_eq : (some (angleStart row29424Pattern row29424Cuts (207482242207841, 207851678114774))) = box29424_10_start := by decide +kernel

def box29424_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_start.bind (run row29424Orientation.signs 2 0x71407130))).map Grid.toRows)
def box29424_10_gram0_run0 : Option (Grid 12) := box29424_10_gram0_run0Rows.map Grid.ofRows
theorem box29424_10_gram0_run0_eq : (box29424_10_start.bind (run row29424Orientation.signs 2 0x71407130)) = box29424_10_gram0_run0 := by decide +kernel

theorem box29424_10_gram0_run : box29424_10_start.bind (run row29424Orientation.signs 2 0x71407130) = box29424_10_gram0_run0 :=
  box29424_10_gram0_run0_eq

def box29424_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram0_run0 0 0 0 8 (125883706261522) false).map Grid.toRows)
def box29424_10_gram0_left : Option (Grid 12) := box29424_10_gram0_leftRows.map Grid.ofRows
theorem box29424_10_gram0_left_eq : splitChild? row29424Orientation.signs box29424_10_gram0_run0 0 0 0 8 (125883706261522) false = box29424_10_gram0_left := by decide +kernel

def box29424_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram0_run0 0 0 0 8 (125883706261522) true).map Grid.toRows)
def box29424_10_gram0_right : Option (Grid 12) := box29424_10_gram0_rightRows.map Grid.ofRows
theorem box29424_10_gram0_right_eq : splitChild? row29424Orientation.signs box29424_10_gram0_run0 0 0 0 8 (125883706261522) true = box29424_10_gram0_right := by decide +kernel

theorem box29424_10_gram14_run : box29424_10_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_10_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_10_gram0_right

def box29424_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram0_right 0 0 2 4 (-102570999380163) false).map Grid.toRows)
def box29424_10_gram14_left : Option (Grid 12) := box29424_10_gram14_leftRows.map Grid.ofRows
theorem box29424_10_gram14_left_eq : splitChild? row29424Orientation.signs box29424_10_gram0_right 0 0 2 4 (-102570999380163) false = box29424_10_gram14_left := by decide +kernel

def box29424_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram0_right 0 0 2 4 (-102570999380163) true).map Grid.toRows)
def box29424_10_gram14_right : Option (Grid 12) := box29424_10_gram14_rightRows.map Grid.ofRows
theorem box29424_10_gram14_right_eq : splitChild? row29424Orientation.signs box29424_10_gram0_right 0 0 2 4 (-102570999380163) true = box29424_10_gram14_right := by decide +kernel

def box29424_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram14_left.bind (run row29424Orientation.signs 1 0x3240))).map Grid.toRows)
def box29424_10_gram15_run0 : Option (Grid 12) := box29424_10_gram15_run0Rows.map Grid.ofRows
theorem box29424_10_gram15_run0_eq : (box29424_10_gram14_left.bind (run row29424Orientation.signs 1 0x3240)) = box29424_10_gram15_run0 := by decide +kernel

theorem box29424_10_gram15_run : box29424_10_gram14_left.bind (run row29424Orientation.signs 1 0x3240) = box29424_10_gram15_run0 :=
  box29424_10_gram15_run0_eq

def box29424_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram15_run0 0 0 0 8 (166867692188148) false).map Grid.toRows)
def box29424_10_gram15_left : Option (Grid 12) := box29424_10_gram15_leftRows.map Grid.ofRows
theorem box29424_10_gram15_left_eq : splitChild? row29424Orientation.signs box29424_10_gram15_run0 0 0 0 8 (166867692188148) false = box29424_10_gram15_left := by decide +kernel

def box29424_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram15_run0 0 0 0 8 (166867692188148) true).map Grid.toRows)
def box29424_10_gram15_right : Option (Grid 12) := box29424_10_gram15_rightRows.map Grid.ofRows
theorem box29424_10_gram15_right_eq : splitChild? row29424Orientation.signs box29424_10_gram15_run0 0 0 0 8 (166867692188148) true = box29424_10_gram15_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
