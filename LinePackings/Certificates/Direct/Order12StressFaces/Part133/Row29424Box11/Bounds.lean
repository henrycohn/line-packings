module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box29424_11_start : Option (Grid 12) := box29424_11_startRows.map Grid.ofRows
theorem box29424_11_start_eq : (some (angleStart row29424Pattern row29424Cuts (207851678114774, 208221114021707))) = box29424_11_start := by decide +kernel

def box29424_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_start.bind (run row29424Orientation.signs 3 0x734071407130))).map Grid.toRows)
def box29424_11_gram0_run0 : Option (Grid 12) := box29424_11_gram0_run0Rows.map Grid.ofRows
theorem box29424_11_gram0_run0_eq : (box29424_11_start.bind (run row29424Orientation.signs 3 0x734071407130)) = box29424_11_gram0_run0 := by decide +kernel

theorem box29424_11_gram0_run : box29424_11_start.bind (run row29424Orientation.signs 3 0x734071407130) = box29424_11_gram0_run0 :=
  box29424_11_gram0_run0_eq

def box29424_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram0_run0 0 0 0 8 (127355518015980) false).map Grid.toRows)
def box29424_11_gram0_left : Option (Grid 12) := box29424_11_gram0_leftRows.map Grid.ofRows
theorem box29424_11_gram0_left_eq : splitChild? row29424Orientation.signs box29424_11_gram0_run0 0 0 0 8 (127355518015980) false = box29424_11_gram0_left := by decide +kernel

def box29424_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram0_run0 0 0 0 8 (127355518015980) true).map Grid.toRows)
def box29424_11_gram0_right : Option (Grid 12) := box29424_11_gram0_rightRows.map Grid.ofRows
theorem box29424_11_gram0_right_eq : splitChild? row29424Orientation.signs box29424_11_gram0_run0 0 0 0 8 (127355518015980) true = box29424_11_gram0_right := by decide +kernel

theorem box29424_11_gram14_run : box29424_11_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_11_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_11_gram0_right

def box29424_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram0_right 0 0 2 4 (-102676686266861) false).map Grid.toRows)
def box29424_11_gram14_left : Option (Grid 12) := box29424_11_gram14_leftRows.map Grid.ofRows
theorem box29424_11_gram14_left_eq : splitChild? row29424Orientation.signs box29424_11_gram0_right 0 0 2 4 (-102676686266861) false = box29424_11_gram14_left := by decide +kernel

def box29424_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram0_right 0 0 2 4 (-102676686266861) true).map Grid.toRows)
def box29424_11_gram14_right : Option (Grid 12) := box29424_11_gram14_rightRows.map Grid.ofRows
theorem box29424_11_gram14_right_eq : splitChild? row29424Orientation.signs box29424_11_gram0_right 0 0 2 4 (-102676686266861) true = box29424_11_gram14_right := by decide +kernel

def box29424_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram14_left.bind (run row29424Orientation.signs 1 0x3240))).map Grid.toRows)
def box29424_11_gram15_run0 : Option (Grid 12) := box29424_11_gram15_run0Rows.map Grid.ofRows
theorem box29424_11_gram15_run0_eq : (box29424_11_gram14_left.bind (run row29424Orientation.signs 1 0x3240)) = box29424_11_gram15_run0 := by decide +kernel

theorem box29424_11_gram15_run : box29424_11_gram14_left.bind (run row29424Orientation.signs 1 0x3240) = box29424_11_gram15_run0 :=
  box29424_11_gram15_run0_eq

def box29424_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram15_run0 0 0 0 8 (167788316018843) false).map Grid.toRows)
def box29424_11_gram15_left : Option (Grid 12) := box29424_11_gram15_leftRows.map Grid.ofRows
theorem box29424_11_gram15_left_eq : splitChild? row29424Orientation.signs box29424_11_gram15_run0 0 0 0 8 (167788316018843) false = box29424_11_gram15_left := by decide +kernel

def box29424_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram15_run0 0 0 0 8 (167788316018843) true).map Grid.toRows)
def box29424_11_gram15_right : Option (Grid 12) := box29424_11_gram15_rightRows.map Grid.ofRows
theorem box29424_11_gram15_right_eq : splitChild? row29424Orientation.signs box29424_11_gram15_run0 0 0 0 8 (167788316018843) true = box29424_11_gram15_right := by decide +kernel

theorem box29424_11_gram35_run : box29424_11_gram15_right.bind (run row29424Orientation.signs 0 0x0) = box29424_11_gram15_right :=
  run_from_zero row29424Orientation.signs 0 box29424_11_gram15_right

def box29424_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram15_right 0 0 2 4 (-136499348166745) false).map Grid.toRows)
def box29424_11_gram35_left : Option (Grid 12) := box29424_11_gram35_leftRows.map Grid.ofRows
theorem box29424_11_gram35_left_eq : splitChild? row29424Orientation.signs box29424_11_gram15_right 0 0 2 4 (-136499348166745) false = box29424_11_gram35_left := by decide +kernel

def box29424_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram15_right 0 0 2 4 (-136499348166745) true).map Grid.toRows)
def box29424_11_gram35_right : Option (Grid 12) := box29424_11_gram35_rightRows.map Grid.ofRows
theorem box29424_11_gram35_right_eq : splitChild? row29424Orientation.signs box29424_11_gram15_right 0 0 2 4 (-136499348166745) true = box29424_11_gram35_right := by decide +kernel

def box29424_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram35_right.bind (run row29424Orientation.signs 4 0x8760617476426042))).map Grid.toRows)
def box29424_11_gram37_run0 : Option (Grid 12) := box29424_11_gram37_run0Rows.map Grid.ofRows
theorem box29424_11_gram37_run0_eq : (box29424_11_gram35_right.bind (run row29424Orientation.signs 4 0x8760617476426042)) = box29424_11_gram37_run0 := by decide +kernel

theorem box29424_11_gram37_run : box29424_11_gram35_right.bind (run row29424Orientation.signs 4 0x8760617476426042) = box29424_11_gram37_run0 :=
  box29424_11_gram37_run0_eq

def box29424_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram37_run0 0 0 0 8 (188004715020275) false).map Grid.toRows)
def box29424_11_gram37_left : Option (Grid 12) := box29424_11_gram37_leftRows.map Grid.ofRows
theorem box29424_11_gram37_left_eq : splitChild? row29424Orientation.signs box29424_11_gram37_run0 0 0 0 8 (188004715020275) false = box29424_11_gram37_left := by decide +kernel

def box29424_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram37_run0 0 0 0 8 (188004715020275) true).map Grid.toRows)
def box29424_11_gram37_right : Option (Grid 12) := box29424_11_gram37_rightRows.map Grid.ofRows
theorem box29424_11_gram37_right_eq : splitChild? row29424Orientation.signs box29424_11_gram37_run0 0 0 0 8 (188004715020275) true = box29424_11_gram37_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
