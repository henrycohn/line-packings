module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19921_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box19921_13_start : Option (Grid 12) := box19921_13_startRows.map Grid.ofRows
theorem box19921_13_start_eq : (some (angleStart row19921Pattern row19921Cuts (208590549928640, 208959985835573))) = box19921_13_start := by decide +kernel

def box19921_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_start.bind (run row19921Orientation.signs 21 0x63b8b3a7b265a3b7b3a7a3b7b3a7215365b2435142517051502121303210b3a821535471325121303210))).map Grid.toRows)
def box19921_13_gram0_run0 : Option (Grid 12) := box19921_13_gram0_run0Rows.map Grid.ofRows
theorem box19921_13_gram0_run0_eq : (box19921_13_start.bind (run row19921Orientation.signs 21 0x63b8b3a7b265a3b7b3a7a3b7b3a7215365b2435142517051502121303210b3a821535471325121303210)) = box19921_13_gram0_run0 := by decide +kernel

theorem box19921_13_gram0_run : box19921_13_start.bind (run row19921Orientation.signs 21 0x63b8b3a7b265a3b7b3a7a3b7b3a7215365b2435142517051502121303210b3a821535471325121303210) = box19921_13_gram0_run0 :=
  box19921_13_gram0_run0_eq

def box19921_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram0_run0 0 0 1 11 (115210183657349) false).map Grid.toRows)
def box19921_13_gram0_left : Option (Grid 12) := box19921_13_gram0_leftRows.map Grid.ofRows
theorem box19921_13_gram0_left_eq : splitChild? row19921Orientation.signs box19921_13_gram0_run0 0 0 1 11 (115210183657349) false = box19921_13_gram0_left := by decide +kernel

def box19921_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram0_run0 0 0 1 11 (115210183657349) true).map Grid.toRows)
def box19921_13_gram0_right : Option (Grid 12) := box19921_13_gram0_rightRows.map Grid.ofRows
theorem box19921_13_gram0_right_eq : splitChild? row19921Orientation.signs box19921_13_gram0_run0 0 0 1 11 (115210183657349) true = box19921_13_gram0_right := by decide +kernel

def box19921_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram0_left.bind (run row19921Orientation.signs 21 0xa532423150212130321021536152213032102153213032102153213032102130321061b5215321303210))).map Grid.toRows)
def box19921_13_gram1_run0 : Option (Grid 12) := box19921_13_gram1_run0Rows.map Grid.ofRows
theorem box19921_13_gram1_run0_eq : (box19921_13_gram0_left.bind (run row19921Orientation.signs 21 0xa532423150212130321021536152213032102153213032102153213032102130321061b5215321303210)) = box19921_13_gram1_run0 := by decide +kernel

theorem box19921_13_gram1_run : box19921_13_gram0_left.bind (run row19921Orientation.signs 21 0xa532423150212130321021536152213032102153213032102153213032102130321061b5215321303210) = box19921_13_gram1_run0 :=
  box19921_13_gram1_run0_eq

def box19921_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram1_run0 0 0 1 11 (71446237879838) false).map Grid.toRows)
def box19921_13_gram1_left : Option (Grid 12) := box19921_13_gram1_leftRows.map Grid.ofRows
theorem box19921_13_gram1_left_eq : splitChild? row19921Orientation.signs box19921_13_gram1_run0 0 0 1 11 (71446237879838) false = box19921_13_gram1_left := by decide +kernel

def box19921_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram1_run0 0 0 1 11 (71446237879838) true).map Grid.toRows)
def box19921_13_gram1_right : Option (Grid 12) := box19921_13_gram1_rightRows.map Grid.ofRows
theorem box19921_13_gram1_right_eq : splitChild? row19921Orientation.signs box19921_13_gram1_run0 0 0 1 11 (71446237879838) true = box19921_13_gram1_right := by decide +kernel

theorem box19921_13_gram3_run : box19921_13_gram1_right.bind (run row19921Orientation.signs 0 0x0) = box19921_13_gram1_right :=
  run_from_zero row19921Orientation.signs 0 box19921_13_gram1_right

def box19921_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram1_right 0 0 3 11 (-87762685910392) false).map Grid.toRows)
def box19921_13_gram3_left : Option (Grid 12) := box19921_13_gram3_leftRows.map Grid.ofRows
theorem box19921_13_gram3_left_eq : splitChild? row19921Orientation.signs box19921_13_gram1_right 0 0 3 11 (-87762685910392) false = box19921_13_gram3_left := by decide +kernel

def box19921_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram1_right 0 0 3 11 (-87762685910392) true).map Grid.toRows)
def box19921_13_gram3_right : Option (Grid 12) := box19921_13_gram3_rightRows.map Grid.ofRows
theorem box19921_13_gram3_right_eq : splitChild? row19921Orientation.signs box19921_13_gram1_right 0 0 3 11 (-87762685910392) true = box19921_13_gram3_right := by decide +kernel

def box19921_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_13_gram3_left.bind (run row19921Orientation.signs 12 0x6152b3a787b3a5b365b2a3b7b3a7a3b7b3a772a3a3b7b073))).map Grid.toRows)
def box19921_13_gram4_run0 : Option (Grid 12) := box19921_13_gram4_run0Rows.map Grid.ofRows
theorem box19921_13_gram4_run0_eq : (box19921_13_gram3_left.bind (run row19921Orientation.signs 12 0x6152b3a787b3a5b365b2a3b7b3a7a3b7b3a772a3a3b7b073)) = box19921_13_gram4_run0 := by decide +kernel

theorem box19921_13_gram4_run : box19921_13_gram3_left.bind (run row19921Orientation.signs 12 0x6152b3a787b3a5b365b2a3b7b3a7a3b7b3a772a3a3b7b073) = box19921_13_gram4_run0 :=
  box19921_13_gram4_run0_eq

def box19921_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram4_run0 0 0 1 11 (93328210768593) false).map Grid.toRows)
def box19921_13_gram4_left : Option (Grid 12) := box19921_13_gram4_leftRows.map Grid.ofRows
theorem box19921_13_gram4_left_eq : splitChild? row19921Orientation.signs box19921_13_gram4_run0 0 0 1 11 (93328210768593) false = box19921_13_gram4_left := by decide +kernel

def box19921_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram4_run0 0 0 1 11 (93328210768593) true).map Grid.toRows)
def box19921_13_gram4_right : Option (Grid 12) := box19921_13_gram4_rightRows.map Grid.ofRows
theorem box19921_13_gram4_right_eq : splitChild? row19921Orientation.signs box19921_13_gram4_run0 0 0 1 11 (93328210768593) true = box19921_13_gram4_right := by decide +kernel

theorem box19921_13_gram10_run : box19921_13_gram4_right.bind (run row19921Orientation.signs 0 0x0) = box19921_13_gram4_right :=
  run_from_zero row19921Orientation.signs 0 box19921_13_gram4_right

def box19921_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram4_right 0 0 1 11 (104269197212971) false).map Grid.toRows)
def box19921_13_gram10_left : Option (Grid 12) := box19921_13_gram10_leftRows.map Grid.ofRows
theorem box19921_13_gram10_left_eq : splitChild? row19921Orientation.signs box19921_13_gram4_right 0 0 1 11 (104269197212971) false = box19921_13_gram10_left := by decide +kernel

def box19921_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_13_gram4_right 0 0 1 11 (104269197212971) true).map Grid.toRows)
def box19921_13_gram10_right : Option (Grid 12) := box19921_13_gram10_rightRows.map Grid.ofRows
theorem box19921_13_gram10_right_eq : splitChild? row19921Orientation.signs box19921_13_gram4_right 0 0 1 11 (104269197212971) true = box19921_13_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
