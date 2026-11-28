module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box7225_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box7225_12_start : Option (Grid 12) := box7225_12_startRows.map Grid.ofRows
theorem box7225_12_start_eq : (some (angleStart row7225Pattern row7225Cuts (208221114021707, 208590549928640))) = box7225_12_start := by decide +kernel

def box7225_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_start.bind (run row7225Orientation.signs 15 0x82656582326140312130321072b6b5869586b286b0835163506243713261))).map Grid.toRows)
def box7225_12_gram0_run0 : Option (Grid 12) := box7225_12_gram0_run0Rows.map Grid.ofRows
theorem box7225_12_gram0_run0_eq : (box7225_12_start.bind (run row7225Orientation.signs 15 0x82656582326140312130321072b6b5869586b286b0835163506243713261)) = box7225_12_gram0_run0 := by decide +kernel

theorem box7225_12_gram0_run : box7225_12_start.bind (run row7225Orientation.signs 15 0x82656582326140312130321072b6b5869586b286b0835163506243713261) = box7225_12_gram0_run0 :=
  box7225_12_gram0_run0_eq

def box7225_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram0_run0 0 0 3 5 (-117589355706549) false).map Grid.toRows)
def box7225_12_gram0_left : Option (Grid 12) := box7225_12_gram0_leftRows.map Grid.ofRows
theorem box7225_12_gram0_left_eq : splitChild? row7225Orientation.signs box7225_12_gram0_run0 0 0 3 5 (-117589355706549) false = box7225_12_gram0_left := by decide +kernel

def box7225_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram0_run0 0 0 3 5 (-117589355706549) true).map Grid.toRows)
def box7225_12_gram0_right : Option (Grid 12) := box7225_12_gram0_rightRows.map Grid.ofRows
theorem box7225_12_gram0_right_eq : splitChild? row7225Orientation.signs box7225_12_gram0_run0 0 0 3 5 (-117589355706549) true = box7225_12_gram0_right := by decide +kernel

def box7225_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram0_right.bind (run row7225Orientation.signs 19 0x7261a32121303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box7225_12_gram2_run0 : Option (Grid 12) := box7225_12_gram2_run0Rows.map Grid.ofRows
theorem box7225_12_gram2_run0_eq : (box7225_12_gram0_right.bind (run row7225Orientation.signs 19 0x7261a32121303210326121303210326121303210326121303210326121303210326121303210)) = box7225_12_gram2_run0 := by decide +kernel

theorem box7225_12_gram2_run : box7225_12_gram0_right.bind (run row7225Orientation.signs 19 0x7261a32121303210326121303210326121303210326121303210326121303210326121303210) = box7225_12_gram2_run0 :=
  box7225_12_gram2_run0_eq

def box7225_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram2_run0 0 0 3 10 (-110260680182067) false).map Grid.toRows)
def box7225_12_gram2_left : Option (Grid 12) := box7225_12_gram2_leftRows.map Grid.ofRows
theorem box7225_12_gram2_left_eq : splitChild? row7225Orientation.signs box7225_12_gram2_run0 0 0 3 10 (-110260680182067) false = box7225_12_gram2_left := by decide +kernel

def box7225_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram2_run0 0 0 3 10 (-110260680182067) true).map Grid.toRows)
def box7225_12_gram2_right : Option (Grid 12) := box7225_12_gram2_rightRows.map Grid.ofRows
theorem box7225_12_gram2_right_eq : splitChild? row7225Orientation.signs box7225_12_gram2_run0 0 0 3 10 (-110260680182067) true = box7225_12_gram2_right := by decide +kernel

theorem box7225_12_gram4_run : box7225_12_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_12_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_12_gram2_right

def box7225_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram2_right 0 0 0 5 (102742138031147) false).map Grid.toRows)
def box7225_12_gram4_left : Option (Grid 12) := box7225_12_gram4_leftRows.map Grid.ofRows
theorem box7225_12_gram4_left_eq : splitChild? row7225Orientation.signs box7225_12_gram2_right 0 0 0 5 (102742138031147) false = box7225_12_gram4_left := by decide +kernel

def box7225_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram2_right 0 0 0 5 (102742138031147) true).map Grid.toRows)
def box7225_12_gram4_right : Option (Grid 12) := box7225_12_gram4_rightRows.map Grid.ofRows
theorem box7225_12_gram4_right_eq : splitChild? row7225Orientation.signs box7225_12_gram2_right 0 0 0 5 (102742138031147) true = box7225_12_gram4_right := by decide +kernel

def box7225_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_12_gram4_right.bind (run row7225Orientation.signs 4 0x9073706360525120))).map Grid.toRows)
def box7225_12_gram26_run0 : Option (Grid 12) := box7225_12_gram26_run0Rows.map Grid.ofRows
theorem box7225_12_gram26_run0_eq : (box7225_12_gram4_right.bind (run row7225Orientation.signs 4 0x9073706360525120)) = box7225_12_gram26_run0 := by decide +kernel

theorem box7225_12_gram26_run : box7225_12_gram4_right.bind (run row7225Orientation.signs 4 0x9073706360525120) = box7225_12_gram26_run0 :=
  box7225_12_gram26_run0_eq

def box7225_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram26_run0 0 0 3 5 (-72088758595504) false).map Grid.toRows)
def box7225_12_gram26_left : Option (Grid 12) := box7225_12_gram26_leftRows.map Grid.ofRows
theorem box7225_12_gram26_left_eq : splitChild? row7225Orientation.signs box7225_12_gram26_run0 0 0 3 5 (-72088758595504) false = box7225_12_gram26_left := by decide +kernel

def box7225_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_12_gram26_run0 0 0 3 5 (-72088758595504) true).map Grid.toRows)
def box7225_12_gram26_right : Option (Grid 12) := box7225_12_gram26_rightRows.map Grid.ofRows
theorem box7225_12_gram26_right_eq : splitChild? row7225Orientation.signs box7225_12_gram26_run0 0 0 3 5 (-72088758595504) true = box7225_12_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
