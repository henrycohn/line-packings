module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box7225_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box7225_11_start : Option (Grid 12) := box7225_11_startRows.map Grid.ofRows
theorem box7225_11_start_eq : (some (angleStart row7225Pattern row7225Cuts (207851678114774, 208221114021707))) = box7225_11_start := by decide +kernel

def box7225_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_start.bind (run row7225Orientation.signs 14 0x2130321082656582326140312130321072b6b5869586b28651635062))).map Grid.toRows)
def box7225_11_gram0_run0 : Option (Grid 12) := box7225_11_gram0_run0Rows.map Grid.ofRows
theorem box7225_11_gram0_run0_eq : (box7225_11_start.bind (run row7225Orientation.signs 14 0x2130321082656582326140312130321072b6b5869586b28651635062)) = box7225_11_gram0_run0 := by decide +kernel

theorem box7225_11_gram0_run : box7225_11_start.bind (run row7225Orientation.signs 14 0x2130321082656582326140312130321072b6b5869586b28651635062) = box7225_11_gram0_run0 :=
  box7225_11_gram0_run0_eq

def box7225_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram0_run0 0 0 3 5 (-116858542213403) false).map Grid.toRows)
def box7225_11_gram0_left : Option (Grid 12) := box7225_11_gram0_leftRows.map Grid.ofRows
theorem box7225_11_gram0_left_eq : splitChild? row7225Orientation.signs box7225_11_gram0_run0 0 0 3 5 (-116858542213403) false = box7225_11_gram0_left := by decide +kernel

def box7225_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram0_run0 0 0 3 5 (-116858542213403) true).map Grid.toRows)
def box7225_11_gram0_right : Option (Grid 12) := box7225_11_gram0_rightRows.map Grid.ofRows
theorem box7225_11_gram0_right_eq : splitChild? row7225Orientation.signs box7225_11_gram0_run0 0 0 3 5 (-116858542213403) true = box7225_11_gram0_right := by decide +kernel

def box7225_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram0_right.bind (run row7225Orientation.signs 19 0x2130321072613261a32121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box7225_11_gram2_run0 : Option (Grid 12) := box7225_11_gram2_run0Rows.map Grid.ofRows
theorem box7225_11_gram2_run0_eq : (box7225_11_gram0_right.bind (run row7225Orientation.signs 19 0x2130321072613261a32121303210326121303210326121303210326121303210326121303210)) = box7225_11_gram2_run0 := by decide +kernel

theorem box7225_11_gram2_run : box7225_11_gram0_right.bind (run row7225Orientation.signs 19 0x2130321072613261a32121303210326121303210326121303210326121303210326121303210) = box7225_11_gram2_run0 :=
  box7225_11_gram2_run0_eq

def box7225_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram2_run0 0 0 3 10 (-110181551796280) false).map Grid.toRows)
def box7225_11_gram2_left : Option (Grid 12) := box7225_11_gram2_leftRows.map Grid.ofRows
theorem box7225_11_gram2_left_eq : splitChild? row7225Orientation.signs box7225_11_gram2_run0 0 0 3 10 (-110181551796280) false = box7225_11_gram2_left := by decide +kernel

def box7225_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram2_run0 0 0 3 10 (-110181551796280) true).map Grid.toRows)
def box7225_11_gram2_right : Option (Grid 12) := box7225_11_gram2_rightRows.map Grid.ofRows
theorem box7225_11_gram2_right_eq : splitChild? row7225Orientation.signs box7225_11_gram2_run0 0 0 3 10 (-110181551796280) true = box7225_11_gram2_right := by decide +kernel

theorem box7225_11_gram4_run : box7225_11_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram2_right

def box7225_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram2_right 0 0 0 5 (101850647321353) false).map Grid.toRows)
def box7225_11_gram4_left : Option (Grid 12) := box7225_11_gram4_leftRows.map Grid.ofRows
theorem box7225_11_gram4_left_eq : splitChild? row7225Orientation.signs box7225_11_gram2_right 0 0 0 5 (101850647321353) false = box7225_11_gram4_left := by decide +kernel

def box7225_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram2_right 0 0 0 5 (101850647321353) true).map Grid.toRows)
def box7225_11_gram4_right : Option (Grid 12) := box7225_11_gram4_rightRows.map Grid.ofRows
theorem box7225_11_gram4_right_eq : splitChild? row7225Orientation.signs box7225_11_gram2_right 0 0 0 5 (101850647321353) true = box7225_11_gram4_right := by decide +kernel

def box7225_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram4_right.bind (run row7225Orientation.signs 4 0x9073706360525120))).map Grid.toRows)
def box7225_11_gram24_run0 : Option (Grid 12) := box7225_11_gram24_run0Rows.map Grid.ofRows
theorem box7225_11_gram24_run0_eq : (box7225_11_gram4_right.bind (run row7225Orientation.signs 4 0x9073706360525120)) = box7225_11_gram24_run0 := by decide +kernel

theorem box7225_11_gram24_run : box7225_11_gram4_right.bind (run row7225Orientation.signs 4 0x9073706360525120) = box7225_11_gram24_run0 :=
  box7225_11_gram24_run0_eq

def box7225_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram24_run0 0 0 3 5 (-71177256309251) false).map Grid.toRows)
def box7225_11_gram24_left : Option (Grid 12) := box7225_11_gram24_leftRows.map Grid.ofRows
theorem box7225_11_gram24_left_eq : splitChild? row7225Orientation.signs box7225_11_gram24_run0 0 0 3 5 (-71177256309251) false = box7225_11_gram24_left := by decide +kernel

def box7225_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram24_run0 0 0 3 5 (-71177256309251) true).map Grid.toRows)
def box7225_11_gram24_right : Option (Grid 12) := box7225_11_gram24_rightRows.map Grid.ofRows
theorem box7225_11_gram24_right_eq : splitChild? row7225Orientation.signs box7225_11_gram24_run0 0 0 3 5 (-71177256309251) true = box7225_11_gram24_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
