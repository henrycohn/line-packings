module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box12184_7_start : Option (Grid 12) := box12184_7_startRows.map Grid.ofRows
theorem box12184_7_start_eq : (some (angleStart row12184Pattern row12184Cuts (206373934487043, 206743370393976))) = box12184_7_start := by decide +kernel

def box12184_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_start.bind (run row12184Orientation.signs 12 0x321021303210213072ba86b953a782b6a2b5b26587a365b2))).map Grid.toRows)
def box12184_7_gram0_run0 : Option (Grid 12) := box12184_7_gram0_run0Rows.map Grid.ofRows
theorem box12184_7_gram0_run0_eq : (box12184_7_start.bind (run row12184Orientation.signs 12 0x321021303210213072ba86b953a782b6a2b5b26587a365b2)) = box12184_7_gram0_run0 := by decide +kernel

theorem box12184_7_gram0_run : box12184_7_start.bind (run row12184Orientation.signs 12 0x321021303210213072ba86b953a782b6a2b5b26587a365b2) = box12184_7_gram0_run0 :=
  box12184_7_gram0_run0_eq

def box12184_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram0_run0 0 0 0 5 (113944985933378) false).map Grid.toRows)
def box12184_7_gram0_left : Option (Grid 12) := box12184_7_gram0_leftRows.map Grid.ofRows
theorem box12184_7_gram0_left_eq : splitChild? row12184Orientation.signs box12184_7_gram0_run0 0 0 0 5 (113944985933378) false = box12184_7_gram0_left := by decide +kernel

def box12184_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram0_run0 0 0 0 5 (113944985933378) true).map Grid.toRows)
def box12184_7_gram0_right : Option (Grid 12) := box12184_7_gram0_rightRows.map Grid.ofRows
theorem box12184_7_gram0_right_eq : splitChild? row12184Orientation.signs box12184_7_gram0_run0 0 0 0 5 (113944985933378) true = box12184_7_gram0_right := by decide +kernel

def box12184_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_7_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120))).map Grid.toRows)
def box12184_7_gram10_run0 : Option (Grid 12) := box12184_7_gram10_run0Rows.map Grid.ofRows
theorem box12184_7_gram10_run0_eq : (box12184_7_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120)) = box12184_7_gram10_run0 := by decide +kernel

theorem box12184_7_gram10_run : box12184_7_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120) = box12184_7_gram10_run0 :=
  box12184_7_gram10_run0_eq

def box12184_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram10_run0 0 0 0 7 (116139792878994) false).map Grid.toRows)
def box12184_7_gram10_left : Option (Grid 12) := box12184_7_gram10_leftRows.map Grid.ofRows
theorem box12184_7_gram10_left_eq : splitChild? row12184Orientation.signs box12184_7_gram10_run0 0 0 0 7 (116139792878994) false = box12184_7_gram10_left := by decide +kernel

def box12184_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram10_run0 0 0 0 7 (116139792878994) true).map Grid.toRows)
def box12184_7_gram10_right : Option (Grid 12) := box12184_7_gram10_rightRows.map Grid.ofRows
theorem box12184_7_gram10_right_eq : splitChild? row12184Orientation.signs box12184_7_gram10_run0 0 0 0 7 (116139792878994) true = box12184_7_gram10_right := by decide +kernel

theorem box12184_7_gram26_run : box12184_7_gram10_right.bind (run row12184Orientation.signs 0 0x0) = box12184_7_gram10_right :=
  run_from_zero row12184Orientation.signs 0 box12184_7_gram10_right

def box12184_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram10_right 0 0 0 5 (160344178163677) false).map Grid.toRows)
def box12184_7_gram26_left : Option (Grid 12) := box12184_7_gram26_leftRows.map Grid.ofRows
theorem box12184_7_gram26_left_eq : splitChild? row12184Orientation.signs box12184_7_gram10_right 0 0 0 5 (160344178163677) false = box12184_7_gram26_left := by decide +kernel

def box12184_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_7_gram10_right 0 0 0 5 (160344178163677) true).map Grid.toRows)
def box12184_7_gram26_right : Option (Grid 12) := box12184_7_gram26_rightRows.map Grid.ofRows
theorem box12184_7_gram26_right_eq : splitChild? row12184Orientation.signs box12184_7_gram10_right 0 0 0 5 (160344178163677) true = box12184_7_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
