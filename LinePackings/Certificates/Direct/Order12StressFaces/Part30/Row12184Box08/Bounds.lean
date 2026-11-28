module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box12184_8_start : Option (Grid 12) := box12184_8_startRows.map Grid.ofRows
theorem box12184_8_start_eq : (some (angleStart row12184Pattern row12184Cuts (206743370393976, 207112806300908))) = box12184_8_start := by decide +kernel

def box12184_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_start.bind (run row12184Orientation.signs 14 0x32102130321021303210213072ba86b953a782b6a2b5b26587a365b2))).map Grid.toRows)
def box12184_8_gram0_run0 : Option (Grid 12) := box12184_8_gram0_run0Rows.map Grid.ofRows
theorem box12184_8_gram0_run0_eq : (box12184_8_start.bind (run row12184Orientation.signs 14 0x32102130321021303210213072ba86b953a782b6a2b5b26587a365b2)) = box12184_8_gram0_run0 := by decide +kernel

theorem box12184_8_gram0_run : box12184_8_start.bind (run row12184Orientation.signs 14 0x32102130321021303210213072ba86b953a782b6a2b5b26587a365b2) = box12184_8_gram0_run0 :=
  box12184_8_gram0_run0_eq

def box12184_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram0_run0 0 0 0 5 (114671920349500) false).map Grid.toRows)
def box12184_8_gram0_left : Option (Grid 12) := box12184_8_gram0_leftRows.map Grid.ofRows
theorem box12184_8_gram0_left_eq : splitChild? row12184Orientation.signs box12184_8_gram0_run0 0 0 0 5 (114671920349500) false = box12184_8_gram0_left := by decide +kernel

def box12184_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram0_run0 0 0 0 5 (114671920349500) true).map Grid.toRows)
def box12184_8_gram0_right : Option (Grid 12) := box12184_8_gram0_rightRows.map Grid.ofRows
theorem box12184_8_gram0_right_eq : splitChild? row12184Orientation.signs box12184_8_gram0_run0 0 0 0 5 (114671920349500) true = box12184_8_gram0_right := by decide +kernel

def box12184_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_8_gram10_run0 : Option (Grid 12) := box12184_8_gram10_run0Rows.map Grid.ofRows
theorem box12184_8_gram10_run0_eq : (box12184_8_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_8_gram10_run0 := by decide +kernel

theorem box12184_8_gram10_run : box12184_8_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_8_gram10_run0 :=
  box12184_8_gram10_run0_eq

def box12184_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram10_run0 0 0 0 7 (116833522949415) false).map Grid.toRows)
def box12184_8_gram10_left : Option (Grid 12) := box12184_8_gram10_leftRows.map Grid.ofRows
theorem box12184_8_gram10_left_eq : splitChild? row12184Orientation.signs box12184_8_gram10_run0 0 0 0 7 (116833522949415) false = box12184_8_gram10_left := by decide +kernel

def box12184_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram10_run0 0 0 0 7 (116833522949415) true).map Grid.toRows)
def box12184_8_gram10_right : Option (Grid 12) := box12184_8_gram10_rightRows.map Grid.ofRows
theorem box12184_8_gram10_right_eq : splitChild? row12184Orientation.signs box12184_8_gram10_run0 0 0 0 7 (116833522949415) true = box12184_8_gram10_right := by decide +kernel

theorem box12184_8_gram28_run : box12184_8_gram10_right.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram10_right :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram10_right

def box12184_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram10_right 0 0 0 5 (160892363325204) false).map Grid.toRows)
def box12184_8_gram28_left : Option (Grid 12) := box12184_8_gram28_leftRows.map Grid.ofRows
theorem box12184_8_gram28_left_eq : splitChild? row12184Orientation.signs box12184_8_gram10_right 0 0 0 5 (160892363325204) false = box12184_8_gram28_left := by decide +kernel

def box12184_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram10_right 0 0 0 5 (160892363325204) true).map Grid.toRows)
def box12184_8_gram28_right : Option (Grid 12) := box12184_8_gram28_rightRows.map Grid.ofRows
theorem box12184_8_gram28_right_eq : splitChild? row12184Orientation.signs box12184_8_gram10_right 0 0 0 5 (160892363325204) true = box12184_8_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
