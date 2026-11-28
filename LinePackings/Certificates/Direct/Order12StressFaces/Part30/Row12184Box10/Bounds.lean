module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box12184_10_start : Option (Grid 12) := box12184_10_startRows.map Grid.ofRows
theorem box12184_10_start_eq : (some (angleStart row12184Pattern row12184Cuts (207482242207841, 207851678114774))) = box12184_10_start := by decide +kernel

def box12184_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_start.bind (run row12184Orientation.signs 13 0x321021303210213065b2321072ba86b953a7a2b582b5b26587a3))).map Grid.toRows)
def box12184_10_gram0_run0 : Option (Grid 12) := box12184_10_gram0_run0Rows.map Grid.ofRows
theorem box12184_10_gram0_run0_eq : (box12184_10_start.bind (run row12184Orientation.signs 13 0x321021303210213065b2321072ba86b953a7a2b582b5b26587a3)) = box12184_10_gram0_run0 := by decide +kernel

theorem box12184_10_gram0_run : box12184_10_start.bind (run row12184Orientation.signs 13 0x321021303210213065b2321072ba86b953a7a2b582b5b26587a3) = box12184_10_gram0_run0 :=
  box12184_10_gram0_run0_eq

def box12184_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram0_run0 0 0 0 5 (116128698489512) false).map Grid.toRows)
def box12184_10_gram0_left : Option (Grid 12) := box12184_10_gram0_leftRows.map Grid.ofRows
theorem box12184_10_gram0_left_eq : splitChild? row12184Orientation.signs box12184_10_gram0_run0 0 0 0 5 (116128698489512) false = box12184_10_gram0_left := by decide +kernel

def box12184_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram0_run0 0 0 0 5 (116128698489512) true).map Grid.toRows)
def box12184_10_gram0_right : Option (Grid 12) := box12184_10_gram0_rightRows.map Grid.ofRows
theorem box12184_10_gram0_right_eq : splitChild? row12184Orientation.signs box12184_10_gram0_run0 0 0 0 5 (116128698489512) true = box12184_10_gram0_right := by decide +kernel

def box12184_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_10_gram10_run0 : Option (Grid 12) := box12184_10_gram10_run0Rows.map Grid.ofRows
theorem box12184_10_gram10_run0_eq : (box12184_10_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_10_gram10_run0 := by decide +kernel

theorem box12184_10_gram10_run : box12184_10_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_10_gram10_run0 :=
  box12184_10_gram10_run0_eq

def box12184_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram10_run0 0 0 0 7 (118224929257558) false).map Grid.toRows)
def box12184_10_gram10_left : Option (Grid 12) := box12184_10_gram10_leftRows.map Grid.ofRows
theorem box12184_10_gram10_left_eq : splitChild? row12184Orientation.signs box12184_10_gram10_run0 0 0 0 7 (118224929257558) false = box12184_10_gram10_left := by decide +kernel

def box12184_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram10_run0 0 0 0 7 (118224929257558) true).map Grid.toRows)
def box12184_10_gram10_right : Option (Grid 12) := box12184_10_gram10_rightRows.map Grid.ofRows
theorem box12184_10_gram10_right_eq : splitChild? row12184Orientation.signs box12184_10_gram10_run0 0 0 0 7 (118224929257558) true = box12184_10_gram10_right := by decide +kernel

theorem box12184_10_gram32_run : box12184_10_gram10_right.bind (run row12184Orientation.signs 0 0x0) = box12184_10_gram10_right :=
  run_from_zero row12184Orientation.signs 0 box12184_10_gram10_right

def box12184_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram10_right 0 0 0 5 (161990188302143) false).map Grid.toRows)
def box12184_10_gram32_left : Option (Grid 12) := box12184_10_gram32_leftRows.map Grid.ofRows
theorem box12184_10_gram32_left_eq : splitChild? row12184Orientation.signs box12184_10_gram10_right 0 0 0 5 (161990188302143) false = box12184_10_gram32_left := by decide +kernel

def box12184_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram10_right 0 0 0 5 (161990188302143) true).map Grid.toRows)
def box12184_10_gram32_right : Option (Grid 12) := box12184_10_gram32_rightRows.map Grid.ofRows
theorem box12184_10_gram32_right_eq : splitChild? row12184Orientation.signs box12184_10_gram10_right 0 0 0 5 (161990188302143) true = box12184_10_gram32_right := by decide +kernel

def box12184_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_10_gram32_right.bind (run row12184Orientation.signs 1 0x6052))).map Grid.toRows)
def box12184_10_gram52_run0 : Option (Grid 12) := box12184_10_gram52_run0Rows.map Grid.ofRows
theorem box12184_10_gram52_run0_eq : (box12184_10_gram32_right.bind (run row12184Orientation.signs 1 0x6052)) = box12184_10_gram52_run0 := by decide +kernel

theorem box12184_10_gram52_run : box12184_10_gram32_right.bind (run row12184Orientation.signs 1 0x6052) = box12184_10_gram52_run0 :=
  box12184_10_gram52_run0_eq

def box12184_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram52_run0 0 0 0 7 (161829528046885) false).map Grid.toRows)
def box12184_10_gram52_left : Option (Grid 12) := box12184_10_gram52_leftRows.map Grid.ofRows
theorem box12184_10_gram52_left_eq : splitChild? row12184Orientation.signs box12184_10_gram52_run0 0 0 0 7 (161829528046885) false = box12184_10_gram52_left := by decide +kernel

def box12184_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_10_gram52_run0 0 0 0 7 (161829528046885) true).map Grid.toRows)
def box12184_10_gram52_right : Option (Grid 12) := box12184_10_gram52_rightRows.map Grid.ofRows
theorem box12184_10_gram52_right_eq : splitChild? row12184Orientation.signs box12184_10_gram52_run0 0 0 0 7 (161829528046885) true = box12184_10_gram52_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
