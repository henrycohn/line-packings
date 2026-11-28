module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8141_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box8141_11_start : Option (Grid 12) := box8141_11_startRows.map Grid.ofRows
theorem box8141_11_start_eq : (some (angleStart row8141Pattern row8141Cuts (207851678114774, 208221114021707))) = box8141_11_start := by decide +kernel

def box8141_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_start.bind (run row8141Orientation.signs 13 0x4021b398839785ba87b9a9b8b49872949674a174914251429042))).map Grid.toRows)
def box8141_11_gram0_run0 : Option (Grid 12) := box8141_11_gram0_run0Rows.map Grid.ofRows
theorem box8141_11_gram0_run0_eq : (box8141_11_start.bind (run row8141Orientation.signs 13 0x4021b398839785ba87b9a9b8b49872949674a174914251429042)) = box8141_11_gram0_run0 := by decide +kernel

theorem box8141_11_gram0_run : box8141_11_start.bind (run row8141Orientation.signs 13 0x4021b398839785ba87b9a9b8b49872949674a174914251429042) = box8141_11_gram0_run0 :=
  box8141_11_gram0_run0_eq

def box8141_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram0_run0 0 0 1 9 (122089715930880) false).map Grid.toRows)
def box8141_11_gram0_left : Option (Grid 12) := box8141_11_gram0_leftRows.map Grid.ofRows
theorem box8141_11_gram0_left_eq : splitChild? row8141Orientation.signs box8141_11_gram0_run0 0 0 1 9 (122089715930880) false = box8141_11_gram0_left := by decide +kernel

def box8141_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram0_run0 0 0 1 9 (122089715930880) true).map Grid.toRows)
def box8141_11_gram0_right : Option (Grid 12) := box8141_11_gram0_rightRows.map Grid.ofRows
theorem box8141_11_gram0_right_eq : splitChild? row8141Orientation.signs box8141_11_gram0_run0 0 0 1 9 (122089715930880) true = box8141_11_gram0_right := by decide +kernel

def box8141_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram0_right.bind (run row8141Orientation.signs 1 0x76b9))).map Grid.toRows)
def box8141_11_gram30_run0 : Option (Grid 12) := box8141_11_gram30_run0Rows.map Grid.ofRows
theorem box8141_11_gram30_run0_eq : (box8141_11_gram0_right.bind (run row8141Orientation.signs 1 0x76b9)) = box8141_11_gram30_run0 := by decide +kernel

theorem box8141_11_gram30_run : box8141_11_gram0_right.bind (run row8141Orientation.signs 1 0x76b9) = box8141_11_gram30_run0 :=
  box8141_11_gram30_run0_eq

def box8141_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram30_run0 0 0 1 7 (75576123693693) false).map Grid.toRows)
def box8141_11_gram30_left : Option (Grid 12) := box8141_11_gram30_leftRows.map Grid.ofRows
theorem box8141_11_gram30_left_eq : splitChild? row8141Orientation.signs box8141_11_gram30_run0 0 0 1 7 (75576123693693) false = box8141_11_gram30_left := by decide +kernel

def box8141_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram30_run0 0 0 1 7 (75576123693693) true).map Grid.toRows)
def box8141_11_gram30_right : Option (Grid 12) := box8141_11_gram30_rightRows.map Grid.ofRows
theorem box8141_11_gram30_right_eq : splitChild? row8141Orientation.signs box8141_11_gram30_run0 0 0 1 7 (75576123693693) true = box8141_11_gram30_right := by decide +kernel

theorem box8141_11_gram31_run : box8141_11_gram30_left.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram30_left :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram30_left

def box8141_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram30_left 0 0 1 9 (163349396296535) false).map Grid.toRows)
def box8141_11_gram31_left : Option (Grid 12) := box8141_11_gram31_leftRows.map Grid.ofRows
theorem box8141_11_gram31_left_eq : splitChild? row8141Orientation.signs box8141_11_gram30_left 0 0 1 9 (163349396296535) false = box8141_11_gram31_left := by decide +kernel

def box8141_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram30_left 0 0 1 9 (163349396296535) true).map Grid.toRows)
def box8141_11_gram31_right : Option (Grid 12) := box8141_11_gram31_rightRows.map Grid.ofRows
theorem box8141_11_gram31_right_eq : splitChild? row8141Orientation.signs box8141_11_gram30_left 0 0 1 9 (163349396296535) true = box8141_11_gram31_right := by decide +kernel

theorem box8141_11_gram32_run : box8141_11_gram31_left.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram31_left :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram31_left

def box8141_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram31_left 0 0 1 7 (50536047049395) false).map Grid.toRows)
def box8141_11_gram32_left : Option (Grid 12) := box8141_11_gram32_leftRows.map Grid.ofRows
theorem box8141_11_gram32_left_eq : splitChild? row8141Orientation.signs box8141_11_gram31_left 0 0 1 7 (50536047049395) false = box8141_11_gram32_left := by decide +kernel

def box8141_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram31_left 0 0 1 7 (50536047049395) true).map Grid.toRows)
def box8141_11_gram32_right : Option (Grid 12) := box8141_11_gram32_rightRows.map Grid.ofRows
theorem box8141_11_gram32_right_eq : splitChild? row8141Orientation.signs box8141_11_gram31_left 0 0 1 7 (50536047049395) true = box8141_11_gram32_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
