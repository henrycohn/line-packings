module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (203787883138514, 203972601091980)))).map Grid.toRows)
def box19941_0_start : Option (Grid 12) := box19941_0_startRows.map Grid.ofRows
theorem box19941_0_start_eq : (some (angleStart row19941Pattern row19941Cuts (203787883138514, 203972601091980))) = box19941_0_start := by decide +kernel

def box19941_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_start.bind (run row19941Orientation.signs 26 0x21303210215365712130612032106153215360526032502121303210215332102153213032102153213032102153753121303210))).map Grid.toRows)
def box19941_0_gram0_run0 : Option (Grid 12) := box19941_0_gram0_run0Rows.map Grid.ofRows
theorem box19941_0_gram0_run0_eq : (box19941_0_start.bind (run row19941Orientation.signs 26 0x21303210215365712130612032106153215360526032502121303210215332102153213032102153213032102153753121303210)) = box19941_0_gram0_run0 := by decide +kernel

theorem box19941_0_gram0_run : box19941_0_start.bind (run row19941Orientation.signs 26 0x21303210215365712130612032106153215360526032502121303210215332102153213032102153213032102153753121303210) = box19941_0_gram0_run0 :=
  box19941_0_gram0_run0_eq

def box19941_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram0_run0 0 0 1 11 (108791239582945) false).map Grid.toRows)
def box19941_0_gram0_left : Option (Grid 12) := box19941_0_gram0_leftRows.map Grid.ofRows
theorem box19941_0_gram0_left_eq : splitChild? row19941Orientation.signs box19941_0_gram0_run0 0 0 1 11 (108791239582945) false = box19941_0_gram0_left := by decide +kernel

def box19941_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram0_run0 0 0 1 11 (108791239582945) true).map Grid.toRows)
def box19941_0_gram0_right : Option (Grid 12) := box19941_0_gram0_rightRows.map Grid.ofRows
theorem box19941_0_gram0_right_eq : splitChild? row19941Orientation.signs box19941_0_gram0_run0 0 0 1 11 (108791239582945) true = box19941_0_gram0_right := by decide +kernel

def box19941_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram0_left.bind (run row19941Orientation.signs 17 0x65326320612042107253605275326032502121303210215321303210215321303210))).map Grid.toRows)
def box19941_0_gram1_run0 : Option (Grid 12) := box19941_0_gram1_run0Rows.map Grid.ofRows
theorem box19941_0_gram1_run0_eq : (box19941_0_gram0_left.bind (run row19941Orientation.signs 17 0x65326320612042107253605275326032502121303210215321303210215321303210)) = box19941_0_gram1_run0 := by decide +kernel

theorem box19941_0_gram1_run : box19941_0_gram0_left.bind (run row19941Orientation.signs 17 0x65326320612042107253605275326032502121303210215321303210215321303210) = box19941_0_gram1_run0 :=
  box19941_0_gram1_run0_eq

def box19941_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram1_run0 0 0 3 11 (-108791239582945) false).map Grid.toRows)
def box19941_0_gram1_left : Option (Grid 12) := box19941_0_gram1_leftRows.map Grid.ofRows
theorem box19941_0_gram1_left_eq : splitChild? row19941Orientation.signs box19941_0_gram1_run0 0 0 3 11 (-108791239582945) false = box19941_0_gram1_left := by decide +kernel

def box19941_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram1_run0 0 0 3 11 (-108791239582945) true).map Grid.toRows)
def box19941_0_gram1_right : Option (Grid 12) := box19941_0_gram1_rightRows.map Grid.ofRows
theorem box19941_0_gram1_right_eq : splitChild? row19941Orientation.signs box19941_0_gram1_run0 0 0 3 11 (-108791239582945) true = box19941_0_gram1_right := by decide +kernel

def box19941_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_0_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_0_gram2_run0 : Option (Grid 12) := box19941_0_gram2_run0Rows.map Grid.ofRows
theorem box19941_0_gram2_run0_eq : (box19941_0_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_0_gram2_run0 := by decide +kernel

theorem box19941_0_gram2_run : box19941_0_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_0_gram2_run0 :=
  box19941_0_gram2_run0_eq

def box19941_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram2_run0 0 0 4 11 (108791239582945) false).map Grid.toRows)
def box19941_0_gram2_left : Option (Grid 12) := box19941_0_gram2_leftRows.map Grid.ofRows
theorem box19941_0_gram2_left_eq : splitChild? row19941Orientation.signs box19941_0_gram2_run0 0 0 4 11 (108791239582945) false = box19941_0_gram2_left := by decide +kernel

def box19941_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram2_run0 0 0 4 11 (108791239582945) true).map Grid.toRows)
def box19941_0_gram2_right : Option (Grid 12) := box19941_0_gram2_rightRows.map Grid.ofRows
theorem box19941_0_gram2_right_eq : splitChild? row19941Orientation.signs box19941_0_gram2_run0 0 0 4 11 (108791239582945) true = box19941_0_gram2_right := by decide +kernel

theorem box19941_0_gram3_run : box19941_0_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram2_left

def box19941_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram2_left 0 0 1 11 (61200558828427) false).map Grid.toRows)
def box19941_0_gram3_left : Option (Grid 12) := box19941_0_gram3_leftRows.map Grid.ofRows
theorem box19941_0_gram3_left_eq : splitChild? row19941Orientation.signs box19941_0_gram2_left 0 0 1 11 (61200558828427) false = box19941_0_gram3_left := by decide +kernel

def box19941_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram2_left 0 0 1 11 (61200558828427) true).map Grid.toRows)
def box19941_0_gram3_right : Option (Grid 12) := box19941_0_gram3_rightRows.map Grid.ofRows
theorem box19941_0_gram3_right_eq : splitChild? row19941Orientation.signs box19941_0_gram2_left 0 0 1 11 (61200558828427) true = box19941_0_gram3_right := by decide +kernel

theorem box19941_0_gram4_run : box19941_0_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_0_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_0_gram3_left

def box19941_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram3_left 0 0 3 11 (-156381920337463) false).map Grid.toRows)
def box19941_0_gram4_left : Option (Grid 12) := box19941_0_gram4_leftRows.map Grid.ofRows
theorem box19941_0_gram4_left_eq : splitChild? row19941Orientation.signs box19941_0_gram3_left 0 0 3 11 (-156381920337463) false = box19941_0_gram4_left := by decide +kernel

def box19941_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_0_gram3_left 0 0 3 11 (-156381920337463) true).map Grid.toRows)
def box19941_0_gram4_right : Option (Grid 12) := box19941_0_gram4_rightRows.map Grid.ofRows
theorem box19941_0_gram4_right_eq : splitChild? row19941Orientation.signs box19941_0_gram3_left 0 0 3 11 (-156381920337463) true = box19941_0_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
