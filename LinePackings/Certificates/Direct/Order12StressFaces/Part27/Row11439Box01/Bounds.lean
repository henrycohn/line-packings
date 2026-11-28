module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box11439_1_start : Option (Grid 12) := box11439_1_startRows.map Grid.ofRows
theorem box11439_1_start_eq : (some (angleStart row11439Pattern row11439Cuts (204157319045446, 204526754952379))) = box11439_1_start := by decide +kernel

def box11439_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_start.bind (run row11439Orientation.signs 4 0x2130637240313270))).map Grid.toRows)
def box11439_1_gram0_run0 : Option (Grid 12) := box11439_1_gram0_run0Rows.map Grid.ofRows
theorem box11439_1_gram0_run0_eq : (box11439_1_start.bind (run row11439Orientation.signs 4 0x2130637240313270)) = box11439_1_gram0_run0 := by decide +kernel

theorem box11439_1_gram0_run : box11439_1_start.bind (run row11439Orientation.signs 4 0x2130637240313270) = box11439_1_gram0_run0 :=
  box11439_1_gram0_run0_eq

def box11439_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram0_run0 0 0 0 5 (109603744591009) false).map Grid.toRows)
def box11439_1_gram0_left : Option (Grid 12) := box11439_1_gram0_leftRows.map Grid.ofRows
theorem box11439_1_gram0_left_eq : splitChild? row11439Orientation.signs box11439_1_gram0_run0 0 0 0 5 (109603744591009) false = box11439_1_gram0_left := by decide +kernel

def box11439_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram0_run0 0 0 0 5 (109603744591009) true).map Grid.toRows)
def box11439_1_gram0_right : Option (Grid 12) := box11439_1_gram0_rightRows.map Grid.ofRows
theorem box11439_1_gram0_right_eq : splitChild? row11439Orientation.signs box11439_1_gram0_run0 0 0 0 5 (109603744591009) true = box11439_1_gram0_right := by decide +kernel

def box11439_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_1_gram0_left.bind (run row11439Orientation.signs 1 0xa052))).map Grid.toRows)
def box11439_1_gram1_run0 : Option (Grid 12) := box11439_1_gram1_run0Rows.map Grid.ofRows
theorem box11439_1_gram1_run0_eq : (box11439_1_gram0_left.bind (run row11439Orientation.signs 1 0xa052)) = box11439_1_gram1_run0 := by decide +kernel

theorem box11439_1_gram1_run : box11439_1_gram0_left.bind (run row11439Orientation.signs 1 0xa052) = box11439_1_gram1_run0 :=
  box11439_1_gram1_run0_eq

def box11439_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram1_run0 0 0 3 10 (-109603744591010) false).map Grid.toRows)
def box11439_1_gram1_left : Option (Grid 12) := box11439_1_gram1_leftRows.map Grid.ofRows
theorem box11439_1_gram1_left_eq : splitChild? row11439Orientation.signs box11439_1_gram1_run0 0 0 3 10 (-109603744591010) false = box11439_1_gram1_left := by decide +kernel

def box11439_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_1_gram1_run0 0 0 3 10 (-109603744591010) true).map Grid.toRows)
def box11439_1_gram1_right : Option (Grid 12) := box11439_1_gram1_rightRows.map Grid.ofRows
theorem box11439_1_gram1_right_eq : splitChild? row11439Orientation.signs box11439_1_gram1_run0 0 0 3 10 (-109603744591010) true = box11439_1_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
