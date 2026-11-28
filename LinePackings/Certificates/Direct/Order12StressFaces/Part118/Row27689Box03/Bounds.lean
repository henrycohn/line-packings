module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27689_3_start : Option (Grid 12) := box27689_3_startRows.map Grid.ofRows
theorem box27689_3_start_eq : (some (angleStart row27689Pattern row27689Cuts (204896190859312, 205265626766245))) = box27689_3_start := by decide +kernel

def box27689_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_3_start.bind (run row27689Orientation.signs 10 0x321076b221303210b27664b797b4439021303210))).map Grid.toRows)
def box27689_3_gram0_run0 : Option (Grid 12) := box27689_3_gram0_run0Rows.map Grid.ofRows
theorem box27689_3_gram0_run0_eq : (box27689_3_start.bind (run row27689Orientation.signs 10 0x321076b221303210b27664b797b4439021303210)) = box27689_3_gram0_run0 := by decide +kernel

theorem box27689_3_gram0_run : box27689_3_start.bind (run row27689Orientation.signs 10 0x321076b221303210b27664b797b4439021303210) = box27689_3_gram0_run0 :=
  box27689_3_gram0_run0_eq

def box27689_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram0_run0 0 0 1 7 (-111046945961444) false).map Grid.toRows)
def box27689_3_gram0_left : Option (Grid 12) := box27689_3_gram0_leftRows.map Grid.ofRows
theorem box27689_3_gram0_left_eq : splitChild? row27689Orientation.signs box27689_3_gram0_run0 0 0 1 7 (-111046945961444) false = box27689_3_gram0_left := by decide +kernel

def box27689_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram0_run0 0 0 1 7 (-111046945961444) true).map Grid.toRows)
def box27689_3_gram0_right : Option (Grid 12) := box27689_3_gram0_rightRows.map Grid.ofRows
theorem box27689_3_gram0_right_eq : splitChild? row27689Orientation.signs box27689_3_gram0_run0 0 0 1 7 (-111046945961444) true = box27689_3_gram0_right := by decide +kernel

theorem box27689_3_gram4_run : box27689_3_gram0_right.bind (run row27689Orientation.signs 0 0x0) = box27689_3_gram0_right :=
  run_from_zero row27689Orientation.signs 0 box27689_3_gram0_right

def box27689_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram0_right 0 0 3 7 (113378073571005) false).map Grid.toRows)
def box27689_3_gram4_left : Option (Grid 12) := box27689_3_gram4_leftRows.map Grid.ofRows
theorem box27689_3_gram4_left_eq : splitChild? row27689Orientation.signs box27689_3_gram0_right 0 0 3 7 (113378073571005) false = box27689_3_gram4_left := by decide +kernel

def box27689_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_3_gram0_right 0 0 3 7 (113378073571005) true).map Grid.toRows)
def box27689_3_gram4_right : Option (Grid 12) := box27689_3_gram4_rightRows.map Grid.ofRows
theorem box27689_3_gram4_right_eq : splitChild? row27689Orientation.signs box27689_3_gram0_right 0 0 3 7 (113378073571005) true = box27689_3_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
