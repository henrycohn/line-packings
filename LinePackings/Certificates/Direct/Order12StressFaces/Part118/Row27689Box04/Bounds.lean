module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27689_4_start : Option (Grid 12) := box27689_4_startRows.map Grid.ofRows
theorem box27689_4_start_eq : (some (angleStart row27689Pattern row27689Cuts (205265626766245, 205635062673177))) = box27689_4_start := by decide +kernel

def box27689_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_start.bind (run row27689Orientation.signs 11 0x32102130321021303210b27676b221303210b2764390))).map Grid.toRows)
def box27689_4_gram0_run0 : Option (Grid 12) := box27689_4_gram0_run0Rows.map Grid.ofRows
theorem box27689_4_gram0_run0_eq : (box27689_4_start.bind (run row27689Orientation.signs 11 0x32102130321021303210b27676b221303210b2764390)) = box27689_4_gram0_run0 := by decide +kernel

theorem box27689_4_gram0_run : box27689_4_start.bind (run row27689Orientation.signs 11 0x32102130321021303210b27676b221303210b2764390) = box27689_4_gram0_run0 :=
  box27689_4_gram0_run0_eq

def box27689_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram0_run0 0 0 1 7 (-111770001300544) false).map Grid.toRows)
def box27689_4_gram0_left : Option (Grid 12) := box27689_4_gram0_leftRows.map Grid.ofRows
theorem box27689_4_gram0_left_eq : splitChild? row27689Orientation.signs box27689_4_gram0_run0 0 0 1 7 (-111770001300544) false = box27689_4_gram0_left := by decide +kernel

def box27689_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram0_run0 0 0 1 7 (-111770001300544) true).map Grid.toRows)
def box27689_4_gram0_right : Option (Grid 12) := box27689_4_gram0_rightRows.map Grid.ofRows
theorem box27689_4_gram0_right_eq : splitChild? row27689Orientation.signs box27689_4_gram0_run0 0 0 1 7 (-111770001300544) true = box27689_4_gram0_right := by decide +kernel

theorem box27689_4_gram4_run : box27689_4_gram0_right.bind (run row27689Orientation.signs 0 0x0) = box27689_4_gram0_right :=
  run_from_zero row27689Orientation.signs 0 box27689_4_gram0_right

def box27689_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram0_right 0 0 3 7 (114066519206825) false).map Grid.toRows)
def box27689_4_gram4_left : Option (Grid 12) := box27689_4_gram4_leftRows.map Grid.ofRows
theorem box27689_4_gram4_left_eq : splitChild? row27689Orientation.signs box27689_4_gram0_right 0 0 3 7 (114066519206825) false = box27689_4_gram4_left := by decide +kernel

def box27689_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram0_right 0 0 3 7 (114066519206825) true).map Grid.toRows)
def box27689_4_gram4_right : Option (Grid 12) := box27689_4_gram4_rightRows.map Grid.ofRows
theorem box27689_4_gram4_right_eq : splitChild? row27689Orientation.signs box27689_4_gram0_right 0 0 3 7 (114066519206825) true = box27689_4_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
