module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27689_7_start : Option (Grid 12) := box27689_7_startRows.map Grid.ofRows
theorem box27689_7_start_eq : (some (angleStart row27689Pattern row27689Cuts (206373934487043, 206743370393976))) = box27689_7_start := by decide +kernel

def box27689_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_start.bind (run row27689Orientation.signs 9 0x76b23210b27676b22130321064b743902130))).map Grid.toRows)
def box27689_7_gram0_run0 : Option (Grid 12) := box27689_7_gram0_run0Rows.map Grid.ofRows
theorem box27689_7_gram0_run0_eq : (box27689_7_start.bind (run row27689Orientation.signs 9 0x76b23210b27676b22130321064b743902130)) = box27689_7_gram0_run0 := by decide +kernel

theorem box27689_7_gram0_run : box27689_7_start.bind (run row27689Orientation.signs 9 0x76b23210b27676b22130321064b743902130) = box27689_7_gram0_run0 :=
  box27689_7_gram0_run0_eq

def box27689_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram0_run0 0 0 1 7 (-113944985933378) false).map Grid.toRows)
def box27689_7_gram0_left : Option (Grid 12) := box27689_7_gram0_leftRows.map Grid.ofRows
theorem box27689_7_gram0_left_eq : splitChild? row27689Orientation.signs box27689_7_gram0_run0 0 0 1 7 (-113944985933378) false = box27689_7_gram0_left := by decide +kernel

def box27689_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram0_run0 0 0 1 7 (-113944985933378) true).map Grid.toRows)
def box27689_7_gram0_right : Option (Grid 12) := box27689_7_gram0_rightRows.map Grid.ofRows
theorem box27689_7_gram0_right_eq : splitChild? row27689Orientation.signs box27689_7_gram0_run0 0 0 1 7 (-113944985933378) true = box27689_7_gram0_right := by decide +kernel

theorem box27689_7_gram4_run : box27689_7_gram0_right.bind (run row27689Orientation.signs 0 0x0) = box27689_7_gram0_right :=
  run_from_zero row27689Orientation.signs 0 box27689_7_gram0_right

def box27689_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram0_right 0 0 3 7 (116139792878994) false).map Grid.toRows)
def box27689_7_gram4_left : Option (Grid 12) := box27689_7_gram4_leftRows.map Grid.ofRows
theorem box27689_7_gram4_left_eq : splitChild? row27689Orientation.signs box27689_7_gram0_right 0 0 3 7 (116139792878994) false = box27689_7_gram4_left := by decide +kernel

def box27689_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram0_right 0 0 3 7 (116139792878994) true).map Grid.toRows)
def box27689_7_gram4_right : Option (Grid 12) := box27689_7_gram4_rightRows.map Grid.ofRows
theorem box27689_7_gram4_right_eq : splitChild? row27689Orientation.signs box27689_7_gram0_right 0 0 3 7 (116139792878994) true = box27689_7_gram4_right := by decide +kernel

theorem box27689_7_gram5_run : box27689_7_gram4_left.bind (run row27689Orientation.signs 0 0x0) = box27689_7_gram4_left :=
  run_from_zero row27689Orientation.signs 0 box27689_7_gram4_left

def box27689_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram4_left 0 0 1 7 (-67545793703079) false).map Grid.toRows)
def box27689_7_gram5_left : Option (Grid 12) := box27689_7_gram5_leftRows.map Grid.ofRows
theorem box27689_7_gram5_left_eq : splitChild? row27689Orientation.signs box27689_7_gram4_left 0 0 1 7 (-67545793703079) false = box27689_7_gram5_left := by decide +kernel

def box27689_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram4_left 0 0 1 7 (-67545793703079) true).map Grid.toRows)
def box27689_7_gram5_right : Option (Grid 12) := box27689_7_gram5_rightRows.map Grid.ofRows
theorem box27689_7_gram5_right_eq : splitChild? row27689Orientation.signs box27689_7_gram4_left 0 0 1 7 (-67545793703079) true = box27689_7_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
