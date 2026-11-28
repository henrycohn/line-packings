module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27516 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27516_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27516Pattern row27516Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27516_12_start : Option (Grid 12) := box27516_12_startRows.map Grid.ofRows
theorem box27516_12_start_eq : (some (angleStart row27516Pattern row27516Cuts (208221114021707, 208590549928640))) = box27516_12_start := by decide +kernel

def box27516_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_start.bind (run row27516Orientation.signs 4 0x9184ba539153b261))).map Grid.toRows)
def box27516_12_gram0_run0 : Option (Grid 12) := box27516_12_gram0_run0Rows.map Grid.ofRows
theorem box27516_12_gram0_run0_eq : (box27516_12_start.bind (run row27516Orientation.signs 4 0x9184ba539153b261)) = box27516_12_gram0_run0 := by decide +kernel

theorem box27516_12_gram0_run : box27516_12_start.bind (run row27516Orientation.signs 4 0x9184ba539153b261) = box27516_12_gram0_run0 :=
  box27516_12_gram0_run0_eq

def box27516_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram0_run0 0 0 5 9 (-104770323429332) false).map Grid.toRows)
def box27516_12_gram0_left : Option (Grid 12) := box27516_12_gram0_leftRows.map Grid.ofRows
theorem box27516_12_gram0_left_eq : splitChild? row27516Orientation.signs box27516_12_gram0_run0 0 0 5 9 (-104770323429332) false = box27516_12_gram0_left := by decide +kernel

def box27516_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram0_run0 0 0 5 9 (-104770323429332) true).map Grid.toRows)
def box27516_12_gram0_right : Option (Grid 12) := box27516_12_gram0_rightRows.map Grid.ofRows
theorem box27516_12_gram0_right_eq : splitChild? row27516Orientation.signs box27516_12_gram0_run0 0 0 5 9 (-104770323429332) true = box27516_12_gram0_right := by decide +kernel

theorem box27516_12_gram14_run : box27516_12_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram0_right

def box27516_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram0_right 0 0 1 9 (129464795569416) false).map Grid.toRows)
def box27516_12_gram14_left : Option (Grid 12) := box27516_12_gram14_leftRows.map Grid.ofRows
theorem box27516_12_gram14_left_eq : splitChild? row27516Orientation.signs box27516_12_gram0_right 0 0 1 9 (129464795569416) false = box27516_12_gram14_left := by decide +kernel

def box27516_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram0_right 0 0 1 9 (129464795569416) true).map Grid.toRows)
def box27516_12_gram14_right : Option (Grid 12) := box27516_12_gram14_rightRows.map Grid.ofRows
theorem box27516_12_gram14_right_eq : splitChild? row27516Orientation.signs box27516_12_gram0_right 0 0 1 9 (129464795569416) true = box27516_12_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
