module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box28022_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box28022_15_start : Option (Grid 12) := box28022_15_startRows.map Grid.ofRows
theorem box28022_15_start_eq : (some (angleStart row28022Pattern row28022Cuts (209329421742506, 209698857649439))) = box28022_15_start := by decide +kernel

def box28022_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_15_start.bind (run row28022Orientation.signs 6 0xa153a053a043869186406340))).map Grid.toRows)
def box28022_15_gram0_run0 : Option (Grid 12) := box28022_15_gram0_run0Rows.map Grid.ofRows
theorem box28022_15_gram0_run0_eq : (box28022_15_start.bind (run row28022Orientation.signs 6 0xa153a053a043869186406340)) = box28022_15_gram0_run0 := by decide +kernel

theorem box28022_15_gram0_run : box28022_15_start.bind (run row28022Orientation.signs 6 0xa153a053a043869186406340) = box28022_15_gram0_run0 :=
  box28022_15_gram0_run0_eq

def box28022_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram0_run0 0 0 3 11 (-119787614801521) false).map Grid.toRows)
def box28022_15_gram0_left : Option (Grid 12) := box28022_15_gram0_leftRows.map Grid.ofRows
theorem box28022_15_gram0_left_eq : splitChild? row28022Orientation.signs box28022_15_gram0_run0 0 0 3 11 (-119787614801521) false = box28022_15_gram0_left := by decide +kernel

def box28022_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_15_gram0_run0 0 0 3 11 (-119787614801521) true).map Grid.toRows)
def box28022_15_gram0_right : Option (Grid 12) := box28022_15_gram0_rightRows.map Grid.ofRows
theorem box28022_15_gram0_right_eq : splitChild? row28022Orientation.signs box28022_15_gram0_run0 0 0 3 11 (-119787614801521) true = box28022_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
