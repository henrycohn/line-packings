module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30204_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30204_10_start : Option (Grid 12) := box30204_10_startRows.map Grid.ofRows
theorem box30204_10_start_eq : (some (angleStart row30204Pattern row30204Cuts (207851678114774, 208221114021707))) = box30204_10_start := by decide +kernel

def box30204_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_10_start.bind (run row30204Orientation.signs 4 0x98a682a642a66194))).map Grid.toRows)
def box30204_10_gram0_run0 : Option (Grid 12) := box30204_10_gram0_run0Rows.map Grid.ofRows
theorem box30204_10_gram0_run0_eq : (box30204_10_start.bind (run row30204Orientation.signs 4 0x98a682a642a66194)) = box30204_10_gram0_run0 := by decide +kernel

theorem box30204_10_gram0_run : box30204_10_start.bind (run row30204Orientation.signs 4 0x98a682a642a66194) = box30204_10_gram0_run0 :=
  box30204_10_gram0_run0_eq

def box30204_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_10_gram0_run0 0 0 3 4 (80868708554103) false).map Grid.toRows)
def box30204_10_gram0_left : Option (Grid 12) := box30204_10_gram0_leftRows.map Grid.ofRows
theorem box30204_10_gram0_left_eq : splitChild? row30204Orientation.signs box30204_10_gram0_run0 0 0 3 4 (80868708554103) false = box30204_10_gram0_left := by decide +kernel

def box30204_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_10_gram0_run0 0 0 3 4 (80868708554103) true).map Grid.toRows)
def box30204_10_gram0_right : Option (Grid 12) := box30204_10_gram0_rightRows.map Grid.ofRows
theorem box30204_10_gram0_right_eq : splitChild? row30204Orientation.signs box30204_10_gram0_run0 0 0 3 4 (80868708554103) true = box30204_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
