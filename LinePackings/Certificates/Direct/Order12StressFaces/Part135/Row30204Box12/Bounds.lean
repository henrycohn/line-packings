module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30204_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30204_12_start : Option (Grid 12) := box30204_12_startRows.map Grid.ofRows
theorem box30204_12_start_eq : (some (angleStart row30204Pattern row30204Cuts (208590549928640, 208959985835573))) = box30204_12_start := by decide +kernel

def box30204_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_start.bind (run row30204Orientation.signs 8 0xa8949864439798a682a642a66194a072))).map Grid.toRows)
def box30204_12_gram0_run0 : Option (Grid 12) := box30204_12_gram0_run0Rows.map Grid.ofRows
theorem box30204_12_gram0_run0_eq : (box30204_12_start.bind (run row30204Orientation.signs 8 0xa8949864439798a682a642a66194a072)) = box30204_12_gram0_run0 := by decide +kernel

theorem box30204_12_gram0_run : box30204_12_start.bind (run row30204Orientation.signs 8 0xa8949864439798a682a642a66194a072) = box30204_12_gram0_run0 :=
  box30204_12_gram0_run0_eq

def box30204_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_12_gram0_run0 0 0 3 4 (80599657819584) false).map Grid.toRows)
def box30204_12_gram0_left : Option (Grid 12) := box30204_12_gram0_leftRows.map Grid.ofRows
theorem box30204_12_gram0_left_eq : splitChild? row30204Orientation.signs box30204_12_gram0_run0 0 0 3 4 (80599657819584) false = box30204_12_gram0_left := by decide +kernel

def box30204_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_12_gram0_run0 0 0 3 4 (80599657819584) true).map Grid.toRows)
def box30204_12_gram0_right : Option (Grid 12) := box30204_12_gram0_rightRows.map Grid.ofRows
theorem box30204_12_gram0_right_eq : splitChild? row30204Orientation.signs box30204_12_gram0_run0 0 0 3 4 (80599657819584) true = box30204_12_gram0_right := by decide +kernel

def box30204_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_12_gram0_left.bind (run row30204Orientation.signs 1 0xa394))).map Grid.toRows)
def box30204_12_gram1_run0 : Option (Grid 12) := box30204_12_gram1_run0Rows.map Grid.ofRows
theorem box30204_12_gram1_run0_eq : (box30204_12_gram0_left.bind (run row30204Orientation.signs 1 0xa394)) = box30204_12_gram1_run0 := by decide +kernel

theorem box30204_12_gram1_run : box30204_12_gram0_left.bind (run row30204Orientation.signs 1 0xa394) = box30204_12_gram1_run0 :=
  box30204_12_gram1_run0_eq

def box30204_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_12_gram1_run0 0 0 3 4 (54140974960956) false).map Grid.toRows)
def box30204_12_gram1_left : Option (Grid 12) := box30204_12_gram1_leftRows.map Grid.ofRows
theorem box30204_12_gram1_left_eq : splitChild? row30204Orientation.signs box30204_12_gram1_run0 0 0 3 4 (54140974960956) false = box30204_12_gram1_left := by decide +kernel

def box30204_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_12_gram1_run0 0 0 3 4 (54140974960956) true).map Grid.toRows)
def box30204_12_gram1_right : Option (Grid 12) := box30204_12_gram1_rightRows.map Grid.ofRows
theorem box30204_12_gram1_right_eq : splitChild? row30204Orientation.signs box30204_12_gram1_run0 0 0 3 4 (54140974960956) true = box30204_12_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
