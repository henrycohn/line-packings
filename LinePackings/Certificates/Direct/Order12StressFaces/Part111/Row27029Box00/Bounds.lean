module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box27029_0_start : Option (Grid 12) := box27029_0_startRows.map Grid.ofRows
theorem box27029_0_start_eq : (some (angleStart row27029Pattern row27029Cuts (203787883138514, 204157319045446))) = box27029_0_start := by decide +kernel

def box27029_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_0_start.bind (run row27029Orientation.signs 5 0x54103210b35250212150))).map Grid.toRows)
def box27029_0_gram0_run0 : Option (Grid 12) := box27029_0_gram0_run0Rows.map Grid.ofRows
theorem box27029_0_gram0_run0_eq : (box27029_0_start.bind (run row27029Orientation.signs 5 0x54103210b35250212150)) = box27029_0_gram0_run0 := by decide +kernel

theorem box27029_0_gram0_run : box27029_0_start.bind (run row27029Orientation.signs 5 0x54103210b35250212150) = box27029_0_gram0_run0 :=
  box27029_0_gram0_run0_eq

def box27029_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram0_run0 0 0 3 11 (-101799899968147) false).map Grid.toRows)
def box27029_0_gram0_left : Option (Grid 12) := box27029_0_gram0_leftRows.map Grid.ofRows
theorem box27029_0_gram0_left_eq : splitChild? row27029Orientation.signs box27029_0_gram0_run0 0 0 3 11 (-101799899968147) false = box27029_0_gram0_left := by decide +kernel

def box27029_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram0_run0 0 0 3 11 (-101799899968147) true).map Grid.toRows)
def box27029_0_gram0_right : Option (Grid 12) := box27029_0_gram0_rightRows.map Grid.ofRows
theorem box27029_0_gram0_right_eq : splitChild? row27029Orientation.signs box27029_0_gram0_run0 0 0 3 11 (-101799899968147) true = box27029_0_gram0_right := by decide +kernel

theorem box27029_0_gram4_run : box27029_0_gram0_right.bind (run row27029Orientation.signs 0 0x0) = box27029_0_gram0_right :=
  run_from_zero row27029Orientation.signs 0 box27029_0_gram0_right

def box27029_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram0_right 0 0 1 11 (118048919152326) false).map Grid.toRows)
def box27029_0_gram4_left : Option (Grid 12) := box27029_0_gram4_leftRows.map Grid.ofRows
theorem box27029_0_gram4_left_eq : splitChild? row27029Orientation.signs box27029_0_gram0_right 0 0 1 11 (118048919152326) false = box27029_0_gram4_left := by decide +kernel

def box27029_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_0_gram0_right 0 0 1 11 (118048919152326) true).map Grid.toRows)
def box27029_0_gram4_right : Option (Grid 12) := box27029_0_gram4_rightRows.map Grid.ofRows
theorem box27029_0_gram4_right_eq : splitChild? row27029Orientation.signs box27029_0_gram0_right 0 0 1 11 (118048919152326) true = box27029_0_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
