module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11135_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box11135_14_start : Option (Grid 12) := box11135_14_startRows.map Grid.ofRows
theorem box11135_14_start_eq : (some (angleStart row11135Pattern row11135Cuts (208959985835573, 209329421742506))) = box11135_14_start := by decide +kernel

def box11135_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_14_start.bind (run row11135Orientation.signs 6 0xb26565b285b6b265a0427261))).map Grid.toRows)
def box11135_14_gram0_run0 : Option (Grid 12) := box11135_14_gram0_run0Rows.map Grid.ofRows
theorem box11135_14_gram0_run0_eq : (box11135_14_start.bind (run row11135Orientation.signs 6 0xb26565b285b6b265a0427261)) = box11135_14_gram0_run0 := by decide +kernel

theorem box11135_14_gram0_run : box11135_14_start.bind (run row11135Orientation.signs 6 0xb26565b285b6b265a0427261) = box11135_14_gram0_run0 :=
  box11135_14_gram0_run0_eq

def box11135_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram0_run0 0 0 3 6 (114113075241424) false).map Grid.toRows)
def box11135_14_gram0_left : Option (Grid 12) := box11135_14_gram0_leftRows.map Grid.ofRows
theorem box11135_14_gram0_left_eq : splitChild? row11135Orientation.signs box11135_14_gram0_run0 0 0 3 6 (114113075241424) false = box11135_14_gram0_left := by decide +kernel

def box11135_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_14_gram0_run0 0 0 3 6 (114113075241424) true).map Grid.toRows)
def box11135_14_gram0_right : Option (Grid 12) := box11135_14_gram0_rightRows.map Grid.ofRows
theorem box11135_14_gram0_right_eq : splitChild? row11135Orientation.signs box11135_14_gram0_run0 0 0 3 6 (114113075241424) true = box11135_14_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
