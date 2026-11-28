module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30343 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30343_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30343Pattern row30343Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box30343_7_start : Option (Grid 12) := box30343_7_startRows.map Grid.ofRows
theorem box30343_7_start_eq : (some (angleStart row30343Pattern row30343Cuts (206373934487043, 206743370393976))) = box30343_7_start := by decide +kernel

def box30343_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_start.bind (run row30343Orientation.signs 11 0x74ba64a86398ba86a986a9b471b4b154719354b17230))).map Grid.toRows)
def box30343_7_gram0_run0 : Option (Grid 12) := box30343_7_gram0_run0Rows.map Grid.ofRows
theorem box30343_7_gram0_run0_eq : (box30343_7_start.bind (run row30343Orientation.signs 11 0x74ba64a86398ba86a986a9b471b4b154719354b17230)) = box30343_7_gram0_run0 := by decide +kernel

theorem box30343_7_gram0_run : box30343_7_start.bind (run row30343Orientation.signs 11 0x74ba64a86398ba86a986a9b471b4b154719354b17230) = box30343_7_gram0_run0 :=
  box30343_7_gram0_run0_eq

def box30343_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram0_run0 0 0 1 7 (-77172030455556) false).map Grid.toRows)
def box30343_7_gram0_left : Option (Grid 12) := box30343_7_gram0_leftRows.map Grid.ofRows
theorem box30343_7_gram0_left_eq : splitChild? row30343Orientation.signs box30343_7_gram0_run0 0 0 1 7 (-77172030455556) false = box30343_7_gram0_left := by decide +kernel

def box30343_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram0_run0 0 0 1 7 (-77172030455556) true).map Grid.toRows)
def box30343_7_gram0_right : Option (Grid 12) := box30343_7_gram0_rightRows.map Grid.ofRows
theorem box30343_7_gram0_right_eq : splitChild? row30343Orientation.signs box30343_7_gram0_run0 0 0 1 7 (-77172030455556) true = box30343_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
