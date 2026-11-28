module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30343 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30343_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30343Pattern row30343Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30343_11_start : Option (Grid 12) := box30343_11_startRows.map Grid.ofRows
theorem box30343_11_start_eq : (some (angleStart row30343Pattern row30343Cuts (207851678114774, 208221114021707))) = box30343_11_start := by decide +kernel

def box30343_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_start.bind (run row30343Orientation.signs 8 0x74ba64a86398ba86a1b471b471937230))).map Grid.toRows)
def box30343_11_gram0_run0 : Option (Grid 12) := box30343_11_gram0_run0Rows.map Grid.ofRows
theorem box30343_11_gram0_run0_eq : (box30343_11_start.bind (run row30343Orientation.signs 8 0x74ba64a86398ba86a1b471b471937230)) = box30343_11_gram0_run0 := by decide +kernel

theorem box30343_11_gram0_run : box30343_11_start.bind (run row30343Orientation.signs 8 0x74ba64a86398ba86a1b471b471937230) = box30343_11_gram0_run0 :=
  box30343_11_gram0_run0_eq

def box30343_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram0_run0 0 0 1 7 (-83770105889317) false).map Grid.toRows)
def box30343_11_gram0_left : Option (Grid 12) := box30343_11_gram0_leftRows.map Grid.ofRows
theorem box30343_11_gram0_left_eq : splitChild? row30343Orientation.signs box30343_11_gram0_run0 0 0 1 7 (-83770105889317) false = box30343_11_gram0_left := by decide +kernel

def box30343_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram0_run0 0 0 1 7 (-83770105889317) true).map Grid.toRows)
def box30343_11_gram0_right : Option (Grid 12) := box30343_11_gram0_rightRows.map Grid.ofRows
theorem box30343_11_gram0_right_eq : splitChild? row30343Orientation.signs box30343_11_gram0_run0 0 0 1 7 (-83770105889317) true = box30343_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
