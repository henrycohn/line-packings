module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30343 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30343_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30343Pattern row30343Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box30343_3_start : Option (Grid 12) := box30343_3_startRows.map Grid.ofRows
theorem box30343_3_start_eq : (some (angleStart row30343Pattern row30343Cuts (204896190859312, 205265626766245))) = box30343_3_start := by decide +kernel

def box30343_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_3_start.bind (run row30343Orientation.signs 17 0x54b1b15454b1b15454b1b154719354b174bab6a86398b3974397ba86a9b471b47230))).map Grid.toRows)
def box30343_3_gram0_run0 : Option (Grid 12) := box30343_3_gram0_run0Rows.map Grid.ofRows
theorem box30343_3_gram0_run0_eq : (box30343_3_start.bind (run row30343Orientation.signs 17 0x54b1b15454b1b15454b1b154719354b174bab6a86398b3974397ba86a9b471b47230)) = box30343_3_gram0_run0 := by decide +kernel

theorem box30343_3_gram0_run : box30343_3_start.bind (run row30343Orientation.signs 17 0x54b1b15454b1b15454b1b154719354b174bab6a86398b3974397ba86a9b471b47230) = box30343_3_gram0_run0 :=
  box30343_3_gram0_run0_eq

def box30343_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram0_run0 0 0 1 7 (-74569780661795) false).map Grid.toRows)
def box30343_3_gram0_left : Option (Grid 12) := box30343_3_gram0_leftRows.map Grid.ofRows
theorem box30343_3_gram0_left_eq : splitChild? row30343Orientation.signs box30343_3_gram0_run0 0 0 1 7 (-74569780661795) false = box30343_3_gram0_left := by decide +kernel

def box30343_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_3_gram0_run0 0 0 1 7 (-74569780661795) true).map Grid.toRows)
def box30343_3_gram0_right : Option (Grid 12) := box30343_3_gram0_rightRows.map Grid.ofRows
theorem box30343_3_gram0_right_eq : splitChild? row30343Orientation.signs box30343_3_gram0_run0 0 0 1 7 (-74569780661795) true = box30343_3_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
