module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30243_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30243_12_start : Option (Grid 12) := box30243_12_startRows.map Grid.ofRows
theorem box30243_12_start_eq : (some (angleStart row30243Pattern row30243Cuts (208221114021707, 208590549928640))) = box30243_12_start := by decide +kernel

def box30243_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_start.bind (run row30243Orientation.signs 6 0x318076536153805360534381))).map Grid.toRows)
def box30243_12_gram0_run0 : Option (Grid 12) := box30243_12_gram0_run0Rows.map Grid.ofRows
theorem box30243_12_gram0_run0_eq : (box30243_12_start.bind (run row30243Orientation.signs 6 0x318076536153805360534381)) = box30243_12_gram0_run0 := by decide +kernel

theorem box30243_12_gram0_run : box30243_12_start.bind (run row30243Orientation.signs 6 0x318076536153805360534381) = box30243_12_gram0_run0 :=
  box30243_12_gram0_run0_eq

def box30243_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram0_run0 0 0 3 4 (69002299237205) false).map Grid.toRows)
def box30243_12_gram0_left : Option (Grid 12) := box30243_12_gram0_leftRows.map Grid.ofRows
theorem box30243_12_gram0_left_eq : splitChild? row30243Orientation.signs box30243_12_gram0_run0 0 0 3 4 (69002299237205) false = box30243_12_gram0_left := by decide +kernel

def box30243_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram0_run0 0 0 3 4 (69002299237205) true).map Grid.toRows)
def box30243_12_gram0_right : Option (Grid 12) := box30243_12_gram0_rightRows.map Grid.ofRows
theorem box30243_12_gram0_right_eq : splitChild? row30243Orientation.signs box30243_12_gram0_run0 0 0 3 4 (69002299237205) true = box30243_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
