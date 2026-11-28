module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26369_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box26369_12_start : Option (Grid 12) := box26369_12_startRows.map Grid.ofRows
theorem box26369_12_start_eq : (some (angleStart row26369Pattern row26369Cuts (208221114021707, 208590549928640))) = box26369_12_start := by decide +kernel

def box26369_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_start.bind (run row26369Orientation.signs 6 0x549391539043a8b276a28531))).map Grid.toRows)
def box26369_12_gram0_run0 : Option (Grid 12) := box26369_12_gram0_run0Rows.map Grid.ofRows
theorem box26369_12_gram0_run0_eq : (box26369_12_start.bind (run row26369Orientation.signs 6 0x549391539043a8b276a28531)) = box26369_12_gram0_run0 := by decide +kernel

theorem box26369_12_gram0_run : box26369_12_start.bind (run row26369Orientation.signs 6 0x549391539043a8b276a28531) = box26369_12_gram0_run0 :=
  box26369_12_gram0_run0_eq

def box26369_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram0_run0 0 0 0 7 (117589355706549) false).map Grid.toRows)
def box26369_12_gram0_left : Option (Grid 12) := box26369_12_gram0_leftRows.map Grid.ofRows
theorem box26369_12_gram0_left_eq : splitChild? row26369Orientation.signs box26369_12_gram0_run0 0 0 0 7 (117589355706549) false = box26369_12_gram0_left := by decide +kernel

def box26369_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram0_run0 0 0 0 7 (117589355706549) true).map Grid.toRows)
def box26369_12_gram0_right : Option (Grid 12) := box26369_12_gram0_rightRows.map Grid.ofRows
theorem box26369_12_gram0_right_eq : splitChild? row26369Orientation.signs box26369_12_gram0_run0 0 0 0 7 (117589355706549) true = box26369_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
