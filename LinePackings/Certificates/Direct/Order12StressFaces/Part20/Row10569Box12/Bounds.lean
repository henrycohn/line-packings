module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10569_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box10569_12_start : Option (Grid 12) := box10569_12_startRows.map Grid.ofRows
theorem box10569_12_start_eq : (some (angleStart row10569Pattern row10569Cuts (208221114021707, 208590549928640))) = box10569_12_start := by decide +kernel

def box10569_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_start.bind (run row10569Orientation.signs 12 0x21303210a0412130321091a451a4a174b4a8a19792a6a083))).map Grid.toRows)
def box10569_12_gram0_run0 : Option (Grid 12) := box10569_12_gram0_run0Rows.map Grid.ofRows
theorem box10569_12_gram0_run0_eq : (box10569_12_start.bind (run row10569Orientation.signs 12 0x21303210a0412130321091a451a4a174b4a8a19792a6a083)) = box10569_12_gram0_run0 := by decide +kernel

theorem box10569_12_gram0_run : box10569_12_start.bind (run row10569Orientation.signs 12 0x21303210a0412130321091a451a4a174b4a8a19792a6a083) = box10569_12_gram0_run0 :=
  box10569_12_gram0_run0_eq

def box10569_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram0_run0 0 0 4 11 (-115134239152676) false).map Grid.toRows)
def box10569_12_gram0_left : Option (Grid 12) := box10569_12_gram0_leftRows.map Grid.ofRows
theorem box10569_12_gram0_left_eq : splitChild? row10569Orientation.signs box10569_12_gram0_run0 0 0 4 11 (-115134239152676) false = box10569_12_gram0_left := by decide +kernel

def box10569_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram0_run0 0 0 4 11 (-115134239152676) true).map Grid.toRows)
def box10569_12_gram0_right : Option (Grid 12) := box10569_12_gram0_rightRows.map Grid.ofRows
theorem box10569_12_gram0_right_eq : splitChild? row10569Orientation.signs box10569_12_gram0_run0 0 0 4 11 (-115134239152676) true = box10569_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
