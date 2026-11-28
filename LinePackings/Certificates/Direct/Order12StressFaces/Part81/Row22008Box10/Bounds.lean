module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22008_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box22008_10_start : Option (Grid 12) := box22008_10_startRows.map Grid.ofRows
theorem box22008_10_start_eq : (some (angleStart row22008Pattern row22008Cuts (208221114021707, 208590549928640))) = box22008_10_start := by decide +kernel

def box22008_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_start.bind (run row22008Orientation.signs 11 0x805150212130321021533210b3a97385215321303210))).map Grid.toRows)
def box22008_10_gram0_run0 : Option (Grid 12) := box22008_10_gram0_run0Rows.map Grid.ofRows
theorem box22008_10_gram0_run0_eq : (box22008_10_start.bind (run row22008Orientation.signs 11 0x805150212130321021533210b3a97385215321303210)) = box22008_10_gram0_run0 := by decide +kernel

theorem box22008_10_gram0_run : box22008_10_start.bind (run row22008Orientation.signs 11 0x805150212130321021533210b3a97385215321303210) = box22008_10_gram0_run0 :=
  box22008_10_gram0_run0_eq

def box22008_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram0_run0 0 0 1 11 (114730453519724) false).map Grid.toRows)
def box22008_10_gram0_left : Option (Grid 12) := box22008_10_gram0_leftRows.map Grid.ofRows
theorem box22008_10_gram0_left_eq : splitChild? row22008Orientation.signs box22008_10_gram0_run0 0 0 1 11 (114730453519724) false = box22008_10_gram0_left := by decide +kernel

def box22008_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_10_gram0_run0 0 0 1 11 (114730453519724) true).map Grid.toRows)
def box22008_10_gram0_right : Option (Grid 12) := box22008_10_gram0_rightRows.map Grid.ofRows
theorem box22008_10_gram0_right_eq : splitChild? row22008Orientation.signs box22008_10_gram0_run0 0 0 1 11 (114730453519724) true = box22008_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
