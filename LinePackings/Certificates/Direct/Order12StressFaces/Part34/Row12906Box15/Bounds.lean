module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12906_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12906_15_start : Option (Grid 12) := box12906_15_startRows.map Grid.ofRows
theorem box12906_15_start_eq : (some (angleStart row12906Pattern row12906Cuts (209329421742506, 209698857649439))) = box12906_15_start := by decide +kernel

def box12906_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_15_start.bind (run row12906Orientation.signs 14 0x2130321042a992a6a29665922130321092a621303210829561a4a564))).map Grid.toRows)
def box12906_15_gram0_run0 : Option (Grid 12) := box12906_15_gram0_run0Rows.map Grid.ofRows
theorem box12906_15_gram0_run0_eq : (box12906_15_start.bind (run row12906Orientation.signs 14 0x2130321042a992a6a29665922130321092a621303210829561a4a564)) = box12906_15_gram0_run0 := by decide +kernel

theorem box12906_15_gram0_run : box12906_15_start.bind (run row12906Orientation.signs 14 0x2130321042a992a6a29665922130321092a621303210829561a4a564) = box12906_15_gram0_run0 :=
  box12906_15_gram0_run0_eq

def box12906_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_15_gram0_run0 0 0 0 6 (119787614801520) false).map Grid.toRows)
def box12906_15_gram0_left : Option (Grid 12) := box12906_15_gram0_leftRows.map Grid.ofRows
theorem box12906_15_gram0_left_eq : splitChild? row12906Orientation.signs box12906_15_gram0_run0 0 0 0 6 (119787614801520) false = box12906_15_gram0_left := by decide +kernel

def box12906_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_15_gram0_run0 0 0 0 6 (119787614801520) true).map Grid.toRows)
def box12906_15_gram0_right : Option (Grid 12) := box12906_15_gram0_rightRows.map Grid.ofRows
theorem box12906_15_gram0_right_eq : splitChild? row12906Orientation.signs box12906_15_gram0_run0 0 0 0 6 (119787614801520) true = box12906_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
