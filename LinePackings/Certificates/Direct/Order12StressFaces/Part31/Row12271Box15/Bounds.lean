module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12271 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12271_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12271Pattern row12271Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12271_15_start : Option (Grid 12) := box12271_15_startRows.map Grid.ofRows
theorem box12271_15_start_eq : (some (angleStart row12271Pattern row12271Cuts (209329421742506, 209698857649439))) = box12271_15_start := by decide +kernel

def box12271_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_start.bind (run row12271Orientation.signs 16 0xb2852130321082b5b2852130321082b5b2852130321082b52130b1a4a083b052))).map Grid.toRows)
def box12271_15_gram0_run0 : Option (Grid 12) := box12271_15_gram0_run0Rows.map Grid.ofRows
theorem box12271_15_gram0_run0_eq : (box12271_15_start.bind (run row12271Orientation.signs 16 0xb2852130321082b5b2852130321082b5b2852130321082b52130b1a4a083b052)) = box12271_15_gram0_run0 := by decide +kernel

theorem box12271_15_gram0_run : box12271_15_start.bind (run row12271Orientation.signs 16 0xb2852130321082b5b2852130321082b5b2852130321082b52130b1a4a083b052) = box12271_15_gram0_run0 :=
  box12271_15_gram0_run0_eq

def box12271_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram0_run0 0 0 0 11 (21395451713758) false).map Grid.toRows)
def box12271_15_gram0_left : Option (Grid 12) := box12271_15_gram0_leftRows.map Grid.ofRows
theorem box12271_15_gram0_left_eq : splitChild? row12271Orientation.signs box12271_15_gram0_run0 0 0 0 11 (21395451713758) false = box12271_15_gram0_left := by decide +kernel

def box12271_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram0_run0 0 0 0 11 (21395451713758) true).map Grid.toRows)
def box12271_15_gram0_right : Option (Grid 12) := box12271_15_gram0_rightRows.map Grid.ofRows
theorem box12271_15_gram0_right_eq : splitChild? row12271Orientation.signs box12271_15_gram0_run0 0 0 0 11 (21395451713758) true = box12271_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
