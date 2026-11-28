module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12271 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12271_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12271Pattern row12271Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box12271_13_start : Option (Grid 12) := box12271_13_startRows.map Grid.ofRows
theorem box12271_13_start_eq : (some (angleStart row12271Pattern row12271Cuts (208590549928640, 208959985835573))) = box12271_13_start := by decide +kernel

def box12271_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_start.bind (run row12271Orientation.signs 13 0xb285213082b5b285321082b5b285213082b564b9b3a8b1a4b052))).map Grid.toRows)
def box12271_13_gram0_run0 : Option (Grid 12) := box12271_13_gram0_run0Rows.map Grid.ofRows
theorem box12271_13_gram0_run0_eq : (box12271_13_start.bind (run row12271Orientation.signs 13 0xb285213082b5b285321082b5b285213082b564b9b3a8b1a4b052)) = box12271_13_gram0_run0 := by decide +kernel

theorem box12271_13_gram0_run : box12271_13_start.bind (run row12271Orientation.signs 13 0xb285213082b5b285321082b5b285213082b564b9b3a8b1a4b052) = box12271_13_gram0_run0 :=
  box12271_13_gram0_run0_eq

def box12271_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram0_run0 0 0 0 11 (19696926516630) false).map Grid.toRows)
def box12271_13_gram0_left : Option (Grid 12) := box12271_13_gram0_leftRows.map Grid.ofRows
theorem box12271_13_gram0_left_eq : splitChild? row12271Orientation.signs box12271_13_gram0_run0 0 0 0 11 (19696926516630) false = box12271_13_gram0_left := by decide +kernel

def box12271_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram0_run0 0 0 0 11 (19696926516630) true).map Grid.toRows)
def box12271_13_gram0_right : Option (Grid 12) := box12271_13_gram0_rightRows.map Grid.ofRows
theorem box12271_13_gram0_right_eq : splitChild? row12271Orientation.signs box12271_13_gram0_run0 0 0 0 11 (19696926516630) true = box12271_13_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
