module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13218_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box13218_13_start : Option (Grid 12) := box13218_13_startRows.map Grid.ofRows
theorem box13218_13_start_eq : (some (angleStart row13218Pattern row13218Cuts (208590549928640, 208959985835573))) = box13218_13_start := by decide +kernel

def box13218_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_start.bind (run row13218Orientation.signs 12 0x213060323260613060328496829564a38763a263a0636592))).map Grid.toRows)
def box13218_13_gram0_run0 : Option (Grid 12) := box13218_13_gram0_run0Rows.map Grid.ofRows
theorem box13218_13_gram0_run0_eq : (box13218_13_start.bind (run row13218Orientation.signs 12 0x213060323260613060328496829564a38763a263a0636592)) = box13218_13_gram0_run0 := by decide +kernel

theorem box13218_13_gram0_run : box13218_13_start.bind (run row13218Orientation.signs 12 0x213060323260613060328496829564a38763a263a0636592) = box13218_13_gram0_run0 :=
  box13218_13_gram0_run0_eq

def box13218_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram0_run0 0 0 1 8 (120321873988820) false).map Grid.toRows)
def box13218_13_gram0_left : Option (Grid 12) := box13218_13_gram0_leftRows.map Grid.ofRows
theorem box13218_13_gram0_left_eq : splitChild? row13218Orientation.signs box13218_13_gram0_run0 0 0 1 8 (120321873988820) false = box13218_13_gram0_left := by decide +kernel

def box13218_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram0_run0 0 0 1 8 (120321873988820) true).map Grid.toRows)
def box13218_13_gram0_right : Option (Grid 12) := box13218_13_gram0_rightRows.map Grid.ofRows
theorem box13218_13_gram0_right_eq : splitChild? row13218Orientation.signs box13218_13_gram0_run0 0 0 1 8 (120321873988820) true = box13218_13_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
