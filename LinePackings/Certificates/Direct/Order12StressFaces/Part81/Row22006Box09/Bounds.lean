module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22006_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box22006_9_start : Option (Grid 12) := box22006_9_startRows.map Grid.ofRows
theorem box22006_9_start_eq : (some (angleStart row22006Pattern row22006Cuts (207851678114774, 208221114021707))) = box22006_9_start := by decide +kernel

def box22006_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_9_start.bind (run row22006Orientation.signs 16 0x2153805150212130321021533210a3977385718561852153a042946021303210))).map Grid.toRows)
def box22006_9_gram0_run0 : Option (Grid 12) := box22006_9_gram0_run0Rows.map Grid.ofRows
theorem box22006_9_gram0_run0_eq : (box22006_9_start.bind (run row22006Orientation.signs 16 0x2153805150212130321021533210a3977385718561852153a042946021303210)) = box22006_9_gram0_run0 := by decide +kernel

theorem box22006_9_gram0_run : box22006_9_start.bind (run row22006Orientation.signs 16 0x2153805150212130321021533210a3977385718561852153a042946021303210) = box22006_9_gram0_run0 :=
  box22006_9_gram0_run0_eq

def box22006_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram0_run0 0 0 7 11 (-116026646068587) false).map Grid.toRows)
def box22006_9_gram0_left : Option (Grid 12) := box22006_9_gram0_leftRows.map Grid.ofRows
theorem box22006_9_gram0_left_eq : splitChild? row22006Orientation.signs box22006_9_gram0_run0 0 0 7 11 (-116026646068587) false = box22006_9_gram0_left := by decide +kernel

def box22006_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_9_gram0_run0 0 0 7 11 (-116026646068587) true).map Grid.toRows)
def box22006_9_gram0_right : Option (Grid 12) := box22006_9_gram0_rightRows.map Grid.ofRows
theorem box22006_9_gram0_right_eq : splitChild? row22006Orientation.signs box22006_9_gram0_run0 0 0 7 11 (-116026646068587) true = box22006_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
