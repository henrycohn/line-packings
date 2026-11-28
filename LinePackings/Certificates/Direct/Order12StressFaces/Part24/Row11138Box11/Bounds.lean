module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11138_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box11138_11_start : Option (Grid 12) := box11138_11_startRows.map Grid.ofRows
theorem box11138_11_start_eq : (some (angleStart row11138Pattern row11138Cuts (207851678114774, 208221114021707))) = box11138_11_start := by decide +kernel

def box11138_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_start.bind (run row11138Orientation.signs 2 0xa0427261))).map Grid.toRows)
def box11138_11_gram0_run0 : Option (Grid 12) := box11138_11_gram0_run0Rows.map Grid.ofRows
theorem box11138_11_gram0_run0_eq : (box11138_11_start.bind (run row11138Orientation.signs 2 0xa0427261)) = box11138_11_gram0_run0 := by decide +kernel

theorem box11138_11_gram0_run : box11138_11_start.bind (run row11138Orientation.signs 2 0xa0427261) = box11138_11_gram0_run0 :=
  box11138_11_gram0_run0_eq

def box11138_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram0_run0 0 0 4 7 (-128646254042440) false).map Grid.toRows)
def box11138_11_gram0_left : Option (Grid 12) := box11138_11_gram0_leftRows.map Grid.ofRows
theorem box11138_11_gram0_left_eq : splitChild? row11138Orientation.signs box11138_11_gram0_run0 0 0 4 7 (-128646254042440) false = box11138_11_gram0_left := by decide +kernel

def box11138_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram0_run0 0 0 4 7 (-128646254042440) true).map Grid.toRows)
def box11138_11_gram0_right : Option (Grid 12) := box11138_11_gram0_rightRows.map Grid.ofRows
theorem box11138_11_gram0_right_eq : splitChild? row11138Orientation.signs box11138_11_gram0_run0 0 0 4 7 (-128646254042440) true = box11138_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
