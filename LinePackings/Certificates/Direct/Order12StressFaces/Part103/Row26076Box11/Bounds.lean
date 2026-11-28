module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26076 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26076_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26076Pattern row26076Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box26076_11_start : Option (Grid 12) := box26076_11_startRows.map Grid.ofRows
theorem box26076_11_start_eq : (some (angleStart row26076Pattern row26076Cuts (208590549928640, 208959985835573))) = box26076_11_start := by decide +kernel

def box26076_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26076_11_start.bind (run row26076Orientation.signs 3 0xba5384714290))).map Grid.toRows)
def box26076_11_gram0_run0 : Option (Grid 12) := box26076_11_gram0_run0Rows.map Grid.ofRows
theorem box26076_11_gram0_run0_eq : (box26076_11_start.bind (run row26076Orientation.signs 3 0xba5384714290)) = box26076_11_gram0_run0 := by decide +kernel

theorem box26076_11_gram0_run : box26076_11_start.bind (run row26076Orientation.signs 3 0xba5384714290) = box26076_11_gram0_run0 :=
  box26076_11_gram0_run0_eq

def box26076_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_11_gram0_run0 0 0 0 7 (179220962093784) false).map Grid.toRows)
def box26076_11_gram0_left : Option (Grid 12) := box26076_11_gram0_leftRows.map Grid.ofRows
theorem box26076_11_gram0_left_eq : splitChild? row26076Orientation.signs box26076_11_gram0_run0 0 0 0 7 (179220962093784) false = box26076_11_gram0_left := by decide +kernel

def box26076_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26076Orientation.signs box26076_11_gram0_run0 0 0 0 7 (179220962093784) true).map Grid.toRows)
def box26076_11_gram0_right : Option (Grid 12) := box26076_11_gram0_rightRows.map Grid.ofRows
theorem box26076_11_gram0_right_eq : splitChild? row26076Orientation.signs box26076_11_gram0_run0 0 0 0 7 (179220962093784) true = box26076_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
