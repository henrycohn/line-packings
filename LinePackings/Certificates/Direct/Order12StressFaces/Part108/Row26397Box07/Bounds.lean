module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26397_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box26397_7_start : Option (Grid 12) := box26397_7_startRows.map Grid.ofRows
theorem box26397_7_start_eq : (some (angleStart row26397Pattern row26397Cuts (206373934487043, 206743370393976))) = box26397_7_start := by decide +kernel

def box26397_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_start.bind (run row26397Orientation.signs 7 0x95a3a04390435261b06160313210))).map Grid.toRows)
def box26397_7_gram0_run0 : Option (Grid 12) := box26397_7_gram0_run0Rows.map Grid.ofRows
theorem box26397_7_gram0_run0_eq : (box26397_7_start.bind (run row26397Orientation.signs 7 0x95a3a04390435261b06160313210)) = box26397_7_gram0_run0 := by decide +kernel

theorem box26397_7_gram0_run : box26397_7_start.bind (run row26397Orientation.signs 7 0x95a3a04390435261b06160313210) = box26397_7_gram0_run0 :=
  box26397_7_gram0_run0_eq

def box26397_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram0_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
def box26397_7_gram0_left : Option (Grid 12) := box26397_7_gram0_leftRows.map Grid.ofRows
theorem box26397_7_gram0_left_eq : splitChild? row26397Orientation.signs box26397_7_gram0_run0 0 0 4 7 (-113944985933378) false = box26397_7_gram0_left := by decide +kernel

def box26397_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram0_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
def box26397_7_gram0_right : Option (Grid 12) := box26397_7_gram0_rightRows.map Grid.ofRows
theorem box26397_7_gram0_right_eq : splitChild? row26397Orientation.signs box26397_7_gram0_run0 0 0 4 7 (-113944985933378) true = box26397_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
