module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26397_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box26397_8_start : Option (Grid 12) := box26397_8_startRows.map Grid.ofRows
theorem box26397_8_start_eq : (some (angleStart row26397Pattern row26397Cuts (206743370393976, 207112806300908))) = box26397_8_start := by decide +kernel

def box26397_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_start.bind (run row26397Orientation.signs 10 0x75a971b895a3a793a04390435261b06160312160))).map Grid.toRows)
def box26397_8_gram0_run0 : Option (Grid 12) := box26397_8_gram0_run0Rows.map Grid.ofRows
theorem box26397_8_gram0_run0_eq : (box26397_8_start.bind (run row26397Orientation.signs 10 0x75a971b895a3a793a04390435261b06160312160)) = box26397_8_gram0_run0 := by decide +kernel

theorem box26397_8_gram0_run : box26397_8_start.bind (run row26397Orientation.signs 10 0x75a971b895a3a793a04390435261b06160312160) = box26397_8_gram0_run0 :=
  box26397_8_gram0_run0_eq

def box26397_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram0_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
def box26397_8_gram0_left : Option (Grid 12) := box26397_8_gram0_leftRows.map Grid.ofRows
theorem box26397_8_gram0_left_eq : splitChild? row26397Orientation.signs box26397_8_gram0_run0 0 0 4 7 (-114671920349500) false = box26397_8_gram0_left := by decide +kernel

def box26397_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram0_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
def box26397_8_gram0_right : Option (Grid 12) := box26397_8_gram0_rightRows.map Grid.ofRows
theorem box26397_8_gram0_right_eq : splitChild? row26397Orientation.signs box26397_8_gram0_run0 0 0 4 7 (-114671920349500) true = box26397_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
