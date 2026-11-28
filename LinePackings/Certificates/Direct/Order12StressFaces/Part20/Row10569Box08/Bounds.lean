module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10569_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box10569_8_start : Option (Grid 12) := box10569_8_startRows.map Grid.ofRows
theorem box10569_8_start_eq : (some (angleStart row10569Pattern row10569Cuts (206743370393976, 207112806300908))) = box10569_8_start := by decide +kernel

def box10569_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_start.bind (run row10569Orientation.signs 18 0xa041403143802130321091a451a4a1744031438021303210a197a0834371403121303210))).map Grid.toRows)
def box10569_8_gram0_run0 : Option (Grid 12) := box10569_8_gram0_run0Rows.map Grid.ofRows
theorem box10569_8_gram0_run0_eq : (box10569_8_start.bind (run row10569Orientation.signs 18 0xa041403143802130321091a451a4a1744031438021303210a197a0834371403121303210)) = box10569_8_gram0_run0 := by decide +kernel

theorem box10569_8_gram0_run : box10569_8_start.bind (run row10569Orientation.signs 18 0xa041403143802130321091a451a4a1744031438021303210a197a0834371403121303210) = box10569_8_gram0_run0 :=
  box10569_8_gram0_run0_eq

def box10569_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram0_run0 0 0 4 11 (-114671920349500) false).map Grid.toRows)
def box10569_8_gram0_left : Option (Grid 12) := box10569_8_gram0_leftRows.map Grid.ofRows
theorem box10569_8_gram0_left_eq : splitChild? row10569Orientation.signs box10569_8_gram0_run0 0 0 4 11 (-114671920349500) false = box10569_8_gram0_left := by decide +kernel

def box10569_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram0_run0 0 0 4 11 (-114671920349500) true).map Grid.toRows)
def box10569_8_gram0_right : Option (Grid 12) := box10569_8_gram0_rightRows.map Grid.ofRows
theorem box10569_8_gram0_right_eq : splitChild? row10569Orientation.signs box10569_8_gram0_run0 0 0 4 11 (-114671920349500) true = box10569_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
