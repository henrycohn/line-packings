module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5498_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box5498_8_start : Option (Grid 12) := box5498_8_startRows.map Grid.ofRows
theorem box5498_8_start_eq : (some (angleStart row5498Pattern row5498Cuts (206743370393976, 207112806300908))) = box5498_8_start := by decide +kernel

def box5498_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_start.bind (run row5498Orientation.signs 8 0xb16371633261213076b33261b376b49575a476b3))).map Grid.toRows)
def box5498_8_gram0_run0 : Option (Grid 12) := box5498_8_gram0_run0Rows.map Grid.ofRows
theorem box5498_8_gram0_run0_eq : (box5498_8_start.bind (run row5498Orientation.signs 8 0xb16371633261213076b33261b376b49575a476b3)) = box5498_8_gram0_run0 := by decide +kernel

def box5498_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_8_gram0_run0.bind (run row5498Orientation.signs 2 0xb1637163))).map Grid.toRows)
def box5498_8_gram0_run8 : Option (Grid 12) := box5498_8_gram0_run8Rows.map Grid.ofRows
theorem box5498_8_gram0_run8_eq : (box5498_8_gram0_run0.bind (run row5498Orientation.signs 2 0xb1637163)) = box5498_8_gram0_run8 := by decide +kernel

theorem box5498_8_gram0_run : box5498_8_start.bind (run row5498Orientation.signs 10 0xb16371633261213076b33261b376b49575a476b3) = box5498_8_gram0_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0xb16371633261213076b33261b376b49575a476b3 box5498_8_gram0_run0_eq (box5498_8_gram0_run8_eq)

def box5498_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram0_run8 0 0 2 8 (-114671920349500) false).map Grid.toRows)
def box5498_8_gram0_left : Option (Grid 12) := box5498_8_gram0_leftRows.map Grid.ofRows
theorem box5498_8_gram0_left_eq : splitChild? row5498Orientation.signs box5498_8_gram0_run8 0 0 2 8 (-114671920349500) false = box5498_8_gram0_left := by decide +kernel

def box5498_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_8_gram0_run8 0 0 2 8 (-114671920349500) true).map Grid.toRows)
def box5498_8_gram0_right : Option (Grid 12) := box5498_8_gram0_rightRows.map Grid.ofRows
theorem box5498_8_gram0_right_eq : splitChild? row5498Orientation.signs box5498_8_gram0_run8 0 0 2 8 (-114671920349500) true = box5498_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
