module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5498_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box5498_12_start : Option (Grid 12) := box5498_12_startRows.map Grid.ofRows
theorem box5498_12_start_eq : (some (angleStart row5498Pattern row5498Cuts (208221114021707, 208590549928640))) = box5498_12_start := by decide +kernel

def box5498_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_start.bind (run row5498Orientation.signs 8 0xb16371633261213076b383b7b376b49575a476b3))).map Grid.toRows)
def box5498_12_gram0_run0 : Option (Grid 12) := box5498_12_gram0_run0Rows.map Grid.ofRows
theorem box5498_12_gram0_run0_eq : (box5498_12_start.bind (run row5498Orientation.signs 8 0xb16371633261213076b383b7b376b49575a476b3)) = box5498_12_gram0_run0 := by decide +kernel

def box5498_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram0_run0.bind (run row5498Orientation.signs 2 0xb1637163))).map Grid.toRows)
def box5498_12_gram0_run8 : Option (Grid 12) := box5498_12_gram0_run8Rows.map Grid.ofRows
theorem box5498_12_gram0_run8_eq : (box5498_12_gram0_run0.bind (run row5498Orientation.signs 2 0xb1637163)) = box5498_12_gram0_run8 := by decide +kernel

theorem box5498_12_gram0_run : box5498_12_start.bind (run row5498Orientation.signs 10 0xb16371633261213076b383b7b376b49575a476b3) = box5498_12_gram0_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0xb16371633261213076b383b7b376b49575a476b3 box5498_12_gram0_run0_eq (box5498_12_gram0_run8_eq)

def box5498_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram0_run8 0 0 2 8 (-117589355706549) false).map Grid.toRows)
def box5498_12_gram0_left : Option (Grid 12) := box5498_12_gram0_leftRows.map Grid.ofRows
theorem box5498_12_gram0_left_eq : splitChild? row5498Orientation.signs box5498_12_gram0_run8 0 0 2 8 (-117589355706549) false = box5498_12_gram0_left := by decide +kernel

def box5498_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram0_run8 0 0 2 8 (-117589355706549) true).map Grid.toRows)
def box5498_12_gram0_right : Option (Grid 12) := box5498_12_gram0_rightRows.map Grid.ofRows
theorem box5498_12_gram0_right_eq : splitChild? row5498Orientation.signs box5498_12_gram0_run8 0 0 2 8 (-117589355706549) true = box5498_12_gram0_right := by decide +kernel

def box5498_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram0_left.bind (run row5498Orientation.signs 8 0x60322130321072633261213032103261213032103261213032102130))).map Grid.toRows)
def box5498_12_gram1_run0 : Option (Grid 12) := box5498_12_gram1_run0Rows.map Grid.ofRows
theorem box5498_12_gram1_run0_eq : (box5498_12_gram0_left.bind (run row5498Orientation.signs 8 0x60322130321072633261213032103261213032103261213032102130)) = box5498_12_gram1_run0 := by decide +kernel

def box5498_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram1_run0.bind (run row5498Orientation.signs 6 0x603221303210726332612130))).map Grid.toRows)
def box5498_12_gram1_run8 : Option (Grid 12) := box5498_12_gram1_run8Rows.map Grid.ofRows
theorem box5498_12_gram1_run8_eq : (box5498_12_gram1_run0.bind (run row5498Orientation.signs 6 0x603221303210726332612130)) = box5498_12_gram1_run8 := by decide +kernel

theorem box5498_12_gram1_run : box5498_12_gram0_left.bind (run row5498Orientation.signs 14 0x60322130321072633261213032103261213032103261213032102130) = box5498_12_gram1_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x60322130321072633261213032103261213032103261213032102130 box5498_12_gram1_run0_eq (box5498_12_gram1_run8_eq)

def box5498_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram1_run8 0 0 3 8 (115134239152676) false).map Grid.toRows)
def box5498_12_gram1_left : Option (Grid 12) := box5498_12_gram1_leftRows.map Grid.ofRows
theorem box5498_12_gram1_left_eq : splitChild? row5498Orientation.signs box5498_12_gram1_run8 0 0 3 8 (115134239152676) false = box5498_12_gram1_left := by decide +kernel

def box5498_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram1_run8 0 0 3 8 (115134239152676) true).map Grid.toRows)
def box5498_12_gram1_right : Option (Grid 12) := box5498_12_gram1_rightRows.map Grid.ofRows
theorem box5498_12_gram1_right_eq : splitChild? row5498Orientation.signs box5498_12_gram1_run8 0 0 3 8 (115134239152676) true = box5498_12_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
