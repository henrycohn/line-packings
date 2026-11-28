module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box29512_8_start : Option (Grid 12) := box29512_8_startRows.map Grid.ofRows
theorem box29512_8_start_eq : (some (angleStart row29512Pattern row29512Cuts (206743370393976, 207112806300908))) = box29512_8_start := by decide +kernel

def box29512_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_start.bind (run row29512Orientation.signs 10 0xa740a98654a3a153a04342703270734071407310))).map Grid.toRows)
def box29512_8_gram0_run0 : Option (Grid 12) := box29512_8_gram0_run0Rows.map Grid.ofRows
theorem box29512_8_gram0_run0_eq : (box29512_8_start.bind (run row29512Orientation.signs 10 0xa740a98654a3a153a04342703270734071407310)) = box29512_8_gram0_run0 := by decide +kernel

theorem box29512_8_gram0_run : box29512_8_start.bind (run row29512Orientation.signs 10 0xa740a98654a3a153a04342703270734071407310) = box29512_8_gram0_run0 :=
  box29512_8_gram0_run0_eq

def box29512_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram0_run0 0 0 4 8 (-114671920349500) false).map Grid.toRows)
def box29512_8_gram0_left : Option (Grid 12) := box29512_8_gram0_leftRows.map Grid.ofRows
theorem box29512_8_gram0_left_eq : splitChild? row29512Orientation.signs box29512_8_gram0_run0 0 0 4 8 (-114671920349500) false = box29512_8_gram0_left := by decide +kernel

def box29512_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram0_run0 0 0 4 8 (-114671920349500) true).map Grid.toRows)
def box29512_8_gram0_right : Option (Grid 12) := box29512_8_gram0_rightRows.map Grid.ofRows
theorem box29512_8_gram0_right_eq : splitChild? row29512Orientation.signs box29512_8_gram0_run0 0 0 4 8 (-114671920349500) true = box29512_8_gram0_right := by decide +kernel

theorem box29512_8_gram36_run : box29512_8_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram0_right

def box29512_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram0_right 0 0 0 8 (116833522949415) false).map Grid.toRows)
def box29512_8_gram36_left : Option (Grid 12) := box29512_8_gram36_leftRows.map Grid.ofRows
theorem box29512_8_gram36_left_eq : splitChild? row29512Orientation.signs box29512_8_gram0_right 0 0 0 8 (116833522949415) false = box29512_8_gram36_left := by decide +kernel

def box29512_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram0_right 0 0 0 8 (116833522949415) true).map Grid.toRows)
def box29512_8_gram36_right : Option (Grid 12) := box29512_8_gram36_rightRows.map Grid.ofRows
theorem box29512_8_gram36_right_eq : splitChild? row29512Orientation.signs box29512_8_gram0_right 0 0 0 8 (116833522949415) true = box29512_8_gram36_right := by decide +kernel

theorem box29512_8_gram38_run : box29512_8_gram36_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram36_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram36_right

def box29512_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram36_right 0 0 4 8 (-68451477373796) false).map Grid.toRows)
def box29512_8_gram38_left : Option (Grid 12) := box29512_8_gram38_leftRows.map Grid.ofRows
theorem box29512_8_gram38_left_eq : splitChild? row29512Orientation.signs box29512_8_gram36_right 0 0 4 8 (-68451477373796) false = box29512_8_gram38_left := by decide +kernel

def box29512_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram36_right 0 0 4 8 (-68451477373796) true).map Grid.toRows)
def box29512_8_gram38_right : Option (Grid 12) := box29512_8_gram38_rightRows.map Grid.ofRows
theorem box29512_8_gram38_right_eq : splitChild? row29512Orientation.signs box29512_8_gram36_right 0 0 4 8 (-68451477373796) true = box29512_8_gram38_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
