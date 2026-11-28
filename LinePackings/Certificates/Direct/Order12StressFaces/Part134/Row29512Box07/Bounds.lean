module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box29512_7_start : Option (Grid 12) := box29512_7_startRows.map Grid.ofRows
theorem box29512_7_start_eq : (some (angleStart row29512Pattern row29512Cuts (206373934487043, 206743370393976))) = box29512_7_start := by decide +kernel

def box29512_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_7_start.bind (run row29512Orientation.signs 11 0xa740a98654a350a3a153a04342703270734071407310))).map Grid.toRows)
def box29512_7_gram0_run0 : Option (Grid 12) := box29512_7_gram0_run0Rows.map Grid.ofRows
theorem box29512_7_gram0_run0_eq : (box29512_7_start.bind (run row29512Orientation.signs 11 0xa740a98654a350a3a153a04342703270734071407310)) = box29512_7_gram0_run0 := by decide +kernel

theorem box29512_7_gram0_run : box29512_7_start.bind (run row29512Orientation.signs 11 0xa740a98654a350a3a153a04342703270734071407310) = box29512_7_gram0_run0 :=
  box29512_7_gram0_run0_eq

def box29512_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram0_run0 0 0 4 8 (-113944985933378) false).map Grid.toRows)
def box29512_7_gram0_left : Option (Grid 12) := box29512_7_gram0_leftRows.map Grid.ofRows
theorem box29512_7_gram0_left_eq : splitChild? row29512Orientation.signs box29512_7_gram0_run0 0 0 4 8 (-113944985933378) false = box29512_7_gram0_left := by decide +kernel

def box29512_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_7_gram0_run0 0 0 4 8 (-113944985933378) true).map Grid.toRows)
def box29512_7_gram0_right : Option (Grid 12) := box29512_7_gram0_rightRows.map Grid.ofRows
theorem box29512_7_gram0_right_eq : splitChild? row29512Orientation.signs box29512_7_gram0_run0 0 0 4 8 (-113944985933378) true = box29512_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
