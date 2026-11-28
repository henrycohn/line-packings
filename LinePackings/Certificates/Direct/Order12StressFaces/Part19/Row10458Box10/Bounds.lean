module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10458_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box10458_10_start : Option (Grid 12) := box10458_10_startRows.map Grid.ofRows
theorem box10458_10_start_eq : (some (angleStart row10458Pattern row10458Cuts (208221114021707, 208590549928640))) = box10458_10_start := by decide +kernel

def box10458_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_start.bind (run row10458Orientation.signs 11 0x429692767692427121309276327086bab4a842976372))).map Grid.toRows)
def box10458_10_gram0_run0 : Option (Grid 12) := box10458_10_gram0_run0Rows.map Grid.ofRows
theorem box10458_10_gram0_run0_eq : (box10458_10_start.bind (run row10458Orientation.signs 11 0x429692767692427121309276327086bab4a842976372)) = box10458_10_gram0_run0 := by decide +kernel

theorem box10458_10_gram0_run : box10458_10_start.bind (run row10458Orientation.signs 11 0x429692767692427121309276327086bab4a842976372) = box10458_10_gram0_run0 :=
  box10458_10_gram0_run0_eq

def box10458_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram0_run0 0 0 3 9 (-125259490421124) false).map Grid.toRows)
def box10458_10_gram0_left : Option (Grid 12) := box10458_10_gram0_leftRows.map Grid.ofRows
theorem box10458_10_gram0_left_eq : splitChild? row10458Orientation.signs box10458_10_gram0_run0 0 0 3 9 (-125259490421124) false = box10458_10_gram0_left := by decide +kernel

def box10458_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram0_run0 0 0 3 9 (-125259490421124) true).map Grid.toRows)
def box10458_10_gram0_right : Option (Grid 12) := box10458_10_gram0_rightRows.map Grid.ofRows
theorem box10458_10_gram0_right_eq : splitChild? row10458Orientation.signs box10458_10_gram0_run0 0 0 3 9 (-125259490421124) true = box10458_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
