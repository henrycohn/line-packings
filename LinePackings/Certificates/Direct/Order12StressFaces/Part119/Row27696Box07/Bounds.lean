module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27696_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27696_7_start : Option (Grid 12) := box27696_7_startRows.map Grid.ofRows
theorem box27696_7_start_eq : (some (angleStart row27696Pattern row27696Cuts (206743370393976, 207112806300908))) = box27696_7_start := by decide +kernel

def box27696_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_start.bind (run row27696Orientation.signs 10 0x32102130b386a695739561839863856376818531))).map Grid.toRows)
def box27696_7_gram0_run0 : Option (Grid 12) := box27696_7_gram0_run0Rows.map Grid.ofRows
theorem box27696_7_gram0_run0_eq : (box27696_7_start.bind (run row27696Orientation.signs 10 0x32102130b386a695739561839863856376818531)) = box27696_7_gram0_run0 := by decide +kernel

theorem box27696_7_gram0_run : box27696_7_start.bind (run row27696Orientation.signs 10 0x32102130b386a695739561839863856376818531) = box27696_7_gram0_run0 :=
  box27696_7_gram0_run0_eq

def box27696_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram0_run0 0 0 7 11 (-112712101133979) false).map Grid.toRows)
def box27696_7_gram0_left : Option (Grid 12) := box27696_7_gram0_leftRows.map Grid.ofRows
theorem box27696_7_gram0_left_eq : splitChild? row27696Orientation.signs box27696_7_gram0_run0 0 0 7 11 (-112712101133979) false = box27696_7_gram0_left := by decide +kernel

def box27696_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_7_gram0_run0 0 0 7 11 (-112712101133979) true).map Grid.toRows)
def box27696_7_gram0_right : Option (Grid 12) := box27696_7_gram0_rightRows.map Grid.ofRows
theorem box27696_7_gram0_right_eq : splitChild? row27696Orientation.signs box27696_7_gram0_run0 0 0 7 11 (-112712101133979) true = box27696_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
