module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21109_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box21109_7_start : Option (Grid 12) := box21109_7_startRows.map Grid.ofRows
theorem box21109_7_start_eq : (some (angleStart row21109Pattern row21109Cuts (207482242207841, 207851678114774))) = box21109_7_start := by decide +kernel

def box21109_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_7_start.bind (run row21109Orientation.signs 30 0x705454815021213032108453548121308453215354103210215354325021213032102153213032107485738584752153904332606340213063103210))).map Grid.toRows)
def box21109_7_gram0_run0 : Option (Grid 12) := box21109_7_gram0_run0Rows.map Grid.ofRows
theorem box21109_7_gram0_run0_eq : (box21109_7_start.bind (run row21109Orientation.signs 30 0x705454815021213032108453548121308453215354103210215354325021213032102153213032107485738584752153904332606340213063103210)) = box21109_7_gram0_run0 := by decide +kernel

theorem box21109_7_gram0_run : box21109_7_start.bind (run row21109Orientation.signs 30 0x705454815021213032108453548121308453215354103210215354325021213032102153213032107485738584752153904332606340213063103210) = box21109_7_gram0_run0 :=
  box21109_7_gram0_run0_eq

def box21109_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_7_gram0_run0 0 0 0 7 (143168768554153) false).map Grid.toRows)
def box21109_7_gram0_left : Option (Grid 12) := box21109_7_gram0_leftRows.map Grid.ofRows
theorem box21109_7_gram0_left_eq : splitChild? row21109Orientation.signs box21109_7_gram0_run0 0 0 0 7 (143168768554153) false = box21109_7_gram0_left := by decide +kernel

def box21109_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_7_gram0_run0 0 0 0 7 (143168768554153) true).map Grid.toRows)
def box21109_7_gram0_right : Option (Grid 12) := box21109_7_gram0_rightRows.map Grid.ofRows
theorem box21109_7_gram0_right_eq : splitChild? row21109Orientation.signs box21109_7_gram0_run0 0 0 0 7 (143168768554153) true = box21109_7_gram0_right := by decide +kernel

theorem box21109_7_gram2_run : box21109_7_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_7_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_7_gram0_right

def box21109_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_7_gram0_right 0 0 1 2 (84284520515654) false).map Grid.toRows)
def box21109_7_gram2_left : Option (Grid 12) := box21109_7_gram2_leftRows.map Grid.ofRows
theorem box21109_7_gram2_left_eq : splitChild? row21109Orientation.signs box21109_7_gram0_right 0 0 1 2 (84284520515654) false = box21109_7_gram2_left := by decide +kernel

def box21109_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_7_gram0_right 0 0 1 2 (84284520515654) true).map Grid.toRows)
def box21109_7_gram2_right : Option (Grid 12) := box21109_7_gram2_rightRows.map Grid.ofRows
theorem box21109_7_gram2_right_eq : splitChild? row21109Orientation.signs box21109_7_gram0_right 0 0 1 2 (84284520515654) true = box21109_7_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
