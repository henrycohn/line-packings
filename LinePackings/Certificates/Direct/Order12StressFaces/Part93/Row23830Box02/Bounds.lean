module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23830 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23830_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23830Pattern row23830Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box23830_2_start : Option (Grid 12) := box23830_2_startRows.map Grid.ofRows
theorem box23830_2_start_eq : (some (angleStart row23830Pattern row23830Cuts (204526754952379, 204896190859312))) = box23830_2_start := by decide +kernel

def box23830_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_2_start.bind (run row23830Orientation.signs 11 0x21303210718321537385619443913251649021303210))).map Grid.toRows)
def box23830_2_gram0_run0 : Option (Grid 12) := box23830_2_gram0_run0Rows.map Grid.ofRows
theorem box23830_2_gram0_run0_eq : (box23830_2_start.bind (run row23830Orientation.signs 11 0x21303210718321537385619443913251649021303210)) = box23830_2_gram0_run0 := by decide +kernel

theorem box23830_2_gram0_run : box23830_2_start.bind (run row23830Orientation.signs 11 0x21303210718321537385619443913251649021303210) = box23830_2_gram0_run0 :=
  box23830_2_gram0_run0_eq

def box23830_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram0_run0 0 0 1 11 (110324860391599) false).map Grid.toRows)
def box23830_2_gram0_left : Option (Grid 12) := box23830_2_gram0_leftRows.map Grid.ofRows
theorem box23830_2_gram0_left_eq : splitChild? row23830Orientation.signs box23830_2_gram0_run0 0 0 1 11 (110324860391599) false = box23830_2_gram0_left := by decide +kernel

def box23830_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_2_gram0_run0 0 0 1 11 (110324860391599) true).map Grid.toRows)
def box23830_2_gram0_right : Option (Grid 12) := box23830_2_gram0_rightRows.map Grid.ofRows
theorem box23830_2_gram0_right_eq : splitChild? row23830Orientation.signs box23830_2_gram0_run0 0 0 1 11 (110324860391599) true = box23830_2_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
