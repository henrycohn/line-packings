module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23973 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23973_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23973Pattern row23973Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box23973_8_start : Option (Grid 12) := box23973_8_startRows.map Grid.ofRows
theorem box23973_8_start_eq : (some (angleStart row23973Pattern row23973Cuts (206743370393976, 207112806300908))) = box23973_8_start := by decide +kernel

def box23973_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_8_start.bind (run row23973Orientation.signs 26 0x324042534051432150212130324040514321502121304253432132402130321042534321213032104251b0418531214021303210))).map Grid.toRows)
def box23973_8_gram0_run0 : Option (Grid 12) := box23973_8_gram0_run0Rows.map Grid.ofRows
theorem box23973_8_gram0_run0_eq : (box23973_8_start.bind (run row23973Orientation.signs 26 0x324042534051432150212130324040514321502121304253432132402130321042534321213032104251b0418531214021303210)) = box23973_8_gram0_run0 := by decide +kernel

theorem box23973_8_gram0_run : box23973_8_start.bind (run row23973Orientation.signs 26 0x324042534051432150212130324040514321502121304253432132402130321042534321213032104251b0418531214021303210) = box23973_8_gram0_run0 :=
  box23973_8_gram0_run0_eq

def box23973_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_8_gram0_run0 0 0 0 7 (156836050794066) false).map Grid.toRows)
def box23973_8_gram0_left : Option (Grid 12) := box23973_8_gram0_leftRows.map Grid.ofRows
theorem box23973_8_gram0_left_eq : splitChild? row23973Orientation.signs box23973_8_gram0_run0 0 0 0 7 (156836050794066) false = box23973_8_gram0_left := by decide +kernel

def box23973_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_8_gram0_run0 0 0 0 7 (156836050794066) true).map Grid.toRows)
def box23973_8_gram0_right : Option (Grid 12) := box23973_8_gram0_rightRows.map Grid.ofRows
theorem box23973_8_gram0_right_eq : splitChild? row23973Orientation.signs box23973_8_gram0_run0 0 0 0 7 (156836050794066) true = box23973_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
