module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12864_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box12864_10_start : Option (Grid 12) := box12864_10_startRows.map Grid.ofRows
theorem box12864_10_start_eq : (some (angleStart row12864Pattern row12864Cuts (207482242207841, 207851678114774))) = box12864_10_start := by decide +kernel

def box12864_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_start.bind (run row12864Orientation.signs 20 0x2130321074a5ba752130321075ba8295ba7540312130321075ba85b743b7ba7563b4b17321303210))).map Grid.toRows)
def box12864_10_gram0_run0 : Option (Grid 12) := box12864_10_gram0_run0Rows.map Grid.ofRows
theorem box12864_10_gram0_run0_eq : (box12864_10_start.bind (run row12864Orientation.signs 20 0x2130321074a5ba752130321075ba8295ba7540312130321075ba85b743b7ba7563b4b17321303210)) = box12864_10_gram0_run0 := by decide +kernel

theorem box12864_10_gram0_run : box12864_10_start.bind (run row12864Orientation.signs 20 0x2130321074a5ba752130321075ba8295ba7540312130321075ba85b743b7ba7563b4b17321303210) = box12864_10_gram0_run0 :=
  box12864_10_gram0_run0_eq

def box12864_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram0_run0 0 0 4 6 (-116128698489512) false).map Grid.toRows)
def box12864_10_gram0_left : Option (Grid 12) := box12864_10_gram0_leftRows.map Grid.ofRows
theorem box12864_10_gram0_left_eq : splitChild? row12864Orientation.signs box12864_10_gram0_run0 0 0 4 6 (-116128698489512) false = box12864_10_gram0_left := by decide +kernel

def box12864_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram0_run0 0 0 4 6 (-116128698489512) true).map Grid.toRows)
def box12864_10_gram0_right : Option (Grid 12) := box12864_10_gram0_rightRows.map Grid.ofRows
theorem box12864_10_gram0_right_eq : splitChild? row12864Orientation.signs box12864_10_gram0_run0 0 0 4 6 (-116128698489512) true = box12864_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
