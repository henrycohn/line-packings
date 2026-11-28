module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12864_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box12864_11_start : Option (Grid 12) := box12864_11_startRows.map Grid.ofRows
theorem box12864_11_start_eq : (some (angleStart row12864Pattern row12864Cuts (207851678114774, 208221114021707))) = box12864_11_start := by decide +kernel

def box12864_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_start.bind (run row12864Orientation.signs 15 0x2130321074a52130321075baba7540312130321075ba85b743b763b4b173))).map Grid.toRows)
def box12864_11_gram0_run0 : Option (Grid 12) := box12864_11_gram0_run0Rows.map Grid.ofRows
theorem box12864_11_gram0_run0_eq : (box12864_11_start.bind (run row12864Orientation.signs 15 0x2130321074a52130321075baba7540312130321075ba85b743b763b4b173)) = box12864_11_gram0_run0 := by decide +kernel

theorem box12864_11_gram0_run : box12864_11_start.bind (run row12864Orientation.signs 15 0x2130321074a52130321075baba7540312130321075ba85b743b763b4b173) = box12864_11_gram0_run0 :=
  box12864_11_gram0_run0_eq

def box12864_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram0_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
def box12864_11_gram0_left : Option (Grid 12) := box12864_11_gram0_leftRows.map Grid.ofRows
theorem box12864_11_gram0_left_eq : splitChild? row12864Orientation.signs box12864_11_gram0_run0 0 0 4 6 (-116858542213403) false = box12864_11_gram0_left := by decide +kernel

def box12864_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram0_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
def box12864_11_gram0_right : Option (Grid 12) := box12864_11_gram0_rightRows.map Grid.ofRows
theorem box12864_11_gram0_right_eq : splitChild? row12864Orientation.signs box12864_11_gram0_run0 0 0 4 6 (-116858542213403) true = box12864_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
