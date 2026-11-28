module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28422 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box28422_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28422Pattern row28422Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box28422_11_start : Option (Grid 12) := box28422_11_startRows.map Grid.ofRows
theorem box28422_11_start_eq : (some (angleStart row28422Pattern row28422Cuts (207851678114774, 208221114021707))) = box28422_11_start := by decide +kernel

def box28422_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_start.bind (run row28422Orientation.signs 8 0x54a3a153a053a0439043953121303210))).map Grid.toRows)
def box28422_11_gram0_run0 : Option (Grid 12) := box28422_11_gram0_run0Rows.map Grid.ofRows
theorem box28422_11_gram0_run0_eq : (box28422_11_start.bind (run row28422Orientation.signs 8 0x54a3a153a053a0439043953121303210)) = box28422_11_gram0_run0 := by decide +kernel

theorem box28422_11_gram0_run : box28422_11_start.bind (run row28422Orientation.signs 8 0x54a3a153a053a0439043953121303210) = box28422_11_gram0_run0 :=
  box28422_11_gram0_run0_eq

def box28422_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram0_run0 0 0 0 7 (116858542213402) false).map Grid.toRows)
def box28422_11_gram0_left : Option (Grid 12) := box28422_11_gram0_leftRows.map Grid.ofRows
theorem box28422_11_gram0_left_eq : splitChild? row28422Orientation.signs box28422_11_gram0_run0 0 0 0 7 (116858542213402) false = box28422_11_gram0_left := by decide +kernel

def box28422_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram0_run0 0 0 0 7 (116858542213402) true).map Grid.toRows)
def box28422_11_gram0_right : Option (Grid 12) := box28422_11_gram0_rightRows.map Grid.ofRows
theorem box28422_11_gram0_right_eq : splitChild? row28422Orientation.signs box28422_11_gram0_run0 0 0 0 7 (116858542213402) true = box28422_11_gram0_right := by decide +kernel

theorem box28422_11_gram6_run : box28422_11_gram0_right.bind (run row28422Orientation.signs 0 0x0) = box28422_11_gram0_right :=
  run_from_zero row28422Orientation.signs 0 box28422_11_gram0_right

def box28422_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram0_right 0 0 4 7 (-116858542213403) false).map Grid.toRows)
def box28422_11_gram6_left : Option (Grid 12) := box28422_11_gram6_leftRows.map Grid.ofRows
theorem box28422_11_gram6_left_eq : splitChild? row28422Orientation.signs box28422_11_gram0_right 0 0 4 7 (-116858542213403) false = box28422_11_gram6_left := by decide +kernel

def box28422_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram0_right 0 0 4 7 (-116858542213403) true).map Grid.toRows)
def box28422_11_gram6_right : Option (Grid 12) := box28422_11_gram6_rightRows.map Grid.ofRows
theorem box28422_11_gram6_right_eq : splitChild? row28422Orientation.signs box28422_11_gram0_right 0 0 4 7 (-116858542213403) true = box28422_11_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
