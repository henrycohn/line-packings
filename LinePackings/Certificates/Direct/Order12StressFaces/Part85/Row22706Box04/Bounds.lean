module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box22706_4_start : Option (Grid 12) := box22706_4_startRows.map Grid.ofRows
theorem box22706_4_start_eq : (some (angleStart row22706Pattern row22706Cuts (205265626766245, 205635062673177))) = box22706_4_start := by decide +kernel

def box22706_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_start.bind (run row22706Orientation.signs 10 0x8051502121303210215385718531649021303210))).map Grid.toRows)
def box22706_4_gram0_run0 : Option (Grid 12) := box22706_4_gram0_run0Rows.map Grid.ofRows
theorem box22706_4_gram0_run0_eq : (box22706_4_start.bind (run row22706Orientation.signs 10 0x8051502121303210215385718531649021303210)) = box22706_4_gram0_run0 := by decide +kernel

theorem box22706_4_gram0_run : box22706_4_start.bind (run row22706Orientation.signs 10 0x8051502121303210215385718531649021303210) = box22706_4_gram0_run0 :=
  box22706_4_gram0_run0_eq

def box22706_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram0_run0 0 0 4 5 (114066519206825) false).map Grid.toRows)
def box22706_4_gram0_left : Option (Grid 12) := box22706_4_gram0_leftRows.map Grid.ofRows
theorem box22706_4_gram0_left_eq : splitChild? row22706Orientation.signs box22706_4_gram0_run0 0 0 4 5 (114066519206825) false = box22706_4_gram0_left := by decide +kernel

def box22706_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram0_run0 0 0 4 5 (114066519206825) true).map Grid.toRows)
def box22706_4_gram0_right : Option (Grid 12) := box22706_4_gram0_rightRows.map Grid.ofRows
theorem box22706_4_gram0_right_eq : splitChild? row22706Orientation.signs box22706_4_gram0_run0 0 0 4 5 (114066519206825) true = box22706_4_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
