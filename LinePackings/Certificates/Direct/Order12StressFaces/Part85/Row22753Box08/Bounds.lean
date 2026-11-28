module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22753 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22753_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22753Pattern row22753Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box22753_8_start : Option (Grid 12) := box22753_8_startRows.map Grid.ofRows
theorem box22753_8_start_eq : (some (angleStart row22753Pattern row22753Cuts (209329421742506, 209698857649439))) = box22753_8_start := by decide +kernel

def box22753_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_8_start.bind (run row22753Orientation.signs 19 0xb1a5b532a132a341321021303210a395a1428671537143714361735121602130641063103210))).map Grid.toRows)
def box22753_8_gram0_run0 : Option (Grid 12) := box22753_8_gram0_run0Rows.map Grid.ofRows
theorem box22753_8_gram0_run0_eq : (box22753_8_start.bind (run row22753Orientation.signs 19 0xb1a5b532a132a341321021303210a395a1428671537143714361735121602130641063103210)) = box22753_8_gram0_run0 := by decide +kernel

theorem box22753_8_gram0_run : box22753_8_start.bind (run row22753Orientation.signs 19 0xb1a5b532a132a341321021303210a395a1428671537143714361735121602130641063103210) = box22753_8_gram0_run0 :=
  box22753_8_gram0_run0_eq

def box22753_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_8_gram0_run0 0 0 1 2 (89846567047177) false).map Grid.toRows)
def box22753_8_gram0_left : Option (Grid 12) := box22753_8_gram0_leftRows.map Grid.ofRows
theorem box22753_8_gram0_left_eq : splitChild? row22753Orientation.signs box22753_8_gram0_run0 0 0 1 2 (89846567047177) false = box22753_8_gram0_left := by decide +kernel

def box22753_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_8_gram0_run0 0 0 1 2 (89846567047177) true).map Grid.toRows)
def box22753_8_gram0_right : Option (Grid 12) := box22753_8_gram0_rightRows.map Grid.ofRows
theorem box22753_8_gram0_right_eq : splitChild? row22753Orientation.signs box22753_8_gram0_run0 0 0 1 2 (89846567047177) true = box22753_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
