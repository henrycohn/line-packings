module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30327_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box30327_9_start : Option (Grid 12) := box30327_9_startRows.map Grid.ofRows
theorem box30327_9_start_eq : (some (angleStart row30327Pattern row30327Cuts (207112806300908, 207482242207841))) = box30327_9_start := by decide +kernel

def box30327_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_9_start.bind (run row30327Orientation.signs 9 0x218554a153b8a3b753b781b582a542a565a2))).map Grid.toRows)
def box30327_9_gram0_run0 : Option (Grid 12) := box30327_9_gram0_run0Rows.map Grid.ofRows
theorem box30327_9_gram0_run0_eq : (box30327_9_start.bind (run row30327Orientation.signs 9 0x218554a153b8a3b753b781b582a542a565a2)) = box30327_9_gram0_run0 := by decide +kernel

theorem box30327_9_gram0_run : box30327_9_start.bind (run row30327Orientation.signs 9 0x218554a153b8a3b753b781b582a542a565a2) = box30327_9_gram0_run0 :=
  box30327_9_gram0_run0_eq

def box30327_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram0_run0 0 0 0 5 (115399824534877) false).map Grid.toRows)
def box30327_9_gram0_left : Option (Grid 12) := box30327_9_gram0_leftRows.map Grid.ofRows
theorem box30327_9_gram0_left_eq : splitChild? row30327Orientation.signs box30327_9_gram0_run0 0 0 0 5 (115399824534877) false = box30327_9_gram0_left := by decide +kernel

def box30327_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_9_gram0_run0 0 0 0 5 (115399824534877) true).map Grid.toRows)
def box30327_9_gram0_right : Option (Grid 12) := box30327_9_gram0_rightRows.map Grid.ofRows
theorem box30327_9_gram0_right_eq : splitChild? row30327Orientation.signs box30327_9_gram0_run0 0 0 0 5 (115399824534877) true = box30327_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
