module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23072_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box23072_9_start : Option (Grid 12) := box23072_9_startRows.map Grid.ofRows
theorem box23072_9_start_eq : (some (angleStart row23072Pattern row23072Cuts (207112806300908, 207482242207841))) = box23072_9_start := by decide +kernel

def box23072_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_start.bind (run row23072Orientation.signs 13 0x718571202153706221303210b275a064215376a2a06264902130))).map Grid.toRows)
def box23072_9_gram0_run0 : Option (Grid 12) := box23072_9_gram0_run0Rows.map Grid.ofRows
theorem box23072_9_gram0_run0_eq : (box23072_9_start.bind (run row23072Orientation.signs 13 0x718571202153706221303210b275a064215376a2a06264902130)) = box23072_9_gram0_run0 := by decide +kernel

theorem box23072_9_gram0_run : box23072_9_start.bind (run row23072Orientation.signs 13 0x718571202153706221303210b275a064215376a2a06264902130) = box23072_9_gram0_run0 :=
  box23072_9_gram0_run0_eq

def box23072_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram0_run0 0 0 1 11 (114872357371953) false).map Grid.toRows)
def box23072_9_gram0_left : Option (Grid 12) := box23072_9_gram0_leftRows.map Grid.ofRows
theorem box23072_9_gram0_left_eq : splitChild? row23072Orientation.signs box23072_9_gram0_run0 0 0 1 11 (114872357371953) false = box23072_9_gram0_left := by decide +kernel

def box23072_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram0_run0 0 0 1 11 (114872357371953) true).map Grid.toRows)
def box23072_9_gram0_right : Option (Grid 12) := box23072_9_gram0_rightRows.map Grid.ofRows
theorem box23072_9_gram0_right_eq : splitChild? row23072Orientation.signs box23072_9_gram0_run0 0 0 1 11 (114872357371953) true = box23072_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
