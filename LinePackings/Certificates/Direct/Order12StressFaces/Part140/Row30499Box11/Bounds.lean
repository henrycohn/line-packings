module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30499_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30499_11_start : Option (Grid 12) := box30499_11_startRows.map Grid.ofRows
theorem box30499_11_start_eq : (some (angleStart row30499Pattern row30499Cuts (209329421742506, 209698857649439))) = box30499_11_start := by decide +kernel

def box30499_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_11_start.bind (run row30499Orientation.signs 19 0x63a7a37232a786a2a3823260607270a2a08282a0a07265b742a7549770a63286a0828762a062))).map Grid.toRows)
def box30499_11_gram0_run0 : Option (Grid 12) := box30499_11_gram0_run0Rows.map Grid.ofRows
theorem box30499_11_gram0_run0_eq : (box30499_11_start.bind (run row30499Orientation.signs 19 0x63a7a37232a786a2a3823260607270a2a08282a0a07265b742a7549770a63286a0828762a062)) = box30499_11_gram0_run0 := by decide +kernel

theorem box30499_11_gram0_run : box30499_11_start.bind (run row30499Orientation.signs 19 0x63a7a37232a786a2a3823260607270a2a08282a0a07265b742a7549770a63286a0828762a062) = box30499_11_gram0_run0 :=
  box30499_11_gram0_run0_eq

def box30499_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_11_gram0_run0 0 0 5 10 (80247028800549) false).map Grid.toRows)
def box30499_11_gram0_left : Option (Grid 12) := box30499_11_gram0_leftRows.map Grid.ofRows
theorem box30499_11_gram0_left_eq : splitChild? row30499Orientation.signs box30499_11_gram0_run0 0 0 5 10 (80247028800549) false = box30499_11_gram0_left := by decide +kernel

def box30499_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_11_gram0_run0 0 0 5 10 (80247028800549) true).map Grid.toRows)
def box30499_11_gram0_right : Option (Grid 12) := box30499_11_gram0_rightRows.map Grid.ofRows
theorem box30499_11_gram0_right_eq : splitChild? row30499Orientation.signs box30499_11_gram0_run0 0 0 5 10 (80247028800549) true = box30499_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
