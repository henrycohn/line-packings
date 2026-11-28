module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29715_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box29715_14_start : Option (Grid 12) := box29715_14_startRows.map Grid.ofRows
theorem box29715_14_start_eq : (some (angleStart row29715Pattern row29715Cuts (209329421742506, 209698857649439))) = box29715_14_start := by decide +kernel

def box29715_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_start.bind (run row29715Orientation.signs 2 0x43919486))).map Grid.toRows)
def box29715_14_gram0_run0 : Option (Grid 12) := box29715_14_gram0_run0Rows.map Grid.ofRows
theorem box29715_14_gram0_run0_eq : (box29715_14_start.bind (run row29715Orientation.signs 2 0x43919486)) = box29715_14_gram0_run0 := by decide +kernel

theorem box29715_14_gram0_run : box29715_14_start.bind (run row29715Orientation.signs 2 0x43919486) = box29715_14_gram0_run0 :=
  box29715_14_gram0_run0_eq

def box29715_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram0_run0 0 0 2 4 (-107736823940160) false).map Grid.toRows)
def box29715_14_gram0_left : Option (Grid 12) := box29715_14_gram0_leftRows.map Grid.ofRows
theorem box29715_14_gram0_left_eq : splitChild? row29715Orientation.signs box29715_14_gram0_run0 0 0 2 4 (-107736823940160) false = box29715_14_gram0_left := by decide +kernel

def box29715_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram0_run0 0 0 2 4 (-107736823940160) true).map Grid.toRows)
def box29715_14_gram0_right : Option (Grid 12) := box29715_14_gram0_rightRows.map Grid.ofRows
theorem box29715_14_gram0_right_eq : splitChild? row29715Orientation.signs box29715_14_gram0_run0 0 0 2 4 (-107736823940160) true = box29715_14_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
