module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9447 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box9447_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9447Pattern row9447Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box9447_11_start : Option (Grid 12) := box9447_11_startRows.map Grid.ofRows
theorem box9447_11_start_eq : (some (angleStart row9447Pattern row9447Cuts (209329421742506, 209698857649439))) = box9447_11_start := by decide +kernel

def box9447_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_11_start.bind (run row9447Orientation.signs 12 0x403132604310b492403196b8a376a2548763b26343616031))).map Grid.toRows)
def box9447_11_gram0_run0 : Option (Grid 12) := box9447_11_gram0_run0Rows.map Grid.ofRows
theorem box9447_11_gram0_run0_eq : (box9447_11_start.bind (run row9447Orientation.signs 12 0x403132604310b492403196b8a376a2548763b26343616031)) = box9447_11_gram0_run0 := by decide +kernel

theorem box9447_11_gram0_run : box9447_11_start.bind (run row9447Orientation.signs 12 0x403132604310b492403196b8a376a2548763b26343616031) = box9447_11_gram0_run0 :=
  box9447_11_gram0_run0_eq

def box9447_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram0_run0 0 0 7 8 (117282897398217) false).map Grid.toRows)
def box9447_11_gram0_left : Option (Grid 12) := box9447_11_gram0_leftRows.map Grid.ofRows
theorem box9447_11_gram0_left_eq : splitChild? row9447Orientation.signs box9447_11_gram0_run0 0 0 7 8 (117282897398217) false = box9447_11_gram0_left := by decide +kernel

def box9447_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_11_gram0_run0 0 0 7 8 (117282897398217) true).map Grid.toRows)
def box9447_11_gram0_right : Option (Grid 12) := box9447_11_gram0_rightRows.map Grid.ofRows
theorem box9447_11_gram0_right_eq : splitChild? row9447Orientation.signs box9447_11_gram0_run0 0 0 7 8 (117282897398217) true = box9447_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
