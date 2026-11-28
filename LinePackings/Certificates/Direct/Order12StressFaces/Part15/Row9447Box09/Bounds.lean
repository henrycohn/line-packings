module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9447 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box9447_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9447Pattern row9447Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box9447_9_start : Option (Grid 12) := box9447_9_startRows.map Grid.ofRows
theorem box9447_9_start_eq : (some (angleStart row9447Pattern row9447Cuts (208590549928640, 208959985835573))) = box9447_9_start := by decide +kernel

def box9447_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_start.bind (run row9447Orientation.signs 15 0x403143104031431040314310b4924031326096b8a3768763b26343616031))).map Grid.toRows)
def box9447_9_gram0_run0 : Option (Grid 12) := box9447_9_gram0_run0Rows.map Grid.ofRows
theorem box9447_9_gram0_run0_eq : (box9447_9_start.bind (run row9447Orientation.signs 15 0x403143104031431040314310b4924031326096b8a3768763b26343616031)) = box9447_9_gram0_run0 := by decide +kernel

theorem box9447_9_gram0_run : box9447_9_start.bind (run row9447Orientation.signs 15 0x403143104031431040314310b4924031326096b8a3768763b26343616031) = box9447_9_gram0_run0 :=
  box9447_9_gram0_run0_eq

def box9447_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram0_run0 0 0 7 8 (117210918677219) false).map Grid.toRows)
def box9447_9_gram0_left : Option (Grid 12) := box9447_9_gram0_leftRows.map Grid.ofRows
theorem box9447_9_gram0_left_eq : splitChild? row9447Orientation.signs box9447_9_gram0_run0 0 0 7 8 (117210918677219) false = box9447_9_gram0_left := by decide +kernel

def box9447_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram0_run0 0 0 7 8 (117210918677219) true).map Grid.toRows)
def box9447_9_gram0_right : Option (Grid 12) := box9447_9_gram0_rightRows.map Grid.ofRows
theorem box9447_9_gram0_right_eq : splitChild? row9447Orientation.signs box9447_9_gram0_run0 0 0 7 8 (117210918677219) true = box9447_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
