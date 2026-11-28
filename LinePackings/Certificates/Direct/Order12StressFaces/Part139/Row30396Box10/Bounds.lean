module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30396_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30396_10_start : Option (Grid 12) := box30396_10_startRows.map Grid.ofRows
theorem box30396_10_start_eq : (some (angleStart row30396Pattern row30396Cuts (208221114021707, 208590549928640))) = box30396_10_start := by decide +kernel

def box30396_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_10_start.bind (run row30396Orientation.signs 7 0x6032326075b9b6977263a0637063))).map Grid.toRows)
def box30396_10_gram0_run0 : Option (Grid 12) := box30396_10_gram0_run0Rows.map Grid.ofRows
theorem box30396_10_gram0_run0_eq : (box30396_10_start.bind (run row30396Orientation.signs 7 0x6032326075b9b6977263a0637063)) = box30396_10_gram0_run0 := by decide +kernel

theorem box30396_10_gram0_run : box30396_10_start.bind (run row30396Orientation.signs 7 0x6032326075b9b6977263a0637063) = box30396_10_gram0_run0 :=
  box30396_10_gram0_run0_eq

def box30396_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_10_gram0_run0 0 0 0 6 (70041860138305) false).map Grid.toRows)
def box30396_10_gram0_left : Option (Grid 12) := box30396_10_gram0_leftRows.map Grid.ofRows
theorem box30396_10_gram0_left_eq : splitChild? row30396Orientation.signs box30396_10_gram0_run0 0 0 0 6 (70041860138305) false = box30396_10_gram0_left := by decide +kernel

def box30396_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_10_gram0_run0 0 0 0 6 (70041860138305) true).map Grid.toRows)
def box30396_10_gram0_right : Option (Grid 12) := box30396_10_gram0_rightRows.map Grid.ofRows
theorem box30396_10_gram0_right_eq : splitChild? row30396Orientation.signs box30396_10_gram0_run0 0 0 0 6 (70041860138305) true = box30396_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
