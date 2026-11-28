module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30396_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30396_11_start : Option (Grid 12) := box30396_11_startRows.map Grid.ofRows
theorem box30396_11_start_eq : (some (angleStart row30396Pattern row30396Cuts (208590549928640, 208959985835573))) = box30396_11_start := by decide +kernel

def box30396_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_11_start.bind (run row30396Orientation.signs 9 0x603275b9b69782953295a2637263a0637063))).map Grid.toRows)
def box30396_11_gram0_run0 : Option (Grid 12) := box30396_11_gram0_run0Rows.map Grid.ofRows
theorem box30396_11_gram0_run0_eq : (box30396_11_start.bind (run row30396Orientation.signs 9 0x603275b9b69782953295a2637263a0637063)) = box30396_11_gram0_run0 := by decide +kernel

theorem box30396_11_gram0_run : box30396_11_start.bind (run row30396Orientation.signs 9 0x603275b9b69782953295a2637263a0637063) = box30396_11_gram0_run0 :=
  box30396_11_gram0_run0_eq

def box30396_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_11_gram0_run0 0 0 0 6 (70338764446860) false).map Grid.toRows)
def box30396_11_gram0_left : Option (Grid 12) := box30396_11_gram0_leftRows.map Grid.ofRows
theorem box30396_11_gram0_left_eq : splitChild? row30396Orientation.signs box30396_11_gram0_run0 0 0 0 6 (70338764446860) false = box30396_11_gram0_left := by decide +kernel

def box30396_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_11_gram0_run0 0 0 0 6 (70338764446860) true).map Grid.toRows)
def box30396_11_gram0_right : Option (Grid 12) := box30396_11_gram0_rightRows.map Grid.ofRows
theorem box30396_11_gram0_right_eq : splitChild? row30396Orientation.signs box30396_11_gram0_run0 0 0 0 6 (70338764446860) true = box30396_11_gram0_right := by decide +kernel

def box30396_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_11_gram0_left.bind (run row30396Orientation.signs 2 0x90866120))).map Grid.toRows)
def box30396_11_gram1_run0 : Option (Grid 12) := box30396_11_gram1_run0Rows.map Grid.ofRows
theorem box30396_11_gram1_run0_eq : (box30396_11_gram0_left.bind (run row30396Orientation.signs 2 0x90866120)) = box30396_11_gram1_run0 := by decide +kernel

theorem box30396_11_gram1_run : box30396_11_gram0_left.bind (run row30396Orientation.signs 2 0x90866120) = box30396_11_gram1_run0 :=
  box30396_11_gram1_run0_eq

def box30396_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_11_gram1_run0 0 0 0 6 (49010528274594) false).map Grid.toRows)
def box30396_11_gram1_left : Option (Grid 12) := box30396_11_gram1_leftRows.map Grid.ofRows
theorem box30396_11_gram1_left_eq : splitChild? row30396Orientation.signs box30396_11_gram1_run0 0 0 0 6 (49010528274594) false = box30396_11_gram1_left := by decide +kernel

def box30396_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_11_gram1_run0 0 0 0 6 (49010528274594) true).map Grid.toRows)
def box30396_11_gram1_right : Option (Grid 12) := box30396_11_gram1_rightRows.map Grid.ofRows
theorem box30396_11_gram1_right_eq : splitChild? row30396Orientation.signs box30396_11_gram1_run0 0 0 0 6 (49010528274594) true = box30396_11_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
