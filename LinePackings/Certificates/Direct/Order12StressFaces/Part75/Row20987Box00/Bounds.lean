module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box20987_0_start : Option (Grid 12) := box20987_0_startRows.map Grid.ofRows
theorem box20987_0_start_eq : (some (angleStart row20987Pattern row20987Cuts (203787883138514, 204157319045446))) = box20987_0_start := by decide +kernel

def box20987_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_start.bind (run row20987Orientation.signs 15 0x2130321021533210215321303210215354712130b4758531326063406310))).map Grid.toRows)
def box20987_0_gram0_run0 : Option (Grid 12) := box20987_0_gram0_run0Rows.map Grid.ofRows
theorem box20987_0_gram0_run0_eq : (box20987_0_start.bind (run row20987Orientation.signs 15 0x2130321021533210215321303210215354712130b4758531326063406310)) = box20987_0_gram0_run0 := by decide +kernel

theorem box20987_0_gram0_run : box20987_0_start.bind (run row20987Orientation.signs 15 0x2130321021533210215321303210215354712130b4758531326063406310) = box20987_0_gram0_run0 :=
  box20987_0_gram0_run0_eq

def box20987_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram0_run0 0 0 0 11 (60715279607634) false).map Grid.toRows)
def box20987_0_gram0_left : Option (Grid 12) := box20987_0_gram0_leftRows.map Grid.ofRows
theorem box20987_0_gram0_left_eq : splitChild? row20987Orientation.signs box20987_0_gram0_run0 0 0 0 11 (60715279607634) false = box20987_0_gram0_left := by decide +kernel

def box20987_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram0_run0 0 0 0 11 (60715279607634) true).map Grid.toRows)
def box20987_0_gram0_right : Option (Grid 12) := box20987_0_gram0_rightRows.map Grid.ofRows
theorem box20987_0_gram0_right_eq : splitChild? row20987Orientation.signs box20987_0_gram0_run0 0 0 0 11 (60715279607634) true = box20987_0_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
