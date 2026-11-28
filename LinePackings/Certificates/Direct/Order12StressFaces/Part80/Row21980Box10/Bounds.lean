module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21980_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box21980_10_start : Option (Grid 12) := box21980_10_startRows.map Grid.ofRows
theorem box21980_10_start_eq : (some (angleStart row21980Pattern row21980Cuts (208590549928640, 208959985835573))) = box21980_10_start := by decide +kernel

def box21980_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_start.bind (run row21980Orientation.signs 2 0x61856581))).map Grid.toRows)
def box21980_10_gram0_run0 : Option (Grid 12) := box21980_10_gram0_run0Rows.map Grid.ofRows
theorem box21980_10_gram0_run0_eq : (box21980_10_start.bind (run row21980Orientation.signs 2 0x61856581)) = box21980_10_gram0_run0 := by decide +kernel

theorem box21980_10_gram0_run : box21980_10_start.bind (run row21980Orientation.signs 2 0x61856581) = box21980_10_gram0_run0 :=
  box21980_10_gram0_run0_eq

def box21980_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram0_run0 0 0 1 6 (-95354418024099) false).map Grid.toRows)
def box21980_10_gram0_left : Option (Grid 12) := box21980_10_gram0_leftRows.map Grid.ofRows
theorem box21980_10_gram0_left_eq : splitChild? row21980Orientation.signs box21980_10_gram0_run0 0 0 1 6 (-95354418024099) false = box21980_10_gram0_left := by decide +kernel

def box21980_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram0_run0 0 0 1 6 (-95354418024099) true).map Grid.toRows)
def box21980_10_gram0_right : Option (Grid 12) := box21980_10_gram0_rightRows.map Grid.ofRows
theorem box21980_10_gram0_right_eq : splitChild? row21980Orientation.signs box21980_10_gram0_run0 0 0 1 6 (-95354418024099) true = box21980_10_gram0_right := by decide +kernel

def box21980_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_10_gram0_left.bind (run row21980Orientation.signs 10 0x2130321021532130321021532130321021303210))).map Grid.toRows)
def box21980_10_gram1_run0 : Option (Grid 12) := box21980_10_gram1_run0Rows.map Grid.ofRows
theorem box21980_10_gram1_run0_eq : (box21980_10_gram0_left.bind (run row21980Orientation.signs 10 0x2130321021532130321021532130321021303210)) = box21980_10_gram1_run0 := by decide +kernel

theorem box21980_10_gram1_run : box21980_10_gram0_left.bind (run row21980Orientation.signs 10 0x2130321021532130321021532130321021303210) = box21980_10_gram1_run0 :=
  box21980_10_gram1_run0_eq

def box21980_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram1_run0 0 0 1 2 (86627610976879) false).map Grid.toRows)
def box21980_10_gram1_left : Option (Grid 12) := box21980_10_gram1_leftRows.map Grid.ofRows
theorem box21980_10_gram1_left_eq : splitChild? row21980Orientation.signs box21980_10_gram1_run0 0 0 1 2 (86627610976879) false = box21980_10_gram1_left := by decide +kernel

def box21980_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_10_gram1_run0 0 0 1 2 (86627610976879) true).map Grid.toRows)
def box21980_10_gram1_right : Option (Grid 12) := box21980_10_gram1_rightRows.map Grid.ofRows
theorem box21980_10_gram1_right_eq : splitChild? row21980Orientation.signs box21980_10_gram1_run0 0 0 1 2 (86627610976879) true = box21980_10_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
