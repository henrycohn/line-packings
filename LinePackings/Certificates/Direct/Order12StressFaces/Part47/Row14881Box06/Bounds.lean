module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14881_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box14881_6_start : Option (Grid 12) := box14881_6_startRows.map Grid.ofRows
theorem box14881_6_start_eq : (some (angleStart row14881Pattern row14881Cuts (206004498580110, 206373934487043))) = box14881_6_start := by decide +kernel

def box14881_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_start.bind (run row14881Orientation.signs 23 0xb285321082b5b2852130321082b5b2852130321082b5b285948021303210b09782b5b2855183b081408121303210))).map Grid.toRows)
def box14881_6_gram0_run0 : Option (Grid 12) := box14881_6_gram0_run0Rows.map Grid.ofRows
theorem box14881_6_gram0_run0_eq : (box14881_6_start.bind (run row14881Orientation.signs 23 0xb285321082b5b2852130321082b5b2852130321082b5b285948021303210b09782b5b2855183b081408121303210)) = box14881_6_gram0_run0 := by decide +kernel

theorem box14881_6_gram0_run : box14881_6_start.bind (run row14881Orientation.signs 23 0xb285321082b5b2852130321082b5b2852130321082b5b285948021303210b09782b5b2855183b081408121303210) = box14881_6_gram0_run0 :=
  box14881_6_gram0_run0_eq

def box14881_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram0_run0 0 0 1 11 (106048864008182) false).map Grid.toRows)
def box14881_6_gram0_left : Option (Grid 12) := box14881_6_gram0_leftRows.map Grid.ofRows
theorem box14881_6_gram0_left_eq : splitChild? row14881Orientation.signs box14881_6_gram0_run0 0 0 1 11 (106048864008182) false = box14881_6_gram0_left := by decide +kernel

def box14881_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram0_run0 0 0 1 11 (106048864008182) true).map Grid.toRows)
def box14881_6_gram0_right : Option (Grid 12) := box14881_6_gram0_rightRows.map Grid.ofRows
theorem box14881_6_gram0_right_eq : splitChild? row14881Orientation.signs box14881_6_gram0_run0 0 0 1 11 (106048864008182) true = box14881_6_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
