module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19921_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box19921_12_start : Option (Grid 12) := box19921_12_startRows.map Grid.ofRows
theorem box19921_12_start_eq : (some (angleStart row19921Pattern row19921Cuts (208221114021707, 208590549928640))) = box19921_12_start := by decide +kernel

def box19921_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_start.bind (run row19921Orientation.signs 23 0xb3a721532130321021303210a3b7b3a7b2652153a3b74351425121303210b3a8215365b254714371325121303210))).map Grid.toRows)
def box19921_12_gram0_run0 : Option (Grid 12) := box19921_12_gram0_run0Rows.map Grid.ofRows
theorem box19921_12_gram0_run0_eq : (box19921_12_start.bind (run row19921Orientation.signs 23 0xb3a721532130321021303210a3b7b3a7b2652153a3b74351425121303210b3a8215365b254714371325121303210)) = box19921_12_gram0_run0 := by decide +kernel

theorem box19921_12_gram0_run : box19921_12_start.bind (run row19921Orientation.signs 23 0xb3a721532130321021303210a3b7b3a7b2652153a3b74351425121303210b3a8215365b254714371325121303210) = box19921_12_gram0_run0 :=
  box19921_12_gram0_run0_eq

def box19921_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram0_run0 0 0 1 11 (115134239152676) false).map Grid.toRows)
def box19921_12_gram0_left : Option (Grid 12) := box19921_12_gram0_leftRows.map Grid.ofRows
theorem box19921_12_gram0_left_eq : splitChild? row19921Orientation.signs box19921_12_gram0_run0 0 0 1 11 (115134239152676) false = box19921_12_gram0_left := by decide +kernel

def box19921_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram0_run0 0 0 1 11 (115134239152676) true).map Grid.toRows)
def box19921_12_gram0_right : Option (Grid 12) := box19921_12_gram0_rightRows.map Grid.ofRows
theorem box19921_12_gram0_right_eq : splitChild? row19921Orientation.signs box19921_12_gram0_run0 0 0 1 11 (115134239152676) true = box19921_12_gram0_right := by decide +kernel

def box19921_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram0_left.bind (run row19921Orientation.signs 13 0x4231502121303210215361522130321021532130321021533210))).map Grid.toRows)
def box19921_12_gram1_run0 : Option (Grid 12) := box19921_12_gram1_run0Rows.map Grid.ofRows
theorem box19921_12_gram1_run0_eq : (box19921_12_gram0_left.bind (run row19921Orientation.signs 13 0x4231502121303210215361522130321021532130321021533210)) = box19921_12_gram1_run0 := by decide +kernel

theorem box19921_12_gram1_run : box19921_12_gram0_left.bind (run row19921Orientation.signs 13 0x4231502121303210215361522130321021532130321021533210) = box19921_12_gram1_run0 :=
  box19921_12_gram1_run0_eq

def box19921_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram1_run0 0 0 1 11 (70861200318567) false).map Grid.toRows)
def box19921_12_gram1_left : Option (Grid 12) := box19921_12_gram1_leftRows.map Grid.ofRows
theorem box19921_12_gram1_left_eq : splitChild? row19921Orientation.signs box19921_12_gram1_run0 0 0 1 11 (70861200318567) false = box19921_12_gram1_left := by decide +kernel

def box19921_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram1_run0 0 0 1 11 (70861200318567) true).map Grid.toRows)
def box19921_12_gram1_right : Option (Grid 12) := box19921_12_gram1_rightRows.map Grid.ofRows
theorem box19921_12_gram1_right_eq : splitChild? row19921Orientation.signs box19921_12_gram1_run0 0 0 1 11 (70861200318567) true = box19921_12_gram1_right := by decide +kernel

theorem box19921_12_gram3_run : box19921_12_gram1_right.bind (run row19921Orientation.signs 0 0x0) = box19921_12_gram1_right :=
  run_from_zero row19921Orientation.signs 0 box19921_12_gram1_right

def box19921_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram1_right 0 0 3 11 (-86954932784207) false).map Grid.toRows)
def box19921_12_gram3_left : Option (Grid 12) := box19921_12_gram3_leftRows.map Grid.ofRows
theorem box19921_12_gram3_left_eq : splitChild? row19921Orientation.signs box19921_12_gram1_right 0 0 3 11 (-86954932784207) false = box19921_12_gram3_left := by decide +kernel

def box19921_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram1_right 0 0 3 11 (-86954932784207) true).map Grid.toRows)
def box19921_12_gram3_right : Option (Grid 12) := box19921_12_gram3_rightRows.map Grid.ofRows
theorem box19921_12_gram3_right_eq : splitChild? row19921Orientation.signs box19921_12_gram1_right 0 0 3 11 (-86954932784207) true = box19921_12_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
