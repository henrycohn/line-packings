module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30597 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30597_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30597Pattern row30597Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box30597_10_start : Option (Grid 12) := box30597_10_startRows.map Grid.ofRows
theorem box30597_10_start_eq : (some (angleStart row30597Pattern row30597Cuts (207482242207841, 207851678114774))) = box30597_10_start := by decide +kernel

def box30597_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_start.bind (run row30597Orientation.signs 12 0x71545471b576a675a475a17521757154a7b2b7a254712160))).map Grid.toRows)
def box30597_10_gram0_run0 : Option (Grid 12) := box30597_10_gram0_run0Rows.map Grid.ofRows
theorem box30597_10_gram0_run0_eq : (box30597_10_start.bind (run row30597Orientation.signs 12 0x71545471b576a675a475a17521757154a7b2b7a254712160)) = box30597_10_gram0_run0 := by decide +kernel

theorem box30597_10_gram0_run : box30597_10_start.bind (run row30597Orientation.signs 12 0x71545471b576a675a475a17521757154a7b2b7a254712160) = box30597_10_gram0_run0 :=
  box30597_10_gram0_run0_eq

def box30597_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram0_run0 0 0 1 10 (138249229180568) false).map Grid.toRows)
def box30597_10_gram0_left : Option (Grid 12) := box30597_10_gram0_leftRows.map Grid.ofRows
theorem box30597_10_gram0_left_eq : splitChild? row30597Orientation.signs box30597_10_gram0_run0 0 0 1 10 (138249229180568) false = box30597_10_gram0_left := by decide +kernel

def box30597_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram0_run0 0 0 1 10 (138249229180568) true).map Grid.toRows)
def box30597_10_gram0_right : Option (Grid 12) := box30597_10_gram0_rightRows.map Grid.ofRows
theorem box30597_10_gram0_right_eq : splitChild? row30597Orientation.signs box30597_10_gram0_run0 0 0 1 10 (138249229180568) true = box30597_10_gram0_right := by decide +kernel

def box30597_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
def box30597_10_gram30_run0 : Option (Grid 12) := box30597_10_gram30_run0Rows.map Grid.ofRows
theorem box30597_10_gram30_run0_eq : (box30597_10_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_10_gram30_run0 := by decide +kernel

theorem box30597_10_gram30_run : box30597_10_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_10_gram30_run0 :=
  box30597_10_gram30_run0_eq

def box30597_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram30_run0 0 0 1 2 (112823174455430) false).map Grid.toRows)
def box30597_10_gram30_left : Option (Grid 12) := box30597_10_gram30_leftRows.map Grid.ofRows
theorem box30597_10_gram30_left_eq : splitChild? row30597Orientation.signs box30597_10_gram30_run0 0 0 1 2 (112823174455430) false = box30597_10_gram30_left := by decide +kernel

def box30597_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram30_run0 0 0 1 2 (112823174455430) true).map Grid.toRows)
def box30597_10_gram30_right : Option (Grid 12) := box30597_10_gram30_rightRows.map Grid.ofRows
theorem box30597_10_gram30_right_eq : splitChild? row30597Orientation.signs box30597_10_gram30_run0 0 0 1 2 (112823174455430) true = box30597_10_gram30_right := by decide +kernel

def box30597_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_10_gram30_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_10_gram34_run0 : Option (Grid 12) := box30597_10_gram34_run0Rows.map Grid.ofRows
theorem box30597_10_gram34_run0_eq : (box30597_10_gram30_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_10_gram34_run0 := by decide +kernel

theorem box30597_10_gram34_run : box30597_10_gram30_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_10_gram34_run0 :=
  box30597_10_gram34_run0_eq

def box30597_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram34_run0 0 0 1 10 (173050453647671) false).map Grid.toRows)
def box30597_10_gram34_left : Option (Grid 12) := box30597_10_gram34_leftRows.map Grid.ofRows
theorem box30597_10_gram34_left_eq : splitChild? row30597Orientation.signs box30597_10_gram34_run0 0 0 1 10 (173050453647671) false = box30597_10_gram34_left := by decide +kernel

def box30597_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_10_gram34_run0 0 0 1 10 (173050453647671) true).map Grid.toRows)
def box30597_10_gram34_right : Option (Grid 12) := box30597_10_gram34_rightRows.map Grid.ofRows
theorem box30597_10_gram34_right_eq : splitChild? row30597Orientation.signs box30597_10_gram34_run0 0 0 1 10 (173050453647671) true = box30597_10_gram34_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
