module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30597 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30597_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30597Pattern row30597Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30597_11_start : Option (Grid 12) := box30597_11_startRows.map Grid.ofRows
theorem box30597_11_start_eq : (some (angleStart row30597Pattern row30597Cuts (207851678114774, 208221114021707))) = box30597_11_start := by decide +kernel

def box30597_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_start.bind (run row30597Orientation.signs 9 0xa675a17521757154a7b2b7a2b06254712160))).map Grid.toRows)
def box30597_11_gram0_run0 : Option (Grid 12) := box30597_11_gram0_run0Rows.map Grid.ofRows
theorem box30597_11_gram0_run0_eq : (box30597_11_start.bind (run row30597Orientation.signs 9 0xa675a17521757154a7b2b7a2b06254712160)) = box30597_11_gram0_run0 := by decide +kernel

theorem box30597_11_gram0_run : box30597_11_start.bind (run row30597Orientation.signs 9 0xa675a17521757154a7b2b7a2b06254712160) = box30597_11_gram0_run0 :=
  box30597_11_gram0_run0_eq

def box30597_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram0_run0 0 0 1 10 (140148735161584) false).map Grid.toRows)
def box30597_11_gram0_left : Option (Grid 12) := box30597_11_gram0_leftRows.map Grid.ofRows
theorem box30597_11_gram0_left_eq : splitChild? row30597Orientation.signs box30597_11_gram0_run0 0 0 1 10 (140148735161584) false = box30597_11_gram0_left := by decide +kernel

def box30597_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram0_run0 0 0 1 10 (140148735161584) true).map Grid.toRows)
def box30597_11_gram0_right : Option (Grid 12) := box30597_11_gram0_rightRows.map Grid.ofRows
theorem box30597_11_gram0_right_eq : splitChild? row30597Orientation.signs box30597_11_gram0_run0 0 0 1 10 (140148735161584) true = box30597_11_gram0_right := by decide +kernel

def box30597_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram0_right.bind (run row30597Orientation.signs 1 0x81a5))).map Grid.toRows)
def box30597_11_gram34_run0 : Option (Grid 12) := box30597_11_gram34_run0Rows.map Grid.ofRows
theorem box30597_11_gram34_run0_eq : (box30597_11_gram0_right.bind (run row30597Orientation.signs 1 0x81a5)) = box30597_11_gram34_run0 := by decide +kernel

theorem box30597_11_gram34_run : box30597_11_gram0_right.bind (run row30597Orientation.signs 1 0x81a5) = box30597_11_gram34_run0 :=
  box30597_11_gram34_run0_eq

def box30597_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram34_run0 0 0 1 2 (112680231585333) false).map Grid.toRows)
def box30597_11_gram34_left : Option (Grid 12) := box30597_11_gram34_leftRows.map Grid.ofRows
theorem box30597_11_gram34_left_eq : splitChild? row30597Orientation.signs box30597_11_gram34_run0 0 0 1 2 (112680231585333) false = box30597_11_gram34_left := by decide +kernel

def box30597_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram34_run0 0 0 1 2 (112680231585333) true).map Grid.toRows)
def box30597_11_gram34_right : Option (Grid 12) := box30597_11_gram34_rightRows.map Grid.ofRows
theorem box30597_11_gram34_right_eq : splitChild? row30597Orientation.signs box30597_11_gram34_run0 0 0 1 2 (112680231585333) true = box30597_11_gram34_right := by decide +kernel

def box30597_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_11_gram34_right.bind (run row30597Orientation.signs 1 0x3210))).map Grid.toRows)
def box30597_11_gram40_run0 : Option (Grid 12) := box30597_11_gram40_run0Rows.map Grid.ofRows
theorem box30597_11_gram40_run0_eq : (box30597_11_gram34_right.bind (run row30597Orientation.signs 1 0x3210)) = box30597_11_gram40_run0 := by decide +kernel

theorem box30597_11_gram40_run : box30597_11_gram34_right.bind (run row30597Orientation.signs 1 0x3210) = box30597_11_gram40_run0 :=
  box30597_11_gram40_run0_eq

def box30597_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram40_run0 0 0 1 10 (174184924591645) false).map Grid.toRows)
def box30597_11_gram40_left : Option (Grid 12) := box30597_11_gram40_leftRows.map Grid.ofRows
theorem box30597_11_gram40_left_eq : splitChild? row30597Orientation.signs box30597_11_gram40_run0 0 0 1 10 (174184924591645) false = box30597_11_gram40_left := by decide +kernel

def box30597_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_11_gram40_run0 0 0 1 10 (174184924591645) true).map Grid.toRows)
def box30597_11_gram40_right : Option (Grid 12) := box30597_11_gram40_rightRows.map Grid.ofRows
theorem box30597_11_gram40_right_eq : splitChild? row30597Orientation.signs box30597_11_gram40_run0 0 0 1 10 (174184924591645) true = box30597_11_gram40_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
