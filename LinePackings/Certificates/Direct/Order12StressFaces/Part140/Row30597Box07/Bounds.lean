module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30597 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30597_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30597Pattern row30597Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box30597_7_start : Option (Grid 12) := box30597_7_startRows.map Grid.ofRows
theorem box30597_7_start_eq : (some (angleStart row30597Pattern row30597Cuts (206373934487043, 206743370393976))) = box30597_7_start := by decide +kernel

def box30597_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_start.bind (run row30597Orientation.signs 9 0xa675a475a17521757154a7b2547171602160))).map Grid.toRows)
def box30597_7_gram0_run0 : Option (Grid 12) := box30597_7_gram0_run0Rows.map Grid.ofRows
theorem box30597_7_gram0_run0_eq : (box30597_7_start.bind (run row30597Orientation.signs 9 0xa675a475a17521757154a7b2547171602160)) = box30597_7_gram0_run0 := by decide +kernel

theorem box30597_7_gram0_run : box30597_7_start.bind (run row30597Orientation.signs 9 0xa675a475a17521757154a7b2547171602160) = box30597_7_gram0_run0 :=
  box30597_7_gram0_run0_eq

def box30597_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram0_run0 0 0 1 10 (132768774111015) false).map Grid.toRows)
def box30597_7_gram0_left : Option (Grid 12) := box30597_7_gram0_leftRows.map Grid.ofRows
theorem box30597_7_gram0_left_eq : splitChild? row30597Orientation.signs box30597_7_gram0_run0 0 0 1 10 (132768774111015) false = box30597_7_gram0_left := by decide +kernel

def box30597_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram0_run0 0 0 1 10 (132768774111015) true).map Grid.toRows)
def box30597_7_gram0_right : Option (Grid 12) := box30597_7_gram0_rightRows.map Grid.ofRows
theorem box30597_7_gram0_right_eq : splitChild? row30597Orientation.signs box30597_7_gram0_run0 0 0 1 10 (132768774111015) true = box30597_7_gram0_right := by decide +kernel

def box30597_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_7_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5))).map Grid.toRows)
def box30597_7_gram28_run0 : Option (Grid 12) := box30597_7_gram28_run0Rows.map Grid.ofRows
theorem box30597_7_gram28_run0_eq : (box30597_7_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5)) = box30597_7_gram28_run0 := by decide +kernel

theorem box30597_7_gram28_run : box30597_7_gram0_right.bind (run row30597Orientation.signs 2 0xb1a581a5) = box30597_7_gram28_run0 :=
  box30597_7_gram28_run0_eq

def box30597_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram28_run0 0 0 1 2 (113219496634133) false).map Grid.toRows)
def box30597_7_gram28_left : Option (Grid 12) := box30597_7_gram28_leftRows.map Grid.ofRows
theorem box30597_7_gram28_left_eq : splitChild? row30597Orientation.signs box30597_7_gram28_run0 0 0 1 2 (113219496634133) false = box30597_7_gram28_left := by decide +kernel

def box30597_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_7_gram28_run0 0 0 1 2 (113219496634133) true).map Grid.toRows)
def box30597_7_gram28_right : Option (Grid 12) := box30597_7_gram28_rightRows.map Grid.ofRows
theorem box30597_7_gram28_right_eq : splitChild? row30597Orientation.signs box30597_7_gram28_run0 0 0 1 2 (113219496634133) true = box30597_7_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
