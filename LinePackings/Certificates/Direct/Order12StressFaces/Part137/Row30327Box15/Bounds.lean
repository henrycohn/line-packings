module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30327_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30327_15_start : Option (Grid 12) := box30327_15_startRows.map Grid.ofRows
theorem box30327_15_start_eq : (some (angleStart row30327Pattern row30327Cuts (209329421742506, 209698857649439))) = box30327_15_start := by decide +kernel

def box30327_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_start.bind (run row30327Orientation.signs 7 0x218553b8a3b781b582a542a595a4))).map Grid.toRows)
def box30327_15_gram0_run0 : Option (Grid 12) := box30327_15_gram0_run0Rows.map Grid.ofRows
theorem box30327_15_gram0_run0_eq : (box30327_15_start.bind (run row30327Orientation.signs 7 0x218553b8a3b781b582a542a595a4)) = box30327_15_gram0_run0 := by decide +kernel

theorem box30327_15_gram0_run : box30327_15_start.bind (run row30327Orientation.signs 7 0x218553b8a3b781b582a542a595a4) = box30327_15_gram0_run0 :=
  box30327_15_gram0_run0_eq

def box30327_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram0_run0 0 0 0 5 (119787614801520) false).map Grid.toRows)
def box30327_15_gram0_left : Option (Grid 12) := box30327_15_gram0_leftRows.map Grid.ofRows
theorem box30327_15_gram0_left_eq : splitChild? row30327Orientation.signs box30327_15_gram0_run0 0 0 0 5 (119787614801520) false = box30327_15_gram0_left := by decide +kernel

def box30327_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram0_run0 0 0 0 5 (119787614801520) true).map Grid.toRows)
def box30327_15_gram0_right : Option (Grid 12) := box30327_15_gram0_rightRows.map Grid.ofRows
theorem box30327_15_gram0_right_eq : splitChild? row30327Orientation.signs box30327_15_gram0_run0 0 0 0 5 (119787614801520) true = box30327_15_gram0_right := by decide +kernel

def box30327_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram0_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
def box30327_15_gram18_run0 : Option (Grid 12) := box30327_15_gram18_run0Rows.map Grid.ofRows
theorem box30327_15_gram18_run0_eq : (box30327_15_gram0_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_15_gram18_run0 := by decide +kernel

theorem box30327_15_gram18_run : box30327_15_gram0_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_15_gram18_run0 :=
  box30327_15_gram18_run0_eq

def box30327_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram18_run0 0 0 0 8 (119787614801520) false).map Grid.toRows)
def box30327_15_gram18_left : Option (Grid 12) := box30327_15_gram18_leftRows.map Grid.ofRows
theorem box30327_15_gram18_left_eq : splitChild? row30327Orientation.signs box30327_15_gram18_run0 0 0 0 8 (119787614801520) false = box30327_15_gram18_left := by decide +kernel

def box30327_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram18_run0 0 0 0 8 (119787614801520) true).map Grid.toRows)
def box30327_15_gram18_right : Option (Grid 12) := box30327_15_gram18_rightRows.map Grid.ofRows
theorem box30327_15_gram18_right_eq : splitChild? row30327Orientation.signs box30327_15_gram18_run0 0 0 0 8 (119787614801520) true = box30327_15_gram18_right := by decide +kernel

theorem box30327_15_gram30_run : box30327_15_gram18_right.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram18_right :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram18_right

def box30327_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram18_right 0 0 0 5 (164743236225479) false).map Grid.toRows)
def box30327_15_gram30_left : Option (Grid 12) := box30327_15_gram30_leftRows.map Grid.ofRows
theorem box30327_15_gram30_left_eq : splitChild? row30327Orientation.signs box30327_15_gram18_right 0 0 0 5 (164743236225479) false = box30327_15_gram30_left := by decide +kernel

def box30327_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram18_right 0 0 0 5 (164743236225479) true).map Grid.toRows)
def box30327_15_gram30_right : Option (Grid 12) := box30327_15_gram30_rightRows.map Grid.ofRows
theorem box30327_15_gram30_right_eq : splitChild? row30327Orientation.signs box30327_15_gram18_right 0 0 0 5 (164743236225479) true = box30327_15_gram30_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
