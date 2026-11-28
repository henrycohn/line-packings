module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22008_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box22008_11_start : Option (Grid 12) := box22008_11_startRows.map Grid.ofRows
theorem box22008_11_start_eq : (some (angleStart row22008Pattern row22008Cuts (208590549928640, 208959985835573))) = box22008_11_start := by decide +kernel

def box22008_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_start.bind (run row22008Orientation.signs 12 0x2130321021538051502121303210215321303210b3a92185))).map Grid.toRows)
def box22008_11_gram0_run0 : Option (Grid 12) := box22008_11_gram0_run0Rows.map Grid.ofRows
theorem box22008_11_gram0_run0_eq : (box22008_11_start.bind (run row22008Orientation.signs 12 0x2130321021538051502121303210215321303210b3a92185)) = box22008_11_gram0_run0 := by decide +kernel

theorem box22008_11_gram0_run : box22008_11_start.bind (run row22008Orientation.signs 12 0x2130321021538051502121303210215321303210b3a92185) = box22008_11_gram0_run0 :=
  box22008_11_gram0_run0_eq

def box22008_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram0_run0 0 0 1 11 (113758655192431) false).map Grid.toRows)
def box22008_11_gram0_left : Option (Grid 12) := box22008_11_gram0_leftRows.map Grid.ofRows
theorem box22008_11_gram0_left_eq : splitChild? row22008Orientation.signs box22008_11_gram0_run0 0 0 1 11 (113758655192431) false = box22008_11_gram0_left := by decide +kernel

def box22008_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram0_run0 0 0 1 11 (113758655192431) true).map Grid.toRows)
def box22008_11_gram0_right : Option (Grid 12) := box22008_11_gram0_rightRows.map Grid.ofRows
theorem box22008_11_gram0_right_eq : splitChild? row22008Orientation.signs box22008_11_gram0_run0 0 0 1 11 (113758655192431) true = box22008_11_gram0_right := by decide +kernel

def box22008_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_11_gram0_left.bind (run row22008Orientation.signs 9 0x213032102153213032102153213032102153))).map Grid.toRows)
def box22008_11_gram1_run0 : Option (Grid 12) := box22008_11_gram1_run0Rows.map Grid.ofRows
theorem box22008_11_gram1_run0_eq : (box22008_11_gram0_left.bind (run row22008Orientation.signs 9 0x213032102153213032102153213032102153)) = box22008_11_gram1_run0 := by decide +kernel

theorem box22008_11_gram1_run : box22008_11_gram0_left.bind (run row22008Orientation.signs 9 0x213032102153213032102153213032102153) = box22008_11_gram1_run0 :=
  box22008_11_gram1_run0_eq

def box22008_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram1_run0 0 0 3 11 (-132560542895747) false).map Grid.toRows)
def box22008_11_gram1_left : Option (Grid 12) := box22008_11_gram1_leftRows.map Grid.ofRows
theorem box22008_11_gram1_left_eq : splitChild? row22008Orientation.signs box22008_11_gram1_run0 0 0 3 11 (-132560542895747) false = box22008_11_gram1_left := by decide +kernel

def box22008_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_11_gram1_run0 0 0 3 11 (-132560542895747) true).map Grid.toRows)
def box22008_11_gram1_right : Option (Grid 12) := box22008_11_gram1_rightRows.map Grid.ofRows
theorem box22008_11_gram1_right_eq : splitChild? row22008Orientation.signs box22008_11_gram1_run0 0 0 3 11 (-132560542895747) true = box22008_11_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
