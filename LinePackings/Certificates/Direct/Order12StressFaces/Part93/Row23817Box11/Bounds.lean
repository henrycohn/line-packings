module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box23817_11_start : Option (Grid 12) := box23817_11_startRows.map Grid.ofRows
theorem box23817_11_start_eq : (some (angleStart row23817Pattern row23817Cuts (207851678114774, 208221114021707))) = box23817_11_start := by decide +kernel

def box23817_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_start.bind (run row23817Orientation.signs 1 0xb062))).map Grid.toRows)
def box23817_11_gram0_run0 : Option (Grid 12) := box23817_11_gram0_run0Rows.map Grid.ofRows
theorem box23817_11_gram0_run0_eq : (box23817_11_start.bind (run row23817Orientation.signs 1 0xb062)) = box23817_11_gram0_run0 := by decide +kernel

theorem box23817_11_gram0_run : box23817_11_start.bind (run row23817Orientation.signs 1 0xb062) = box23817_11_gram0_run0 :=
  box23817_11_gram0_run0_eq

def box23817_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram0_run0 0 0 0 7 (135128524686596) false).map Grid.toRows)
def box23817_11_gram0_left : Option (Grid 12) := box23817_11_gram0_leftRows.map Grid.ofRows
theorem box23817_11_gram0_left_eq : splitChild? row23817Orientation.signs box23817_11_gram0_run0 0 0 0 7 (135128524686596) false = box23817_11_gram0_left := by decide +kernel

def box23817_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram0_run0 0 0 0 7 (135128524686596) true).map Grid.toRows)
def box23817_11_gram0_right : Option (Grid 12) := box23817_11_gram0_rightRows.map Grid.ofRows
theorem box23817_11_gram0_right_eq : splitChild? row23817Orientation.signs box23817_11_gram0_run0 0 0 0 7 (135128524686596) true = box23817_11_gram0_right := by decide +kernel

theorem box23817_11_gram10_run : box23817_11_gram0_right.bind (run row23817Orientation.signs 0 0x0) = box23817_11_gram0_right :=
  run_from_zero row23817Orientation.signs 0 box23817_11_gram0_right

def box23817_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram0_right 0 0 0 7 (171674819354151) false).map Grid.toRows)
def box23817_11_gram10_left : Option (Grid 12) := box23817_11_gram10_leftRows.map Grid.ofRows
theorem box23817_11_gram10_left_eq : splitChild? row23817Orientation.signs box23817_11_gram0_right 0 0 0 7 (171674819354151) false = box23817_11_gram10_left := by decide +kernel

def box23817_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram0_right 0 0 0 7 (171674819354151) true).map Grid.toRows)
def box23817_11_gram10_right : Option (Grid 12) := box23817_11_gram10_rightRows.map Grid.ofRows
theorem box23817_11_gram10_right_eq : splitChild? row23817Orientation.signs box23817_11_gram0_right 0 0 0 7 (171674819354151) true = box23817_11_gram10_right := by decide +kernel

theorem box23817_11_gram11_run : box23817_11_gram10_left.bind (run row23817Orientation.signs 0 0x0) = box23817_11_gram10_left :=
  run_from_zero row23817Orientation.signs 0 box23817_11_gram10_left

def box23817_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram10_left 0 0 1 2 (86181868693196) false).map Grid.toRows)
def box23817_11_gram11_left : Option (Grid 12) := box23817_11_gram11_leftRows.map Grid.ofRows
theorem box23817_11_gram11_left_eq : splitChild? row23817Orientation.signs box23817_11_gram10_left 0 0 1 2 (86181868693196) false = box23817_11_gram11_left := by decide +kernel

def box23817_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram10_left 0 0 1 2 (86181868693196) true).map Grid.toRows)
def box23817_11_gram11_right : Option (Grid 12) := box23817_11_gram11_rightRows.map Grid.ofRows
theorem box23817_11_gram11_right_eq : splitChild? row23817Orientation.signs box23817_11_gram10_left 0 0 1 2 (86181868693196) true = box23817_11_gram11_right := by decide +kernel

def box23817_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram11_left.bind (run row23817Orientation.signs 3 0x605250212160))).map Grid.toRows)
def box23817_11_gram12_run0 : Option (Grid 12) := box23817_11_gram12_run0Rows.map Grid.ofRows
theorem box23817_11_gram12_run0_eq : (box23817_11_gram11_left.bind (run row23817Orientation.signs 3 0x605250212160)) = box23817_11_gram12_run0 := by decide +kernel

theorem box23817_11_gram12_run : box23817_11_gram11_left.bind (run row23817Orientation.signs 3 0x605250212160) = box23817_11_gram12_run0 :=
  box23817_11_gram12_run0_eq

def box23817_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram12_run0 0 0 0 7 (153401672020373) false).map Grid.toRows)
def box23817_11_gram12_left : Option (Grid 12) := box23817_11_gram12_leftRows.map Grid.ofRows
theorem box23817_11_gram12_left_eq : splitChild? row23817Orientation.signs box23817_11_gram12_run0 0 0 0 7 (153401672020373) false = box23817_11_gram12_left := by decide +kernel

def box23817_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram12_run0 0 0 0 7 (153401672020373) true).map Grid.toRows)
def box23817_11_gram12_right : Option (Grid 12) := box23817_11_gram12_rightRows.map Grid.ofRows
theorem box23817_11_gram12_right_eq : splitChild? row23817Orientation.signs box23817_11_gram12_run0 0 0 0 7 (153401672020373) true = box23817_11_gram12_right := by decide +kernel

theorem box23817_11_gram40_run : box23817_11_gram10_right.bind (run row23817Orientation.signs 0 0x0) = box23817_11_gram10_right :=
  run_from_zero row23817Orientation.signs 0 box23817_11_gram10_right

def box23817_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram10_right 0 0 1 2 (86181868693196) false).map Grid.toRows)
def box23817_11_gram40_left : Option (Grid 12) := box23817_11_gram40_leftRows.map Grid.ofRows
theorem box23817_11_gram40_left_eq : splitChild? row23817Orientation.signs box23817_11_gram10_right 0 0 1 2 (86181868693196) false = box23817_11_gram40_left := by decide +kernel

def box23817_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram10_right 0 0 1 2 (86181868693196) true).map Grid.toRows)
def box23817_11_gram40_right : Option (Grid 12) := box23817_11_gram40_rightRows.map Grid.ofRows
theorem box23817_11_gram40_right_eq : splitChild? row23817Orientation.signs box23817_11_gram10_right 0 0 1 2 (86181868693196) true = box23817_11_gram40_right := by decide +kernel

def box23817_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram40_left.bind (run row23817Orientation.signs 9 0x216032106152605250212160605250214210))).map Grid.toRows)
def box23817_11_gram41_run0 : Option (Grid 12) := box23817_11_gram41_run0Rows.map Grid.ofRows
theorem box23817_11_gram41_run0_eq : (box23817_11_gram40_left.bind (run row23817Orientation.signs 9 0x216032106152605250212160605250214210)) = box23817_11_gram41_run0 := by decide +kernel

theorem box23817_11_gram41_run : box23817_11_gram40_left.bind (run row23817Orientation.signs 9 0x216032106152605250212160605250214210) = box23817_11_gram41_run0 :=
  box23817_11_gram41_run0_eq

def box23817_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram41_run0 0 0 0 7 (189947966687929) false).map Grid.toRows)
def box23817_11_gram41_left : Option (Grid 12) := box23817_11_gram41_leftRows.map Grid.ofRows
theorem box23817_11_gram41_left_eq : splitChild? row23817Orientation.signs box23817_11_gram41_run0 0 0 0 7 (189947966687929) false = box23817_11_gram41_left := by decide +kernel

def box23817_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram41_run0 0 0 0 7 (189947966687929) true).map Grid.toRows)
def box23817_11_gram41_right : Option (Grid 12) := box23817_11_gram41_rightRows.map Grid.ofRows
theorem box23817_11_gram41_right_eq : splitChild? row23817Orientation.signs box23817_11_gram41_run0 0 0 0 7 (189947966687929) true = box23817_11_gram41_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
