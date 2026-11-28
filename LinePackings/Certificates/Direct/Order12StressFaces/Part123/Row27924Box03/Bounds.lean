module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27924_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27924_3_start : Option (Grid 12) := box27924_3_startRows.map Grid.ofRows
theorem box27924_3_start_eq : (some (angleStart row27924Pattern row27924Cuts (204896190859312, 205265626766245))) = box27924_3_start := by decide +kernel

def box27924_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_3_start.bind (run row27924Orientation.signs 8 0x3210a0412150a184b052827150212150))).map Grid.toRows)
def box27924_3_gram0_run0 : Option (Grid 12) := box27924_3_gram0_run0Rows.map Grid.ofRows
theorem box27924_3_gram0_run0_eq : (box27924_3_start.bind (run row27924Orientation.signs 8 0x3210a0412150a184b052827150212150)) = box27924_3_gram0_run0 := by decide +kernel

theorem box27924_3_gram0_run : box27924_3_start.bind (run row27924Orientation.signs 8 0x3210a0412150a184b052827150212150) = box27924_3_gram0_run0 :=
  box27924_3_gram0_run0_eq

def box27924_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram0_run0 0 0 1 7 (-111046945961444) false).map Grid.toRows)
def box27924_3_gram0_left : Option (Grid 12) := box27924_3_gram0_leftRows.map Grid.ofRows
theorem box27924_3_gram0_left_eq : splitChild? row27924Orientation.signs box27924_3_gram0_run0 0 0 1 7 (-111046945961444) false = box27924_3_gram0_left := by decide +kernel

def box27924_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_3_gram0_run0 0 0 1 7 (-111046945961444) true).map Grid.toRows)
def box27924_3_gram0_right : Option (Grid 12) := box27924_3_gram0_rightRows.map Grid.ofRows
theorem box27924_3_gram0_right_eq : splitChild? row27924Orientation.signs box27924_3_gram0_run0 0 0 1 7 (-111046945961444) true = box27924_3_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
