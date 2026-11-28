module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27141_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27141_7_start : Option (Grid 12) := box27141_7_startRows.map Grid.ofRows
theorem box27141_7_start_eq : (some (angleStart row27141Pattern row27141Cuts (206373934487043, 206743370393976))) = box27141_7_start := by decide +kernel

def box27141_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_7_start.bind (run row27141Orientation.signs 10 0x2130321042a6a04376a298b1b041904121303210))).map Grid.toRows)
def box27141_7_gram0_run0 : Option (Grid 12) := box27141_7_gram0_run0Rows.map Grid.ofRows
theorem box27141_7_gram0_run0_eq : (box27141_7_start.bind (run row27141Orientation.signs 10 0x2130321042a6a04376a298b1b041904121303210)) = box27141_7_gram0_run0 := by decide +kernel

theorem box27141_7_gram0_run : box27141_7_start.bind (run row27141Orientation.signs 10 0x2130321042a6a04376a298b1b041904121303210) = box27141_7_gram0_run0 :=
  box27141_7_gram0_run0_eq

def box27141_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram0_run0 0 0 1 6 (116139792878994) false).map Grid.toRows)
def box27141_7_gram0_left : Option (Grid 12) := box27141_7_gram0_leftRows.map Grid.ofRows
theorem box27141_7_gram0_left_eq : splitChild? row27141Orientation.signs box27141_7_gram0_run0 0 0 1 6 (116139792878994) false = box27141_7_gram0_left := by decide +kernel

def box27141_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_7_gram0_run0 0 0 1 6 (116139792878994) true).map Grid.toRows)
def box27141_7_gram0_right : Option (Grid 12) := box27141_7_gram0_rightRows.map Grid.ofRows
theorem box27141_7_gram0_right_eq : splitChild? row27141Orientation.signs box27141_7_gram0_run0 0 0 1 6 (116139792878994) true = box27141_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
