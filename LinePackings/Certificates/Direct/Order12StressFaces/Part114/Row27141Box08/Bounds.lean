module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27141_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27141_8_start : Option (Grid 12) := box27141_8_startRows.map Grid.ofRows
theorem box27141_8_start_eq : (some (angleStart row27141Pattern row27141Cuts (206743370393976, 207112806300908))) = box27141_8_start := by decide +kernel

def box27141_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_start.bind (run row27141Orientation.signs 11 0x8672321042a663a4a04376a298b1b041904121303210))).map Grid.toRows)
def box27141_8_gram0_run0 : Option (Grid 12) := box27141_8_gram0_run0Rows.map Grid.ofRows
theorem box27141_8_gram0_run0_eq : (box27141_8_start.bind (run row27141Orientation.signs 11 0x8672321042a663a4a04376a298b1b041904121303210)) = box27141_8_gram0_run0 := by decide +kernel

theorem box27141_8_gram0_run : box27141_8_start.bind (run row27141Orientation.signs 11 0x8672321042a663a4a04376a298b1b041904121303210) = box27141_8_gram0_run0 :=
  box27141_8_gram0_run0_eq

def box27141_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram0_run0 0 0 1 6 (116833522949415) false).map Grid.toRows)
def box27141_8_gram0_left : Option (Grid 12) := box27141_8_gram0_leftRows.map Grid.ofRows
theorem box27141_8_gram0_left_eq : splitChild? row27141Orientation.signs box27141_8_gram0_run0 0 0 1 6 (116833522949415) false = box27141_8_gram0_left := by decide +kernel

def box27141_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram0_run0 0 0 1 6 (116833522949415) true).map Grid.toRows)
def box27141_8_gram0_right : Option (Grid 12) := box27141_8_gram0_rightRows.map Grid.ofRows
theorem box27141_8_gram0_right_eq : splitChild? row27141Orientation.signs box27141_8_gram0_run0 0 0 1 6 (116833522949415) true = box27141_8_gram0_right := by decide +kernel

def box27141_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
def box27141_8_gram18_run0 : Option (Grid 12) := box27141_8_gram18_run0Rows.map Grid.ofRows
theorem box27141_8_gram18_run0_eq : (box27141_8_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_8_gram18_run0 := by decide +kernel

theorem box27141_8_gram18_run : box27141_8_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_8_gram18_run0 :=
  box27141_8_gram18_run0_eq

def box27141_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram18_run0 0 0 4 6 (-79430850820638) false).map Grid.toRows)
def box27141_8_gram18_left : Option (Grid 12) := box27141_8_gram18_leftRows.map Grid.ofRows
theorem box27141_8_gram18_left_eq : splitChild? row27141Orientation.signs box27141_8_gram18_run0 0 0 4 6 (-79430850820638) false = box27141_8_gram18_left := by decide +kernel

def box27141_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram18_run0 0 0 4 6 (-79430850820638) true).map Grid.toRows)
def box27141_8_gram18_right : Option (Grid 12) := box27141_8_gram18_rightRows.map Grid.ofRows
theorem box27141_8_gram18_right_eq : splitChild? row27141Orientation.signs box27141_8_gram18_run0 0 0 4 6 (-79430850820638) true = box27141_8_gram18_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
