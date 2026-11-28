module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27141_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27141_11_start : Option (Grid 12) := box27141_11_startRows.map Grid.ofRows
theorem box27141_11_start_eq : (some (angleStart row27141Pattern row27141Cuts (207851678114774, 208221114021707))) = box27141_11_start := by decide +kernel

def box27141_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_start.bind (run row27141Orientation.signs 9 0x321042a663a4a04376a298b1b04190412130))).map Grid.toRows)
def box27141_11_gram0_run0 : Option (Grid 12) := box27141_11_gram0_run0Rows.map Grid.ofRows
theorem box27141_11_gram0_run0_eq : (box27141_11_start.bind (run row27141Orientation.signs 9 0x321042a663a4a04376a298b1b04190412130)) = box27141_11_gram0_run0 := by decide +kernel

theorem box27141_11_gram0_run : box27141_11_start.bind (run row27141Orientation.signs 9 0x321042a663a4a04376a298b1b04190412130) = box27141_11_gram0_run0 :=
  box27141_11_gram0_run0_eq

def box27141_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram0_run0 0 0 1 6 (118922601472234) false).map Grid.toRows)
def box27141_11_gram0_left : Option (Grid 12) := box27141_11_gram0_leftRows.map Grid.ofRows
theorem box27141_11_gram0_left_eq : splitChild? row27141Orientation.signs box27141_11_gram0_run0 0 0 1 6 (118922601472234) false = box27141_11_gram0_left := by decide +kernel

def box27141_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram0_run0 0 0 1 6 (118922601472234) true).map Grid.toRows)
def box27141_11_gram0_right : Option (Grid 12) := box27141_11_gram0_rightRows.map Grid.ofRows
theorem box27141_11_gram0_right_eq : splitChild? row27141Orientation.signs box27141_11_gram0_run0 0 0 1 6 (118922601472234) true = box27141_11_gram0_right := by decide +kernel

def box27141_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
def box27141_11_gram22_run0 : Option (Grid 12) := box27141_11_gram22_run0Rows.map Grid.ofRows
theorem box27141_11_gram22_run0_eq : (box27141_11_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_11_gram22_run0 := by decide +kernel

theorem box27141_11_gram22_run : box27141_11_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_11_gram22_run0 :=
  box27141_11_gram22_run0_eq

def box27141_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram22_run0 0 0 4 6 (-80700610294686) false).map Grid.toRows)
def box27141_11_gram22_left : Option (Grid 12) := box27141_11_gram22_leftRows.map Grid.ofRows
theorem box27141_11_gram22_left_eq : splitChild? row27141Orientation.signs box27141_11_gram22_run0 0 0 4 6 (-80700610294686) false = box27141_11_gram22_left := by decide +kernel

def box27141_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram22_run0 0 0 4 6 (-80700610294686) true).map Grid.toRows)
def box27141_11_gram22_right : Option (Grid 12) := box27141_11_gram22_rightRows.map Grid.ofRows
theorem box27141_11_gram22_right_eq : splitChild? row27141Orientation.signs box27141_11_gram22_run0 0 0 4 6 (-80700610294686) true = box27141_11_gram22_right := by decide +kernel

theorem box27141_11_gram24_run : box27141_11_gram22_right.bind (run row27141Orientation.signs 0 0x0) = box27141_11_gram22_right :=
  run_from_zero row27141Orientation.signs 0 box27141_11_gram22_right

def box27141_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram22_right 0 0 1 6 (163571857746970) false).map Grid.toRows)
def box27141_11_gram24_left : Option (Grid 12) := box27141_11_gram24_leftRows.map Grid.ofRows
theorem box27141_11_gram24_left_eq : splitChild? row27141Orientation.signs box27141_11_gram22_right 0 0 1 6 (163571857746970) false = box27141_11_gram24_left := by decide +kernel

def box27141_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram22_right 0 0 1 6 (163571857746970) true).map Grid.toRows)
def box27141_11_gram24_right : Option (Grid 12) := box27141_11_gram24_rightRows.map Grid.ofRows
theorem box27141_11_gram24_right_eq : splitChild? row27141Orientation.signs box27141_11_gram22_right 0 0 1 6 (163571857746970) true = box27141_11_gram24_right := by decide +kernel

def box27141_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_11_gram24_left.bind (run row27141Orientation.signs 3 0x86b998b1b165))).map Grid.toRows)
def box27141_11_gram25_run0 : Option (Grid 12) := box27141_11_gram25_run0Rows.map Grid.ofRows
theorem box27141_11_gram25_run0_eq : (box27141_11_gram24_left.bind (run row27141Orientation.signs 3 0x86b998b1b165)) = box27141_11_gram25_run0 := by decide +kernel

theorem box27141_11_gram25_run : box27141_11_gram24_left.bind (run row27141Orientation.signs 3 0x86b998b1b165) = box27141_11_gram25_run0 :=
  box27141_11_gram25_run0_eq

def box27141_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram25_run0 0 0 4 6 (-53098290349892) false).map Grid.toRows)
def box27141_11_gram25_left : Option (Grid 12) := box27141_11_gram25_leftRows.map Grid.ofRows
theorem box27141_11_gram25_left_eq : splitChild? row27141Orientation.signs box27141_11_gram25_run0 0 0 4 6 (-53098290349892) false = box27141_11_gram25_left := by decide +kernel

def box27141_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_11_gram25_run0 0 0 4 6 (-53098290349892) true).map Grid.toRows)
def box27141_11_gram25_right : Option (Grid 12) := box27141_11_gram25_rightRows.map Grid.ofRows
theorem box27141_11_gram25_right_eq : splitChild? row27141Orientation.signs box27141_11_gram25_run0 0 0 4 6 (-53098290349892) true = box27141_11_gram25_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
