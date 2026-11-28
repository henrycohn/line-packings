module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27141_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27141_9_start : Option (Grid 12) := box27141_9_startRows.map Grid.ofRows
theorem box27141_9_start_eq : (some (angleStart row27141Pattern row27141Cuts (207112806300908, 207482242207841))) = box27141_9_start := by decide +kernel

def box27141_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_start.bind (run row27141Orientation.signs 9 0x321064a942a663a4a04398b1b04190412130))).map Grid.toRows)
def box27141_9_gram0_run0 : Option (Grid 12) := box27141_9_gram0_run0Rows.map Grid.ofRows
theorem box27141_9_gram0_run0_eq : (box27141_9_start.bind (run row27141Orientation.signs 9 0x321064a942a663a4a04398b1b04190412130)) = box27141_9_gram0_run0 := by decide +kernel

theorem box27141_9_gram0_run : box27141_9_start.bind (run row27141Orientation.signs 9 0x321064a942a663a4a04398b1b04190412130) = box27141_9_gram0_run0 :=
  box27141_9_gram0_run0_eq

def box27141_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram0_run0 0 0 1 6 (117528569079968) false).map Grid.toRows)
def box27141_9_gram0_left : Option (Grid 12) := box27141_9_gram0_leftRows.map Grid.ofRows
theorem box27141_9_gram0_left_eq : splitChild? row27141Orientation.signs box27141_9_gram0_run0 0 0 1 6 (117528569079968) false = box27141_9_gram0_left := by decide +kernel

def box27141_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram0_run0 0 0 1 6 (117528569079968) true).map Grid.toRows)
def box27141_9_gram0_right : Option (Grid 12) := box27141_9_gram0_rightRows.map Grid.ofRows
theorem box27141_9_gram0_right_eq : splitChild? row27141Orientation.signs box27141_9_gram0_run0 0 0 1 6 (117528569079968) true = box27141_9_gram0_right := by decide +kernel

def box27141_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram0_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
def box27141_9_gram18_run0 : Option (Grid 12) := box27141_9_gram18_run0Rows.map Grid.ofRows
theorem box27141_9_gram18_run0_eq : (box27141_9_gram0_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_9_gram18_run0 := by decide +kernel

theorem box27141_9_gram18_run : box27141_9_gram0_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_9_gram18_run0 :=
  box27141_9_gram18_run0_eq

def box27141_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram18_run0 0 0 4 6 (-79857821334058) false).map Grid.toRows)
def box27141_9_gram18_left : Option (Grid 12) := box27141_9_gram18_leftRows.map Grid.ofRows
theorem box27141_9_gram18_left_eq : splitChild? row27141Orientation.signs box27141_9_gram18_run0 0 0 4 6 (-79857821334058) false = box27141_9_gram18_left := by decide +kernel

def box27141_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram18_run0 0 0 4 6 (-79857821334058) true).map Grid.toRows)
def box27141_9_gram18_right : Option (Grid 12) := box27141_9_gram18_rightRows.map Grid.ofRows
theorem box27141_9_gram18_right_eq : splitChild? row27141Orientation.signs box27141_9_gram18_run0 0 0 4 6 (-79857821334058) true = box27141_9_gram18_right := by decide +kernel

theorem box27141_9_gram22_run : box27141_9_gram18_right.bind (run row27141Orientation.signs 0 0x0) = box27141_9_gram18_right :=
  run_from_zero row27141Orientation.signs 0 box27141_9_gram18_right

def box27141_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram18_right 0 0 1 6 (162505405643904) false).map Grid.toRows)
def box27141_9_gram22_left : Option (Grid 12) := box27141_9_gram22_leftRows.map Grid.ofRows
theorem box27141_9_gram22_left_eq : splitChild? row27141Orientation.signs box27141_9_gram18_right 0 0 1 6 (162505405643904) false = box27141_9_gram22_left := by decide +kernel

def box27141_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram18_right 0 0 1 6 (162505405643904) true).map Grid.toRows)
def box27141_9_gram22_right : Option (Grid 12) := box27141_9_gram22_rightRows.map Grid.ofRows
theorem box27141_9_gram22_right_eq : splitChild? row27141Orientation.signs box27141_9_gram18_right 0 0 1 6 (162505405643904) true = box27141_9_gram22_right := by decide +kernel

def box27141_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram22_left.bind (run row27141Orientation.signs 3 0x86b998b1b165))).map Grid.toRows)
def box27141_9_gram23_run0 : Option (Grid 12) := box27141_9_gram23_run0Rows.map Grid.ofRows
theorem box27141_9_gram23_run0_eq : (box27141_9_gram22_left.bind (run row27141Orientation.signs 3 0x86b998b1b165)) = box27141_9_gram23_run0 := by decide +kernel

theorem box27141_9_gram23_run : box27141_9_gram22_left.bind (run row27141Orientation.signs 3 0x86b998b1b165) = box27141_9_gram23_run0 :=
  box27141_9_gram23_run0_eq

def box27141_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram23_run0 0 0 4 6 (-51587614097986) false).map Grid.toRows)
def box27141_9_gram23_left : Option (Grid 12) := box27141_9_gram23_leftRows.map Grid.ofRows
theorem box27141_9_gram23_left_eq : splitChild? row27141Orientation.signs box27141_9_gram23_run0 0 0 4 6 (-51587614097986) false = box27141_9_gram23_left := by decide +kernel

def box27141_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram23_run0 0 0 4 6 (-51587614097986) true).map Grid.toRows)
def box27141_9_gram23_right : Option (Grid 12) := box27141_9_gram23_rightRows.map Grid.ofRows
theorem box27141_9_gram23_right_eq : splitChild? row27141Orientation.signs box27141_9_gram23_run0 0 0 4 6 (-51587614097986) true = box27141_9_gram23_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
