module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26277 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26277_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26277Pattern row26277Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box26277_14_start : Option (Grid 12) := box26277_14_startRows.map Grid.ofRows
theorem box26277_14_start_eq : (some (angleStart row26277Pattern row26277Cuts (208959985835573, 209329421742506))) = box26277_14_start := by decide +kernel

def box26277_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_start.bind (run row26277Orientation.signs 7 0x50212150b0747153853150215470))).map Grid.toRows)
def box26277_14_gram0_run0 : Option (Grid 12) := box26277_14_gram0_run0Rows.map Grid.ofRows
theorem box26277_14_gram0_run0_eq : (box26277_14_start.bind (run row26277Orientation.signs 7 0x50212150b0747153853150215470)) = box26277_14_gram0_run0 := by decide +kernel

theorem box26277_14_gram0_run : box26277_14_start.bind (run row26277Orientation.signs 7 0x50212150b0747153853150215470) = box26277_14_gram0_run0 :=
  box26277_14_gram0_run0_eq

def box26277_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram0_run0 0 0 0 11 (82691746297821) false).map Grid.toRows)
def box26277_14_gram0_left : Option (Grid 12) := box26277_14_gram0_leftRows.map Grid.ofRows
theorem box26277_14_gram0_left_eq : splitChild? row26277Orientation.signs box26277_14_gram0_run0 0 0 0 11 (82691746297821) false = box26277_14_gram0_left := by decide +kernel

def box26277_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram0_run0 0 0 0 11 (82691746297821) true).map Grid.toRows)
def box26277_14_gram0_right : Option (Grid 12) := box26277_14_gram0_rightRows.map Grid.ofRows
theorem box26277_14_gram0_right_eq : splitChild? row26277Orientation.signs box26277_14_gram0_run0 0 0 0 11 (82691746297821) true = box26277_14_gram0_right := by decide +kernel

theorem box26277_14_gram6_run : box26277_14_gram0_right.bind (run row26277Orientation.signs 0 0x0) = box26277_14_gram0_right :=
  run_from_zero row26277Orientation.signs 0 box26277_14_gram0_right

def box26277_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram0_right 0 0 0 11 (146010584020163) false).map Grid.toRows)
def box26277_14_gram6_left : Option (Grid 12) := box26277_14_gram6_leftRows.map Grid.ofRows
theorem box26277_14_gram6_left_eq : splitChild? row26277Orientation.signs box26277_14_gram0_right 0 0 0 11 (146010584020163) false = box26277_14_gram6_left := by decide +kernel

def box26277_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram0_right 0 0 0 11 (146010584020163) true).map Grid.toRows)
def box26277_14_gram6_right : Option (Grid 12) := box26277_14_gram6_rightRows.map Grid.ofRows
theorem box26277_14_gram6_right_eq : splitChild? row26277Orientation.signs box26277_14_gram0_right 0 0 0 11 (146010584020163) true = box26277_14_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
