module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27773_9_start : Option (Grid 12) := box27773_9_startRows.map Grid.ofRows
theorem box27773_9_start_eq : (some (angleStart row27773Pattern row27773Cuts (207112806300908, 207482242207841))) = box27773_9_start := by decide +kernel

def box27773_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_start.bind (run row27773Orientation.signs 3 0xa6b49254a781))).map Grid.toRows)
def box27773_9_gram0_run0 : Option (Grid 12) := box27773_9_gram0_run0Rows.map Grid.ofRows
theorem box27773_9_gram0_run0_eq : (box27773_9_start.bind (run row27773Orientation.signs 3 0xa6b49254a781)) = box27773_9_gram0_run0 := by decide +kernel

theorem box27773_9_gram0_run : box27773_9_start.bind (run row27773Orientation.signs 3 0xa6b49254a781) = box27773_9_gram0_run0 :=
  box27773_9_gram0_run0_eq

def box27773_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram0_run0 0 0 0 5 (117528569079968) false).map Grid.toRows)
def box27773_9_gram0_left : Option (Grid 12) := box27773_9_gram0_leftRows.map Grid.ofRows
theorem box27773_9_gram0_left_eq : splitChild? row27773Orientation.signs box27773_9_gram0_run0 0 0 0 5 (117528569079968) false = box27773_9_gram0_left := by decide +kernel

def box27773_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram0_run0 0 0 0 5 (117528569079968) true).map Grid.toRows)
def box27773_9_gram0_right : Option (Grid 12) := box27773_9_gram0_rightRows.map Grid.ofRows
theorem box27773_9_gram0_right_eq : splitChild? row27773Orientation.signs box27773_9_gram0_run0 0 0 0 5 (117528569079968) true = box27773_9_gram0_right := by decide +kernel

theorem box27773_9_gram1_run : box27773_9_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_9_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_9_gram0_left

def box27773_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram0_left 0 0 1 2 (88332935587362) false).map Grid.toRows)
def box27773_9_gram1_left : Option (Grid 12) := box27773_9_gram1_leftRows.map Grid.ofRows
theorem box27773_9_gram1_left_eq : splitChild? row27773Orientation.signs box27773_9_gram0_left 0 0 1 2 (88332935587362) false = box27773_9_gram1_left := by decide +kernel

def box27773_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram0_left 0 0 1 2 (88332935587362) true).map Grid.toRows)
def box27773_9_gram1_right : Option (Grid 12) := box27773_9_gram1_rightRows.map Grid.ofRows
theorem box27773_9_gram1_right_eq : splitChild? row27773Orientation.signs box27773_9_gram0_left 0 0 1 2 (88332935587362) true = box27773_9_gram1_right := by decide +kernel

def box27773_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_9_gram2_run0 : Option (Grid 12) := box27773_9_gram2_run0Rows.map Grid.ofRows
theorem box27773_9_gram2_run0_eq : (box27773_9_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_9_gram2_run0 := by decide +kernel

theorem box27773_9_gram2_run : box27773_9_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_9_gram2_run0 :=
  box27773_9_gram2_run0_eq

def box27773_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram2_run0 0 0 0 5 (72551732516032) false).map Grid.toRows)
def box27773_9_gram2_left : Option (Grid 12) := box27773_9_gram2_leftRows.map Grid.ofRows
theorem box27773_9_gram2_left_eq : splitChild? row27773Orientation.signs box27773_9_gram2_run0 0 0 0 5 (72551732516032) false = box27773_9_gram2_left := by decide +kernel

def box27773_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram2_run0 0 0 0 5 (72551732516032) true).map Grid.toRows)
def box27773_9_gram2_right : Option (Grid 12) := box27773_9_gram2_rightRows.map Grid.ofRows
theorem box27773_9_gram2_right_eq : splitChild? row27773Orientation.signs box27773_9_gram2_run0 0 0 0 5 (72551732516032) true = box27773_9_gram2_right := by decide +kernel

theorem box27773_9_gram6_run : box27773_9_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_9_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_9_gram2_right

def box27773_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram2_right 0 0 1 2 (55825171224638) false).map Grid.toRows)
def box27773_9_gram6_left : Option (Grid 12) := box27773_9_gram6_leftRows.map Grid.ofRows
theorem box27773_9_gram6_left_eq : splitChild? row27773Orientation.signs box27773_9_gram2_right 0 0 1 2 (55825171224638) false = box27773_9_gram6_left := by decide +kernel

def box27773_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram2_right 0 0 1 2 (55825171224638) true).map Grid.toRows)
def box27773_9_gram6_right : Option (Grid 12) := box27773_9_gram6_rightRows.map Grid.ofRows
theorem box27773_9_gram6_right_eq : splitChild? row27773Orientation.signs box27773_9_gram2_right 0 0 1 2 (55825171224638) true = box27773_9_gram6_right := by decide +kernel

theorem box27773_9_gram42_run : box27773_9_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_9_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_9_gram0_right

def box27773_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram0_right 0 0 1 2 (88332935587362) false).map Grid.toRows)
def box27773_9_gram42_left : Option (Grid 12) := box27773_9_gram42_leftRows.map Grid.ofRows
theorem box27773_9_gram42_left_eq : splitChild? row27773Orientation.signs box27773_9_gram0_right 0 0 1 2 (88332935587362) false = box27773_9_gram42_left := by decide +kernel

def box27773_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram0_right 0 0 1 2 (88332935587362) true).map Grid.toRows)
def box27773_9_gram42_right : Option (Grid 12) := box27773_9_gram42_rightRows.map Grid.ofRows
theorem box27773_9_gram42_right_eq : splitChild? row27773Orientation.signs box27773_9_gram0_right 0 0 1 2 (88332935587362) true = box27773_9_gram42_right := by decide +kernel

def box27773_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram42_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_9_gram43_run0 : Option (Grid 12) := box27773_9_gram43_run0Rows.map Grid.ofRows
theorem box27773_9_gram43_run0_eq : (box27773_9_gram42_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_9_gram43_run0 := by decide +kernel

theorem box27773_9_gram43_run : box27773_9_gram42_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_9_gram43_run0 :=
  box27773_9_gram43_run0_eq

def box27773_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram43_run0 0 0 0 5 (162505405643904) false).map Grid.toRows)
def box27773_9_gram43_left : Option (Grid 12) := box27773_9_gram43_leftRows.map Grid.ofRows
theorem box27773_9_gram43_left_eq : splitChild? row27773Orientation.signs box27773_9_gram43_run0 0 0 0 5 (162505405643904) false = box27773_9_gram43_left := by decide +kernel

def box27773_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram43_run0 0 0 0 5 (162505405643904) true).map Grid.toRows)
def box27773_9_gram43_right : Option (Grid 12) := box27773_9_gram43_rightRows.map Grid.ofRows
theorem box27773_9_gram43_right_eq : splitChild? row27773Orientation.signs box27773_9_gram43_run0 0 0 0 5 (162505405643904) true = box27773_9_gram43_right := by decide +kernel

def box27773_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram43_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
def box27773_9_gram44_run0 : Option (Grid 12) := box27773_9_gram44_run0Rows.map Grid.ofRows
theorem box27773_9_gram44_run0_eq : (box27773_9_gram43_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_9_gram44_run0 := by decide +kernel

theorem box27773_9_gram44_run : box27773_9_gram43_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_9_gram44_run0 :=
  box27773_9_gram44_run0_eq

def box27773_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram44_run0 0 0 1 2 (55825171224638) false).map Grid.toRows)
def box27773_9_gram44_left : Option (Grid 12) := box27773_9_gram44_leftRows.map Grid.ofRows
theorem box27773_9_gram44_left_eq : splitChild? row27773Orientation.signs box27773_9_gram44_run0 0 0 1 2 (55825171224638) false = box27773_9_gram44_left := by decide +kernel

def box27773_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram44_run0 0 0 1 2 (55825171224638) true).map Grid.toRows)
def box27773_9_gram44_right : Option (Grid 12) := box27773_9_gram44_rightRows.map Grid.ofRows
theorem box27773_9_gram44_right_eq : splitChild? row27773Orientation.signs box27773_9_gram44_run0 0 0 1 2 (55825171224638) true = box27773_9_gram44_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
