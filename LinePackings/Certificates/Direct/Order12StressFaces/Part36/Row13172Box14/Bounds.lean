module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13172_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box13172_14_start : Option (Grid 12) := box13172_14_startRows.map Grid.ofRows
theorem box13172_14_start_eq : (some (angleStart row13172Pattern row13172Cuts (208959985835573, 209329421742506))) = box13172_14_start := by decide +kernel

def box13172_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_start.bind (run row13172Orientation.signs 7 0x84b942a7a9b6a276b085b7a2a372))).map Grid.toRows)
def box13172_14_gram0_run0 : Option (Grid 12) := box13172_14_gram0_run0Rows.map Grid.ofRows
theorem box13172_14_gram0_run0_eq : (box13172_14_start.bind (run row13172Orientation.signs 7 0x84b942a7a9b6a276b085b7a2a372)) = box13172_14_gram0_run0 := by decide +kernel

theorem box13172_14_gram0_run : box13172_14_start.bind (run row13172Orientation.signs 7 0x84b942a7a9b6a276b085b7a2a372) = box13172_14_gram0_run0 :=
  box13172_14_gram0_run0_eq

def box13172_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram0_run0 0 0 3 10 (-128080806247741) false).map Grid.toRows)
def box13172_14_gram0_left : Option (Grid 12) := box13172_14_gram0_leftRows.map Grid.ofRows
theorem box13172_14_gram0_left_eq : splitChild? row13172Orientation.signs box13172_14_gram0_run0 0 0 3 10 (-128080806247741) false = box13172_14_gram0_left := by decide +kernel

def box13172_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram0_run0 0 0 3 10 (-128080806247741) true).map Grid.toRows)
def box13172_14_gram0_right : Option (Grid 12) := box13172_14_gram0_rightRows.map Grid.ofRows
theorem box13172_14_gram0_right_eq : splitChild? row13172Orientation.signs box13172_14_gram0_run0 0 0 3 10 (-128080806247741) true = box13172_14_gram0_right := by decide +kernel

theorem box13172_14_gram16_run : box13172_14_gram0_right.bind (run row13172Orientation.signs 0 0x0) = box13172_14_gram0_right :=
  run_from_zero row13172Orientation.signs 0 box13172_14_gram0_right

def box13172_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram0_right 0 0 3 4 (108748038665641) false).map Grid.toRows)
def box13172_14_gram16_left : Option (Grid 12) := box13172_14_gram16_leftRows.map Grid.ofRows
theorem box13172_14_gram16_left_eq : splitChild? row13172Orientation.signs box13172_14_gram0_right 0 0 3 4 (108748038665641) false = box13172_14_gram16_left := by decide +kernel

def box13172_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram0_right 0 0 3 4 (108748038665641) true).map Grid.toRows)
def box13172_14_gram16_right : Option (Grid 12) := box13172_14_gram16_rightRows.map Grid.ofRows
theorem box13172_14_gram16_right_eq : splitChild? row13172Orientation.signs box13172_14_gram0_right 0 0 3 4 (108748038665641) true = box13172_14_gram16_right := by decide +kernel

def box13172_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram16_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
def box13172_14_gram17_run0 : Option (Grid 12) := box13172_14_gram17_run0Rows.map Grid.ofRows
theorem box13172_14_gram17_run0_eq : (box13172_14_gram16_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_14_gram17_run0 := by decide +kernel

theorem box13172_14_gram17_run : box13172_14_gram16_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_14_gram17_run0 :=
  box13172_14_gram17_run0_eq

def box13172_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram17_run0 0 0 3 10 (-87456498500359) false).map Grid.toRows)
def box13172_14_gram17_left : Option (Grid 12) := box13172_14_gram17_leftRows.map Grid.ofRows
theorem box13172_14_gram17_left_eq : splitChild? row13172Orientation.signs box13172_14_gram17_run0 0 0 3 10 (-87456498500359) false = box13172_14_gram17_left := by decide +kernel

def box13172_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram17_run0 0 0 3 10 (-87456498500359) true).map Grid.toRows)
def box13172_14_gram17_right : Option (Grid 12) := box13172_14_gram17_rightRows.map Grid.ofRows
theorem box13172_14_gram17_right_eq : splitChild? row13172Orientation.signs box13172_14_gram17_run0 0 0 3 10 (-87456498500359) true = box13172_14_gram17_right := by decide +kernel

def box13172_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram17_left.bind (run row13172Orientation.signs 1 0x63a7))).map Grid.toRows)
def box13172_14_gram18_run0 : Option (Grid 12) := box13172_14_gram18_run0Rows.map Grid.ofRows
theorem box13172_14_gram18_run0_eq : (box13172_14_gram17_left.bind (run row13172Orientation.signs 1 0x63a7)) = box13172_14_gram18_run0 := by decide +kernel

theorem box13172_14_gram18_run : box13172_14_gram17_left.bind (run row13172Orientation.signs 1 0x63a7) = box13172_14_gram18_run0 :=
  box13172_14_gram18_run0_eq

def box13172_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram18_run0 0 0 3 4 (68763200462175) false).map Grid.toRows)
def box13172_14_gram18_left : Option (Grid 12) := box13172_14_gram18_leftRows.map Grid.ofRows
theorem box13172_14_gram18_left_eq : splitChild? row13172Orientation.signs box13172_14_gram18_run0 0 0 3 4 (68763200462175) false = box13172_14_gram18_left := by decide +kernel

def box13172_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram18_run0 0 0 3 4 (68763200462175) true).map Grid.toRows)
def box13172_14_gram18_right : Option (Grid 12) := box13172_14_gram18_rightRows.map Grid.ofRows
theorem box13172_14_gram18_right_eq : splitChild? row13172Orientation.signs box13172_14_gram18_run0 0 0 3 4 (68763200462175) true = box13172_14_gram18_right := by decide +kernel

def box13172_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram18_right.bind (run row13172Orientation.signs 2 0xa0414031))).map Grid.toRows)
def box13172_14_gram30_run0 : Option (Grid 12) := box13172_14_gram30_run0Rows.map Grid.ofRows
theorem box13172_14_gram30_run0_eq : (box13172_14_gram18_right.bind (run row13172Orientation.signs 2 0xa0414031)) = box13172_14_gram30_run0 := by decide +kernel

theorem box13172_14_gram30_run : box13172_14_gram18_right.bind (run row13172Orientation.signs 2 0xa0414031) = box13172_14_gram30_run0 :=
  box13172_14_gram30_run0_eq

def box13172_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram30_run0 0 0 3 10 (-107768652374050) false).map Grid.toRows)
def box13172_14_gram30_left : Option (Grid 12) := box13172_14_gram30_leftRows.map Grid.ofRows
theorem box13172_14_gram30_left_eq : splitChild? row13172Orientation.signs box13172_14_gram30_run0 0 0 3 10 (-107768652374050) false = box13172_14_gram30_left := by decide +kernel

def box13172_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram30_run0 0 0 3 10 (-107768652374050) true).map Grid.toRows)
def box13172_14_gram30_right : Option (Grid 12) := box13172_14_gram30_rightRows.map Grid.ofRows
theorem box13172_14_gram30_right_eq : splitChild? row13172Orientation.signs box13172_14_gram30_run0 0 0 3 10 (-107768652374050) true = box13172_14_gram30_right := by decide +kernel

theorem box13172_14_gram31_run : box13172_14_gram30_left.bind (run row13172Orientation.signs 0 0x0) = box13172_14_gram30_left :=
  run_from_zero row13172Orientation.signs 0 box13172_14_gram30_left

def box13172_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram30_left 0 0 3 4 (88755619563908) false).map Grid.toRows)
def box13172_14_gram31_left : Option (Grid 12) := box13172_14_gram31_leftRows.map Grid.ofRows
theorem box13172_14_gram31_left_eq : splitChild? row13172Orientation.signs box13172_14_gram30_left 0 0 3 4 (88755619563908) false = box13172_14_gram31_left := by decide +kernel

def box13172_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram30_left 0 0 3 4 (88755619563908) true).map Grid.toRows)
def box13172_14_gram31_right : Option (Grid 12) := box13172_14_gram31_rightRows.map Grid.ofRows
theorem box13172_14_gram31_right_eq : splitChild? row13172Orientation.signs box13172_14_gram30_left 0 0 3 4 (88755619563908) true = box13172_14_gram31_right := by decide +kernel

def box13172_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram31_left.bind (run row13172Orientation.signs 27 0xb043b3a8a8b3b3a7b740b043b3a8a8b3b3a7b740a873b0438740b3a8a8b3b3a8b3a7a8738473b74087408470a0737043b04190414031))).map Grid.toRows)
def box13172_14_gram32_run0 : Option (Grid 12) := box13172_14_gram32_run0Rows.map Grid.ofRows
theorem box13172_14_gram32_run0_eq : (box13172_14_gram31_left.bind (run row13172Orientation.signs 27 0xb043b3a8a8b3b3a7b740b043b3a8a8b3b3a7b740a873b0438740b3a8a8b3b3a8b3a7a8738473b74087408470a0737043b04190414031)) = box13172_14_gram32_run0 := by decide +kernel

theorem box13172_14_gram32_run : box13172_14_gram31_left.bind (run row13172Orientation.signs 27 0xb043b3a8a8b3b3a7b740b043b3a8a8b3b3a7b740a873b0438740b3a8a8b3b3a8b3a7a8738473b74087408470a0737043b04190414031) = box13172_14_gram32_run0 :=
  box13172_14_gram32_run0_eq

def box13172_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram32_run0 0 0 3 10 (-117924729310896) false).map Grid.toRows)
def box13172_14_gram32_left : Option (Grid 12) := box13172_14_gram32_leftRows.map Grid.ofRows
theorem box13172_14_gram32_left_eq : splitChild? row13172Orientation.signs box13172_14_gram32_run0 0 0 3 10 (-117924729310896) false = box13172_14_gram32_left := by decide +kernel

def box13172_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram32_run0 0 0 3 10 (-117924729310896) true).map Grid.toRows)
def box13172_14_gram32_right : Option (Grid 12) := box13172_14_gram32_rightRows.map Grid.ofRows
theorem box13172_14_gram32_right_eq : splitChild? row13172Orientation.signs box13172_14_gram32_run0 0 0 3 10 (-117924729310896) true = box13172_14_gram32_right := by decide +kernel

theorem box13172_14_gram58_run : box13172_14_gram30_right.bind (run row13172Orientation.signs 0 0x0) = box13172_14_gram30_right :=
  run_from_zero row13172Orientation.signs 0 box13172_14_gram30_right

def box13172_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram30_right 0 0 3 4 (88755619563908) false).map Grid.toRows)
def box13172_14_gram58_left : Option (Grid 12) := box13172_14_gram58_leftRows.map Grid.ofRows
theorem box13172_14_gram58_left_eq : splitChild? row13172Orientation.signs box13172_14_gram30_right 0 0 3 4 (88755619563908) false = box13172_14_gram58_left := by decide +kernel

def box13172_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram30_right 0 0 3 4 (88755619563908) true).map Grid.toRows)
def box13172_14_gram58_right : Option (Grid 12) := box13172_14_gram58_rightRows.map Grid.ofRows
theorem box13172_14_gram58_right_eq : splitChild? row13172Orientation.signs box13172_14_gram30_right 0 0 3 4 (88755619563908) true = box13172_14_gram58_right := by decide +kernel

def box13172_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram58_right.bind (run row13172Orientation.signs 2 0x70434031))).map Grid.toRows)
def box13172_14_gram64_run0 : Option (Grid 12) := box13172_14_gram64_run0Rows.map Grid.ofRows
theorem box13172_14_gram64_run0_eq : (box13172_14_gram58_right.bind (run row13172Orientation.signs 2 0x70434031)) = box13172_14_gram64_run0 := by decide +kernel

theorem box13172_14_gram64_run : box13172_14_gram58_right.bind (run row13172Orientation.signs 2 0x70434031) = box13172_14_gram64_run0 :=
  box13172_14_gram64_run0_eq

def box13172_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram64_run0 0 0 3 10 (-97612575437205) false).map Grid.toRows)
def box13172_14_gram64_left : Option (Grid 12) := box13172_14_gram64_leftRows.map Grid.ofRows
theorem box13172_14_gram64_left_eq : splitChild? row13172Orientation.signs box13172_14_gram64_run0 0 0 3 10 (-97612575437205) false = box13172_14_gram64_left := by decide +kernel

def box13172_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram64_run0 0 0 3 10 (-97612575437205) true).map Grid.toRows)
def box13172_14_gram64_right : Option (Grid 12) := box13172_14_gram64_rightRows.map Grid.ofRows
theorem box13172_14_gram64_right_eq : splitChild? row13172Orientation.signs box13172_14_gram64_run0 0 0 3 10 (-97612575437205) true = box13172_14_gram64_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
