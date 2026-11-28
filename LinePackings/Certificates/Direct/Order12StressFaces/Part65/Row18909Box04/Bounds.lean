module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box18909_4_start : Option (Grid 12) := box18909_4_startRows.map Grid.ofRows
theorem box18909_4_start_eq : (some (angleStart row18909Pattern row18909Cuts (205265626766245, 205635062673177))) = box18909_4_start := by decide +kernel

def box18909_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_start.bind (run row18909Orientation.signs 14 0x21303210215332102153213032102153a17595314380814021303210))).map Grid.toRows)
def box18909_4_gram0_run0 : Option (Grid 12) := box18909_4_gram0_run0Rows.map Grid.ofRows
theorem box18909_4_gram0_run0_eq : (box18909_4_start.bind (run row18909Orientation.signs 14 0x21303210215332102153213032102153a17595314380814021303210)) = box18909_4_gram0_run0 := by decide +kernel

theorem box18909_4_gram0_run : box18909_4_start.bind (run row18909Orientation.signs 14 0x21303210215332102153213032102153a17595314380814021303210) = box18909_4_gram0_run0 :=
  box18909_4_gram0_run0_eq

def box18909_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram0_run0 0 0 5 9 (53740016632864) false).map Grid.toRows)
def box18909_4_gram0_left : Option (Grid 12) := box18909_4_gram0_leftRows.map Grid.ofRows
theorem box18909_4_gram0_left_eq : splitChild? row18909Orientation.signs box18909_4_gram0_run0 0 0 5 9 (53740016632864) false = box18909_4_gram0_left := by decide +kernel

def box18909_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram0_run0 0 0 5 9 (53740016632864) true).map Grid.toRows)
def box18909_4_gram0_right : Option (Grid 12) := box18909_4_gram0_rightRows.map Grid.ofRows
theorem box18909_4_gram0_right_eq : splitChild? row18909Orientation.signs box18909_4_gram0_run0 0 0 5 9 (53740016632864) true = box18909_4_gram0_right := by decide +kernel

def box18909_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram0_left.bind (run row18909Orientation.signs 18 0x725360525021213032102153823021303210215321304210321021532130321021539351))).map Grid.toRows)
def box18909_4_gram1_run0 : Option (Grid 12) := box18909_4_gram1_run0Rows.map Grid.ofRows
theorem box18909_4_gram1_run0_eq : (box18909_4_gram0_left.bind (run row18909Orientation.signs 18 0x725360525021213032102153823021303210215321304210321021532130321021539351)) = box18909_4_gram1_run0 := by decide +kernel

theorem box18909_4_gram1_run : box18909_4_gram0_left.bind (run row18909Orientation.signs 18 0x725360525021213032102153823021303210215321304210321021532130321021539351) = box18909_4_gram1_run0 :=
  box18909_4_gram1_run0_eq

def box18909_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram1_run0 0 0 3 9 (-97332332041698) false).map Grid.toRows)
def box18909_4_gram1_left : Option (Grid 12) := box18909_4_gram1_leftRows.map Grid.ofRows
theorem box18909_4_gram1_left_eq : splitChild? row18909Orientation.signs box18909_4_gram1_run0 0 0 3 9 (-97332332041698) false = box18909_4_gram1_left := by decide +kernel

def box18909_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram1_run0 0 0 3 9 (-97332332041698) true).map Grid.toRows)
def box18909_4_gram1_right : Option (Grid 12) := box18909_4_gram1_rightRows.map Grid.ofRows
theorem box18909_4_gram1_right_eq : splitChild? row18909Orientation.signs box18909_4_gram1_run0 0 0 3 9 (-97332332041698) true = box18909_4_gram1_right := by decide +kernel

theorem box18909_4_gram19_run : box18909_4_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram1_right

def box18909_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram1_right 0 0 1 9 (80631015484536) false).map Grid.toRows)
def box18909_4_gram19_left : Option (Grid 12) := box18909_4_gram19_leftRows.map Grid.ofRows
theorem box18909_4_gram19_left_eq : splitChild? row18909Orientation.signs box18909_4_gram1_right 0 0 1 9 (80631015484536) false = box18909_4_gram19_left := by decide +kernel

def box18909_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram1_right 0 0 1 9 (80631015484536) true).map Grid.toRows)
def box18909_4_gram19_right : Option (Grid 12) := box18909_4_gram19_rightRows.map Grid.ofRows
theorem box18909_4_gram19_right_eq : splitChild? row18909Orientation.signs box18909_4_gram1_right 0 0 1 9 (80631015484536) true = box18909_4_gram19_right := by decide +kernel

def box18909_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram19_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_4_gram20_run0 : Option (Grid 12) := box18909_4_gram20_run0Rows.map Grid.ofRows
theorem box18909_4_gram20_run0_eq : (box18909_4_gram19_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_4_gram20_run0 := by decide +kernel

theorem box18909_4_gram20_run : box18909_4_gram19_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_4_gram20_run0 :=
  box18909_4_gram20_run0_eq

def box18909_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram20_run0 0 0 5 9 (-4715758962321) false).map Grid.toRows)
def box18909_4_gram20_left : Option (Grid 12) := box18909_4_gram20_leftRows.map Grid.ofRows
theorem box18909_4_gram20_left_eq : splitChild? row18909Orientation.signs box18909_4_gram20_run0 0 0 5 9 (-4715758962321) false = box18909_4_gram20_left := by decide +kernel

def box18909_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram20_run0 0 0 5 9 (-4715758962321) true).map Grid.toRows)
def box18909_4_gram20_right : Option (Grid 12) := box18909_4_gram20_rightRows.map Grid.ofRows
theorem box18909_4_gram20_right_eq : splitChild? row18909Orientation.signs box18909_4_gram20_run0 0 0 5 9 (-4715758962321) true = box18909_4_gram20_right := by decide +kernel

def box18909_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram0_right.bind (run row18909Orientation.signs 18 0x605250218230213042103210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_4_gram84_run0 : Option (Grid 12) := box18909_4_gram84_run0Rows.map Grid.ofRows
theorem box18909_4_gram84_run0_eq : (box18909_4_gram0_right.bind (run row18909Orientation.signs 18 0x605250218230213042103210215321303210215321303210215321303210215321303210)) = box18909_4_gram84_run0 := by decide +kernel

theorem box18909_4_gram84_run : box18909_4_gram0_right.bind (run row18909Orientation.signs 18 0x605250218230213042103210215321303210215321303210215321303210215321303210) = box18909_4_gram84_run0 :=
  box18909_4_gram84_run0_eq

def box18909_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram84_run0 0 0 3 9 (-111770001300544) false).map Grid.toRows)
def box18909_4_gram84_left : Option (Grid 12) := box18909_4_gram84_leftRows.map Grid.ofRows
theorem box18909_4_gram84_left_eq : splitChild? row18909Orientation.signs box18909_4_gram84_run0 0 0 3 9 (-111770001300544) false = box18909_4_gram84_left := by decide +kernel

def box18909_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram84_run0 0 0 3 9 (-111770001300544) true).map Grid.toRows)
def box18909_4_gram84_right : Option (Grid 12) := box18909_4_gram84_rightRows.map Grid.ofRows
theorem box18909_4_gram84_right_eq : splitChild? row18909Orientation.signs box18909_4_gram84_run0 0 0 3 9 (-111770001300544) true = box18909_4_gram84_right := by decide +kernel

theorem box18909_4_gram112_run : box18909_4_gram84_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram84_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram84_right

def box18909_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram84_right 0 0 5 9 (128329810684185) false).map Grid.toRows)
def box18909_4_gram112_left : Option (Grid 12) := box18909_4_gram112_leftRows.map Grid.ofRows
theorem box18909_4_gram112_left_eq : splitChild? row18909Orientation.signs box18909_4_gram84_right 0 0 5 9 (128329810684185) false = box18909_4_gram112_left := by decide +kernel

def box18909_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram84_right 0 0 5 9 (128329810684185) true).map Grid.toRows)
def box18909_4_gram112_right : Option (Grid 12) := box18909_4_gram112_rightRows.map Grid.ofRows
theorem box18909_4_gram112_right_eq : splitChild? row18909Orientation.signs box18909_4_gram84_right 0 0 5 9 (128329810684185) true = box18909_4_gram112_right := by decide +kernel

theorem box18909_4_gram113_run : box18909_4_gram112_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram112_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram112_left

def box18909_4_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram112_left 0 0 1 9 (80631015484536) false).map Grid.toRows)
def box18909_4_gram113_left : Option (Grid 12) := box18909_4_gram113_leftRows.map Grid.ofRows
theorem box18909_4_gram113_left_eq : splitChild? row18909Orientation.signs box18909_4_gram112_left 0 0 1 9 (80631015484536) false = box18909_4_gram113_left := by decide +kernel

def box18909_4_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram112_left 0 0 1 9 (80631015484536) true).map Grid.toRows)
def box18909_4_gram113_right : Option (Grid 12) := box18909_4_gram113_rightRows.map Grid.ofRows
theorem box18909_4_gram113_right_eq : splitChild? row18909Orientation.signs box18909_4_gram112_left 0 0 1 9 (80631015484536) true = box18909_4_gram113_right := by decide +kernel

def box18909_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram113_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
def box18909_4_gram114_run0 : Option (Grid 12) := box18909_4_gram114_run0Rows.map Grid.ofRows
theorem box18909_4_gram114_run0_eq : (box18909_4_gram113_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_4_gram114_run0 := by decide +kernel

theorem box18909_4_gram114_run : box18909_4_gram113_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_4_gram114_run0 :=
  box18909_4_gram114_run0_eq

def box18909_4_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram114_run0 0 0 3 9 (-64837470614227) false).map Grid.toRows)
def box18909_4_gram114_left : Option (Grid 12) := box18909_4_gram114_leftRows.map Grid.ofRows
theorem box18909_4_gram114_left_eq : splitChild? row18909Orientation.signs box18909_4_gram114_run0 0 0 3 9 (-64837470614227) false = box18909_4_gram114_left := by decide +kernel

def box18909_4_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram114_run0 0 0 3 9 (-64837470614227) true).map Grid.toRows)
def box18909_4_gram114_right : Option (Grid 12) := box18909_4_gram114_rightRows.map Grid.ofRows
theorem box18909_4_gram114_right_eq : splitChild? row18909Orientation.signs box18909_4_gram114_run0 0 0 3 9 (-64837470614227) true = box18909_4_gram114_right := by decide +kernel

def box18909_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram113_right.bind (run row18909Orientation.signs 3 0x917474919174))).map Grid.toRows)
def box18909_4_gram143_run0 : Option (Grid 12) := box18909_4_gram143_run0Rows.map Grid.ofRows
theorem box18909_4_gram143_run0_eq : (box18909_4_gram113_right.bind (run row18909Orientation.signs 3 0x917474919174)) = box18909_4_gram143_run0 := by decide +kernel

theorem box18909_4_gram143_run : box18909_4_gram113_right.bind (run row18909Orientation.signs 3 0x917474919174) = box18909_4_gram143_run0 :=
  box18909_4_gram143_run0_eq

def box18909_4_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram143_run0 0 0 3 9 (-64837470614227) false).map Grid.toRows)
def box18909_4_gram143_left : Option (Grid 12) := box18909_4_gram143_leftRows.map Grid.ofRows
theorem box18909_4_gram143_left_eq : splitChild? row18909Orientation.signs box18909_4_gram143_run0 0 0 3 9 (-64837470614227) false = box18909_4_gram143_left := by decide +kernel

def box18909_4_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram143_run0 0 0 3 9 (-64837470614227) true).map Grid.toRows)
def box18909_4_gram143_right : Option (Grid 12) := box18909_4_gram143_rightRows.map Grid.ofRows
theorem box18909_4_gram143_right_eq : splitChild? row18909Orientation.signs box18909_4_gram143_run0 0 0 3 9 (-64837470614227) true = box18909_4_gram143_right := by decide +kernel

theorem box18909_4_gram194_run : box18909_4_gram112_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram112_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram112_right

def box18909_4_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram112_right 0 0 1 9 (80631015484536) false).map Grid.toRows)
def box18909_4_gram194_left : Option (Grid 12) := box18909_4_gram194_leftRows.map Grid.ofRows
theorem box18909_4_gram194_left_eq : splitChild? row18909Orientation.signs box18909_4_gram112_right 0 0 1 9 (80631015484536) false = box18909_4_gram194_left := by decide +kernel

def box18909_4_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram112_right 0 0 1 9 (80631015484536) true).map Grid.toRows)
def box18909_4_gram194_right : Option (Grid 12) := box18909_4_gram194_rightRows.map Grid.ofRows
theorem box18909_4_gram194_right_eq : splitChild? row18909Orientation.signs box18909_4_gram112_right 0 0 1 9 (80631015484536) true = box18909_4_gram194_right := by decide +kernel

def box18909_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram194_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
def box18909_4_gram200_run0 : Option (Grid 12) := box18909_4_gram200_run0Rows.map Grid.ofRows
theorem box18909_4_gram200_run0_eq : (box18909_4_gram194_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_4_gram200_run0 := by decide +kernel

theorem box18909_4_gram200_run : box18909_4_gram194_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_4_gram200_run0 :=
  box18909_4_gram200_run0_eq

def box18909_4_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram200_run0 0 0 3 9 (-64837470614227) false).map Grid.toRows)
def box18909_4_gram200_left : Option (Grid 12) := box18909_4_gram200_leftRows.map Grid.ofRows
theorem box18909_4_gram200_left_eq : splitChild? row18909Orientation.signs box18909_4_gram200_run0 0 0 3 9 (-64837470614227) false = box18909_4_gram200_left := by decide +kernel

def box18909_4_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram200_run0 0 0 3 9 (-64837470614227) true).map Grid.toRows)
def box18909_4_gram200_right : Option (Grid 12) := box18909_4_gram200_rightRows.map Grid.ofRows
theorem box18909_4_gram200_right_eq : splitChild? row18909Orientation.signs box18909_4_gram200_run0 0 0 3 9 (-64837470614227) true = box18909_4_gram200_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
