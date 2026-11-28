module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (204711472905845, 204896190859312)))).map Grid.toRows)
def box27686_5_start : Option (Grid 12) := box27686_5_startRows.map Grid.ofRows
theorem box27686_5_start_eq : (some (angleStart row27686Pattern row27686Cuts (204711472905845, 204896190859312))) = box27686_5_start := by decide +kernel

def box27686_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140))).map Grid.toRows)
def box27686_5_gram0_run0 : Option (Grid 12) := box27686_5_gram0_run0Rows.map Grid.ofRows
theorem box27686_5_gram0_run0_eq : (box27686_5_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140)) = box27686_5_gram0_run0 := by decide +kernel

theorem box27686_5_gram0_run : box27686_5_start.bind (run row27686Orientation.signs 6 0x321021303210647243909140) = box27686_5_gram0_run0 :=
  box27686_5_gram0_run0_eq

def box27686_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram0_run0 0 0 3 7 (11455724772129) false).map Grid.toRows)
def box27686_5_gram0_left : Option (Grid 12) := box27686_5_gram0_leftRows.map Grid.ofRows
theorem box27686_5_gram0_left_eq : splitChild? row27686Orientation.signs box27686_5_gram0_run0 0 0 3 7 (11455724772129) false = box27686_5_gram0_left := by decide +kernel

def box27686_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram0_run0 0 0 3 7 (11455724772129) true).map Grid.toRows)
def box27686_5_gram0_right : Option (Grid 12) := box27686_5_gram0_rightRows.map Grid.ofRows
theorem box27686_5_gram0_right_eq : splitChild? row27686Orientation.signs box27686_5_gram0_run0 0 0 3 7 (11455724772129) true = box27686_5_gram0_right := by decide +kernel

theorem box27686_5_gram1_run : box27686_5_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram0_left

def box27686_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram0_left 0 0 3 7 (-85264508271462) false).map Grid.toRows)
def box27686_5_gram1_left : Option (Grid 12) := box27686_5_gram1_leftRows.map Grid.ofRows
theorem box27686_5_gram1_left_eq : splitChild? row27686Orientation.signs box27686_5_gram0_left 0 0 3 7 (-85264508271462) false = box27686_5_gram1_left := by decide +kernel

def box27686_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram0_left 0 0 3 7 (-85264508271462) true).map Grid.toRows)
def box27686_5_gram1_right : Option (Grid 12) := box27686_5_gram1_rightRows.map Grid.ofRows
theorem box27686_5_gram1_right_eq : splitChild? row27686Orientation.signs box27686_5_gram0_left 0 0 3 7 (-85264508271462) true = box27686_5_gram1_right := by decide +kernel

theorem box27686_5_gram19_run : box27686_5_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram1_right

def box27686_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram1_right 0 0 1 7 (-110593422978630) false).map Grid.toRows)
def box27686_5_gram19_left : Option (Grid 12) := box27686_5_gram19_leftRows.map Grid.ofRows
theorem box27686_5_gram19_left_eq : splitChild? row27686Orientation.signs box27686_5_gram1_right 0 0 1 7 (-110593422978630) false = box27686_5_gram19_left := by decide +kernel

def box27686_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram1_right 0 0 1 7 (-110593422978630) true).map Grid.toRows)
def box27686_5_gram19_right : Option (Grid 12) := box27686_5_gram19_rightRows.map Grid.ofRows
theorem box27686_5_gram19_right_eq : splitChild? row27686Orientation.signs box27686_5_gram1_right 0 0 1 7 (-110593422978630) true = box27686_5_gram19_right := by decide +kernel

def box27686_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram19_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_5_gram20_run0 : Option (Grid 12) := box27686_5_gram20_run0Rows.map Grid.ofRows
theorem box27686_5_gram20_run0_eq : (box27686_5_gram19_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_5_gram20_run0 := by decide +kernel

theorem box27686_5_gram20_run : box27686_5_gram19_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_5_gram20_run0 :=
  box27686_5_gram20_run0_eq

def box27686_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram20_run0 0 0 1 10 (110593422978630) false).map Grid.toRows)
def box27686_5_gram20_left : Option (Grid 12) := box27686_5_gram20_leftRows.map Grid.ofRows
theorem box27686_5_gram20_left_eq : splitChild? row27686Orientation.signs box27686_5_gram20_run0 0 0 1 10 (110593422978630) false = box27686_5_gram20_left := by decide +kernel

def box27686_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram20_run0 0 0 1 10 (110593422978630) true).map Grid.toRows)
def box27686_5_gram20_right : Option (Grid 12) := box27686_5_gram20_rightRows.map Grid.ofRows
theorem box27686_5_gram20_right_eq : splitChild? row27686Orientation.signs box27686_5_gram20_run0 0 0 1 10 (110593422978630) true = box27686_5_gram20_right := by decide +kernel

theorem box27686_5_gram76_run : box27686_5_gram20_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram20_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram20_right

def box27686_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram20_right 0 0 3 7 (-36904391749667) false).map Grid.toRows)
def box27686_5_gram76_left : Option (Grid 12) := box27686_5_gram76_leftRows.map Grid.ofRows
theorem box27686_5_gram76_left_eq : splitChild? row27686Orientation.signs box27686_5_gram20_right 0 0 3 7 (-36904391749667) false = box27686_5_gram76_left := by decide +kernel

def box27686_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram20_right 0 0 3 7 (-36904391749667) true).map Grid.toRows)
def box27686_5_gram76_right : Option (Grid 12) := box27686_5_gram76_rightRows.map Grid.ofRows
theorem box27686_5_gram76_right_eq : splitChild? row27686Orientation.signs box27686_5_gram20_right 0 0 3 7 (-36904391749667) true = box27686_5_gram76_right := by decide +kernel

theorem box27686_5_gram94_run : box27686_5_gram76_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram76_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram76_right

def box27686_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram76_right 0 0 1 7 (-157744806918971) false).map Grid.toRows)
def box27686_5_gram94_left : Option (Grid 12) := box27686_5_gram94_leftRows.map Grid.ofRows
theorem box27686_5_gram94_left_eq : splitChild? row27686Orientation.signs box27686_5_gram76_right 0 0 1 7 (-157744806918971) false = box27686_5_gram94_left := by decide +kernel

def box27686_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram76_right 0 0 1 7 (-157744806918971) true).map Grid.toRows)
def box27686_5_gram94_right : Option (Grid 12) := box27686_5_gram94_rightRows.map Grid.ofRows
theorem box27686_5_gram94_right_eq : splitChild? row27686Orientation.signs box27686_5_gram76_right 0 0 1 7 (-157744806918971) true = box27686_5_gram94_right := by decide +kernel

theorem box27686_5_gram112_run : box27686_5_gram94_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram94_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram94_right

def box27686_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram94_right 0 0 1 10 (157744806918971) false).map Grid.toRows)
def box27686_5_gram112_left : Option (Grid 12) := box27686_5_gram112_leftRows.map Grid.ofRows
theorem box27686_5_gram112_left_eq : splitChild? row27686Orientation.signs box27686_5_gram94_right 0 0 1 10 (157744806918971) false = box27686_5_gram112_left := by decide +kernel

def box27686_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram94_right 0 0 1 10 (157744806918971) true).map Grid.toRows)
def box27686_5_gram112_right : Option (Grid 12) := box27686_5_gram112_rightRows.map Grid.ofRows
theorem box27686_5_gram112_right_eq : splitChild? row27686Orientation.signs box27686_5_gram94_right 0 0 1 10 (157744806918971) true = box27686_5_gram112_right := by decide +kernel

theorem box27686_5_gram161_run : box27686_5_gram19_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram19_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram19_right

def box27686_5_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram19_right 0 0 1 10 (110593422978630) false).map Grid.toRows)
def box27686_5_gram161_left : Option (Grid 12) := box27686_5_gram161_leftRows.map Grid.ofRows
theorem box27686_5_gram161_left_eq : splitChild? row27686Orientation.signs box27686_5_gram19_right 0 0 1 10 (110593422978630) false = box27686_5_gram161_left := by decide +kernel

def box27686_5_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram19_right 0 0 1 10 (110593422978630) true).map Grid.toRows)
def box27686_5_gram161_right : Option (Grid 12) := box27686_5_gram161_rightRows.map Grid.ofRows
theorem box27686_5_gram161_right_eq : splitChild? row27686Orientation.signs box27686_5_gram19_right 0 0 1 10 (110593422978630) true = box27686_5_gram161_right := by decide +kernel

theorem box27686_5_gram207_run : box27686_5_gram161_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram161_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram161_right

def box27686_5_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram161_right 0 0 3 7 (-36904391749667) false).map Grid.toRows)
def box27686_5_gram207_left : Option (Grid 12) := box27686_5_gram207_leftRows.map Grid.ofRows
theorem box27686_5_gram207_left_eq : splitChild? row27686Orientation.signs box27686_5_gram161_right 0 0 3 7 (-36904391749667) false = box27686_5_gram207_left := by decide +kernel

def box27686_5_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram161_right 0 0 3 7 (-36904391749667) true).map Grid.toRows)
def box27686_5_gram207_right : Option (Grid 12) := box27686_5_gram207_rightRows.map Grid.ofRows
theorem box27686_5_gram207_right_eq : splitChild? row27686Orientation.signs box27686_5_gram161_right 0 0 3 7 (-36904391749667) true = box27686_5_gram207_right := by decide +kernel

def box27686_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram207_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_5_gram213_run0 : Option (Grid 12) := box27686_5_gram213_run0Rows.map Grid.ofRows
theorem box27686_5_gram213_run0_eq : (box27686_5_gram207_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_5_gram213_run0 := by decide +kernel

theorem box27686_5_gram213_run : box27686_5_gram207_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_5_gram213_run0 :=
  box27686_5_gram213_run0_eq

def box27686_5_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram213_run0 0 0 1 7 (-63442039038289) false).map Grid.toRows)
def box27686_5_gram213_left : Option (Grid 12) := box27686_5_gram213_leftRows.map Grid.ofRows
theorem box27686_5_gram213_left_eq : splitChild? row27686Orientation.signs box27686_5_gram213_run0 0 0 1 7 (-63442039038289) false = box27686_5_gram213_left := by decide +kernel

def box27686_5_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram213_run0 0 0 1 7 (-63442039038289) true).map Grid.toRows)
def box27686_5_gram213_right : Option (Grid 12) := box27686_5_gram213_rightRows.map Grid.ofRows
theorem box27686_5_gram213_right_eq : splitChild? row27686Orientation.signs box27686_5_gram213_run0 0 0 1 7 (-63442039038289) true = box27686_5_gram213_right := by decide +kernel

theorem box27686_5_gram214_run : box27686_5_gram213_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram213_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram213_left

def box27686_5_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram213_left 0 0 1 10 (157744806918971) false).map Grid.toRows)
def box27686_5_gram214_left : Option (Grid 12) := box27686_5_gram214_leftRows.map Grid.ofRows
theorem box27686_5_gram214_left_eq : splitChild? row27686Orientation.signs box27686_5_gram213_left 0 0 1 10 (157744806918971) false = box27686_5_gram214_left := by decide +kernel

def box27686_5_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram213_left 0 0 1 10 (157744806918971) true).map Grid.toRows)
def box27686_5_gram214_right : Option (Grid 12) := box27686_5_gram214_rightRows.map Grid.ofRows
theorem box27686_5_gram214_right_eq : splitChild? row27686Orientation.signs box27686_5_gram213_left 0 0 1 10 (157744806918971) true = box27686_5_gram214_right := by decide +kernel

def box27686_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram214_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_5_gram215_run0 : Option (Grid 12) := box27686_5_gram215_run0Rows.map Grid.ofRows
theorem box27686_5_gram215_run0_eq : (box27686_5_gram214_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_5_gram215_run0 := by decide +kernel

theorem box27686_5_gram215_run : box27686_5_gram214_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_5_gram215_run0 :=
  box27686_5_gram215_run0_eq

def box27686_5_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram215_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
def box27686_5_gram215_left : Option (Grid 12) := box27686_5_gram215_leftRows.map Grid.ofRows
theorem box27686_5_gram215_left_eq : splitChild? row27686Orientation.signs box27686_5_gram215_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram215_left := by decide +kernel

def box27686_5_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram215_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
def box27686_5_gram215_right : Option (Grid 12) := box27686_5_gram215_rightRows.map Grid.ofRows
theorem box27686_5_gram215_right_eq : splitChild? row27686Orientation.signs box27686_5_gram215_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram215_right := by decide +kernel

theorem box27686_5_gram237_run : box27686_5_gram215_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram215_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram215_right

def box27686_5_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram215_right 0 0 1 7 (-87017731008460) false).map Grid.toRows)
def box27686_5_gram237_left : Option (Grid 12) := box27686_5_gram237_leftRows.map Grid.ofRows
theorem box27686_5_gram237_left_eq : splitChild? row27686Orientation.signs box27686_5_gram215_right 0 0 1 7 (-87017731008460) false = box27686_5_gram237_left := by decide +kernel

def box27686_5_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram215_right 0 0 1 7 (-87017731008460) true).map Grid.toRows)
def box27686_5_gram237_right : Option (Grid 12) := box27686_5_gram237_rightRows.map Grid.ofRows
theorem box27686_5_gram237_right_eq : splitChild? row27686Orientation.signs box27686_5_gram215_right 0 0 1 7 (-87017731008460) true = box27686_5_gram237_right := by decide +kernel

def box27686_5_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram214_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351))).map Grid.toRows)
def box27686_5_gram276_run0 : Option (Grid 12) := box27686_5_gram276_run0Rows.map Grid.ofRows
theorem box27686_5_gram276_run0_eq : (box27686_5_gram214_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351)) = box27686_5_gram276_run0 := by decide +kernel

theorem box27686_5_gram276_run : box27686_5_gram214_right.bind (run row27686Orientation.signs 4 0x4375547175a3a351) = box27686_5_gram276_run0 :=
  box27686_5_gram276_run0_eq

def box27686_5_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram276_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
def box27686_5_gram276_left : Option (Grid 12) := box27686_5_gram276_leftRows.map Grid.ofRows
theorem box27686_5_gram276_left_eq : splitChild? row27686Orientation.signs box27686_5_gram276_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram276_left := by decide +kernel

def box27686_5_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram276_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
def box27686_5_gram276_right : Option (Grid 12) := box27686_5_gram276_rightRows.map Grid.ofRows
theorem box27686_5_gram276_right_eq : splitChild? row27686Orientation.signs box27686_5_gram276_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram276_right := by decide +kernel

theorem box27686_5_gram304_run : box27686_5_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram0_right

def box27686_5_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram0_right 0 0 3 7 (108175957815720) false).map Grid.toRows)
def box27686_5_gram304_left : Option (Grid 12) := box27686_5_gram304_leftRows.map Grid.ofRows
theorem box27686_5_gram304_left_eq : splitChild? row27686Orientation.signs box27686_5_gram0_right 0 0 3 7 (108175957815720) false = box27686_5_gram304_left := by decide +kernel

def box27686_5_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram0_right 0 0 3 7 (108175957815720) true).map Grid.toRows)
def box27686_5_gram304_right : Option (Grid 12) := box27686_5_gram304_rightRows.map Grid.ofRows
theorem box27686_5_gram304_right_eq : splitChild? row27686Orientation.signs box27686_5_gram0_right 0 0 3 7 (108175957815720) true = box27686_5_gram304_right := by decide +kernel

theorem box27686_5_gram305_run : box27686_5_gram304_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram304_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram304_left

def box27686_5_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram304_left 0 0 1 7 (-110593422978630) false).map Grid.toRows)
def box27686_5_gram305_left : Option (Grid 12) := box27686_5_gram305_leftRows.map Grid.ofRows
theorem box27686_5_gram305_left_eq : splitChild? row27686Orientation.signs box27686_5_gram304_left 0 0 1 7 (-110593422978630) false = box27686_5_gram305_left := by decide +kernel

def box27686_5_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram304_left 0 0 1 7 (-110593422978630) true).map Grid.toRows)
def box27686_5_gram305_right : Option (Grid 12) := box27686_5_gram305_rightRows.map Grid.ofRows
theorem box27686_5_gram305_right_eq : splitChild? row27686Orientation.signs box27686_5_gram304_left 0 0 1 7 (-110593422978630) true = box27686_5_gram305_right := by decide +kernel

def box27686_5_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram305_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_5_gram306_run0 : Option (Grid 12) := box27686_5_gram306_run0Rows.map Grid.ofRows
theorem box27686_5_gram306_run0_eq : (box27686_5_gram305_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_5_gram306_run0 := by decide +kernel

theorem box27686_5_gram306_run : box27686_5_gram305_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_5_gram306_run0 :=
  box27686_5_gram306_run0_eq

def box27686_5_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram306_run0 0 0 1 10 (110593422978630) false).map Grid.toRows)
def box27686_5_gram306_left : Option (Grid 12) := box27686_5_gram306_leftRows.map Grid.ofRows
theorem box27686_5_gram306_left_eq : splitChild? row27686Orientation.signs box27686_5_gram306_run0 0 0 1 10 (110593422978630) false = box27686_5_gram306_left := by decide +kernel

def box27686_5_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram306_run0 0 0 1 10 (110593422978630) true).map Grid.toRows)
def box27686_5_gram306_right : Option (Grid 12) := box27686_5_gram306_rightRows.map Grid.ofRows
theorem box27686_5_gram306_right_eq : splitChild? row27686Orientation.signs box27686_5_gram306_run0 0 0 1 10 (110593422978630) true = box27686_5_gram306_right := by decide +kernel

theorem box27686_5_gram399_run : box27686_5_gram305_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram305_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram305_right

def box27686_5_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram305_right 0 0 1 10 (110593422978630) false).map Grid.toRows)
def box27686_5_gram399_left : Option (Grid 12) := box27686_5_gram399_leftRows.map Grid.ofRows
theorem box27686_5_gram399_left_eq : splitChild? row27686Orientation.signs box27686_5_gram305_right 0 0 1 10 (110593422978630) false = box27686_5_gram399_left := by decide +kernel

def box27686_5_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram305_right 0 0 1 10 (110593422978630) true).map Grid.toRows)
def box27686_5_gram399_right : Option (Grid 12) := box27686_5_gram399_rightRows.map Grid.ofRows
theorem box27686_5_gram399_right_eq : splitChild? row27686Orientation.signs box27686_5_gram305_right 0 0 1 10 (110593422978630) true = box27686_5_gram399_right := by decide +kernel

theorem box27686_5_gram400_run : box27686_5_gram399_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram399_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram399_left

def box27686_5_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram399_left 0 0 3 7 (59815841293924) false).map Grid.toRows)
def box27686_5_gram400_left : Option (Grid 12) := box27686_5_gram400_leftRows.map Grid.ofRows
theorem box27686_5_gram400_left_eq : splitChild? row27686Orientation.signs box27686_5_gram399_left 0 0 3 7 (59815841293924) false = box27686_5_gram400_left := by decide +kernel

def box27686_5_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram399_left 0 0 3 7 (59815841293924) true).map Grid.toRows)
def box27686_5_gram400_right : Option (Grid 12) := box27686_5_gram400_rightRows.map Grid.ofRows
theorem box27686_5_gram400_right_eq : splitChild? row27686Orientation.signs box27686_5_gram399_left 0 0 3 7 (59815841293924) true = box27686_5_gram400_right := by decide +kernel

theorem box27686_5_gram401_run : box27686_5_gram400_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram400_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram400_left

def box27686_5_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram400_left 0 0 1 7 (-63442039038289) false).map Grid.toRows)
def box27686_5_gram401_left : Option (Grid 12) := box27686_5_gram401_leftRows.map Grid.ofRows
theorem box27686_5_gram401_left_eq : splitChild? row27686Orientation.signs box27686_5_gram400_left 0 0 1 7 (-63442039038289) false = box27686_5_gram401_left := by decide +kernel

def box27686_5_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram400_left 0 0 1 7 (-63442039038289) true).map Grid.toRows)
def box27686_5_gram401_right : Option (Grid 12) := box27686_5_gram401_rightRows.map Grid.ofRows
theorem box27686_5_gram401_right_eq : splitChild? row27686Orientation.signs box27686_5_gram400_left 0 0 1 7 (-63442039038289) true = box27686_5_gram401_right := by decide +kernel

def box27686_5_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram401_right.bind (run row27686Orientation.signs 5 0x21307032327070327031))).map Grid.toRows)
def box27686_5_gram431_run0 : Option (Grid 12) := box27686_5_gram431_run0Rows.map Grid.ofRows
theorem box27686_5_gram431_run0_eq : (box27686_5_gram401_right.bind (run row27686Orientation.signs 5 0x21307032327070327031)) = box27686_5_gram431_run0 := by decide +kernel

theorem box27686_5_gram431_run : box27686_5_gram401_right.bind (run row27686Orientation.signs 5 0x21307032327070327031) = box27686_5_gram431_run0 :=
  box27686_5_gram431_run0_eq

def box27686_5_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram431_run0 0 0 1 10 (63442039038289) false).map Grid.toRows)
def box27686_5_gram431_left : Option (Grid 12) := box27686_5_gram431_leftRows.map Grid.ofRows
theorem box27686_5_gram431_left_eq : splitChild? row27686Orientation.signs box27686_5_gram431_run0 0 0 1 10 (63442039038289) false = box27686_5_gram431_left := by decide +kernel

def box27686_5_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram431_run0 0 0 1 10 (63442039038289) true).map Grid.toRows)
def box27686_5_gram431_right : Option (Grid 12) := box27686_5_gram431_rightRows.map Grid.ofRows
theorem box27686_5_gram431_right_eq : splitChild? row27686Orientation.signs box27686_5_gram431_run0 0 0 1 10 (63442039038289) true = box27686_5_gram431_right := by decide +kernel

theorem box27686_5_gram460_run : box27686_5_gram400_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram400_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram400_right

def box27686_5_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram400_right 0 0 1 7 (-63442039038289) false).map Grid.toRows)
def box27686_5_gram460_left : Option (Grid 12) := box27686_5_gram460_leftRows.map Grid.ofRows
theorem box27686_5_gram460_left_eq : splitChild? row27686Orientation.signs box27686_5_gram400_right 0 0 1 7 (-63442039038289) false = box27686_5_gram460_left := by decide +kernel

def box27686_5_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram400_right 0 0 1 7 (-63442039038289) true).map Grid.toRows)
def box27686_5_gram460_right : Option (Grid 12) := box27686_5_gram460_rightRows.map Grid.ofRows
theorem box27686_5_gram460_right_eq : splitChild? row27686Orientation.signs box27686_5_gram400_right 0 0 1 7 (-63442039038289) true = box27686_5_gram460_right := by decide +kernel

theorem box27686_5_gram496_run : box27686_5_gram460_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram460_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram460_right

def box27686_5_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram460_right 0 0 1 10 (63442039038289) false).map Grid.toRows)
def box27686_5_gram496_left : Option (Grid 12) := box27686_5_gram496_leftRows.map Grid.ofRows
theorem box27686_5_gram496_left_eq : splitChild? row27686Orientation.signs box27686_5_gram460_right 0 0 1 10 (63442039038289) false = box27686_5_gram496_left := by decide +kernel

def box27686_5_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram460_right 0 0 1 10 (63442039038289) true).map Grid.toRows)
def box27686_5_gram496_right : Option (Grid 12) := box27686_5_gram496_rightRows.map Grid.ofRows
theorem box27686_5_gram496_right_eq : splitChild? row27686Orientation.signs box27686_5_gram460_right 0 0 1 10 (63442039038289) true = box27686_5_gram496_right := by decide +kernel

def box27686_5_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram496_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_5_gram497_run0 : Option (Grid 12) := box27686_5_gram497_run0Rows.map Grid.ofRows
theorem box27686_5_gram497_run0_eq : (box27686_5_gram496_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_5_gram497_run0 := by decide +kernel

theorem box27686_5_gram497_run : box27686_5_gram496_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_5_gram497_run0 :=
  box27686_5_gram497_run0_eq

def box27686_5_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram497_run0 0 0 3 7 (83995899554822) false).map Grid.toRows)
def box27686_5_gram497_left : Option (Grid 12) := box27686_5_gram497_leftRows.map Grid.ofRows
theorem box27686_5_gram497_left_eq : splitChild? row27686Orientation.signs box27686_5_gram497_run0 0 0 3 7 (83995899554822) false = box27686_5_gram497_left := by decide +kernel

def box27686_5_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram497_run0 0 0 3 7 (83995899554822) true).map Grid.toRows)
def box27686_5_gram497_right : Option (Grid 12) := box27686_5_gram497_rightRows.map Grid.ofRows
theorem box27686_5_gram497_right_eq : splitChild? row27686Orientation.signs box27686_5_gram497_run0 0 0 3 7 (83995899554822) true = box27686_5_gram497_right := by decide +kernel

theorem box27686_5_gram534_run : box27686_5_gram496_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram496_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram496_right

def box27686_5_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram496_right 0 0 3 7 (83995899554822) false).map Grid.toRows)
def box27686_5_gram534_left : Option (Grid 12) := box27686_5_gram534_leftRows.map Grid.ofRows
theorem box27686_5_gram534_left_eq : splitChild? row27686Orientation.signs box27686_5_gram496_right 0 0 3 7 (83995899554822) false = box27686_5_gram534_left := by decide +kernel

def box27686_5_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram496_right 0 0 3 7 (83995899554822) true).map Grid.toRows)
def box27686_5_gram534_right : Option (Grid 12) := box27686_5_gram534_rightRows.map Grid.ofRows
theorem box27686_5_gram534_right_eq : splitChild? row27686Orientation.signs box27686_5_gram496_right 0 0 3 7 (83995899554822) true = box27686_5_gram534_right := by decide +kernel

theorem box27686_5_gram554_run : box27686_5_gram534_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram534_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram534_right

def box27686_5_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram534_right 0 0 1 7 (-39866347068119) false).map Grid.toRows)
def box27686_5_gram554_left : Option (Grid 12) := box27686_5_gram554_leftRows.map Grid.ofRows
theorem box27686_5_gram554_left_eq : splitChild? row27686Orientation.signs box27686_5_gram534_right 0 0 1 7 (-39866347068119) false = box27686_5_gram554_left := by decide +kernel

def box27686_5_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram534_right 0 0 1 7 (-39866347068119) true).map Grid.toRows)
def box27686_5_gram554_right : Option (Grid 12) := box27686_5_gram554_rightRows.map Grid.ofRows
theorem box27686_5_gram554_right_eq : splitChild? row27686Orientation.signs box27686_5_gram534_right 0 0 1 7 (-39866347068119) true = box27686_5_gram554_right := by decide +kernel

theorem box27686_5_gram560_run : box27686_5_gram554_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram554_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram554_right

def box27686_5_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram554_right 0 0 1 10 (87017731008459) false).map Grid.toRows)
def box27686_5_gram560_left : Option (Grid 12) := box27686_5_gram560_leftRows.map Grid.ofRows
theorem box27686_5_gram560_left_eq : splitChild? row27686Orientation.signs box27686_5_gram554_right 0 0 1 10 (87017731008459) false = box27686_5_gram560_left := by decide +kernel

def box27686_5_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram554_right 0 0 1 10 (87017731008459) true).map Grid.toRows)
def box27686_5_gram560_right : Option (Grid 12) := box27686_5_gram560_rightRows.map Grid.ofRows
theorem box27686_5_gram560_right_eq : splitChild? row27686Orientation.signs box27686_5_gram554_right 0 0 1 10 (87017731008459) true = box27686_5_gram560_right := by decide +kernel

def box27686_5_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram399_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
def box27686_5_gram595_run0 : Option (Grid 12) := box27686_5_gram595_run0Rows.map Grid.ofRows
theorem box27686_5_gram595_run0_eq : (box27686_5_gram399_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_5_gram595_run0 := by decide +kernel

theorem box27686_5_gram595_run : box27686_5_gram399_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_5_gram595_run0 :=
  box27686_5_gram595_run0_eq

def box27686_5_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram595_run0 0 0 3 7 (59815841293924) false).map Grid.toRows)
def box27686_5_gram595_left : Option (Grid 12) := box27686_5_gram595_leftRows.map Grid.ofRows
theorem box27686_5_gram595_left_eq : splitChild? row27686Orientation.signs box27686_5_gram595_run0 0 0 3 7 (59815841293924) false = box27686_5_gram595_left := by decide +kernel

def box27686_5_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram595_run0 0 0 3 7 (59815841293924) true).map Grid.toRows)
def box27686_5_gram595_right : Option (Grid 12) := box27686_5_gram595_rightRows.map Grid.ofRows
theorem box27686_5_gram595_right_eq : splitChild? row27686Orientation.signs box27686_5_gram595_run0 0 0 3 7 (59815841293924) true = box27686_5_gram595_right := by decide +kernel

theorem box27686_5_gram596_run : box27686_5_gram595_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram595_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram595_left

def box27686_5_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram595_left 0 0 1 7 (-63442039038289) false).map Grid.toRows)
def box27686_5_gram596_left : Option (Grid 12) := box27686_5_gram596_leftRows.map Grid.ofRows
theorem box27686_5_gram596_left_eq : splitChild? row27686Orientation.signs box27686_5_gram595_left 0 0 1 7 (-63442039038289) false = box27686_5_gram596_left := by decide +kernel

def box27686_5_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram595_left 0 0 1 7 (-63442039038289) true).map Grid.toRows)
def box27686_5_gram596_right : Option (Grid 12) := box27686_5_gram596_rightRows.map Grid.ofRows
theorem box27686_5_gram596_right_eq : splitChild? row27686Orientation.signs box27686_5_gram595_left 0 0 1 7 (-63442039038289) true = box27686_5_gram596_right := by decide +kernel

theorem box27686_5_gram597_run : box27686_5_gram596_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram596_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram596_left

def box27686_5_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram596_left 0 0 1 10 (157744806918971) false).map Grid.toRows)
def box27686_5_gram597_left : Option (Grid 12) := box27686_5_gram597_leftRows.map Grid.ofRows
theorem box27686_5_gram597_left_eq : splitChild? row27686Orientation.signs box27686_5_gram596_left 0 0 1 10 (157744806918971) false = box27686_5_gram597_left := by decide +kernel

def box27686_5_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram596_left 0 0 1 10 (157744806918971) true).map Grid.toRows)
def box27686_5_gram597_right : Option (Grid 12) := box27686_5_gram597_rightRows.map Grid.ofRows
theorem box27686_5_gram597_right_eq : splitChild? row27686Orientation.signs box27686_5_gram596_left 0 0 1 10 (157744806918971) true = box27686_5_gram597_right := by decide +kernel

def box27686_5_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram597_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_5_gram598_run0 : Option (Grid 12) := box27686_5_gram598_run0Rows.map Grid.ofRows
theorem box27686_5_gram598_run0_eq : (box27686_5_gram597_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_5_gram598_run0 := by decide +kernel

theorem box27686_5_gram598_run : box27686_5_gram597_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_5_gram598_run0 :=
  box27686_5_gram598_run0_eq

def box27686_5_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram598_run0 0 0 3 7 (35635783033026) false).map Grid.toRows)
def box27686_5_gram598_left : Option (Grid 12) := box27686_5_gram598_leftRows.map Grid.ofRows
theorem box27686_5_gram598_left_eq : splitChild? row27686Orientation.signs box27686_5_gram598_run0 0 0 3 7 (35635783033026) false = box27686_5_gram598_left := by decide +kernel

def box27686_5_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram598_run0 0 0 3 7 (35635783033026) true).map Grid.toRows)
def box27686_5_gram598_right : Option (Grid 12) := box27686_5_gram598_rightRows.map Grid.ofRows
theorem box27686_5_gram598_right_eq : splitChild? row27686Orientation.signs box27686_5_gram598_run0 0 0 3 7 (35635783033026) true = box27686_5_gram598_right := by decide +kernel

theorem box27686_5_gram599_run : box27686_5_gram598_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram598_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram598_left

def box27686_5_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram598_left 0 0 1 7 (-87017731008460) false).map Grid.toRows)
def box27686_5_gram599_left : Option (Grid 12) := box27686_5_gram599_leftRows.map Grid.ofRows
theorem box27686_5_gram599_left_eq : splitChild? row27686Orientation.signs box27686_5_gram598_left 0 0 1 7 (-87017731008460) false = box27686_5_gram599_left := by decide +kernel

def box27686_5_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram598_left 0 0 1 7 (-87017731008460) true).map Grid.toRows)
def box27686_5_gram599_right : Option (Grid 12) := box27686_5_gram599_rightRows.map Grid.ofRows
theorem box27686_5_gram599_right_eq : splitChild? row27686Orientation.signs box27686_5_gram598_left 0 0 1 7 (-87017731008460) true = box27686_5_gram599_right := by decide +kernel

def box27686_5_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram597_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_5_gram663_run0 : Option (Grid 12) := box27686_5_gram663_run0Rows.map Grid.ofRows
theorem box27686_5_gram663_run0_eq : (box27686_5_gram597_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_5_gram663_run0 := by decide +kernel

theorem box27686_5_gram663_run : box27686_5_gram597_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_5_gram663_run0 :=
  box27686_5_gram663_run0_eq

def box27686_5_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram663_run0 0 0 3 7 (35635783033026) false).map Grid.toRows)
def box27686_5_gram663_left : Option (Grid 12) := box27686_5_gram663_leftRows.map Grid.ofRows
theorem box27686_5_gram663_left_eq : splitChild? row27686Orientation.signs box27686_5_gram663_run0 0 0 3 7 (35635783033026) false = box27686_5_gram663_left := by decide +kernel

def box27686_5_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram663_run0 0 0 3 7 (35635783033026) true).map Grid.toRows)
def box27686_5_gram663_right : Option (Grid 12) := box27686_5_gram663_rightRows.map Grid.ofRows
theorem box27686_5_gram663_right_eq : splitChild? row27686Orientation.signs box27686_5_gram663_run0 0 0 3 7 (35635783033026) true = box27686_5_gram663_right := by decide +kernel

def box27686_5_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram596_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_5_gram698_run0 : Option (Grid 12) := box27686_5_gram698_run0Rows.map Grid.ofRows
theorem box27686_5_gram698_run0_eq : (box27686_5_gram596_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_5_gram698_run0 := by decide +kernel

theorem box27686_5_gram698_run : box27686_5_gram596_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_5_gram698_run0 :=
  box27686_5_gram698_run0_eq

def box27686_5_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram698_run0 0 0 1 10 (157744806918971) false).map Grid.toRows)
def box27686_5_gram698_left : Option (Grid 12) := box27686_5_gram698_leftRows.map Grid.ofRows
theorem box27686_5_gram698_left_eq : splitChild? row27686Orientation.signs box27686_5_gram698_run0 0 0 1 10 (157744806918971) false = box27686_5_gram698_left := by decide +kernel

def box27686_5_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram698_run0 0 0 1 10 (157744806918971) true).map Grid.toRows)
def box27686_5_gram698_right : Option (Grid 12) := box27686_5_gram698_rightRows.map Grid.ofRows
theorem box27686_5_gram698_right_eq : splitChild? row27686Orientation.signs box27686_5_gram698_run0 0 0 1 10 (157744806918971) true = box27686_5_gram698_right := by decide +kernel

theorem box27686_5_gram699_run : box27686_5_gram698_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram698_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram698_left

def box27686_5_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram698_left 0 0 3 7 (35635783033026) false).map Grid.toRows)
def box27686_5_gram699_left : Option (Grid 12) := box27686_5_gram699_leftRows.map Grid.ofRows
theorem box27686_5_gram699_left_eq : splitChild? row27686Orientation.signs box27686_5_gram698_left 0 0 3 7 (35635783033026) false = box27686_5_gram699_left := by decide +kernel

def box27686_5_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram698_left 0 0 3 7 (35635783033026) true).map Grid.toRows)
def box27686_5_gram699_right : Option (Grid 12) := box27686_5_gram699_rightRows.map Grid.ofRows
theorem box27686_5_gram699_right_eq : splitChild? row27686Orientation.signs box27686_5_gram698_left 0 0 3 7 (35635783033026) true = box27686_5_gram699_right := by decide +kernel

def box27686_5_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram699_right.bind (run row27686Orientation.signs 8 0x21732130321021733210217321303270))).map Grid.toRows)
def box27686_5_gram715_run0 : Option (Grid 12) := box27686_5_gram715_run0Rows.map Grid.ofRows
theorem box27686_5_gram715_run0_eq : (box27686_5_gram699_right.bind (run row27686Orientation.signs 8 0x21732130321021733210217321303270)) = box27686_5_gram715_run0 := by decide +kernel

theorem box27686_5_gram715_run : box27686_5_gram699_right.bind (run row27686Orientation.signs 8 0x21732130321021733210217321303270) = box27686_5_gram715_run0 :=
  box27686_5_gram715_run0_eq

def box27686_5_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram715_run0 0 0 1 7 (-39866347068119) false).map Grid.toRows)
def box27686_5_gram715_left : Option (Grid 12) := box27686_5_gram715_leftRows.map Grid.ofRows
theorem box27686_5_gram715_left_eq : splitChild? row27686Orientation.signs box27686_5_gram715_run0 0 0 1 7 (-39866347068119) false = box27686_5_gram715_left := by decide +kernel

def box27686_5_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram715_run0 0 0 1 7 (-39866347068119) true).map Grid.toRows)
def box27686_5_gram715_right : Option (Grid 12) := box27686_5_gram715_rightRows.map Grid.ofRows
theorem box27686_5_gram715_right_eq : splitChild? row27686Orientation.signs box27686_5_gram715_run0 0 0 1 7 (-39866347068119) true = box27686_5_gram715_right := by decide +kernel

theorem box27686_5_gram757_run : box27686_5_gram595_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram595_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram595_right

def box27686_5_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram595_right 0 0 1 7 (-63442039038289) false).map Grid.toRows)
def box27686_5_gram757_left : Option (Grid 12) := box27686_5_gram757_leftRows.map Grid.ofRows
theorem box27686_5_gram757_left_eq : splitChild? row27686Orientation.signs box27686_5_gram595_right 0 0 1 7 (-63442039038289) false = box27686_5_gram757_left := by decide +kernel

def box27686_5_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram595_right 0 0 1 7 (-63442039038289) true).map Grid.toRows)
def box27686_5_gram757_right : Option (Grid 12) := box27686_5_gram757_rightRows.map Grid.ofRows
theorem box27686_5_gram757_right_eq : splitChild? row27686Orientation.signs box27686_5_gram595_right 0 0 1 7 (-63442039038289) true = box27686_5_gram757_right := by decide +kernel

theorem box27686_5_gram758_run : box27686_5_gram757_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram757_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram757_left

def box27686_5_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram757_left 0 0 1 10 (157744806918971) false).map Grid.toRows)
def box27686_5_gram758_left : Option (Grid 12) := box27686_5_gram758_leftRows.map Grid.ofRows
theorem box27686_5_gram758_left_eq : splitChild? row27686Orientation.signs box27686_5_gram757_left 0 0 1 10 (157744806918971) false = box27686_5_gram758_left := by decide +kernel

def box27686_5_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram757_left 0 0 1 10 (157744806918971) true).map Grid.toRows)
def box27686_5_gram758_right : Option (Grid 12) := box27686_5_gram758_rightRows.map Grid.ofRows
theorem box27686_5_gram758_right_eq : splitChild? row27686Orientation.signs box27686_5_gram757_left 0 0 1 10 (157744806918971) true = box27686_5_gram758_right := by decide +kernel

def box27686_5_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram758_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_5_gram759_run0 : Option (Grid 12) := box27686_5_gram759_run0Rows.map Grid.ofRows
theorem box27686_5_gram759_run0_eq : (box27686_5_gram758_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_5_gram759_run0 := by decide +kernel

theorem box27686_5_gram759_run : box27686_5_gram758_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_5_gram759_run0 :=
  box27686_5_gram759_run0_eq

def box27686_5_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram759_run0 0 0 3 7 (83995899554822) false).map Grid.toRows)
def box27686_5_gram759_left : Option (Grid 12) := box27686_5_gram759_leftRows.map Grid.ofRows
theorem box27686_5_gram759_left_eq : splitChild? row27686Orientation.signs box27686_5_gram759_run0 0 0 3 7 (83995899554822) false = box27686_5_gram759_left := by decide +kernel

def box27686_5_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram759_run0 0 0 3 7 (83995899554822) true).map Grid.toRows)
def box27686_5_gram759_right : Option (Grid 12) := box27686_5_gram759_rightRows.map Grid.ofRows
theorem box27686_5_gram759_right_eq : splitChild? row27686Orientation.signs box27686_5_gram759_run0 0 0 3 7 (83995899554822) true = box27686_5_gram759_right := by decide +kernel

theorem box27686_5_gram815_run : box27686_5_gram757_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram757_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram757_right

def box27686_5_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram757_right 0 0 1 10 (157744806918971) false).map Grid.toRows)
def box27686_5_gram815_left : Option (Grid 12) := box27686_5_gram815_leftRows.map Grid.ofRows
theorem box27686_5_gram815_left_eq : splitChild? row27686Orientation.signs box27686_5_gram757_right 0 0 1 10 (157744806918971) false = box27686_5_gram815_left := by decide +kernel

def box27686_5_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram757_right 0 0 1 10 (157744806918971) true).map Grid.toRows)
def box27686_5_gram815_right : Option (Grid 12) := box27686_5_gram815_rightRows.map Grid.ofRows
theorem box27686_5_gram815_right_eq : splitChild? row27686Orientation.signs box27686_5_gram757_right 0 0 1 10 (157744806918971) true = box27686_5_gram815_right := by decide +kernel

theorem box27686_5_gram816_run : box27686_5_gram815_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram815_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram815_left

def box27686_5_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram815_left 0 0 3 7 (83995899554822) false).map Grid.toRows)
def box27686_5_gram816_left : Option (Grid 12) := box27686_5_gram816_leftRows.map Grid.ofRows
theorem box27686_5_gram816_left_eq : splitChild? row27686Orientation.signs box27686_5_gram815_left 0 0 3 7 (83995899554822) false = box27686_5_gram816_left := by decide +kernel

def box27686_5_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram815_left 0 0 3 7 (83995899554822) true).map Grid.toRows)
def box27686_5_gram816_right : Option (Grid 12) := box27686_5_gram816_rightRows.map Grid.ofRows
theorem box27686_5_gram816_right_eq : splitChild? row27686Orientation.signs box27686_5_gram815_left 0 0 3 7 (83995899554822) true = box27686_5_gram816_right := by decide +kernel

theorem box27686_5_gram817_run : box27686_5_gram816_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram816_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram816_left

def box27686_5_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram816_left 0 0 1 7 (-39866347068119) false).map Grid.toRows)
def box27686_5_gram817_left : Option (Grid 12) := box27686_5_gram817_leftRows.map Grid.ofRows
theorem box27686_5_gram817_left_eq : splitChild? row27686Orientation.signs box27686_5_gram816_left 0 0 1 7 (-39866347068119) false = box27686_5_gram817_left := by decide +kernel

def box27686_5_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram816_left 0 0 1 7 (-39866347068119) true).map Grid.toRows)
def box27686_5_gram817_right : Option (Grid 12) := box27686_5_gram817_rightRows.map Grid.ofRows
theorem box27686_5_gram817_right_eq : splitChild? row27686Orientation.signs box27686_5_gram816_left 0 0 1 7 (-39866347068119) true = box27686_5_gram817_right := by decide +kernel

theorem box27686_5_gram856_run : box27686_5_gram816_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram816_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram816_right

def box27686_5_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram816_right 0 0 1 7 (-39866347068119) false).map Grid.toRows)
def box27686_5_gram856_left : Option (Grid 12) := box27686_5_gram856_leftRows.map Grid.ofRows
theorem box27686_5_gram856_left_eq : splitChild? row27686Orientation.signs box27686_5_gram816_right 0 0 1 7 (-39866347068119) false = box27686_5_gram856_left := by decide +kernel

def box27686_5_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram816_right 0 0 1 7 (-39866347068119) true).map Grid.toRows)
def box27686_5_gram856_right : Option (Grid 12) := box27686_5_gram856_rightRows.map Grid.ofRows
theorem box27686_5_gram856_right_eq : splitChild? row27686Orientation.signs box27686_5_gram816_right 0 0 1 7 (-39866347068119) true = box27686_5_gram856_right := by decide +kernel

theorem box27686_5_gram898_run : box27686_5_gram304_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram304_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram304_right

def box27686_5_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram304_right 0 0 1 10 (110593422978630) false).map Grid.toRows)
def box27686_5_gram898_left : Option (Grid 12) := box27686_5_gram898_leftRows.map Grid.ofRows
theorem box27686_5_gram898_left_eq : splitChild? row27686Orientation.signs box27686_5_gram304_right 0 0 1 10 (110593422978630) false = box27686_5_gram898_left := by decide +kernel

def box27686_5_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram304_right 0 0 1 10 (110593422978630) true).map Grid.toRows)
def box27686_5_gram898_right : Option (Grid 12) := box27686_5_gram898_rightRows.map Grid.ofRows
theorem box27686_5_gram898_right_eq : splitChild? row27686Orientation.signs box27686_5_gram304_right 0 0 1 10 (110593422978630) true = box27686_5_gram898_right := by decide +kernel

theorem box27686_5_gram899_run : box27686_5_gram898_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram898_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram898_left

def box27686_5_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram898_left 0 0 1 7 (-89324942541693) false).map Grid.toRows)
def box27686_5_gram899_left : Option (Grid 12) := box27686_5_gram899_leftRows.map Grid.ofRows
theorem box27686_5_gram899_left_eq : splitChild? row27686Orientation.signs box27686_5_gram898_left 0 0 1 7 (-89324942541693) false = box27686_5_gram899_left := by decide +kernel

def box27686_5_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram898_left 0 0 1 7 (-89324942541693) true).map Grid.toRows)
def box27686_5_gram899_right : Option (Grid 12) := box27686_5_gram899_rightRows.map Grid.ofRows
theorem box27686_5_gram899_right_eq : splitChild? row27686Orientation.signs box27686_5_gram898_left 0 0 1 7 (-89324942541693) true = box27686_5_gram899_right := by decide +kernel

theorem box27686_5_gram901_run : box27686_5_gram899_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram899_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram899_right

def box27686_5_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram899_right 0 0 3 7 (156536074337516) false).map Grid.toRows)
def box27686_5_gram901_left : Option (Grid 12) := box27686_5_gram901_leftRows.map Grid.ofRows
theorem box27686_5_gram901_left_eq : splitChild? row27686Orientation.signs box27686_5_gram899_right 0 0 3 7 (156536074337516) false = box27686_5_gram901_left := by decide +kernel

def box27686_5_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram899_right 0 0 3 7 (156536074337516) true).map Grid.toRows)
def box27686_5_gram901_right : Option (Grid 12) := box27686_5_gram901_rightRows.map Grid.ofRows
theorem box27686_5_gram901_right_eq : splitChild? row27686Orientation.signs box27686_5_gram899_right 0 0 3 7 (156536074337516) true = box27686_5_gram901_right := by decide +kernel

theorem box27686_5_gram902_run : box27686_5_gram901_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram901_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram901_left

def box27686_5_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram901_left 0 0 1 10 (63442039038289) false).map Grid.toRows)
def box27686_5_gram902_left : Option (Grid 12) := box27686_5_gram902_leftRows.map Grid.ofRows
theorem box27686_5_gram902_left_eq : splitChild? row27686Orientation.signs box27686_5_gram901_left 0 0 1 10 (63442039038289) false = box27686_5_gram902_left := by decide +kernel

def box27686_5_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram901_left 0 0 1 10 (63442039038289) true).map Grid.toRows)
def box27686_5_gram902_right : Option (Grid 12) := box27686_5_gram902_rightRows.map Grid.ofRows
theorem box27686_5_gram902_right_eq : splitChild? row27686Orientation.signs box27686_5_gram901_left 0 0 1 10 (63442039038289) true = box27686_5_gram902_right := by decide +kernel

def box27686_5_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram902_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_5_gram912_run0 : Option (Grid 12) := box27686_5_gram912_run0Rows.map Grid.ofRows
theorem box27686_5_gram912_run0_eq : (box27686_5_gram902_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_5_gram912_run0 := by decide +kernel

theorem box27686_5_gram912_run : box27686_5_gram902_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_5_gram912_run0 :=
  box27686_5_gram912_run0_eq

def box27686_5_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram912_run0 0 0 1 7 (-52807798819821) false).map Grid.toRows)
def box27686_5_gram912_left : Option (Grid 12) := box27686_5_gram912_leftRows.map Grid.ofRows
theorem box27686_5_gram912_left_eq : splitChild? row27686Orientation.signs box27686_5_gram912_run0 0 0 1 7 (-52807798819821) false = box27686_5_gram912_left := by decide +kernel

def box27686_5_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram912_run0 0 0 1 7 (-52807798819821) true).map Grid.toRows)
def box27686_5_gram912_right : Option (Grid 12) := box27686_5_gram912_rightRows.map Grid.ofRows
theorem box27686_5_gram912_right_eq : splitChild? row27686Orientation.signs box27686_5_gram912_run0 0 0 1 7 (-52807798819821) true = box27686_5_gram912_right := by decide +kernel

def box27686_5_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram912_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_5_gram918_run0 : Option (Grid 12) := box27686_5_gram918_run0Rows.map Grid.ofRows
theorem box27686_5_gram918_run0_eq : (box27686_5_gram912_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_5_gram918_run0 := by decide +kernel

theorem box27686_5_gram918_run : box27686_5_gram912_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_5_gram918_run0 :=
  box27686_5_gram918_run0_eq

def box27686_5_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram918_run0 0 0 3 7 (132356016076618) false).map Grid.toRows)
def box27686_5_gram918_left : Option (Grid 12) := box27686_5_gram918_leftRows.map Grid.ofRows
theorem box27686_5_gram918_left_eq : splitChild? row27686Orientation.signs box27686_5_gram918_run0 0 0 3 7 (132356016076618) false = box27686_5_gram918_left := by decide +kernel

def box27686_5_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram918_run0 0 0 3 7 (132356016076618) true).map Grid.toRows)
def box27686_5_gram918_right : Option (Grid 12) := box27686_5_gram918_rightRows.map Grid.ofRows
theorem box27686_5_gram918_right_eq : splitChild? row27686Orientation.signs box27686_5_gram918_run0 0 0 3 7 (132356016076618) true = box27686_5_gram918_right := by decide +kernel

theorem box27686_5_gram919_run : box27686_5_gram918_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram918_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram918_left

def box27686_5_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram918_left 0 0 1 10 (87017731008459) false).map Grid.toRows)
def box27686_5_gram919_left : Option (Grid 12) := box27686_5_gram919_leftRows.map Grid.ofRows
theorem box27686_5_gram919_left_eq : splitChild? row27686Orientation.signs box27686_5_gram918_left 0 0 1 10 (87017731008459) false = box27686_5_gram919_left := by decide +kernel

def box27686_5_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram918_left 0 0 1 10 (87017731008459) true).map Grid.toRows)
def box27686_5_gram919_right : Option (Grid 12) := box27686_5_gram919_rightRows.map Grid.ofRows
theorem box27686_5_gram919_right_eq : splitChild? row27686Orientation.signs box27686_5_gram918_left 0 0 1 10 (87017731008459) true = box27686_5_gram919_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
