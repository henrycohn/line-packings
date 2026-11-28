module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box12133_9_start : Option (Grid 12) := box12133_9_startRows.map Grid.ofRows
theorem box12133_9_start_eq : (some (angleStart row12133Pattern row12133Cuts (207112806300908, 207482242207841))) = box12133_9_start := by decide +kernel

def box12133_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b9a895b083b173))).map Grid.toRows)
def box12133_9_gram0_run0 : Option (Grid 12) := box12133_9_gram0_run0Rows.map Grid.ofRows
theorem box12133_9_gram0_run0_eq : (box12133_9_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b9a895b083b173)) = box12133_9_gram0_run0 := by decide +kernel

theorem box12133_9_gram0_run : box12133_9_start.bind (run row12133Orientation.signs 15 0x6120213032102130321021303210213032102130321084b9a895b083b173) = box12133_9_gram0_run0 :=
  box12133_9_gram0_run0_eq

def box12133_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram0_run0 0 0 1 10 (115399824534877) false).map Grid.toRows)
def box12133_9_gram0_left : Option (Grid 12) := box12133_9_gram0_leftRows.map Grid.ofRows
theorem box12133_9_gram0_left_eq : splitChild? row12133Orientation.signs box12133_9_gram0_run0 0 0 1 10 (115399824534877) false = box12133_9_gram0_left := by decide +kernel

def box12133_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram0_run0 0 0 1 10 (115399824534877) true).map Grid.toRows)
def box12133_9_gram0_right : Option (Grid 12) := box12133_9_gram0_rightRows.map Grid.ofRows
theorem box12133_9_gram0_right_eq : splitChild? row12133Orientation.signs box12133_9_gram0_run0 0 0 1 10 (115399824534877) true = box12133_9_gram0_right := by decide +kernel

theorem box12133_9_gram1_run : box12133_9_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram0_left

def box12133_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram0_left 0 0 1 8 (117528569079968) false).map Grid.toRows)
def box12133_9_gram1_left : Option (Grid 12) := box12133_9_gram1_leftRows.map Grid.ofRows
theorem box12133_9_gram1_left_eq : splitChild? row12133Orientation.signs box12133_9_gram0_left 0 0 1 8 (117528569079968) false = box12133_9_gram1_left := by decide +kernel

def box12133_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram0_left 0 0 1 8 (117528569079968) true).map Grid.toRows)
def box12133_9_gram1_right : Option (Grid 12) := box12133_9_gram1_rightRows.map Grid.ofRows
theorem box12133_9_gram1_right_eq : splitChild? row12133Orientation.signs box12133_9_gram0_left 0 0 1 8 (117528569079968) true = box12133_9_gram1_right := by decide +kernel

theorem box12133_9_gram2_run : box12133_9_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram1_left

def box12133_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram1_left 0 0 4 8 (99932984032999) false).map Grid.toRows)
def box12133_9_gram2_left : Option (Grid 12) := box12133_9_gram2_leftRows.map Grid.ofRows
theorem box12133_9_gram2_left_eq : splitChild? row12133Orientation.signs box12133_9_gram1_left 0 0 4 8 (99932984032999) false = box12133_9_gram2_left := by decide +kernel

def box12133_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram1_left 0 0 4 8 (99932984032999) true).map Grid.toRows)
def box12133_9_gram2_right : Option (Grid 12) := box12133_9_gram2_rightRows.map Grid.ofRows
theorem box12133_9_gram2_right_eq : splitChild? row12133Orientation.signs box12133_9_gram1_left 0 0 4 8 (99932984032999) true = box12133_9_gram2_right := by decide +kernel

def box12133_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_9_gram3_run0 : Option (Grid 12) := box12133_9_gram3_run0Rows.map Grid.ofRows
theorem box12133_9_gram3_run0_eq : (box12133_9_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_9_gram3_run0 := by decide +kernel

theorem box12133_9_gram3_run : box12133_9_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_9_gram3_run0 :=
  box12133_9_gram3_run0_eq

def box12133_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram3_run0 0 0 1 10 (69358615698395) false).map Grid.toRows)
def box12133_9_gram3_left : Option (Grid 12) := box12133_9_gram3_leftRows.map Grid.ofRows
theorem box12133_9_gram3_left_eq : splitChild? row12133Orientation.signs box12133_9_gram3_run0 0 0 1 10 (69358615698395) false = box12133_9_gram3_left := by decide +kernel

def box12133_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram3_run0 0 0 1 10 (69358615698395) true).map Grid.toRows)
def box12133_9_gram3_right : Option (Grid 12) := box12133_9_gram3_rightRows.map Grid.ofRows
theorem box12133_9_gram3_right_eq : splitChild? row12133Orientation.signs box12133_9_gram3_run0 0 0 1 10 (69358615698395) true = box12133_9_gram3_right := by decide +kernel

theorem box12133_9_gram29_run : box12133_9_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram3_right

def box12133_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram3_right 0 0 1 8 (72551732516032) false).map Grid.toRows)
def box12133_9_gram29_left : Option (Grid 12) := box12133_9_gram29_leftRows.map Grid.ofRows
theorem box12133_9_gram29_left_eq : splitChild? row12133Orientation.signs box12133_9_gram3_right 0 0 1 8 (72551732516032) false = box12133_9_gram29_left := by decide +kernel

def box12133_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram3_right 0 0 1 8 (72551732516032) true).map Grid.toRows)
def box12133_9_gram29_right : Option (Grid 12) := box12133_9_gram29_rightRows.map Grid.ofRows
theorem box12133_9_gram29_right_eq : splitChild? row12133Orientation.signs box12133_9_gram3_right 0 0 1 8 (72551732516032) true = box12133_9_gram29_right := by decide +kernel

theorem box12133_9_gram79_run : box12133_9_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram1_right

def box12133_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram1_right 0 0 4 8 (99932984032999) false).map Grid.toRows)
def box12133_9_gram79_left : Option (Grid 12) := box12133_9_gram79_leftRows.map Grid.ofRows
theorem box12133_9_gram79_left_eq : splitChild? row12133Orientation.signs box12133_9_gram1_right 0 0 4 8 (99932984032999) false = box12133_9_gram79_left := by decide +kernel

def box12133_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram1_right 0 0 4 8 (99932984032999) true).map Grid.toRows)
def box12133_9_gram79_right : Option (Grid 12) := box12133_9_gram79_rightRows.map Grid.ofRows
theorem box12133_9_gram79_right_eq : splitChild? row12133Orientation.signs box12133_9_gram1_right 0 0 4 8 (99932984032999) true = box12133_9_gram79_right := by decide +kernel

theorem box12133_9_gram80_run : box12133_9_gram79_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram79_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram79_left

def box12133_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram79_left 0 0 1 10 (69358615698395) false).map Grid.toRows)
def box12133_9_gram80_left : Option (Grid 12) := box12133_9_gram80_leftRows.map Grid.ofRows
theorem box12133_9_gram80_left_eq : splitChild? row12133Orientation.signs box12133_9_gram79_left 0 0 1 10 (69358615698395) false = box12133_9_gram80_left := by decide +kernel

def box12133_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram79_left 0 0 1 10 (69358615698395) true).map Grid.toRows)
def box12133_9_gram80_right : Option (Grid 12) := box12133_9_gram80_rightRows.map Grid.ofRows
theorem box12133_9_gram80_right_eq : splitChild? row12133Orientation.signs box12133_9_gram79_left 0 0 1 10 (69358615698395) true = box12133_9_gram80_right := by decide +kernel

theorem box12133_9_gram81_run : box12133_9_gram80_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram80_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram80_left

def box12133_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram80_left 0 0 1 8 (162505405643904) false).map Grid.toRows)
def box12133_9_gram81_left : Option (Grid 12) := box12133_9_gram81_leftRows.map Grid.ofRows
theorem box12133_9_gram81_left_eq : splitChild? row12133Orientation.signs box12133_9_gram80_left 0 0 1 8 (162505405643904) false = box12133_9_gram81_left := by decide +kernel

def box12133_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram80_left 0 0 1 8 (162505405643904) true).map Grid.toRows)
def box12133_9_gram81_right : Option (Grid 12) := box12133_9_gram81_rightRows.map Grid.ofRows
theorem box12133_9_gram81_right_eq : splitChild? row12133Orientation.signs box12133_9_gram80_left 0 0 1 8 (162505405643904) true = box12133_9_gram81_right := by decide +kernel

theorem box12133_9_gram82_run : box12133_9_gram81_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram81_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram81_left

def box12133_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram81_left 0 0 4 8 (61625195447456) false).map Grid.toRows)
def box12133_9_gram82_left : Option (Grid 12) := box12133_9_gram82_leftRows.map Grid.ofRows
theorem box12133_9_gram82_left_eq : splitChild? row12133Orientation.signs box12133_9_gram81_left 0 0 4 8 (61625195447456) false = box12133_9_gram82_left := by decide +kernel

def box12133_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram81_left 0 0 4 8 (61625195447456) true).map Grid.toRows)
def box12133_9_gram82_right : Option (Grid 12) := box12133_9_gram82_rightRows.map Grid.ofRows
theorem box12133_9_gram82_right_eq : splitChild? row12133Orientation.signs box12133_9_gram81_left 0 0 4 8 (61625195447456) true = box12133_9_gram82_right := by decide +kernel

def box12133_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram81_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
def box12133_9_gram135_run0 : Option (Grid 12) := box12133_9_gram135_run0Rows.map Grid.ofRows
theorem box12133_9_gram135_run0_eq : (box12133_9_gram81_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_9_gram135_run0 := by decide +kernel

theorem box12133_9_gram135_run : box12133_9_gram81_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_9_gram135_run0 :=
  box12133_9_gram135_run0_eq

def box12133_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram135_run0 0 0 4 8 (65426714899990) false).map Grid.toRows)
def box12133_9_gram135_left : Option (Grid 12) := box12133_9_gram135_leftRows.map Grid.ofRows
theorem box12133_9_gram135_left_eq : splitChild? row12133Orientation.signs box12133_9_gram135_run0 0 0 4 8 (65426714899990) false = box12133_9_gram135_left := by decide +kernel

def box12133_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram135_run0 0 0 4 8 (65426714899990) true).map Grid.toRows)
def box12133_9_gram135_right : Option (Grid 12) := box12133_9_gram135_rightRows.map Grid.ofRows
theorem box12133_9_gram135_right_eq : splitChild? row12133Orientation.signs box12133_9_gram135_run0 0 0 4 8 (65426714899990) true = box12133_9_gram135_right := by decide +kernel

theorem box12133_9_gram168_run : box12133_9_gram80_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram80_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram80_right

def box12133_9_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram80_right 0 0 1 8 (162505405643904) false).map Grid.toRows)
def box12133_9_gram168_left : Option (Grid 12) := box12133_9_gram168_leftRows.map Grid.ofRows
theorem box12133_9_gram168_left_eq : splitChild? row12133Orientation.signs box12133_9_gram80_right 0 0 1 8 (162505405643904) false = box12133_9_gram168_left := by decide +kernel

def box12133_9_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram80_right 0 0 1 8 (162505405643904) true).map Grid.toRows)
def box12133_9_gram168_right : Option (Grid 12) := box12133_9_gram168_rightRows.map Grid.ofRows
theorem box12133_9_gram168_right_eq : splitChild? row12133Orientation.signs box12133_9_gram80_right 0 0 1 8 (162505405643904) true = box12133_9_gram168_right := by decide +kernel

def box12133_9_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_9_gram222_run0 : Option (Grid 12) := box12133_9_gram222_run0Rows.map Grid.ofRows
theorem box12133_9_gram222_run0_eq : (box12133_9_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_9_gram222_run0 := by decide +kernel

theorem box12133_9_gram222_run : box12133_9_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_9_gram222_run0 :=
  box12133_9_gram222_run0_eq

def box12133_9_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram222_run0 0 0 1 8 (117528569079968) false).map Grid.toRows)
def box12133_9_gram222_left : Option (Grid 12) := box12133_9_gram222_leftRows.map Grid.ofRows
theorem box12133_9_gram222_left_eq : splitChild? row12133Orientation.signs box12133_9_gram222_run0 0 0 1 8 (117528569079968) false = box12133_9_gram222_left := by decide +kernel

def box12133_9_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram222_run0 0 0 1 8 (117528569079968) true).map Grid.toRows)
def box12133_9_gram222_right : Option (Grid 12) := box12133_9_gram222_rightRows.map Grid.ofRows
theorem box12133_9_gram222_right_eq : splitChild? row12133Orientation.signs box12133_9_gram222_run0 0 0 1 8 (117528569079968) true = box12133_9_gram222_right := by decide +kernel

theorem box12133_9_gram223_run : box12133_9_gram222_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram222_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram222_left

def box12133_9_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram222_left 0 0 4 8 (99932984032999) false).map Grid.toRows)
def box12133_9_gram223_left : Option (Grid 12) := box12133_9_gram223_leftRows.map Grid.ofRows
theorem box12133_9_gram223_left_eq : splitChild? row12133Orientation.signs box12133_9_gram222_left 0 0 4 8 (99932984032999) false = box12133_9_gram223_left := by decide +kernel

def box12133_9_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram222_left 0 0 4 8 (99932984032999) true).map Grid.toRows)
def box12133_9_gram223_right : Option (Grid 12) := box12133_9_gram223_rightRows.map Grid.ofRows
theorem box12133_9_gram223_right_eq : splitChild? row12133Orientation.signs box12133_9_gram222_left 0 0 4 8 (99932984032999) true = box12133_9_gram223_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
