module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box5674_13_start : Option (Grid 12) := box5674_13_startRows.map Grid.ofRows
theorem box5674_13_start_eq : (some (angleStart row5674Pattern row5674Cuts (208590549928640, 208959985835573))) = box5674_13_start := by decide +kernel

def box5674_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_start.bind (run row5674Orientation.signs 7 0x32612130321032612130b1636592))).map Grid.toRows)
def box5674_13_gram0_run0 : Option (Grid 12) := box5674_13_gram0_run0Rows.map Grid.ofRows
theorem box5674_13_gram0_run0_eq : (box5674_13_start.bind (run row5674Orientation.signs 7 0x32612130321032612130b1636592)) = box5674_13_gram0_run0 := by decide +kernel

theorem box5674_13_gram0_run : box5674_13_start.bind (run row5674Orientation.signs 7 0x32612130321032612130b1636592) = box5674_13_gram0_run0 :=
  box5674_13_gram0_run0_eq

def box5674_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram0_run0 0 0 7 9 (-118321138968951) false).map Grid.toRows)
def box5674_13_gram0_left : Option (Grid 12) := box5674_13_gram0_leftRows.map Grid.ofRows
theorem box5674_13_gram0_left_eq : splitChild? row5674Orientation.signs box5674_13_gram0_run0 0 0 7 9 (-118321138968951) false = box5674_13_gram0_left := by decide +kernel

def box5674_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram0_run0 0 0 7 9 (-118321138968951) true).map Grid.toRows)
def box5674_13_gram0_right : Option (Grid 12) := box5674_13_gram0_rightRows.map Grid.ofRows
theorem box5674_13_gram0_right_eq : splitChild? row5674Orientation.signs box5674_13_gram0_run0 0 0 7 9 (-118321138968951) true = box5674_13_gram0_right := by decide +kernel

def box5674_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram0_left.bind (run row5674Orientation.signs 8 0x321091626032213032103261213032103261213032612130321021303210326121303210))).map Grid.toRows)
def box5674_13_gram1_run0 : Option (Grid 12) := box5674_13_gram1_run0Rows.map Grid.ofRows
theorem box5674_13_gram1_run0_eq : (box5674_13_gram0_left.bind (run row5674Orientation.signs 8 0x321091626032213032103261213032103261213032612130321021303210326121303210)) = box5674_13_gram1_run0 := by decide +kernel

def box5674_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram1_run0.bind (run row5674Orientation.signs 8 0x3210916260322130321032612130321032612130))).map Grid.toRows)
def box5674_13_gram1_run8 : Option (Grid 12) := box5674_13_gram1_run8Rows.map Grid.ofRows
theorem box5674_13_gram1_run8_eq : (box5674_13_gram1_run0.bind (run row5674Orientation.signs 8 0x3210916260322130321032612130321032612130)) = box5674_13_gram1_run8 := by decide +kernel

def box5674_13_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram1_run8.bind (run row5674Orientation.signs 2 0x32109162))).map Grid.toRows)
def box5674_13_gram1_run16 : Option (Grid 12) := box5674_13_gram1_run16Rows.map Grid.ofRows
theorem box5674_13_gram1_run16_eq : (box5674_13_gram1_run8.bind (run row5674Orientation.signs 2 0x32109162)) = box5674_13_gram1_run16 := by decide +kernel

theorem box5674_13_gram1_run : box5674_13_gram0_left.bind (run row5674Orientation.signs 18 0x321091626032213032103261213032103261213032612130321021303210326121303210) = box5674_13_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x321091626032213032103261213032103261213032612130321021303210326121303210 box5674_13_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x3210916260322130321032612130321032612130 box5674_13_gram1_run8_eq (box5674_13_gram1_run16_eq))

def box5674_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram1_run16 0 0 1 9 (108907434460378) false).map Grid.toRows)
def box5674_13_gram1_left : Option (Grid 12) := box5674_13_gram1_leftRows.map Grid.ofRows
theorem box5674_13_gram1_left_eq : splitChild? row5674Orientation.signs box5674_13_gram1_run16 0 0 1 9 (108907434460378) false = box5674_13_gram1_left := by decide +kernel

def box5674_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram1_run16 0 0 1 9 (108907434460378) true).map Grid.toRows)
def box5674_13_gram1_right : Option (Grid 12) := box5674_13_gram1_rightRows.map Grid.ofRows
theorem box5674_13_gram1_right_eq : splitChild? row5674Orientation.signs box5674_13_gram1_run16 0 0 1 9 (108907434460378) true = box5674_13_gram1_right := by decide +kernel

theorem box5674_13_gram2_run : box5674_13_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram1_left

def box5674_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram1_left 0 0 3 9 (-129841901415784) false).map Grid.toRows)
def box5674_13_gram2_left : Option (Grid 12) := box5674_13_gram2_leftRows.map Grid.ofRows
theorem box5674_13_gram2_left_eq : splitChild? row5674Orientation.signs box5674_13_gram1_left 0 0 3 9 (-129841901415784) false = box5674_13_gram2_left := by decide +kernel

def box5674_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram1_left 0 0 3 9 (-129841901415784) true).map Grid.toRows)
def box5674_13_gram2_right : Option (Grid 12) := box5674_13_gram2_rightRows.map Grid.ofRows
theorem box5674_13_gram2_right_eq : splitChild? row5674Orientation.signs box5674_13_gram1_left 0 0 3 9 (-129841901415784) true = box5674_13_gram2_right := by decide +kernel

theorem box5674_13_gram3_run : box5674_13_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram2_left

def box5674_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram2_left 0 0 7 9 (-163640562402262) false).map Grid.toRows)
def box5674_13_gram3_left : Option (Grid 12) := box5674_13_gram3_leftRows.map Grid.ofRows
theorem box5674_13_gram3_left_eq : splitChild? row5674Orientation.signs box5674_13_gram2_left 0 0 7 9 (-163640562402262) false = box5674_13_gram3_left := by decide +kernel

def box5674_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram2_left 0 0 7 9 (-163640562402262) true).map Grid.toRows)
def box5674_13_gram3_right : Option (Grid 12) := box5674_13_gram3_rightRows.map Grid.ofRows
theorem box5674_13_gram3_right_eq : splitChild? row5674Orientation.signs box5674_13_gram2_left 0 0 7 9 (-163640562402262) true = box5674_13_gram3_right := by decide +kernel

def box5674_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram3_right.bind (run row5674Orientation.signs 1 0x7263))).map Grid.toRows)
def box5674_13_gram7_run0 : Option (Grid 12) := box5674_13_gram7_run0Rows.map Grid.ofRows
theorem box5674_13_gram7_run0_eq : (box5674_13_gram3_right.bind (run row5674Orientation.signs 1 0x7263)) = box5674_13_gram7_run0 := by decide +kernel

theorem box5674_13_gram7_run : box5674_13_gram3_right.bind (run row5674Orientation.signs 1 0x7263) = box5674_13_gram7_run0 :=
  box5674_13_gram7_run0_eq

def box5674_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram7_run0 0 0 1 9 (68294863281353) false).map Grid.toRows)
def box5674_13_gram7_left : Option (Grid 12) := box5674_13_gram7_leftRows.map Grid.ofRows
theorem box5674_13_gram7_left_eq : splitChild? row5674Orientation.signs box5674_13_gram7_run0 0 0 1 9 (68294863281353) false = box5674_13_gram7_left := by decide +kernel

def box5674_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram7_run0 0 0 1 9 (68294863281353) true).map Grid.toRows)
def box5674_13_gram7_right : Option (Grid 12) := box5674_13_gram7_rightRows.map Grid.ofRows
theorem box5674_13_gram7_right_eq : splitChild? row5674Orientation.signs box5674_13_gram7_run0 0 0 1 9 (68294863281353) true = box5674_13_gram7_right := by decide +kernel

def box5674_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram0_right.bind (run row5674Orientation.signs 8 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_13_gram52_run0 : Option (Grid 12) := box5674_13_gram52_run0Rows.map Grid.ofRows
theorem box5674_13_gram52_run0_eq : (box5674_13_gram0_right.bind (run row5674Orientation.signs 8 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210)) = box5674_13_gram52_run0 := by decide +kernel

def box5674_13_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram52_run0.bind (run row5674Orientation.signs 8 0x6032723032109162213032103261213032103261213032103261))).map Grid.toRows)
def box5674_13_gram52_run8 : Option (Grid 12) := box5674_13_gram52_run8Rows.map Grid.ofRows
theorem box5674_13_gram52_run8_eq : (box5674_13_gram52_run0.bind (run row5674Orientation.signs 8 0x6032723032109162213032103261213032103261213032103261)) = box5674_13_gram52_run8 := by decide +kernel

def box5674_13_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram52_run8.bind (run row5674Orientation.signs 5 0x60327230321091622130))).map Grid.toRows)
def box5674_13_gram52_run16 : Option (Grid 12) := box5674_13_gram52_run16Rows.map Grid.ofRows
theorem box5674_13_gram52_run16_eq : (box5674_13_gram52_run8.bind (run row5674Orientation.signs 5 0x60327230321091622130)) = box5674_13_gram52_run16 := by decide +kernel

theorem box5674_13_gram52_run : box5674_13_gram0_right.bind (run row5674Orientation.signs 21 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210) = box5674_13_gram52_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x603272303210916221303210326121303210326121303210326121303210326121303210326121303210 box5674_13_gram52_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x6032723032109162213032103261213032103261213032103261 box5674_13_gram52_run8_eq (box5674_13_gram52_run16_eq))

def box5674_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram52_run16 0 0 1 9 (108907434460378) false).map Grid.toRows)
def box5674_13_gram52_left : Option (Grid 12) := box5674_13_gram52_leftRows.map Grid.ofRows
theorem box5674_13_gram52_left_eq : splitChild? row5674Orientation.signs box5674_13_gram52_run16 0 0 1 9 (108907434460378) false = box5674_13_gram52_left := by decide +kernel

def box5674_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram52_run16 0 0 1 9 (108907434460378) true).map Grid.toRows)
def box5674_13_gram52_right : Option (Grid 12) := box5674_13_gram52_rightRows.map Grid.ofRows
theorem box5674_13_gram52_right_eq : splitChild? row5674Orientation.signs box5674_13_gram52_run16 0 0 1 9 (108907434460378) true = box5674_13_gram52_right := by decide +kernel

theorem box5674_13_gram53_run : box5674_13_gram52_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram52_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram52_left

def box5674_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram52_left 0 0 3 9 (-129841901415784) false).map Grid.toRows)
def box5674_13_gram53_left : Option (Grid 12) := box5674_13_gram53_leftRows.map Grid.ofRows
theorem box5674_13_gram53_left_eq : splitChild? row5674Orientation.signs box5674_13_gram52_left 0 0 3 9 (-129841901415784) false = box5674_13_gram53_left := by decide +kernel

def box5674_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram52_left 0 0 3 9 (-129841901415784) true).map Grid.toRows)
def box5674_13_gram53_right : Option (Grid 12) := box5674_13_gram53_rightRows.map Grid.ofRows
theorem box5674_13_gram53_right_eq : splitChild? row5674Orientation.signs box5674_13_gram52_left 0 0 3 9 (-129841901415784) true = box5674_13_gram53_right := by decide +kernel

theorem box5674_13_gram54_run : box5674_13_gram53_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram53_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram53_left

def box5674_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram53_left 0 0 7 9 (-73001715535640) false).map Grid.toRows)
def box5674_13_gram54_left : Option (Grid 12) := box5674_13_gram54_leftRows.map Grid.ofRows
theorem box5674_13_gram54_left_eq : splitChild? row5674Orientation.signs box5674_13_gram53_left 0 0 7 9 (-73001715535640) false = box5674_13_gram54_left := by decide +kernel

def box5674_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram53_left 0 0 7 9 (-73001715535640) true).map Grid.toRows)
def box5674_13_gram54_right : Option (Grid 12) := box5674_13_gram54_rightRows.map Grid.ofRows
theorem box5674_13_gram54_right_eq : splitChild? row5674Orientation.signs box5674_13_gram53_left 0 0 7 9 (-73001715535640) true = box5674_13_gram54_right := by decide +kernel

theorem box5674_13_gram55_run : box5674_13_gram54_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram54_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram54_left

def box5674_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram54_left 0 0 1 9 (67609620450844) false).map Grid.toRows)
def box5674_13_gram55_left : Option (Grid 12) := box5674_13_gram55_leftRows.map Grid.ofRows
theorem box5674_13_gram55_left_eq : splitChild? row5674Orientation.signs box5674_13_gram54_left 0 0 1 9 (67609620450844) false = box5674_13_gram55_left := by decide +kernel

def box5674_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram54_left 0 0 1 9 (67609620450844) true).map Grid.toRows)
def box5674_13_gram55_right : Option (Grid 12) := box5674_13_gram55_rightRows.map Grid.ofRows
theorem box5674_13_gram55_right_eq : splitChild? row5674Orientation.signs box5674_13_gram54_left 0 0 1 9 (67609620450844) true = box5674_13_gram55_right := by decide +kernel

theorem box5674_13_gram56_run : box5674_13_gram55_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram55_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram55_left

def box5674_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram55_left 0 0 3 9 (-169400943625679) false).map Grid.toRows)
def box5674_13_gram56_left : Option (Grid 12) := box5674_13_gram56_leftRows.map Grid.ofRows
theorem box5674_13_gram56_left_eq : splitChild? row5674Orientation.signs box5674_13_gram55_left 0 0 3 9 (-169400943625679) false = box5674_13_gram56_left := by decide +kernel

def box5674_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram55_left 0 0 3 9 (-169400943625679) true).map Grid.toRows)
def box5674_13_gram56_right : Option (Grid 12) := box5674_13_gram56_rightRows.map Grid.ofRows
theorem box5674_13_gram56_right_eq : splitChild? row5674Orientation.signs box5674_13_gram55_left 0 0 3 9 (-169400943625679) true = box5674_13_gram56_right := by decide +kernel

def box5674_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram56_right.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
def box5674_13_gram58_run0 : Option (Grid 12) := box5674_13_gram58_run0Rows.map Grid.ofRows
theorem box5674_13_gram58_run0_eq : (box5674_13_gram56_right.bind (run row5674Orientation.signs 1 0x9063)) = box5674_13_gram58_run0 := by decide +kernel

theorem box5674_13_gram58_run : box5674_13_gram56_right.bind (run row5674Orientation.signs 1 0x9063) = box5674_13_gram58_run0 :=
  box5674_13_gram58_run0_eq

def box5674_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram58_run0 0 0 7 9 (-95661427252296) false).map Grid.toRows)
def box5674_13_gram58_left : Option (Grid 12) := box5674_13_gram58_leftRows.map Grid.ofRows
theorem box5674_13_gram58_left_eq : splitChild? row5674Orientation.signs box5674_13_gram58_run0 0 0 7 9 (-95661427252296) false = box5674_13_gram58_left := by decide +kernel

def box5674_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram58_run0 0 0 7 9 (-95661427252296) true).map Grid.toRows)
def box5674_13_gram58_right : Option (Grid 12) := box5674_13_gram58_rightRows.map Grid.ofRows
theorem box5674_13_gram58_right_eq : splitChild? row5674Orientation.signs box5674_13_gram58_run0 0 0 7 9 (-95661427252296) true = box5674_13_gram58_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
