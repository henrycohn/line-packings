module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box5674_11_start : Option (Grid 12) := box5674_11_startRows.map Grid.ofRows
theorem box5674_11_start_eq : (some (angleStart row5674Pattern row5674Cuts (207851678114774, 208221114021707))) = box5674_11_start := by decide +kernel

def box5674_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_start.bind (run row5674Orientation.signs 8 0x213032612130321032612130b1636592))).map Grid.toRows)
def box5674_11_gram0_run0 : Option (Grid 12) := box5674_11_gram0_run0Rows.map Grid.ofRows
theorem box5674_11_gram0_run0_eq : (box5674_11_start.bind (run row5674Orientation.signs 8 0x213032612130321032612130b1636592)) = box5674_11_gram0_run0 := by decide +kernel

theorem box5674_11_gram0_run : box5674_11_start.bind (run row5674Orientation.signs 8 0x213032612130321032612130b1636592) = box5674_11_gram0_run0 :=
  box5674_11_gram0_run0_eq

def box5674_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram0_run0 0 0 7 9 (-116858542213403) false).map Grid.toRows)
def box5674_11_gram0_left : Option (Grid 12) := box5674_11_gram0_leftRows.map Grid.ofRows
theorem box5674_11_gram0_left_eq : splitChild? row5674Orientation.signs box5674_11_gram0_run0 0 0 7 9 (-116858542213403) false = box5674_11_gram0_left := by decide +kernel

def box5674_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram0_run0 0 0 7 9 (-116858542213403) true).map Grid.toRows)
def box5674_11_gram0_right : Option (Grid 12) := box5674_11_gram0_rightRows.map Grid.ofRows
theorem box5674_11_gram0_right_eq : splitChild? row5674Orientation.signs box5674_11_gram0_run0 0 0 7 9 (-116858542213403) true = box5674_11_gram0_right := by decide +kernel

def box5674_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram0_left.bind (run row5674Orientation.signs 8 0x723032109162213053203261213032105062603221303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_11_gram1_run0 : Option (Grid 12) := box5674_11_gram1_run0Rows.map Grid.ofRows
theorem box5674_11_gram1_run0_eq : (box5674_11_gram0_left.bind (run row5674Orientation.signs 8 0x723032109162213053203261213032105062603221303210326121303210326121303210326121303210326121303210)) = box5674_11_gram1_run0 := by decide +kernel

def box5674_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram1_run0.bind (run row5674Orientation.signs 8 0x7230321091622130532032612130321050626032213032103261213032103261))).map Grid.toRows)
def box5674_11_gram1_run8 : Option (Grid 12) := box5674_11_gram1_run8Rows.map Grid.ofRows
theorem box5674_11_gram1_run8_eq : (box5674_11_gram1_run0.bind (run row5674Orientation.signs 8 0x7230321091622130532032612130321050626032213032103261213032103261)) = box5674_11_gram1_run8 := by decide +kernel

def box5674_11_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram1_run8.bind (run row5674Orientation.signs 8 0x72303210916221305320326121303210))).map Grid.toRows)
def box5674_11_gram1_run16 : Option (Grid 12) := box5674_11_gram1_run16Rows.map Grid.ofRows
theorem box5674_11_gram1_run16_eq : (box5674_11_gram1_run8.bind (run row5674Orientation.signs 8 0x72303210916221305320326121303210)) = box5674_11_gram1_run16 := by decide +kernel

theorem box5674_11_gram1_run : box5674_11_gram0_left.bind (run row5674Orientation.signs 24 0x723032109162213053203261213032105062603221303210326121303210326121303210326121303210326121303210) = box5674_11_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x723032109162213053203261213032105062603221303210326121303210326121303210326121303210326121303210 box5674_11_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x7230321091622130532032612130321050626032213032103261213032103261 box5674_11_gram1_run8_eq (box5674_11_gram1_run16_eq))

def box5674_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram1_run16 0 0 1 9 (108185756633466) false).map Grid.toRows)
def box5674_11_gram1_left : Option (Grid 12) := box5674_11_gram1_leftRows.map Grid.ofRows
theorem box5674_11_gram1_left_eq : splitChild? row5674Orientation.signs box5674_11_gram1_run16 0 0 1 9 (108185756633466) false = box5674_11_gram1_left := by decide +kernel

def box5674_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram1_run16 0 0 1 9 (108185756633466) true).map Grid.toRows)
def box5674_11_gram1_right : Option (Grid 12) := box5674_11_gram1_rightRows.map Grid.ofRows
theorem box5674_11_gram1_right_eq : splitChild? row5674Orientation.signs box5674_11_gram1_run16 0 0 1 9 (108185756633466) true = box5674_11_gram1_right := by decide +kernel

theorem box5674_11_gram2_run : box5674_11_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram1_left

def box5674_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram1_left 0 0 3 9 (-129237630461139) false).map Grid.toRows)
def box5674_11_gram2_left : Option (Grid 12) := box5674_11_gram2_leftRows.map Grid.ofRows
theorem box5674_11_gram2_left_eq : splitChild? row5674Orientation.signs box5674_11_gram1_left 0 0 3 9 (-129237630461139) false = box5674_11_gram2_left := by decide +kernel

def box5674_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram1_left 0 0 3 9 (-129237630461139) true).map Grid.toRows)
def box5674_11_gram2_right : Option (Grid 12) := box5674_11_gram2_rightRows.map Grid.ofRows
theorem box5674_11_gram2_right_eq : splitChild? row5674Orientation.signs box5674_11_gram1_left 0 0 3 9 (-129237630461139) true = box5674_11_gram2_right := by decide +kernel

theorem box5674_11_gram3_run : box5674_11_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram2_left

def box5674_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram2_left 0 0 7 9 (-162539828117555) false).map Grid.toRows)
def box5674_11_gram3_left : Option (Grid 12) := box5674_11_gram3_leftRows.map Grid.ofRows
theorem box5674_11_gram3_left_eq : splitChild? row5674Orientation.signs box5674_11_gram2_left 0 0 7 9 (-162539828117555) false = box5674_11_gram3_left := by decide +kernel

def box5674_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram2_left 0 0 7 9 (-162539828117555) true).map Grid.toRows)
def box5674_11_gram3_right : Option (Grid 12) := box5674_11_gram3_rightRows.map Grid.ofRows
theorem box5674_11_gram3_right_eq : splitChild? row5674Orientation.signs box5674_11_gram2_left 0 0 7 9 (-162539828117555) true = box5674_11_gram3_right := by decide +kernel

theorem box5674_11_gram19_run : box5674_11_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram3_right

def box5674_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram3_right 0 0 1 9 (66840863519282) false).map Grid.toRows)
def box5674_11_gram19_left : Option (Grid 12) := box5674_11_gram19_leftRows.map Grid.ofRows
theorem box5674_11_gram19_left_eq : splitChild? row5674Orientation.signs box5674_11_gram3_right 0 0 1 9 (66840863519282) false = box5674_11_gram19_left := by decide +kernel

def box5674_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram3_right 0 0 1 9 (66840863519282) true).map Grid.toRows)
def box5674_11_gram19_right : Option (Grid 12) := box5674_11_gram19_rightRows.map Grid.ofRows
theorem box5674_11_gram19_right_eq : splitChild? row5674Orientation.signs box5674_11_gram3_right 0 0 1 9 (66840863519282) true = box5674_11_gram19_right := by decide +kernel

def box5674_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram0_right.bind (run row5674Orientation.signs 8 0x3210213060323261723021303210b26321303210326121303210326121303210))).map Grid.toRows)
def box5674_11_gram64_run0 : Option (Grid 12) := box5674_11_gram64_run0Rows.map Grid.ofRows
theorem box5674_11_gram64_run0_eq : (box5674_11_gram0_right.bind (run row5674Orientation.signs 8 0x3210213060323261723021303210b26321303210326121303210326121303210)) = box5674_11_gram64_run0 := by decide +kernel

def box5674_11_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram64_run0.bind (run row5674Orientation.signs 8 0x3210213060323261723021303210b263))).map Grid.toRows)
def box5674_11_gram64_run8 : Option (Grid 12) := box5674_11_gram64_run8Rows.map Grid.ofRows
theorem box5674_11_gram64_run8_eq : (box5674_11_gram64_run0.bind (run row5674Orientation.signs 8 0x3210213060323261723021303210b263)) = box5674_11_gram64_run8 := by decide +kernel

theorem box5674_11_gram64_run : box5674_11_gram0_right.bind (run row5674Orientation.signs 16 0x3210213060323261723021303210b26321303210326121303210326121303210) = box5674_11_gram64_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x3210213060323261723021303210b26321303210326121303210326121303210 box5674_11_gram64_run0_eq (box5674_11_gram64_run8_eq)

def box5674_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram64_run8 0 0 1 9 (108185756633466) false).map Grid.toRows)
def box5674_11_gram64_left : Option (Grid 12) := box5674_11_gram64_leftRows.map Grid.ofRows
theorem box5674_11_gram64_left_eq : splitChild? row5674Orientation.signs box5674_11_gram64_run8 0 0 1 9 (108185756633466) false = box5674_11_gram64_left := by decide +kernel

def box5674_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram64_run8 0 0 1 9 (108185756633466) true).map Grid.toRows)
def box5674_11_gram64_right : Option (Grid 12) := box5674_11_gram64_rightRows.map Grid.ofRows
theorem box5674_11_gram64_right_eq : splitChild? row5674Orientation.signs box5674_11_gram64_run8 0 0 1 9 (108185756633466) true = box5674_11_gram64_right := by decide +kernel

theorem box5674_11_gram65_run : box5674_11_gram64_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram64_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram64_left

def box5674_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram64_left 0 0 3 9 (-129237630461139) false).map Grid.toRows)
def box5674_11_gram65_left : Option (Grid 12) := box5674_11_gram65_leftRows.map Grid.ofRows
theorem box5674_11_gram65_left_eq : splitChild? row5674Orientation.signs box5674_11_gram64_left 0 0 3 9 (-129237630461139) false = box5674_11_gram65_left := by decide +kernel

def box5674_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram64_left 0 0 3 9 (-129237630461139) true).map Grid.toRows)
def box5674_11_gram65_right : Option (Grid 12) := box5674_11_gram65_rightRows.map Grid.ofRows
theorem box5674_11_gram65_right_eq : splitChild? row5674Orientation.signs box5674_11_gram64_left 0 0 3 9 (-129237630461139) true = box5674_11_gram65_right := by decide +kernel

theorem box5674_11_gram66_run : box5674_11_gram65_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram65_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram65_left

def box5674_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram65_left 0 0 7 9 (-71177256309251) false).map Grid.toRows)
def box5674_11_gram66_left : Option (Grid 12) := box5674_11_gram66_leftRows.map Grid.ofRows
theorem box5674_11_gram66_left_eq : splitChild? row5674Orientation.signs box5674_11_gram65_left 0 0 7 9 (-71177256309251) false = box5674_11_gram66_left := by decide +kernel

def box5674_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram65_left 0 0 7 9 (-71177256309251) true).map Grid.toRows)
def box5674_11_gram66_right : Option (Grid 12) := box5674_11_gram66_rightRows.map Grid.ofRows
theorem box5674_11_gram66_right_eq : splitChild? row5674Orientation.signs box5674_11_gram65_left 0 0 7 9 (-71177256309251) true = box5674_11_gram66_right := by decide +kernel

theorem box5674_11_gram67_run : box5674_11_gram66_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram66_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram66_left

def box5674_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram66_left 0 0 1 9 (66840863519282) false).map Grid.toRows)
def box5674_11_gram67_left : Option (Grid 12) := box5674_11_gram67_leftRows.map Grid.ofRows
theorem box5674_11_gram67_left_eq : splitChild? row5674Orientation.signs box5674_11_gram66_left 0 0 1 9 (66840863519282) false = box5674_11_gram67_left := by decide +kernel

def box5674_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram66_left 0 0 1 9 (66840863519282) true).map Grid.toRows)
def box5674_11_gram67_right : Option (Grid 12) := box5674_11_gram67_rightRows.map Grid.ofRows
theorem box5674_11_gram67_right_eq : splitChild? row5674Orientation.signs box5674_11_gram66_left 0 0 1 9 (66840863519282) true = box5674_11_gram67_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
