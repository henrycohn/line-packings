module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box18909_1_start : Option (Grid 12) := box18909_1_startRows.map Grid.ofRows
theorem box18909_1_start_eq : (some (angleStart row18909Pattern row18909Cuts (204157319045446, 204526754952379))) = box18909_1_start := by decide +kernel

def box18909_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_start.bind (run row18909Orientation.signs 12 0x21303210215321303210a1752153a9719531438021303210))).map Grid.toRows)
def box18909_1_gram0_run0 : Option (Grid 12) := box18909_1_gram0_run0Rows.map Grid.ofRows
theorem box18909_1_gram0_run0_eq : (box18909_1_start.bind (run row18909Orientation.signs 12 0x21303210215321303210a1752153a9719531438021303210)) = box18909_1_gram0_run0 := by decide +kernel

theorem box18909_1_gram0_run : box18909_1_start.bind (run row18909Orientation.signs 12 0x21303210215321303210a1752153a9719531438021303210) = box18909_1_gram0_run0 :=
  box18909_1_gram0_run0_eq

def box18909_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram0_run0 0 0 5 9 (48486874265651) false).map Grid.toRows)
def box18909_1_gram0_left : Option (Grid 12) := box18909_1_gram0_leftRows.map Grid.ofRows
theorem box18909_1_gram0_left_eq : splitChild? row18909Orientation.signs box18909_1_gram0_run0 0 0 5 9 (48486874265651) false = box18909_1_gram0_left := by decide +kernel

def box18909_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram0_run0 0 0 5 9 (48486874265651) true).map Grid.toRows)
def box18909_1_gram0_right : Option (Grid 12) := box18909_1_gram0_rightRows.map Grid.ofRows
theorem box18909_1_gram0_right_eq : splitChild? row18909Orientation.signs box18909_1_gram0_run0 0 0 5 9 (48486874265651) true = box18909_1_gram0_right := by decide +kernel

def box18909_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram0_left.bind (run row18909Orientation.signs 20 0x21303210215342103210213032102153605250212130321072532153213032102153935121303210))).map Grid.toRows)
def box18909_1_gram1_run0 : Option (Grid 12) := box18909_1_gram1_run0Rows.map Grid.ofRows
theorem box18909_1_gram1_run0_eq : (box18909_1_gram0_left.bind (run row18909Orientation.signs 20 0x21303210215342103210213032102153605250212130321072532153213032102153935121303210)) = box18909_1_gram1_run0 := by decide +kernel

theorem box18909_1_gram1_run : box18909_1_gram0_left.bind (run row18909Orientation.signs 20 0x21303210215342103210213032102153605250212130321072532153213032102153935121303210) = box18909_1_gram1_run0 :=
  box18909_1_gram1_run0_eq

def box18909_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram1_run0 0 0 3 9 (-95798907803393) false).map Grid.toRows)
def box18909_1_gram1_left : Option (Grid 12) := box18909_1_gram1_leftRows.map Grid.ofRows
theorem box18909_1_gram1_left_eq : splitChild? row18909Orientation.signs box18909_1_gram1_run0 0 0 3 9 (-95798907803393) false = box18909_1_gram1_left := by decide +kernel

def box18909_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram1_run0 0 0 3 9 (-95798907803393) true).map Grid.toRows)
def box18909_1_gram1_right : Option (Grid 12) := box18909_1_gram1_rightRows.map Grid.ofRows
theorem box18909_1_gram1_right_eq : splitChild? row18909Orientation.signs box18909_1_gram1_run0 0 0 3 9 (-95798907803393) true = box18909_1_gram1_right := by decide +kernel

theorem box18909_1_gram19_run : box18909_1_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram1_right

def box18909_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram1_right 0 0 1 9 (78905891613438) false).map Grid.toRows)
def box18909_1_gram19_left : Option (Grid 12) := box18909_1_gram19_leftRows.map Grid.ofRows
theorem box18909_1_gram19_left_eq : splitChild? row18909Orientation.signs box18909_1_gram1_right 0 0 1 9 (78905891613438) false = box18909_1_gram19_left := by decide +kernel

def box18909_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram1_right 0 0 1 9 (78905891613438) true).map Grid.toRows)
def box18909_1_gram19_right : Option (Grid 12) := box18909_1_gram19_rightRows.map Grid.ofRows
theorem box18909_1_gram19_right_eq : splitChild? row18909Orientation.signs box18909_1_gram1_right 0 0 1 9 (78905891613438) true = box18909_1_gram19_right := by decide +kernel

def box18909_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram19_left.bind (run row18909Orientation.signs 2 0x61949051))).map Grid.toRows)
def box18909_1_gram20_run0 : Option (Grid 12) := box18909_1_gram20_run0Rows.map Grid.ofRows
theorem box18909_1_gram20_run0_eq : (box18909_1_gram19_left.bind (run row18909Orientation.signs 2 0x61949051)) = box18909_1_gram20_run0 := by decide +kernel

theorem box18909_1_gram20_run : box18909_1_gram19_left.bind (run row18909Orientation.signs 2 0x61949051) = box18909_1_gram20_run0 :=
  box18909_1_gram20_run0_eq

def box18909_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram20_run0 0 0 5 9 (-5055006819447) false).map Grid.toRows)
def box18909_1_gram20_left : Option (Grid 12) := box18909_1_gram20_leftRows.map Grid.ofRows
theorem box18909_1_gram20_left_eq : splitChild? row18909Orientation.signs box18909_1_gram20_run0 0 0 5 9 (-5055006819447) false = box18909_1_gram20_left := by decide +kernel

def box18909_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram20_run0 0 0 5 9 (-5055006819447) true).map Grid.toRows)
def box18909_1_gram20_right : Option (Grid 12) := box18909_1_gram20_rightRows.map Grid.ofRows
theorem box18909_1_gram20_right_eq : splitChild? row18909Orientation.signs box18909_1_gram20_run0 0 0 5 9 (-5055006819447) true = box18909_1_gram20_right := by decide +kernel

def box18909_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram0_right.bind (run row18909Orientation.signs 14 0x60525021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box18909_1_gram66_run0 : Option (Grid 12) := box18909_1_gram66_run0Rows.map Grid.ofRows
theorem box18909_1_gram66_run0_eq : (box18909_1_gram0_right.bind (run row18909Orientation.signs 14 0x60525021213032102153213032102153213032102153213032102153)) = box18909_1_gram66_run0 := by decide +kernel

theorem box18909_1_gram66_run : box18909_1_gram0_right.bind (run row18909Orientation.signs 14 0x60525021213032102153213032102153213032102153213032102153) = box18909_1_gram66_run0 :=
  box18909_1_gram66_run0_eq

def box18909_1_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram66_run0 0 0 3 9 (-109603744591010) false).map Grid.toRows)
def box18909_1_gram66_left : Option (Grid 12) := box18909_1_gram66_leftRows.map Grid.ofRows
theorem box18909_1_gram66_left_eq : splitChild? row18909Orientation.signs box18909_1_gram66_run0 0 0 3 9 (-109603744591010) false = box18909_1_gram66_left := by decide +kernel

def box18909_1_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram66_run0 0 0 3 9 (-109603744591010) true).map Grid.toRows)
def box18909_1_gram66_right : Option (Grid 12) := box18909_1_gram66_rightRows.map Grid.ofRows
theorem box18909_1_gram66_right_eq : splitChild? row18909Orientation.signs box18909_1_gram66_run0 0 0 3 9 (-109603744591010) true = box18909_1_gram66_right := by decide +kernel

theorem box18909_1_gram90_run : box18909_1_gram66_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram66_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram66_right

def box18909_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram66_right 0 0 5 9 (126506814609015) false).map Grid.toRows)
def box18909_1_gram90_left : Option (Grid 12) := box18909_1_gram90_leftRows.map Grid.ofRows
theorem box18909_1_gram90_left_eq : splitChild? row18909Orientation.signs box18909_1_gram66_right 0 0 5 9 (126506814609015) false = box18909_1_gram90_left := by decide +kernel

def box18909_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram66_right 0 0 5 9 (126506814609015) true).map Grid.toRows)
def box18909_1_gram90_right : Option (Grid 12) := box18909_1_gram90_rightRows.map Grid.ofRows
theorem box18909_1_gram90_right_eq : splitChild? row18909Orientation.signs box18909_1_gram66_right 0 0 5 9 (126506814609015) true = box18909_1_gram90_right := by decide +kernel

theorem box18909_1_gram91_run : box18909_1_gram90_left.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram90_left :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram90_left

def box18909_1_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram90_left 0 0 1 9 (78905891613438) false).map Grid.toRows)
def box18909_1_gram91_left : Option (Grid 12) := box18909_1_gram91_leftRows.map Grid.ofRows
theorem box18909_1_gram91_left_eq : splitChild? row18909Orientation.signs box18909_1_gram90_left 0 0 1 9 (78905891613438) false = box18909_1_gram91_left := by decide +kernel

def box18909_1_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram90_left 0 0 1 9 (78905891613438) true).map Grid.toRows)
def box18909_1_gram91_right : Option (Grid 12) := box18909_1_gram91_rightRows.map Grid.ofRows
theorem box18909_1_gram91_right_eq : splitChild? row18909Orientation.signs box18909_1_gram90_left 0 0 1 9 (78905891613438) true = box18909_1_gram91_right := by decide +kernel

theorem box18909_1_gram164_run : box18909_1_gram90_right.bind (run row18909Orientation.signs 0 0x0) = box18909_1_gram90_right :=
  run_from_zero row18909Orientation.signs 0 box18909_1_gram90_right

def box18909_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram90_right 0 0 1 9 (78905891613438) false).map Grid.toRows)
def box18909_1_gram164_left : Option (Grid 12) := box18909_1_gram164_leftRows.map Grid.ofRows
theorem box18909_1_gram164_left_eq : splitChild? row18909Orientation.signs box18909_1_gram90_right 0 0 1 9 (78905891613438) false = box18909_1_gram164_left := by decide +kernel

def box18909_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram90_right 0 0 1 9 (78905891613438) true).map Grid.toRows)
def box18909_1_gram164_right : Option (Grid 12) := box18909_1_gram164_rightRows.map Grid.ofRows
theorem box18909_1_gram164_right_eq : splitChild? row18909Orientation.signs box18909_1_gram90_right 0 0 1 9 (78905891613438) true = box18909_1_gram164_right := by decide +kernel

def box18909_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram164_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
def box18909_1_gram168_run0 : Option (Grid 12) := box18909_1_gram168_run0Rows.map Grid.ofRows
theorem box18909_1_gram168_run0_eq : (box18909_1_gram164_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_1_gram168_run0 := by decide +kernel

theorem box18909_1_gram168_run : box18909_1_gram164_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_1_gram168_run0 :=
  box18909_1_gram168_run0_eq

def box18909_1_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram168_run0 0 0 3 9 (-62142239410325) false).map Grid.toRows)
def box18909_1_gram168_left : Option (Grid 12) := box18909_1_gram168_leftRows.map Grid.ofRows
theorem box18909_1_gram168_left_eq : splitChild? row18909Orientation.signs box18909_1_gram168_run0 0 0 3 9 (-62142239410325) false = box18909_1_gram168_left := by decide +kernel

def box18909_1_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram168_run0 0 0 3 9 (-62142239410325) true).map Grid.toRows)
def box18909_1_gram168_right : Option (Grid 12) := box18909_1_gram168_rightRows.map Grid.ofRows
theorem box18909_1_gram168_right_eq : splitChild? row18909Orientation.signs box18909_1_gram168_run0 0 0 3 9 (-62142239410325) true = box18909_1_gram168_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
