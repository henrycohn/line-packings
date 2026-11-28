module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (204342036998912, 204526754952379)))).map Grid.toRows)
def box27686_3_start : Option (Grid 12) := box27686_3_startRows.map Grid.ofRows
theorem box27686_3_start_eq : (some (angleStart row27686Pattern row27686Cuts (204342036998912, 204526754952379))) = box27686_3_start := by decide +kernel

def box27686_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210))).map Grid.toRows)
def box27686_3_gram0_run0 : Option (Grid 12) := box27686_3_gram0_run0Rows.map Grid.ofRows
theorem box27686_3_gram0_run0_eq : (box27686_3_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210)) = box27686_3_gram0_run0 := by decide +kernel

theorem box27686_3_gram0_run : box27686_3_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210) = box27686_3_gram0_run0 :=
  box27686_3_gram0_run0_eq

def box27686_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram0_run0 0 0 3 7 (10656242429518) false).map Grid.toRows)
def box27686_3_gram0_left : Option (Grid 12) := box27686_3_gram0_leftRows.map Grid.ofRows
theorem box27686_3_gram0_left_eq : splitChild? row27686Orientation.signs box27686_3_gram0_run0 0 0 3 7 (10656242429518) false = box27686_3_gram0_left := by decide +kernel

def box27686_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram0_run0 0 0 3 7 (10656242429518) true).map Grid.toRows)
def box27686_3_gram0_right : Option (Grid 12) := box27686_3_gram0_rightRows.map Grid.ofRows
theorem box27686_3_gram0_right_eq : splitChild? row27686Orientation.signs box27686_3_gram0_run0 0 0 3 7 (10656242429518) true = box27686_3_gram0_right := by decide +kernel

theorem box27686_3_gram1_run : box27686_3_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram0_left

def box27686_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram0_left 0 0 3 7 (-86279013831913) false).map Grid.toRows)
def box27686_3_gram1_left : Option (Grid 12) := box27686_3_gram1_leftRows.map Grid.ofRows
theorem box27686_3_gram1_left_eq : splitChild? row27686Orientation.signs box27686_3_gram0_left 0 0 3 7 (-86279013831913) false = box27686_3_gram1_left := by decide +kernel

def box27686_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram0_left 0 0 3 7 (-86279013831913) true).map Grid.toRows)
def box27686_3_gram1_right : Option (Grid 12) := box27686_3_gram1_rightRows.map Grid.ofRows
theorem box27686_3_gram1_right_eq : splitChild? row27686Orientation.signs box27686_3_gram0_left 0 0 3 7 (-86279013831913) true = box27686_3_gram1_right := by decide +kernel

theorem box27686_3_gram19_run : box27686_3_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram1_right

def box27686_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram1_right 0 0 1 7 (-109871822293414) false).map Grid.toRows)
def box27686_3_gram19_left : Option (Grid 12) := box27686_3_gram19_leftRows.map Grid.ofRows
theorem box27686_3_gram19_left_eq : splitChild? row27686Orientation.signs box27686_3_gram1_right 0 0 1 7 (-109871822293414) false = box27686_3_gram19_left := by decide +kernel

def box27686_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram1_right 0 0 1 7 (-109871822293414) true).map Grid.toRows)
def box27686_3_gram19_right : Option (Grid 12) := box27686_3_gram19_rightRows.map Grid.ofRows
theorem box27686_3_gram19_right_eq : splitChild? row27686Orientation.signs box27686_3_gram1_right 0 0 1 7 (-109871822293414) true = box27686_3_gram19_right := by decide +kernel

def box27686_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram19_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_3_gram20_run0 : Option (Grid 12) := box27686_3_gram20_run0Rows.map Grid.ofRows
theorem box27686_3_gram20_run0_eq : (box27686_3_gram19_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_3_gram20_run0 := by decide +kernel

theorem box27686_3_gram20_run : box27686_3_gram19_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_3_gram20_run0 :=
  box27686_3_gram20_run0_eq

def box27686_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram20_run0 0 0 1 10 (109871822293413) false).map Grid.toRows)
def box27686_3_gram20_left : Option (Grid 12) := box27686_3_gram20_leftRows.map Grid.ofRows
theorem box27686_3_gram20_left_eq : splitChild? row27686Orientation.signs box27686_3_gram20_run0 0 0 1 10 (109871822293413) false = box27686_3_gram20_left := by decide +kernel

def box27686_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram20_run0 0 0 1 10 (109871822293413) true).map Grid.toRows)
def box27686_3_gram20_right : Option (Grid 12) := box27686_3_gram20_rightRows.map Grid.ofRows
theorem box27686_3_gram20_right_eq : splitChild? row27686Orientation.signs box27686_3_gram20_run0 0 0 1 10 (109871822293413) true = box27686_3_gram20_right := by decide +kernel

theorem box27686_3_gram80_run : box27686_3_gram20_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram20_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram20_right

def box27686_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram20_right 0 0 3 7 (-37811385701198) false).map Grid.toRows)
def box27686_3_gram80_left : Option (Grid 12) := box27686_3_gram80_leftRows.map Grid.ofRows
theorem box27686_3_gram80_left_eq : splitChild? row27686Orientation.signs box27686_3_gram20_right 0 0 3 7 (-37811385701198) false = box27686_3_gram80_left := by decide +kernel

def box27686_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram20_right 0 0 3 7 (-37811385701198) true).map Grid.toRows)
def box27686_3_gram80_right : Option (Grid 12) := box27686_3_gram80_rightRows.map Grid.ofRows
theorem box27686_3_gram80_right_eq : splitChild? row27686Orientation.signs box27686_3_gram20_right 0 0 3 7 (-37811385701198) true = box27686_3_gram80_right := by decide +kernel

theorem box27686_3_gram94_run : box27686_3_gram80_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram80_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram80_right

def box27686_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram80_right 0 0 1 10 (157199288622896) false).map Grid.toRows)
def box27686_3_gram94_left : Option (Grid 12) := box27686_3_gram94_leftRows.map Grid.ofRows
theorem box27686_3_gram94_left_eq : splitChild? row27686Orientation.signs box27686_3_gram80_right 0 0 1 10 (157199288622896) false = box27686_3_gram94_left := by decide +kernel

def box27686_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram80_right 0 0 1 10 (157199288622896) true).map Grid.toRows)
def box27686_3_gram94_right : Option (Grid 12) := box27686_3_gram94_rightRows.map Grid.ofRows
theorem box27686_3_gram94_right_eq : splitChild? row27686Orientation.signs box27686_3_gram80_right 0 0 1 10 (157199288622896) true = box27686_3_gram94_right := by decide +kernel

theorem box27686_3_gram161_run : box27686_3_gram19_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram19_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram19_right

def box27686_3_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram19_right 0 0 1 10 (109871822293413) false).map Grid.toRows)
def box27686_3_gram161_left : Option (Grid 12) := box27686_3_gram161_leftRows.map Grid.ofRows
theorem box27686_3_gram161_left_eq : splitChild? row27686Orientation.signs box27686_3_gram19_right 0 0 1 10 (109871822293413) false = box27686_3_gram161_left := by decide +kernel

def box27686_3_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram19_right 0 0 1 10 (109871822293413) true).map Grid.toRows)
def box27686_3_gram161_right : Option (Grid 12) := box27686_3_gram161_rightRows.map Grid.ofRows
theorem box27686_3_gram161_right_eq : splitChild? row27686Orientation.signs box27686_3_gram19_right 0 0 1 10 (109871822293413) true = box27686_3_gram161_right := by decide +kernel

theorem box27686_3_gram203_run : box27686_3_gram161_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram161_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram161_right

def box27686_3_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram161_right 0 0 3 7 (-37811385701198) false).map Grid.toRows)
def box27686_3_gram203_left : Option (Grid 12) := box27686_3_gram203_leftRows.map Grid.ofRows
theorem box27686_3_gram203_left_eq : splitChild? row27686Orientation.signs box27686_3_gram161_right 0 0 3 7 (-37811385701198) false = box27686_3_gram203_left := by decide +kernel

def box27686_3_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram161_right 0 0 3 7 (-37811385701198) true).map Grid.toRows)
def box27686_3_gram203_right : Option (Grid 12) := box27686_3_gram203_rightRows.map Grid.ofRows
theorem box27686_3_gram203_right_eq : splitChild? row27686Orientation.signs box27686_3_gram161_right 0 0 3 7 (-37811385701198) true = box27686_3_gram203_right := by decide +kernel

def box27686_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram203_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_3_gram209_run0 : Option (Grid 12) := box27686_3_gram209_run0Rows.map Grid.ofRows
theorem box27686_3_gram209_run0_eq : (box27686_3_gram203_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_3_gram209_run0 := by decide +kernel

theorem box27686_3_gram209_run : box27686_3_gram203_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_3_gram209_run0 :=
  box27686_3_gram209_run0_eq

def box27686_3_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram209_run0 0 0 1 7 (-62544355963931) false).map Grid.toRows)
def box27686_3_gram209_left : Option (Grid 12) := box27686_3_gram209_leftRows.map Grid.ofRows
theorem box27686_3_gram209_left_eq : splitChild? row27686Orientation.signs box27686_3_gram209_run0 0 0 1 7 (-62544355963931) false = box27686_3_gram209_left := by decide +kernel

def box27686_3_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram209_run0 0 0 1 7 (-62544355963931) true).map Grid.toRows)
def box27686_3_gram209_right : Option (Grid 12) := box27686_3_gram209_rightRows.map Grid.ofRows
theorem box27686_3_gram209_right_eq : splitChild? row27686Orientation.signs box27686_3_gram209_run0 0 0 1 7 (-62544355963931) true = box27686_3_gram209_right := by decide +kernel

theorem box27686_3_gram210_run : box27686_3_gram209_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram209_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram209_left

def box27686_3_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram209_left 0 0 1 10 (157199288622896) false).map Grid.toRows)
def box27686_3_gram210_left : Option (Grid 12) := box27686_3_gram210_leftRows.map Grid.ofRows
theorem box27686_3_gram210_left_eq : splitChild? row27686Orientation.signs box27686_3_gram209_left 0 0 1 10 (157199288622896) false = box27686_3_gram210_left := by decide +kernel

def box27686_3_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram209_left 0 0 1 10 (157199288622896) true).map Grid.toRows)
def box27686_3_gram210_right : Option (Grid 12) := box27686_3_gram210_rightRows.map Grid.ofRows
theorem box27686_3_gram210_right_eq : splitChild? row27686Orientation.signs box27686_3_gram209_left 0 0 1 10 (157199288622896) true = box27686_3_gram210_right := by decide +kernel

def box27686_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram210_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_3_gram211_run0 : Option (Grid 12) := box27686_3_gram211_run0Rows.map Grid.ofRows
theorem box27686_3_gram211_run0_eq : (box27686_3_gram210_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_3_gram211_run0 := by decide +kernel

theorem box27686_3_gram211_run : box27686_3_gram210_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_3_gram211_run0 :=
  box27686_3_gram211_run0_eq

def box27686_3_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram211_run0 0 0 3 7 (-13577571635840) false).map Grid.toRows)
def box27686_3_gram211_left : Option (Grid 12) := box27686_3_gram211_leftRows.map Grid.ofRows
theorem box27686_3_gram211_left_eq : splitChild? row27686Orientation.signs box27686_3_gram211_run0 0 0 3 7 (-13577571635840) false = box27686_3_gram211_left := by decide +kernel

def box27686_3_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram211_run0 0 0 3 7 (-13577571635840) true).map Grid.toRows)
def box27686_3_gram211_right : Option (Grid 12) := box27686_3_gram211_rightRows.map Grid.ofRows
theorem box27686_3_gram211_right_eq : splitChild? row27686Orientation.signs box27686_3_gram211_run0 0 0 3 7 (-13577571635840) true = box27686_3_gram211_right := by decide +kernel

def box27686_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram211_right.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_3_gram231_run0 : Option (Grid 12) := box27686_3_gram231_run0Rows.map Grid.ofRows
theorem box27686_3_gram231_run0_eq : (box27686_3_gram211_right.bind (run row27686Orientation.signs 1 0x4375)) = box27686_3_gram231_run0 := by decide +kernel

theorem box27686_3_gram231_run : box27686_3_gram211_right.bind (run row27686Orientation.signs 1 0x4375) = box27686_3_gram231_run0 :=
  box27686_3_gram231_run0_eq

def box27686_3_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram231_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
def box27686_3_gram231_left : Option (Grid 12) := box27686_3_gram231_leftRows.map Grid.ofRows
theorem box27686_3_gram231_left_eq : splitChild? row27686Orientation.signs box27686_3_gram231_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram231_left := by decide +kernel

def box27686_3_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram231_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
def box27686_3_gram231_right : Option (Grid 12) := box27686_3_gram231_rightRows.map Grid.ofRows
theorem box27686_3_gram231_right_eq : splitChild? row27686Orientation.signs box27686_3_gram231_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram231_right := by decide +kernel

theorem box27686_3_gram294_run : box27686_3_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram0_right

def box27686_3_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram0_right 0 0 3 7 (107591498690948) false).map Grid.toRows)
def box27686_3_gram294_left : Option (Grid 12) := box27686_3_gram294_leftRows.map Grid.ofRows
theorem box27686_3_gram294_left_eq : splitChild? row27686Orientation.signs box27686_3_gram0_right 0 0 3 7 (107591498690948) false = box27686_3_gram294_left := by decide +kernel

def box27686_3_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram0_right 0 0 3 7 (107591498690948) true).map Grid.toRows)
def box27686_3_gram294_right : Option (Grid 12) := box27686_3_gram294_rightRows.map Grid.ofRows
theorem box27686_3_gram294_right_eq : splitChild? row27686Orientation.signs box27686_3_gram0_right 0 0 3 7 (107591498690948) true = box27686_3_gram294_right := by decide +kernel

theorem box27686_3_gram295_run : box27686_3_gram294_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram294_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram294_left

def box27686_3_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram294_left 0 0 1 7 (-109871822293414) false).map Grid.toRows)
def box27686_3_gram295_left : Option (Grid 12) := box27686_3_gram295_leftRows.map Grid.ofRows
theorem box27686_3_gram295_left_eq : splitChild? row27686Orientation.signs box27686_3_gram294_left 0 0 1 7 (-109871822293414) false = box27686_3_gram295_left := by decide +kernel

def box27686_3_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram294_left 0 0 1 7 (-109871822293414) true).map Grid.toRows)
def box27686_3_gram295_right : Option (Grid 12) := box27686_3_gram295_rightRows.map Grid.ofRows
theorem box27686_3_gram295_right_eq : splitChild? row27686Orientation.signs box27686_3_gram294_left 0 0 1 7 (-109871822293414) true = box27686_3_gram295_right := by decide +kernel

def box27686_3_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram295_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_3_gram296_run0 : Option (Grid 12) := box27686_3_gram296_run0Rows.map Grid.ofRows
theorem box27686_3_gram296_run0_eq : (box27686_3_gram295_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_3_gram296_run0 := by decide +kernel

theorem box27686_3_gram296_run : box27686_3_gram295_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_3_gram296_run0 :=
  box27686_3_gram296_run0_eq

def box27686_3_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram296_run0 0 0 1 10 (109871822293413) false).map Grid.toRows)
def box27686_3_gram296_left : Option (Grid 12) := box27686_3_gram296_leftRows.map Grid.ofRows
theorem box27686_3_gram296_left_eq : splitChild? row27686Orientation.signs box27686_3_gram296_run0 0 0 1 10 (109871822293413) false = box27686_3_gram296_left := by decide +kernel

def box27686_3_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram296_run0 0 0 1 10 (109871822293413) true).map Grid.toRows)
def box27686_3_gram296_right : Option (Grid 12) := box27686_3_gram296_rightRows.map Grid.ofRows
theorem box27686_3_gram296_right_eq : splitChild? row27686Orientation.signs box27686_3_gram296_run0 0 0 1 10 (109871822293413) true = box27686_3_gram296_right := by decide +kernel

theorem box27686_3_gram377_run : box27686_3_gram295_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram295_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram295_right

def box27686_3_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram295_right 0 0 1 10 (109871822293413) false).map Grid.toRows)
def box27686_3_gram377_left : Option (Grid 12) := box27686_3_gram377_leftRows.map Grid.ofRows
theorem box27686_3_gram377_left_eq : splitChild? row27686Orientation.signs box27686_3_gram295_right 0 0 1 10 (109871822293413) false = box27686_3_gram377_left := by decide +kernel

def box27686_3_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram295_right 0 0 1 10 (109871822293413) true).map Grid.toRows)
def box27686_3_gram377_right : Option (Grid 12) := box27686_3_gram377_rightRows.map Grid.ofRows
theorem box27686_3_gram377_right_eq : splitChild? row27686Orientation.signs box27686_3_gram295_right 0 0 1 10 (109871822293413) true = box27686_3_gram377_right := by decide +kernel

theorem box27686_3_gram378_run : box27686_3_gram377_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram377_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram377_left

def box27686_3_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram377_left 0 0 3 7 (59123870560233) false).map Grid.toRows)
def box27686_3_gram378_left : Option (Grid 12) := box27686_3_gram378_leftRows.map Grid.ofRows
theorem box27686_3_gram378_left_eq : splitChild? row27686Orientation.signs box27686_3_gram377_left 0 0 3 7 (59123870560233) false = box27686_3_gram378_left := by decide +kernel

def box27686_3_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram377_left 0 0 3 7 (59123870560233) true).map Grid.toRows)
def box27686_3_gram378_right : Option (Grid 12) := box27686_3_gram378_rightRows.map Grid.ofRows
theorem box27686_3_gram378_right_eq : splitChild? row27686Orientation.signs box27686_3_gram377_left 0 0 3 7 (59123870560233) true = box27686_3_gram378_right := by decide +kernel

theorem box27686_3_gram379_run : box27686_3_gram378_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram378_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram378_left

def box27686_3_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram378_left 0 0 1 7 (-62544355963931) false).map Grid.toRows)
def box27686_3_gram379_left : Option (Grid 12) := box27686_3_gram379_leftRows.map Grid.ofRows
theorem box27686_3_gram379_left_eq : splitChild? row27686Orientation.signs box27686_3_gram378_left 0 0 1 7 (-62544355963931) false = box27686_3_gram379_left := by decide +kernel

def box27686_3_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram378_left 0 0 1 7 (-62544355963931) true).map Grid.toRows)
def box27686_3_gram379_right : Option (Grid 12) := box27686_3_gram379_rightRows.map Grid.ofRows
theorem box27686_3_gram379_right_eq : splitChild? row27686Orientation.signs box27686_3_gram378_left 0 0 1 7 (-62544355963931) true = box27686_3_gram379_right := by decide +kernel

def box27686_3_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram379_right.bind (run row27686Orientation.signs 3 0x213070327031))).map Grid.toRows)
def box27686_3_gram407_run0 : Option (Grid 12) := box27686_3_gram407_run0Rows.map Grid.ofRows
theorem box27686_3_gram407_run0_eq : (box27686_3_gram379_right.bind (run row27686Orientation.signs 3 0x213070327031)) = box27686_3_gram407_run0 := by decide +kernel

theorem box27686_3_gram407_run : box27686_3_gram379_right.bind (run row27686Orientation.signs 3 0x213070327031) = box27686_3_gram407_run0 :=
  box27686_3_gram407_run0_eq

def box27686_3_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram407_run0 0 0 1 10 (62544355963930) false).map Grid.toRows)
def box27686_3_gram407_left : Option (Grid 12) := box27686_3_gram407_leftRows.map Grid.ofRows
theorem box27686_3_gram407_left_eq : splitChild? row27686Orientation.signs box27686_3_gram407_run0 0 0 1 10 (62544355963930) false = box27686_3_gram407_left := by decide +kernel

def box27686_3_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram407_run0 0 0 1 10 (62544355963930) true).map Grid.toRows)
def box27686_3_gram407_right : Option (Grid 12) := box27686_3_gram407_rightRows.map Grid.ofRows
theorem box27686_3_gram407_right_eq : splitChild? row27686Orientation.signs box27686_3_gram407_run0 0 0 1 10 (62544355963930) true = box27686_3_gram407_right := by decide +kernel

theorem box27686_3_gram432_run : box27686_3_gram378_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram378_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram378_right

def box27686_3_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram378_right 0 0 1 7 (-62544355963931) false).map Grid.toRows)
def box27686_3_gram432_left : Option (Grid 12) := box27686_3_gram432_leftRows.map Grid.ofRows
theorem box27686_3_gram432_left_eq : splitChild? row27686Orientation.signs box27686_3_gram378_right 0 0 1 7 (-62544355963931) false = box27686_3_gram432_left := by decide +kernel

def box27686_3_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram378_right 0 0 1 7 (-62544355963931) true).map Grid.toRows)
def box27686_3_gram432_right : Option (Grid 12) := box27686_3_gram432_rightRows.map Grid.ofRows
theorem box27686_3_gram432_right_eq : splitChild? row27686Orientation.signs box27686_3_gram378_right 0 0 1 7 (-62544355963931) true = box27686_3_gram432_right := by decide +kernel

theorem box27686_3_gram462_run : box27686_3_gram432_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram432_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram432_right

def box27686_3_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram432_right 0 0 1 10 (62544355963930) false).map Grid.toRows)
def box27686_3_gram462_left : Option (Grid 12) := box27686_3_gram462_leftRows.map Grid.ofRows
theorem box27686_3_gram462_left_eq : splitChild? row27686Orientation.signs box27686_3_gram432_right 0 0 1 10 (62544355963930) false = box27686_3_gram462_left := by decide +kernel

def box27686_3_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram432_right 0 0 1 10 (62544355963930) true).map Grid.toRows)
def box27686_3_gram462_right : Option (Grid 12) := box27686_3_gram462_rightRows.map Grid.ofRows
theorem box27686_3_gram462_right_eq : splitChild? row27686Orientation.signs box27686_3_gram432_right 0 0 1 10 (62544355963930) true = box27686_3_gram462_right := by decide +kernel

def box27686_3_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram462_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_3_gram463_run0 : Option (Grid 12) := box27686_3_gram463_run0Rows.map Grid.ofRows
theorem box27686_3_gram463_run0_eq : (box27686_3_gram462_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_3_gram463_run0 := by decide +kernel

theorem box27686_3_gram463_run : box27686_3_gram462_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_3_gram463_run0 :=
  box27686_3_gram463_run0_eq

def box27686_3_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram463_run0 0 0 3 7 (83357684625590) false).map Grid.toRows)
def box27686_3_gram463_left : Option (Grid 12) := box27686_3_gram463_leftRows.map Grid.ofRows
theorem box27686_3_gram463_left_eq : splitChild? row27686Orientation.signs box27686_3_gram463_run0 0 0 3 7 (83357684625590) false = box27686_3_gram463_left := by decide +kernel

def box27686_3_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram463_run0 0 0 3 7 (83357684625590) true).map Grid.toRows)
def box27686_3_gram463_right : Option (Grid 12) := box27686_3_gram463_rightRows.map Grid.ofRows
theorem box27686_3_gram463_right_eq : splitChild? row27686Orientation.signs box27686_3_gram463_run0 0 0 3 7 (83357684625590) true = box27686_3_gram463_right := by decide +kernel

theorem box27686_3_gram496_run : box27686_3_gram462_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram462_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram462_right

def box27686_3_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram462_right 0 0 3 7 (83357684625590) false).map Grid.toRows)
def box27686_3_gram496_left : Option (Grid 12) := box27686_3_gram496_leftRows.map Grid.ofRows
theorem box27686_3_gram496_left_eq : splitChild? row27686Orientation.signs box27686_3_gram462_right 0 0 3 7 (83357684625590) false = box27686_3_gram496_left := by decide +kernel

def box27686_3_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram462_right 0 0 3 7 (83357684625590) true).map Grid.toRows)
def box27686_3_gram496_right : Option (Grid 12) := box27686_3_gram496_rightRows.map Grid.ofRows
theorem box27686_3_gram496_right_eq : splitChild? row27686Orientation.signs box27686_3_gram462_right 0 0 3 7 (83357684625590) true = box27686_3_gram496_right := by decide +kernel

theorem box27686_3_gram516_run : box27686_3_gram496_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram496_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram496_right

def box27686_3_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram496_right 0 0 1 7 (-38880622799190) false).map Grid.toRows)
def box27686_3_gram516_left : Option (Grid 12) := box27686_3_gram516_leftRows.map Grid.ofRows
theorem box27686_3_gram516_left_eq : splitChild? row27686Orientation.signs box27686_3_gram496_right 0 0 1 7 (-38880622799190) false = box27686_3_gram516_left := by decide +kernel

def box27686_3_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram496_right 0 0 1 7 (-38880622799190) true).map Grid.toRows)
def box27686_3_gram516_right : Option (Grid 12) := box27686_3_gram516_rightRows.map Grid.ofRows
theorem box27686_3_gram516_right_eq : splitChild? row27686Orientation.signs box27686_3_gram496_right 0 0 1 7 (-38880622799190) true = box27686_3_gram516_right := by decide +kernel

theorem box27686_3_gram522_run : box27686_3_gram516_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram516_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram516_right

def box27686_3_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram516_right 0 0 1 10 (86208089128671) false).map Grid.toRows)
def box27686_3_gram522_left : Option (Grid 12) := box27686_3_gram522_leftRows.map Grid.ofRows
theorem box27686_3_gram522_left_eq : splitChild? row27686Orientation.signs box27686_3_gram516_right 0 0 1 10 (86208089128671) false = box27686_3_gram522_left := by decide +kernel

def box27686_3_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram516_right 0 0 1 10 (86208089128671) true).map Grid.toRows)
def box27686_3_gram522_right : Option (Grid 12) := box27686_3_gram522_rightRows.map Grid.ofRows
theorem box27686_3_gram522_right_eq : splitChild? row27686Orientation.signs box27686_3_gram516_right 0 0 1 10 (86208089128671) true = box27686_3_gram522_right := by decide +kernel

theorem box27686_3_gram557_run : box27686_3_gram377_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram377_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram377_right

def box27686_3_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram377_right 0 0 3 7 (59123870560233) false).map Grid.toRows)
def box27686_3_gram557_left : Option (Grid 12) := box27686_3_gram557_leftRows.map Grid.ofRows
theorem box27686_3_gram557_left_eq : splitChild? row27686Orientation.signs box27686_3_gram377_right 0 0 3 7 (59123870560233) false = box27686_3_gram557_left := by decide +kernel

def box27686_3_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram377_right 0 0 3 7 (59123870560233) true).map Grid.toRows)
def box27686_3_gram557_right : Option (Grid 12) := box27686_3_gram557_rightRows.map Grid.ofRows
theorem box27686_3_gram557_right_eq : splitChild? row27686Orientation.signs box27686_3_gram377_right 0 0 3 7 (59123870560233) true = box27686_3_gram557_right := by decide +kernel

theorem box27686_3_gram558_run : box27686_3_gram557_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram557_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram557_left

def box27686_3_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram557_left 0 0 1 7 (-62544355963931) false).map Grid.toRows)
def box27686_3_gram558_left : Option (Grid 12) := box27686_3_gram558_leftRows.map Grid.ofRows
theorem box27686_3_gram558_left_eq : splitChild? row27686Orientation.signs box27686_3_gram557_left 0 0 1 7 (-62544355963931) false = box27686_3_gram558_left := by decide +kernel

def box27686_3_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram557_left 0 0 1 7 (-62544355963931) true).map Grid.toRows)
def box27686_3_gram558_right : Option (Grid 12) := box27686_3_gram558_rightRows.map Grid.ofRows
theorem box27686_3_gram558_right_eq : splitChild? row27686Orientation.signs box27686_3_gram557_left 0 0 1 7 (-62544355963931) true = box27686_3_gram558_right := by decide +kernel

theorem box27686_3_gram559_run : box27686_3_gram558_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram558_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram558_left

def box27686_3_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram558_left 0 0 1 10 (157199288622896) false).map Grid.toRows)
def box27686_3_gram559_left : Option (Grid 12) := box27686_3_gram559_leftRows.map Grid.ofRows
theorem box27686_3_gram559_left_eq : splitChild? row27686Orientation.signs box27686_3_gram558_left 0 0 1 10 (157199288622896) false = box27686_3_gram559_left := by decide +kernel

def box27686_3_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram558_left 0 0 1 10 (157199288622896) true).map Grid.toRows)
def box27686_3_gram559_right : Option (Grid 12) := box27686_3_gram559_rightRows.map Grid.ofRows
theorem box27686_3_gram559_right_eq : splitChild? row27686Orientation.signs box27686_3_gram558_left 0 0 1 10 (157199288622896) true = box27686_3_gram559_right := by decide +kernel

def box27686_3_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram559_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_3_gram560_run0 : Option (Grid 12) := box27686_3_gram560_run0Rows.map Grid.ofRows
theorem box27686_3_gram560_run0_eq : (box27686_3_gram559_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_3_gram560_run0 := by decide +kernel

theorem box27686_3_gram560_run : box27686_3_gram559_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_3_gram560_run0 :=
  box27686_3_gram560_run0_eq

def box27686_3_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram560_run0 0 0 3 7 (34890056494875) false).map Grid.toRows)
def box27686_3_gram560_left : Option (Grid 12) := box27686_3_gram560_leftRows.map Grid.ofRows
theorem box27686_3_gram560_left_eq : splitChild? row27686Orientation.signs box27686_3_gram560_run0 0 0 3 7 (34890056494875) false = box27686_3_gram560_left := by decide +kernel

def box27686_3_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram560_run0 0 0 3 7 (34890056494875) true).map Grid.toRows)
def box27686_3_gram560_right : Option (Grid 12) := box27686_3_gram560_rightRows.map Grid.ofRows
theorem box27686_3_gram560_right_eq : splitChild? row27686Orientation.signs box27686_3_gram560_run0 0 0 3 7 (34890056494875) true = box27686_3_gram560_right := by decide +kernel

def box27686_3_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram560_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_3_gram561_run0 : Option (Grid 12) := box27686_3_gram561_run0Rows.map Grid.ofRows
theorem box27686_3_gram561_run0_eq : (box27686_3_gram560_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_3_gram561_run0 := by decide +kernel

theorem box27686_3_gram561_run : box27686_3_gram560_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_3_gram561_run0 :=
  box27686_3_gram561_run0_eq

def box27686_3_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram561_run0 0 0 1 7 (-86208089128673) false).map Grid.toRows)
def box27686_3_gram561_left : Option (Grid 12) := box27686_3_gram561_leftRows.map Grid.ofRows
theorem box27686_3_gram561_left_eq : splitChild? row27686Orientation.signs box27686_3_gram561_run0 0 0 1 7 (-86208089128673) false = box27686_3_gram561_left := by decide +kernel

def box27686_3_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram561_run0 0 0 1 7 (-86208089128673) true).map Grid.toRows)
def box27686_3_gram561_right : Option (Grid 12) := box27686_3_gram561_rightRows.map Grid.ofRows
theorem box27686_3_gram561_right_eq : splitChild? row27686Orientation.signs box27686_3_gram561_run0 0 0 1 7 (-86208089128673) true = box27686_3_gram561_right := by decide +kernel

def box27686_3_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram559_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
def box27686_3_gram619_run0 : Option (Grid 12) := box27686_3_gram619_run0Rows.map Grid.ofRows
theorem box27686_3_gram619_run0_eq : (box27686_3_gram559_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_3_gram619_run0 := by decide +kernel

theorem box27686_3_gram619_run : box27686_3_gram559_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_3_gram619_run0 :=
  box27686_3_gram619_run0_eq

def box27686_3_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram619_run0 0 0 3 7 (34890056494875) false).map Grid.toRows)
def box27686_3_gram619_left : Option (Grid 12) := box27686_3_gram619_leftRows.map Grid.ofRows
theorem box27686_3_gram619_left_eq : splitChild? row27686Orientation.signs box27686_3_gram619_run0 0 0 3 7 (34890056494875) false = box27686_3_gram619_left := by decide +kernel

def box27686_3_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram619_run0 0 0 3 7 (34890056494875) true).map Grid.toRows)
def box27686_3_gram619_right : Option (Grid 12) := box27686_3_gram619_rightRows.map Grid.ofRows
theorem box27686_3_gram619_right_eq : splitChild? row27686Orientation.signs box27686_3_gram619_run0 0 0 3 7 (34890056494875) true = box27686_3_gram619_right := by decide +kernel

def box27686_3_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram558_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_3_gram654_run0 : Option (Grid 12) := box27686_3_gram654_run0Rows.map Grid.ofRows
theorem box27686_3_gram654_run0_eq : (box27686_3_gram558_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_3_gram654_run0 := by decide +kernel

theorem box27686_3_gram654_run : box27686_3_gram558_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_3_gram654_run0 :=
  box27686_3_gram654_run0_eq

def box27686_3_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram654_run0 0 0 1 10 (157199288622896) false).map Grid.toRows)
def box27686_3_gram654_left : Option (Grid 12) := box27686_3_gram654_leftRows.map Grid.ofRows
theorem box27686_3_gram654_left_eq : splitChild? row27686Orientation.signs box27686_3_gram654_run0 0 0 1 10 (157199288622896) false = box27686_3_gram654_left := by decide +kernel

def box27686_3_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram654_run0 0 0 1 10 (157199288622896) true).map Grid.toRows)
def box27686_3_gram654_right : Option (Grid 12) := box27686_3_gram654_rightRows.map Grid.ofRows
theorem box27686_3_gram654_right_eq : splitChild? row27686Orientation.signs box27686_3_gram654_run0 0 0 1 10 (157199288622896) true = box27686_3_gram654_right := by decide +kernel

theorem box27686_3_gram655_run : box27686_3_gram654_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram654_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram654_left

def box27686_3_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram654_left 0 0 3 7 (34890056494875) false).map Grid.toRows)
def box27686_3_gram655_left : Option (Grid 12) := box27686_3_gram655_leftRows.map Grid.ofRows
theorem box27686_3_gram655_left_eq : splitChild? row27686Orientation.signs box27686_3_gram654_left 0 0 3 7 (34890056494875) false = box27686_3_gram655_left := by decide +kernel

def box27686_3_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram654_left 0 0 3 7 (34890056494875) true).map Grid.toRows)
def box27686_3_gram655_right : Option (Grid 12) := box27686_3_gram655_rightRows.map Grid.ofRows
theorem box27686_3_gram655_right_eq : splitChild? row27686Orientation.signs box27686_3_gram654_left 0 0 3 7 (34890056494875) true = box27686_3_gram655_right := by decide +kernel

def box27686_3_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram655_right.bind (run row27686Orientation.signs 5 0x21732130321021733270))).map Grid.toRows)
def box27686_3_gram667_run0 : Option (Grid 12) := box27686_3_gram667_run0Rows.map Grid.ofRows
theorem box27686_3_gram667_run0_eq : (box27686_3_gram655_right.bind (run row27686Orientation.signs 5 0x21732130321021733270)) = box27686_3_gram667_run0 := by decide +kernel

theorem box27686_3_gram667_run : box27686_3_gram655_right.bind (run row27686Orientation.signs 5 0x21732130321021733270) = box27686_3_gram667_run0 :=
  box27686_3_gram667_run0_eq

def box27686_3_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram667_run0 0 0 1 7 (-38880622799190) false).map Grid.toRows)
def box27686_3_gram667_left : Option (Grid 12) := box27686_3_gram667_leftRows.map Grid.ofRows
theorem box27686_3_gram667_left_eq : splitChild? row27686Orientation.signs box27686_3_gram667_run0 0 0 1 7 (-38880622799190) false = box27686_3_gram667_left := by decide +kernel

def box27686_3_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram667_run0 0 0 1 7 (-38880622799190) true).map Grid.toRows)
def box27686_3_gram667_right : Option (Grid 12) := box27686_3_gram667_rightRows.map Grid.ofRows
theorem box27686_3_gram667_right_eq : splitChild? row27686Orientation.signs box27686_3_gram667_run0 0 0 1 7 (-38880622799190) true = box27686_3_gram667_right := by decide +kernel

theorem box27686_3_gram705_run : box27686_3_gram557_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram557_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram557_right

def box27686_3_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram557_right 0 0 1 7 (-62544355963931) false).map Grid.toRows)
def box27686_3_gram705_left : Option (Grid 12) := box27686_3_gram705_leftRows.map Grid.ofRows
theorem box27686_3_gram705_left_eq : splitChild? row27686Orientation.signs box27686_3_gram557_right 0 0 1 7 (-62544355963931) false = box27686_3_gram705_left := by decide +kernel

def box27686_3_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram557_right 0 0 1 7 (-62544355963931) true).map Grid.toRows)
def box27686_3_gram705_right : Option (Grid 12) := box27686_3_gram705_rightRows.map Grid.ofRows
theorem box27686_3_gram705_right_eq : splitChild? row27686Orientation.signs box27686_3_gram557_right 0 0 1 7 (-62544355963931) true = box27686_3_gram705_right := by decide +kernel

theorem box27686_3_gram706_run : box27686_3_gram705_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram705_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram705_left

def box27686_3_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram705_left 0 0 1 10 (157199288622896) false).map Grid.toRows)
def box27686_3_gram706_left : Option (Grid 12) := box27686_3_gram706_leftRows.map Grid.ofRows
theorem box27686_3_gram706_left_eq : splitChild? row27686Orientation.signs box27686_3_gram705_left 0 0 1 10 (157199288622896) false = box27686_3_gram706_left := by decide +kernel

def box27686_3_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram705_left 0 0 1 10 (157199288622896) true).map Grid.toRows)
def box27686_3_gram706_right : Option (Grid 12) := box27686_3_gram706_rightRows.map Grid.ofRows
theorem box27686_3_gram706_right_eq : splitChild? row27686Orientation.signs box27686_3_gram705_left 0 0 1 10 (157199288622896) true = box27686_3_gram706_right := by decide +kernel

def box27686_3_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram706_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_3_gram707_run0 : Option (Grid 12) := box27686_3_gram707_run0Rows.map Grid.ofRows
theorem box27686_3_gram707_run0_eq : (box27686_3_gram706_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_3_gram707_run0 := by decide +kernel

theorem box27686_3_gram707_run : box27686_3_gram706_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_3_gram707_run0 :=
  box27686_3_gram707_run0_eq

def box27686_3_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram707_run0 0 0 3 7 (83357684625590) false).map Grid.toRows)
def box27686_3_gram707_left : Option (Grid 12) := box27686_3_gram707_leftRows.map Grid.ofRows
theorem box27686_3_gram707_left_eq : splitChild? row27686Orientation.signs box27686_3_gram707_run0 0 0 3 7 (83357684625590) false = box27686_3_gram707_left := by decide +kernel

def box27686_3_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram707_run0 0 0 3 7 (83357684625590) true).map Grid.toRows)
def box27686_3_gram707_right : Option (Grid 12) := box27686_3_gram707_rightRows.map Grid.ofRows
theorem box27686_3_gram707_right_eq : splitChild? row27686Orientation.signs box27686_3_gram707_run0 0 0 3 7 (83357684625590) true = box27686_3_gram707_right := by decide +kernel

theorem box27686_3_gram763_run : box27686_3_gram705_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram705_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram705_right

def box27686_3_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram705_right 0 0 1 10 (157199288622896) false).map Grid.toRows)
def box27686_3_gram763_left : Option (Grid 12) := box27686_3_gram763_leftRows.map Grid.ofRows
theorem box27686_3_gram763_left_eq : splitChild? row27686Orientation.signs box27686_3_gram705_right 0 0 1 10 (157199288622896) false = box27686_3_gram763_left := by decide +kernel

def box27686_3_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram705_right 0 0 1 10 (157199288622896) true).map Grid.toRows)
def box27686_3_gram763_right : Option (Grid 12) := box27686_3_gram763_rightRows.map Grid.ofRows
theorem box27686_3_gram763_right_eq : splitChild? row27686Orientation.signs box27686_3_gram705_right 0 0 1 10 (157199288622896) true = box27686_3_gram763_right := by decide +kernel

def box27686_3_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram763_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
def box27686_3_gram764_run0 : Option (Grid 12) := box27686_3_gram764_run0Rows.map Grid.ofRows
theorem box27686_3_gram764_run0_eq : (box27686_3_gram763_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_3_gram764_run0 := by decide +kernel

theorem box27686_3_gram764_run : box27686_3_gram763_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_3_gram764_run0 :=
  box27686_3_gram764_run0_eq

def box27686_3_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram764_run0 0 0 3 7 (83357684625590) false).map Grid.toRows)
def box27686_3_gram764_left : Option (Grid 12) := box27686_3_gram764_leftRows.map Grid.ofRows
theorem box27686_3_gram764_left_eq : splitChild? row27686Orientation.signs box27686_3_gram764_run0 0 0 3 7 (83357684625590) false = box27686_3_gram764_left := by decide +kernel

def box27686_3_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram764_run0 0 0 3 7 (83357684625590) true).map Grid.toRows)
def box27686_3_gram764_right : Option (Grid 12) := box27686_3_gram764_rightRows.map Grid.ofRows
theorem box27686_3_gram764_right_eq : splitChild? row27686Orientation.signs box27686_3_gram764_run0 0 0 3 7 (83357684625590) true = box27686_3_gram764_right := by decide +kernel

theorem box27686_3_gram765_run : box27686_3_gram764_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram764_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram764_left

def box27686_3_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram764_left 0 0 1 7 (-38880622799190) false).map Grid.toRows)
def box27686_3_gram765_left : Option (Grid 12) := box27686_3_gram765_leftRows.map Grid.ofRows
theorem box27686_3_gram765_left_eq : splitChild? row27686Orientation.signs box27686_3_gram764_left 0 0 1 7 (-38880622799190) false = box27686_3_gram765_left := by decide +kernel

def box27686_3_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram764_left 0 0 1 7 (-38880622799190) true).map Grid.toRows)
def box27686_3_gram765_right : Option (Grid 12) := box27686_3_gram765_rightRows.map Grid.ofRows
theorem box27686_3_gram765_right_eq : splitChild? row27686Orientation.signs box27686_3_gram764_left 0 0 1 7 (-38880622799190) true = box27686_3_gram765_right := by decide +kernel

def box27686_3_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram765_left.bind (run row27686Orientation.signs 3 0x954154719173))).map Grid.toRows)
def box27686_3_gram766_run0 : Option (Grid 12) := box27686_3_gram766_run0Rows.map Grid.ofRows
theorem box27686_3_gram766_run0_eq : (box27686_3_gram765_left.bind (run row27686Orientation.signs 3 0x954154719173)) = box27686_3_gram766_run0 := by decide +kernel

theorem box27686_3_gram766_run : box27686_3_gram765_left.bind (run row27686Orientation.signs 3 0x954154719173) = box27686_3_gram766_run0 :=
  box27686_3_gram766_run0_eq

def box27686_3_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram766_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
def box27686_3_gram766_left : Option (Grid 12) := box27686_3_gram766_leftRows.map Grid.ofRows
theorem box27686_3_gram766_left_eq : splitChild? row27686Orientation.signs box27686_3_gram766_run0 0 0 1 10 (133535555458154) false = box27686_3_gram766_left := by decide +kernel

def box27686_3_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram766_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
def box27686_3_gram766_right : Option (Grid 12) := box27686_3_gram766_rightRows.map Grid.ofRows
theorem box27686_3_gram766_right_eq : splitChild? row27686Orientation.signs box27686_3_gram766_run0 0 0 1 10 (133535555458154) true = box27686_3_gram766_right := by decide +kernel

theorem box27686_3_gram798_run : box27686_3_gram764_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram764_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram764_right

def box27686_3_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram764_right 0 0 1 7 (-38880622799190) false).map Grid.toRows)
def box27686_3_gram798_left : Option (Grid 12) := box27686_3_gram798_leftRows.map Grid.ofRows
theorem box27686_3_gram798_left_eq : splitChild? row27686Orientation.signs box27686_3_gram764_right 0 0 1 7 (-38880622799190) false = box27686_3_gram798_left := by decide +kernel

def box27686_3_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram764_right 0 0 1 7 (-38880622799190) true).map Grid.toRows)
def box27686_3_gram798_right : Option (Grid 12) := box27686_3_gram798_rightRows.map Grid.ofRows
theorem box27686_3_gram798_right_eq : splitChild? row27686Orientation.signs box27686_3_gram764_right 0 0 1 7 (-38880622799190) true = box27686_3_gram798_right := by decide +kernel

theorem box27686_3_gram840_run : box27686_3_gram294_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram294_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram294_right

def box27686_3_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram294_right 0 0 1 10 (109871822293413) false).map Grid.toRows)
def box27686_3_gram840_left : Option (Grid 12) := box27686_3_gram840_leftRows.map Grid.ofRows
theorem box27686_3_gram840_left_eq : splitChild? row27686Orientation.signs box27686_3_gram294_right 0 0 1 10 (109871822293413) false = box27686_3_gram840_left := by decide +kernel

def box27686_3_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram294_right 0 0 1 10 (109871822293413) true).map Grid.toRows)
def box27686_3_gram840_right : Option (Grid 12) := box27686_3_gram840_rightRows.map Grid.ofRows
theorem box27686_3_gram840_right_eq : splitChild? row27686Orientation.signs box27686_3_gram294_right 0 0 1 10 (109871822293413) true = box27686_3_gram840_right := by decide +kernel

theorem box27686_3_gram841_run : box27686_3_gram840_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram840_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram840_left

def box27686_3_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram840_left 0 0 1 7 (-90045034628119) false).map Grid.toRows)
def box27686_3_gram841_left : Option (Grid 12) := box27686_3_gram841_leftRows.map Grid.ofRows
theorem box27686_3_gram841_left_eq : splitChild? row27686Orientation.signs box27686_3_gram840_left 0 0 1 7 (-90045034628119) false = box27686_3_gram841_left := by decide +kernel

def box27686_3_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram840_left 0 0 1 7 (-90045034628119) true).map Grid.toRows)
def box27686_3_gram841_right : Option (Grid 12) := box27686_3_gram841_rightRows.map Grid.ofRows
theorem box27686_3_gram841_right_eq : splitChild? row27686Orientation.signs box27686_3_gram840_left 0 0 1 7 (-90045034628119) true = box27686_3_gram841_right := by decide +kernel

theorem box27686_3_gram843_run : box27686_3_gram841_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram841_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram841_right

def box27686_3_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram841_right 0 0 3 7 (156059126821663) false).map Grid.toRows)
def box27686_3_gram843_left : Option (Grid 12) := box27686_3_gram843_leftRows.map Grid.ofRows
theorem box27686_3_gram843_left_eq : splitChild? row27686Orientation.signs box27686_3_gram841_right 0 0 3 7 (156059126821663) false = box27686_3_gram843_left := by decide +kernel

def box27686_3_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram841_right 0 0 3 7 (156059126821663) true).map Grid.toRows)
def box27686_3_gram843_right : Option (Grid 12) := box27686_3_gram843_rightRows.map Grid.ofRows
theorem box27686_3_gram843_right_eq : splitChild? row27686Orientation.signs box27686_3_gram841_right 0 0 3 7 (156059126821663) true = box27686_3_gram843_right := by decide +kernel

theorem box27686_3_gram844_run : box27686_3_gram843_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram843_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram843_left

def box27686_3_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram843_left 0 0 1 10 (62544355963930) false).map Grid.toRows)
def box27686_3_gram844_left : Option (Grid 12) := box27686_3_gram844_leftRows.map Grid.ofRows
theorem box27686_3_gram844_left_eq : splitChild? row27686Orientation.signs box27686_3_gram843_left 0 0 1 10 (62544355963930) false = box27686_3_gram844_left := by decide +kernel

def box27686_3_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram843_left 0 0 1 10 (62544355963930) true).map Grid.toRows)
def box27686_3_gram844_right : Option (Grid 12) := box27686_3_gram844_rightRows.map Grid.ofRows
theorem box27686_3_gram844_right_eq : splitChild? row27686Orientation.signs box27686_3_gram843_left 0 0 1 10 (62544355963930) true = box27686_3_gram844_right := by decide +kernel

theorem box27686_3_gram854_run : box27686_3_gram844_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram844_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram844_right

def box27686_3_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram844_right 0 0 1 7 (-52630962131284) false).map Grid.toRows)
def box27686_3_gram854_left : Option (Grid 12) := box27686_3_gram854_leftRows.map Grid.ofRows
theorem box27686_3_gram854_left_eq : splitChild? row27686Orientation.signs box27686_3_gram844_right 0 0 1 7 (-52630962131284) false = box27686_3_gram854_left := by decide +kernel

def box27686_3_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram844_right 0 0 1 7 (-52630962131284) true).map Grid.toRows)
def box27686_3_gram854_right : Option (Grid 12) := box27686_3_gram854_rightRows.map Grid.ofRows
theorem box27686_3_gram854_right_eq : splitChild? row27686Orientation.signs box27686_3_gram844_right 0 0 1 7 (-52630962131284) true = box27686_3_gram854_right := by decide +kernel

def box27686_3_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram854_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_3_gram860_run0 : Option (Grid 12) := box27686_3_gram860_run0Rows.map Grid.ofRows
theorem box27686_3_gram860_run0_eq : (box27686_3_gram854_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_3_gram860_run0 := by decide +kernel

theorem box27686_3_gram860_run : box27686_3_gram854_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_3_gram860_run0 :=
  box27686_3_gram860_run0_eq

def box27686_3_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram860_run0 0 0 3 7 (131825312756305) false).map Grid.toRows)
def box27686_3_gram860_left : Option (Grid 12) := box27686_3_gram860_leftRows.map Grid.ofRows
theorem box27686_3_gram860_left_eq : splitChild? row27686Orientation.signs box27686_3_gram860_run0 0 0 3 7 (131825312756305) false = box27686_3_gram860_left := by decide +kernel

def box27686_3_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram860_run0 0 0 3 7 (131825312756305) true).map Grid.toRows)
def box27686_3_gram860_right : Option (Grid 12) := box27686_3_gram860_rightRows.map Grid.ofRows
theorem box27686_3_gram860_right_eq : splitChild? row27686Orientation.signs box27686_3_gram860_run0 0 0 3 7 (131825312756305) true = box27686_3_gram860_right := by decide +kernel

theorem box27686_3_gram861_run : box27686_3_gram860_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram860_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram860_left

def box27686_3_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram860_left 0 0 1 10 (86208089128671) false).map Grid.toRows)
def box27686_3_gram861_left : Option (Grid 12) := box27686_3_gram861_leftRows.map Grid.ofRows
theorem box27686_3_gram861_left_eq : splitChild? row27686Orientation.signs box27686_3_gram860_left 0 0 1 10 (86208089128671) false = box27686_3_gram861_left := by decide +kernel

def box27686_3_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram860_left 0 0 1 10 (86208089128671) true).map Grid.toRows)
def box27686_3_gram861_right : Option (Grid 12) := box27686_3_gram861_rightRows.map Grid.ofRows
theorem box27686_3_gram861_right_eq : splitChild? row27686Orientation.signs box27686_3_gram860_left 0 0 1 10 (86208089128671) true = box27686_3_gram861_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
