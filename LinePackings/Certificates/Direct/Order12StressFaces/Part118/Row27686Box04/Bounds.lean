module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (204526754952379, 204711472905845)))).map Grid.toRows)
def box27686_4_start : Option (Grid 12) := box27686_4_startRows.map Grid.ofRows
theorem box27686_4_start_eq : (some (angleStart row27686Pattern row27686Cuts (204526754952379, 204711472905845))) = box27686_4_start := by decide +kernel

def box27686_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130))).map Grid.toRows)
def box27686_4_gram0_run0 : Option (Grid 12) := box27686_4_gram0_run0Rows.map Grid.ofRows
theorem box27686_4_gram0_run0_eq : (box27686_4_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130)) = box27686_4_gram0_run0 := by decide +kernel

theorem box27686_4_gram0_run : box27686_4_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130) = box27686_4_gram0_run0 :=
  box27686_4_gram0_run0_eq

def box27686_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram0_run0 0 0 3 7 (11055455437898) false).map Grid.toRows)
def box27686_4_gram0_left : Option (Grid 12) := box27686_4_gram0_leftRows.map Grid.ofRows
theorem box27686_4_gram0_left_eq : splitChild? row27686Orientation.signs box27686_4_gram0_run0 0 0 3 7 (11055455437898) false = box27686_4_gram0_left := by decide +kernel

def box27686_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram0_run0 0 0 3 7 (11055455437898) true).map Grid.toRows)
def box27686_4_gram0_right : Option (Grid 12) := box27686_4_gram0_rightRows.map Grid.ofRows
theorem box27686_4_gram0_right_eq : splitChild? row27686Orientation.signs box27686_4_gram0_run0 0 0 3 7 (11055455437898) true = box27686_4_gram0_right := by decide +kernel

theorem box27686_4_gram1_run : box27686_4_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram0_left

def box27686_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram0_left 0 0 3 7 (-85772553296075) false).map Grid.toRows)
def box27686_4_gram1_left : Option (Grid 12) := box27686_4_gram1_leftRows.map Grid.ofRows
theorem box27686_4_gram1_left_eq : splitChild? row27686Orientation.signs box27686_4_gram0_left 0 0 3 7 (-85772553296075) false = box27686_4_gram1_left := by decide +kernel

def box27686_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram0_left 0 0 3 7 (-85772553296075) true).map Grid.toRows)
def box27686_4_gram1_right : Option (Grid 12) := box27686_4_gram1_rightRows.map Grid.ofRows
theorem box27686_4_gram1_right_eq : splitChild? row27686Orientation.signs box27686_4_gram0_left 0 0 3 7 (-85772553296075) true = box27686_4_gram1_right := by decide +kernel

theorem box27686_4_gram19_run : box27686_4_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram1_right

def box27686_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram1_right 0 0 1 7 (-110232501414866) false).map Grid.toRows)
def box27686_4_gram19_left : Option (Grid 12) := box27686_4_gram19_leftRows.map Grid.ofRows
theorem box27686_4_gram19_left_eq : splitChild? row27686Orientation.signs box27686_4_gram1_right 0 0 1 7 (-110232501414866) false = box27686_4_gram19_left := by decide +kernel

def box27686_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram1_right 0 0 1 7 (-110232501414866) true).map Grid.toRows)
def box27686_4_gram19_right : Option (Grid 12) := box27686_4_gram19_rightRows.map Grid.ofRows
theorem box27686_4_gram19_right_eq : splitChild? row27686Orientation.signs box27686_4_gram1_right 0 0 1 7 (-110232501414866) true = box27686_4_gram19_right := by decide +kernel

def box27686_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram19_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_4_gram20_run0 : Option (Grid 12) := box27686_4_gram20_run0Rows.map Grid.ofRows
theorem box27686_4_gram20_run0_eq : (box27686_4_gram19_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_4_gram20_run0 := by decide +kernel

theorem box27686_4_gram20_run : box27686_4_gram19_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_4_gram20_run0 :=
  box27686_4_gram20_run0_eq

def box27686_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram20_run0 0 0 1 10 (110232501414865) false).map Grid.toRows)
def box27686_4_gram20_left : Option (Grid 12) := box27686_4_gram20_leftRows.map Grid.ofRows
theorem box27686_4_gram20_left_eq : splitChild? row27686Orientation.signs box27686_4_gram20_run0 0 0 1 10 (110232501414865) false = box27686_4_gram20_left := by decide +kernel

def box27686_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram20_run0 0 0 1 10 (110232501414865) true).map Grid.toRows)
def box27686_4_gram20_right : Option (Grid 12) := box27686_4_gram20_rightRows.map Grid.ofRows
theorem box27686_4_gram20_right_eq : splitChild? row27686Orientation.signs box27686_4_gram20_run0 0 0 1 10 (110232501414865) true = box27686_4_gram20_right := by decide +kernel

theorem box27686_4_gram80_run : box27686_4_gram20_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram20_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram20_right

def box27686_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram20_right 0 0 3 7 (-37358548929089) false).map Grid.toRows)
def box27686_4_gram80_left : Option (Grid 12) := box27686_4_gram80_leftRows.map Grid.ofRows
theorem box27686_4_gram80_left_eq : splitChild? row27686Orientation.signs box27686_4_gram20_right 0 0 3 7 (-37358548929089) false = box27686_4_gram80_left := by decide +kernel

def box27686_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram20_right 0 0 3 7 (-37358548929089) true).map Grid.toRows)
def box27686_4_gram80_right : Option (Grid 12) := box27686_4_gram80_rightRows.map Grid.ofRows
theorem box27686_4_gram80_right_eq : splitChild? row27686Orientation.signs box27686_4_gram20_right 0 0 3 7 (-37358548929089) true = box27686_4_gram80_right := by decide +kernel

theorem box27686_4_gram94_run : box27686_4_gram80_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram80_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram80_right

def box27686_4_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram80_right 0 0 1 10 (157471987160355) false).map Grid.toRows)
def box27686_4_gram94_left : Option (Grid 12) := box27686_4_gram94_leftRows.map Grid.ofRows
theorem box27686_4_gram94_left_eq : splitChild? row27686Orientation.signs box27686_4_gram80_right 0 0 1 10 (157471987160355) false = box27686_4_gram94_left := by decide +kernel

def box27686_4_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram80_right 0 0 1 10 (157471987160355) true).map Grid.toRows)
def box27686_4_gram94_right : Option (Grid 12) := box27686_4_gram94_rightRows.map Grid.ofRows
theorem box27686_4_gram94_right_eq : splitChild? row27686Orientation.signs box27686_4_gram80_right 0 0 1 10 (157471987160355) true = box27686_4_gram94_right := by decide +kernel

theorem box27686_4_gram161_run : box27686_4_gram19_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram19_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram19_right

def box27686_4_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram19_right 0 0 1 10 (110232501414865) false).map Grid.toRows)
def box27686_4_gram161_left : Option (Grid 12) := box27686_4_gram161_leftRows.map Grid.ofRows
theorem box27686_4_gram161_left_eq : splitChild? row27686Orientation.signs box27686_4_gram19_right 0 0 1 10 (110232501414865) false = box27686_4_gram161_left := by decide +kernel

def box27686_4_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram19_right 0 0 1 10 (110232501414865) true).map Grid.toRows)
def box27686_4_gram161_right : Option (Grid 12) := box27686_4_gram161_rightRows.map Grid.ofRows
theorem box27686_4_gram161_right_eq : splitChild? row27686Orientation.signs box27686_4_gram19_right 0 0 1 10 (110232501414865) true = box27686_4_gram161_right := by decide +kernel

theorem box27686_4_gram205_run : box27686_4_gram161_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram161_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram161_right

def box27686_4_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram161_right 0 0 3 7 (-37358548929089) false).map Grid.toRows)
def box27686_4_gram205_left : Option (Grid 12) := box27686_4_gram205_leftRows.map Grid.ofRows
theorem box27686_4_gram205_left_eq : splitChild? row27686Orientation.signs box27686_4_gram161_right 0 0 3 7 (-37358548929089) false = box27686_4_gram205_left := by decide +kernel

def box27686_4_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram161_right 0 0 3 7 (-37358548929089) true).map Grid.toRows)
def box27686_4_gram205_right : Option (Grid 12) := box27686_4_gram205_rightRows.map Grid.ofRows
theorem box27686_4_gram205_right_eq : splitChild? row27686Orientation.signs box27686_4_gram161_right 0 0 3 7 (-37358548929089) true = box27686_4_gram205_right := by decide +kernel

def box27686_4_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram205_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_4_gram211_run0 : Option (Grid 12) := box27686_4_gram211_run0Rows.map Grid.ofRows
theorem box27686_4_gram211_run0_eq : (box27686_4_gram205_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_4_gram211_run0 := by decide +kernel

theorem box27686_4_gram211_run : box27686_4_gram205_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_4_gram211_run0 :=
  box27686_4_gram211_run0_eq

def box27686_4_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram211_run0 0 0 1 7 (-62993015669376) false).map Grid.toRows)
def box27686_4_gram211_left : Option (Grid 12) := box27686_4_gram211_leftRows.map Grid.ofRows
theorem box27686_4_gram211_left_eq : splitChild? row27686Orientation.signs box27686_4_gram211_run0 0 0 1 7 (-62993015669376) false = box27686_4_gram211_left := by decide +kernel

def box27686_4_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram211_run0 0 0 1 7 (-62993015669376) true).map Grid.toRows)
def box27686_4_gram211_right : Option (Grid 12) := box27686_4_gram211_rightRows.map Grid.ofRows
theorem box27686_4_gram211_right_eq : splitChild? row27686Orientation.signs box27686_4_gram211_run0 0 0 1 7 (-62993015669376) true = box27686_4_gram211_right := by decide +kernel

theorem box27686_4_gram212_run : box27686_4_gram211_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram211_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram211_left

def box27686_4_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram211_left 0 0 1 10 (157471987160355) false).map Grid.toRows)
def box27686_4_gram212_left : Option (Grid 12) := box27686_4_gram212_leftRows.map Grid.ofRows
theorem box27686_4_gram212_left_eq : splitChild? row27686Orientation.signs box27686_4_gram211_left 0 0 1 10 (157471987160355) false = box27686_4_gram212_left := by decide +kernel

def box27686_4_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram211_left 0 0 1 10 (157471987160355) true).map Grid.toRows)
def box27686_4_gram212_right : Option (Grid 12) := box27686_4_gram212_rightRows.map Grid.ofRows
theorem box27686_4_gram212_right_eq : splitChild? row27686Orientation.signs box27686_4_gram211_left 0 0 1 10 (157471987160355) true = box27686_4_gram212_right := by decide +kernel

def box27686_4_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram212_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_4_gram213_run0 : Option (Grid 12) := box27686_4_gram213_run0Rows.map Grid.ofRows
theorem box27686_4_gram213_run0_eq : (box27686_4_gram212_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_4_gram213_run0 := by decide +kernel

theorem box27686_4_gram213_run : box27686_4_gram212_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_4_gram213_run0 :=
  box27686_4_gram213_run0_eq

def box27686_4_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram213_run0 0 0 3 7 (-13151546745596) false).map Grid.toRows)
def box27686_4_gram213_left : Option (Grid 12) := box27686_4_gram213_leftRows.map Grid.ofRows
theorem box27686_4_gram213_left_eq : splitChild? row27686Orientation.signs box27686_4_gram213_run0 0 0 3 7 (-13151546745596) false = box27686_4_gram213_left := by decide +kernel

def box27686_4_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram213_run0 0 0 3 7 (-13151546745596) true).map Grid.toRows)
def box27686_4_gram213_right : Option (Grid 12) := box27686_4_gram213_rightRows.map Grid.ofRows
theorem box27686_4_gram213_right_eq : splitChild? row27686Orientation.signs box27686_4_gram213_run0 0 0 3 7 (-13151546745596) true = box27686_4_gram213_right := by decide +kernel

theorem box27686_4_gram231_run : box27686_4_gram213_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram213_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram213_right

def box27686_4_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram213_right 0 0 1 7 (-86612758542121) false).map Grid.toRows)
def box27686_4_gram231_left : Option (Grid 12) := box27686_4_gram231_leftRows.map Grid.ofRows
theorem box27686_4_gram231_left_eq : splitChild? row27686Orientation.signs box27686_4_gram213_right 0 0 1 7 (-86612758542121) false = box27686_4_gram231_left := by decide +kernel

def box27686_4_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram213_right 0 0 1 7 (-86612758542121) true).map Grid.toRows)
def box27686_4_gram231_right : Option (Grid 12) := box27686_4_gram231_rightRows.map Grid.ofRows
theorem box27686_4_gram231_right_eq : splitChild? row27686Orientation.signs box27686_4_gram213_right 0 0 1 7 (-86612758542121) true = box27686_4_gram231_right := by decide +kernel

theorem box27686_4_gram292_run : box27686_4_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram0_right

def box27686_4_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram0_right 0 0 3 7 (107883464171871) false).map Grid.toRows)
def box27686_4_gram292_left : Option (Grid 12) := box27686_4_gram292_leftRows.map Grid.ofRows
theorem box27686_4_gram292_left_eq : splitChild? row27686Orientation.signs box27686_4_gram0_right 0 0 3 7 (107883464171871) false = box27686_4_gram292_left := by decide +kernel

def box27686_4_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram0_right 0 0 3 7 (107883464171871) true).map Grid.toRows)
def box27686_4_gram292_right : Option (Grid 12) := box27686_4_gram292_rightRows.map Grid.ofRows
theorem box27686_4_gram292_right_eq : splitChild? row27686Orientation.signs box27686_4_gram0_right 0 0 3 7 (107883464171871) true = box27686_4_gram292_right := by decide +kernel

theorem box27686_4_gram293_run : box27686_4_gram292_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram292_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram292_left

def box27686_4_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram292_left 0 0 1 7 (-110232501414866) false).map Grid.toRows)
def box27686_4_gram293_left : Option (Grid 12) := box27686_4_gram293_leftRows.map Grid.ofRows
theorem box27686_4_gram293_left_eq : splitChild? row27686Orientation.signs box27686_4_gram292_left 0 0 1 7 (-110232501414866) false = box27686_4_gram293_left := by decide +kernel

def box27686_4_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram292_left 0 0 1 7 (-110232501414866) true).map Grid.toRows)
def box27686_4_gram293_right : Option (Grid 12) := box27686_4_gram293_rightRows.map Grid.ofRows
theorem box27686_4_gram293_right_eq : splitChild? row27686Orientation.signs box27686_4_gram292_left 0 0 1 7 (-110232501414866) true = box27686_4_gram293_right := by decide +kernel

def box27686_4_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram293_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_4_gram294_run0 : Option (Grid 12) := box27686_4_gram294_run0Rows.map Grid.ofRows
theorem box27686_4_gram294_run0_eq : (box27686_4_gram293_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_4_gram294_run0 := by decide +kernel

theorem box27686_4_gram294_run : box27686_4_gram293_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_4_gram294_run0 :=
  box27686_4_gram294_run0_eq

def box27686_4_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram294_run0 0 0 1 10 (110232501414865) false).map Grid.toRows)
def box27686_4_gram294_left : Option (Grid 12) := box27686_4_gram294_leftRows.map Grid.ofRows
theorem box27686_4_gram294_left_eq : splitChild? row27686Orientation.signs box27686_4_gram294_run0 0 0 1 10 (110232501414865) false = box27686_4_gram294_left := by decide +kernel

def box27686_4_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram294_run0 0 0 1 10 (110232501414865) true).map Grid.toRows)
def box27686_4_gram294_right : Option (Grid 12) := box27686_4_gram294_rightRows.map Grid.ofRows
theorem box27686_4_gram294_right_eq : splitChild? row27686Orientation.signs box27686_4_gram294_run0 0 0 1 10 (110232501414865) true = box27686_4_gram294_right := by decide +kernel

theorem box27686_4_gram377_run : box27686_4_gram293_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram293_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram293_right

def box27686_4_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram293_right 0 0 1 10 (110232501414865) false).map Grid.toRows)
def box27686_4_gram377_left : Option (Grid 12) := box27686_4_gram377_leftRows.map Grid.ofRows
theorem box27686_4_gram377_left_eq : splitChild? row27686Orientation.signs box27686_4_gram293_right 0 0 1 10 (110232501414865) false = box27686_4_gram377_left := by decide +kernel

def box27686_4_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram293_right 0 0 1 10 (110232501414865) true).map Grid.toRows)
def box27686_4_gram377_right : Option (Grid 12) := box27686_4_gram377_rightRows.map Grid.ofRows
theorem box27686_4_gram377_right_eq : splitChild? row27686Orientation.signs box27686_4_gram293_right 0 0 1 10 (110232501414865) true = box27686_4_gram377_right := by decide +kernel

theorem box27686_4_gram378_run : box27686_4_gram377_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram377_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram377_left

def box27686_4_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram377_left 0 0 3 7 (59469459804884) false).map Grid.toRows)
def box27686_4_gram378_left : Option (Grid 12) := box27686_4_gram378_leftRows.map Grid.ofRows
theorem box27686_4_gram378_left_eq : splitChild? row27686Orientation.signs box27686_4_gram377_left 0 0 3 7 (59469459804884) false = box27686_4_gram378_left := by decide +kernel

def box27686_4_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram377_left 0 0 3 7 (59469459804884) true).map Grid.toRows)
def box27686_4_gram378_right : Option (Grid 12) := box27686_4_gram378_rightRows.map Grid.ofRows
theorem box27686_4_gram378_right_eq : splitChild? row27686Orientation.signs box27686_4_gram377_left 0 0 3 7 (59469459804884) true = box27686_4_gram378_right := by decide +kernel

theorem box27686_4_gram379_run : box27686_4_gram378_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram378_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram378_left

def box27686_4_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram378_left 0 0 1 7 (-62993015669376) false).map Grid.toRows)
def box27686_4_gram379_left : Option (Grid 12) := box27686_4_gram379_leftRows.map Grid.ofRows
theorem box27686_4_gram379_left_eq : splitChild? row27686Orientation.signs box27686_4_gram378_left 0 0 1 7 (-62993015669376) false = box27686_4_gram379_left := by decide +kernel

def box27686_4_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram378_left 0 0 1 7 (-62993015669376) true).map Grid.toRows)
def box27686_4_gram379_right : Option (Grid 12) := box27686_4_gram379_rightRows.map Grid.ofRows
theorem box27686_4_gram379_right_eq : splitChild? row27686Orientation.signs box27686_4_gram378_left 0 0 1 7 (-62993015669376) true = box27686_4_gram379_right := by decide +kernel

def box27686_4_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram379_right.bind (run row27686Orientation.signs 8 0x21307032327070323270703232707031))).map Grid.toRows)
def box27686_4_gram409_run0 : Option (Grid 12) := box27686_4_gram409_run0Rows.map Grid.ofRows
theorem box27686_4_gram409_run0_eq : (box27686_4_gram379_right.bind (run row27686Orientation.signs 8 0x21307032327070323270703232707031)) = box27686_4_gram409_run0 := by decide +kernel

theorem box27686_4_gram409_run : box27686_4_gram379_right.bind (run row27686Orientation.signs 8 0x21307032327070323270703232707031) = box27686_4_gram409_run0 :=
  box27686_4_gram409_run0_eq

def box27686_4_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram409_run0 0 0 1 10 (62993015669375) false).map Grid.toRows)
def box27686_4_gram409_left : Option (Grid 12) := box27686_4_gram409_leftRows.map Grid.ofRows
theorem box27686_4_gram409_left_eq : splitChild? row27686Orientation.signs box27686_4_gram409_run0 0 0 1 10 (62993015669375) false = box27686_4_gram409_left := by decide +kernel

def box27686_4_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram409_run0 0 0 1 10 (62993015669375) true).map Grid.toRows)
def box27686_4_gram409_right : Option (Grid 12) := box27686_4_gram409_rightRows.map Grid.ofRows
theorem box27686_4_gram409_right_eq : splitChild? row27686Orientation.signs box27686_4_gram409_run0 0 0 1 10 (62993015669375) true = box27686_4_gram409_right := by decide +kernel

theorem box27686_4_gram436_run : box27686_4_gram378_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram378_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram378_right

def box27686_4_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram378_right 0 0 1 7 (-62993015669376) false).map Grid.toRows)
def box27686_4_gram436_left : Option (Grid 12) := box27686_4_gram436_leftRows.map Grid.ofRows
theorem box27686_4_gram436_left_eq : splitChild? row27686Orientation.signs box27686_4_gram378_right 0 0 1 7 (-62993015669376) false = box27686_4_gram436_left := by decide +kernel

def box27686_4_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram378_right 0 0 1 7 (-62993015669376) true).map Grid.toRows)
def box27686_4_gram436_right : Option (Grid 12) := box27686_4_gram436_rightRows.map Grid.ofRows
theorem box27686_4_gram436_right_eq : splitChild? row27686Orientation.signs box27686_4_gram378_right 0 0 1 7 (-62993015669376) true = box27686_4_gram436_right := by decide +kernel

theorem box27686_4_gram468_run : box27686_4_gram436_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram436_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram436_right

def box27686_4_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram436_right 0 0 1 10 (62993015669375) false).map Grid.toRows)
def box27686_4_gram468_left : Option (Grid 12) := box27686_4_gram468_leftRows.map Grid.ofRows
theorem box27686_4_gram468_left_eq : splitChild? row27686Orientation.signs box27686_4_gram436_right 0 0 1 10 (62993015669375) false = box27686_4_gram468_left := by decide +kernel

def box27686_4_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram436_right 0 0 1 10 (62993015669375) true).map Grid.toRows)
def box27686_4_gram468_right : Option (Grid 12) := box27686_4_gram468_rightRows.map Grid.ofRows
theorem box27686_4_gram468_right_eq : splitChild? row27686Orientation.signs box27686_4_gram436_right 0 0 1 10 (62993015669375) true = box27686_4_gram468_right := by decide +kernel

def box27686_4_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram468_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_4_gram469_run0 : Option (Grid 12) := box27686_4_gram469_run0Rows.map Grid.ofRows
theorem box27686_4_gram469_run0_eq : (box27686_4_gram468_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_4_gram469_run0 := by decide +kernel

theorem box27686_4_gram469_run : box27686_4_gram468_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_4_gram469_run0 :=
  box27686_4_gram469_run0_eq

def box27686_4_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram469_run0 0 0 3 7 (83676461988377) false).map Grid.toRows)
def box27686_4_gram469_left : Option (Grid 12) := box27686_4_gram469_leftRows.map Grid.ofRows
theorem box27686_4_gram469_left_eq : splitChild? row27686Orientation.signs box27686_4_gram469_run0 0 0 3 7 (83676461988377) false = box27686_4_gram469_left := by decide +kernel

def box27686_4_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram469_run0 0 0 3 7 (83676461988377) true).map Grid.toRows)
def box27686_4_gram469_right : Option (Grid 12) := box27686_4_gram469_rightRows.map Grid.ofRows
theorem box27686_4_gram469_right_eq : splitChild? row27686Orientation.signs box27686_4_gram469_run0 0 0 3 7 (83676461988377) true = box27686_4_gram469_right := by decide +kernel

theorem box27686_4_gram506_run : box27686_4_gram468_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram468_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram468_right

def box27686_4_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram468_right 0 0 3 7 (83676461988377) false).map Grid.toRows)
def box27686_4_gram506_left : Option (Grid 12) := box27686_4_gram506_leftRows.map Grid.ofRows
theorem box27686_4_gram506_left_eq : splitChild? row27686Orientation.signs box27686_4_gram468_right 0 0 3 7 (83676461988377) false = box27686_4_gram506_left := by decide +kernel

def box27686_4_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram468_right 0 0 3 7 (83676461988377) true).map Grid.toRows)
def box27686_4_gram506_right : Option (Grid 12) := box27686_4_gram506_rightRows.map Grid.ofRows
theorem box27686_4_gram506_right_eq : splitChild? row27686Orientation.signs box27686_4_gram468_right 0 0 3 7 (83676461988377) true = box27686_4_gram506_right := by decide +kernel

theorem box27686_4_gram526_run : box27686_4_gram506_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram506_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram506_right

def box27686_4_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram506_right 0 0 1 7 (-39373272796631) false).map Grid.toRows)
def box27686_4_gram526_left : Option (Grid 12) := box27686_4_gram526_leftRows.map Grid.ofRows
theorem box27686_4_gram526_left_eq : splitChild? row27686Orientation.signs box27686_4_gram506_right 0 0 1 7 (-39373272796631) false = box27686_4_gram526_left := by decide +kernel

def box27686_4_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram506_right 0 0 1 7 (-39373272796631) true).map Grid.toRows)
def box27686_4_gram526_right : Option (Grid 12) := box27686_4_gram526_rightRows.map Grid.ofRows
theorem box27686_4_gram526_right_eq : splitChild? row27686Orientation.signs box27686_4_gram506_right 0 0 1 7 (-39373272796631) true = box27686_4_gram526_right := by decide +kernel

theorem box27686_4_gram532_run : box27686_4_gram526_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram526_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram526_right

def box27686_4_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram526_right 0 0 1 10 (86612758542120) false).map Grid.toRows)
def box27686_4_gram532_left : Option (Grid 12) := box27686_4_gram532_leftRows.map Grid.ofRows
theorem box27686_4_gram532_left_eq : splitChild? row27686Orientation.signs box27686_4_gram526_right 0 0 1 10 (86612758542120) false = box27686_4_gram532_left := by decide +kernel

def box27686_4_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram526_right 0 0 1 10 (86612758542120) true).map Grid.toRows)
def box27686_4_gram532_right : Option (Grid 12) := box27686_4_gram532_rightRows.map Grid.ofRows
theorem box27686_4_gram532_right_eq : splitChild? row27686Orientation.signs box27686_4_gram526_right 0 0 1 10 (86612758542120) true = box27686_4_gram532_right := by decide +kernel

theorem box27686_4_gram567_run : box27686_4_gram377_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram377_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram377_right

def box27686_4_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram377_right 0 0 3 7 (59469459804884) false).map Grid.toRows)
def box27686_4_gram567_left : Option (Grid 12) := box27686_4_gram567_leftRows.map Grid.ofRows
theorem box27686_4_gram567_left_eq : splitChild? row27686Orientation.signs box27686_4_gram377_right 0 0 3 7 (59469459804884) false = box27686_4_gram567_left := by decide +kernel

def box27686_4_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram377_right 0 0 3 7 (59469459804884) true).map Grid.toRows)
def box27686_4_gram567_right : Option (Grid 12) := box27686_4_gram567_rightRows.map Grid.ofRows
theorem box27686_4_gram567_right_eq : splitChild? row27686Orientation.signs box27686_4_gram377_right 0 0 3 7 (59469459804884) true = box27686_4_gram567_right := by decide +kernel

theorem box27686_4_gram568_run : box27686_4_gram567_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram567_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram567_left

def box27686_4_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram567_left 0 0 1 7 (-62993015669376) false).map Grid.toRows)
def box27686_4_gram568_left : Option (Grid 12) := box27686_4_gram568_leftRows.map Grid.ofRows
theorem box27686_4_gram568_left_eq : splitChild? row27686Orientation.signs box27686_4_gram567_left 0 0 1 7 (-62993015669376) false = box27686_4_gram568_left := by decide +kernel

def box27686_4_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram567_left 0 0 1 7 (-62993015669376) true).map Grid.toRows)
def box27686_4_gram568_right : Option (Grid 12) := box27686_4_gram568_rightRows.map Grid.ofRows
theorem box27686_4_gram568_right_eq : splitChild? row27686Orientation.signs box27686_4_gram567_left 0 0 1 7 (-62993015669376) true = box27686_4_gram568_right := by decide +kernel

theorem box27686_4_gram569_run : box27686_4_gram568_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram568_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram568_left

def box27686_4_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram568_left 0 0 1 10 (157471987160355) false).map Grid.toRows)
def box27686_4_gram569_left : Option (Grid 12) := box27686_4_gram569_leftRows.map Grid.ofRows
theorem box27686_4_gram569_left_eq : splitChild? row27686Orientation.signs box27686_4_gram568_left 0 0 1 10 (157471987160355) false = box27686_4_gram569_left := by decide +kernel

def box27686_4_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram568_left 0 0 1 10 (157471987160355) true).map Grid.toRows)
def box27686_4_gram569_right : Option (Grid 12) := box27686_4_gram569_rightRows.map Grid.ofRows
theorem box27686_4_gram569_right_eq : splitChild? row27686Orientation.signs box27686_4_gram568_left 0 0 1 10 (157471987160355) true = box27686_4_gram569_right := by decide +kernel

def box27686_4_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram569_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_4_gram570_run0 : Option (Grid 12) := box27686_4_gram570_run0Rows.map Grid.ofRows
theorem box27686_4_gram570_run0_eq : (box27686_4_gram569_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_4_gram570_run0 := by decide +kernel

theorem box27686_4_gram570_run : box27686_4_gram569_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_4_gram570_run0 :=
  box27686_4_gram570_run0_eq

def box27686_4_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram570_run0 0 0 3 7 (35262457621391) false).map Grid.toRows)
def box27686_4_gram570_left : Option (Grid 12) := box27686_4_gram570_leftRows.map Grid.ofRows
theorem box27686_4_gram570_left_eq : splitChild? row27686Orientation.signs box27686_4_gram570_run0 0 0 3 7 (35262457621391) false = box27686_4_gram570_left := by decide +kernel

def box27686_4_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram570_run0 0 0 3 7 (35262457621391) true).map Grid.toRows)
def box27686_4_gram570_right : Option (Grid 12) := box27686_4_gram570_rightRows.map Grid.ofRows
theorem box27686_4_gram570_right_eq : splitChild? row27686Orientation.signs box27686_4_gram570_run0 0 0 3 7 (35262457621391) true = box27686_4_gram570_right := by decide +kernel

def box27686_4_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram570_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
def box27686_4_gram571_run0 : Option (Grid 12) := box27686_4_gram571_run0Rows.map Grid.ofRows
theorem box27686_4_gram571_run0_eq : (box27686_4_gram570_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_4_gram571_run0 := by decide +kernel

theorem box27686_4_gram571_run : box27686_4_gram570_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_4_gram571_run0 :=
  box27686_4_gram571_run0_eq

def box27686_4_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram571_run0 0 0 1 7 (-86612758542121) false).map Grid.toRows)
def box27686_4_gram571_left : Option (Grid 12) := box27686_4_gram571_leftRows.map Grid.ofRows
theorem box27686_4_gram571_left_eq : splitChild? row27686Orientation.signs box27686_4_gram571_run0 0 0 1 7 (-86612758542121) false = box27686_4_gram571_left := by decide +kernel

def box27686_4_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram571_run0 0 0 1 7 (-86612758542121) true).map Grid.toRows)
def box27686_4_gram571_right : Option (Grid 12) := box27686_4_gram571_rightRows.map Grid.ofRows
theorem box27686_4_gram571_right_eq : splitChild? row27686Orientation.signs box27686_4_gram571_run0 0 0 1 7 (-86612758542121) true = box27686_4_gram571_right := by decide +kernel

def box27686_4_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram569_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
def box27686_4_gram631_run0 : Option (Grid 12) := box27686_4_gram631_run0Rows.map Grid.ofRows
theorem box27686_4_gram631_run0_eq : (box27686_4_gram569_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_4_gram631_run0 := by decide +kernel

theorem box27686_4_gram631_run : box27686_4_gram569_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_4_gram631_run0 :=
  box27686_4_gram631_run0_eq

def box27686_4_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram631_run0 0 0 3 7 (35262457621391) false).map Grid.toRows)
def box27686_4_gram631_left : Option (Grid 12) := box27686_4_gram631_leftRows.map Grid.ofRows
theorem box27686_4_gram631_left_eq : splitChild? row27686Orientation.signs box27686_4_gram631_run0 0 0 3 7 (35262457621391) false = box27686_4_gram631_left := by decide +kernel

def box27686_4_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram631_run0 0 0 3 7 (35262457621391) true).map Grid.toRows)
def box27686_4_gram631_right : Option (Grid 12) := box27686_4_gram631_rightRows.map Grid.ofRows
theorem box27686_4_gram631_right_eq : splitChild? row27686Orientation.signs box27686_4_gram631_run0 0 0 3 7 (35262457621391) true = box27686_4_gram631_right := by decide +kernel

def box27686_4_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram568_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_4_gram666_run0 : Option (Grid 12) := box27686_4_gram666_run0Rows.map Grid.ofRows
theorem box27686_4_gram666_run0_eq : (box27686_4_gram568_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_4_gram666_run0 := by decide +kernel

theorem box27686_4_gram666_run : box27686_4_gram568_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_4_gram666_run0 :=
  box27686_4_gram666_run0_eq

def box27686_4_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram666_run0 0 0 1 10 (157471987160355) false).map Grid.toRows)
def box27686_4_gram666_left : Option (Grid 12) := box27686_4_gram666_leftRows.map Grid.ofRows
theorem box27686_4_gram666_left_eq : splitChild? row27686Orientation.signs box27686_4_gram666_run0 0 0 1 10 (157471987160355) false = box27686_4_gram666_left := by decide +kernel

def box27686_4_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram666_run0 0 0 1 10 (157471987160355) true).map Grid.toRows)
def box27686_4_gram666_right : Option (Grid 12) := box27686_4_gram666_rightRows.map Grid.ofRows
theorem box27686_4_gram666_right_eq : splitChild? row27686Orientation.signs box27686_4_gram666_run0 0 0 1 10 (157471987160355) true = box27686_4_gram666_right := by decide +kernel

theorem box27686_4_gram667_run : box27686_4_gram666_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram666_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram666_left

def box27686_4_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram666_left 0 0 3 7 (35262457621391) false).map Grid.toRows)
def box27686_4_gram667_left : Option (Grid 12) := box27686_4_gram667_leftRows.map Grid.ofRows
theorem box27686_4_gram667_left_eq : splitChild? row27686Orientation.signs box27686_4_gram666_left 0 0 3 7 (35262457621391) false = box27686_4_gram667_left := by decide +kernel

def box27686_4_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram666_left 0 0 3 7 (35262457621391) true).map Grid.toRows)
def box27686_4_gram667_right : Option (Grid 12) := box27686_4_gram667_rightRows.map Grid.ofRows
theorem box27686_4_gram667_right_eq : splitChild? row27686Orientation.signs box27686_4_gram666_left 0 0 3 7 (35262457621391) true = box27686_4_gram667_right := by decide +kernel

theorem box27686_4_gram715_run : box27686_4_gram567_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram567_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram567_right

def box27686_4_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram567_right 0 0 1 7 (-62993015669376) false).map Grid.toRows)
def box27686_4_gram715_left : Option (Grid 12) := box27686_4_gram715_leftRows.map Grid.ofRows
theorem box27686_4_gram715_left_eq : splitChild? row27686Orientation.signs box27686_4_gram567_right 0 0 1 7 (-62993015669376) false = box27686_4_gram715_left := by decide +kernel

def box27686_4_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram567_right 0 0 1 7 (-62993015669376) true).map Grid.toRows)
def box27686_4_gram715_right : Option (Grid 12) := box27686_4_gram715_rightRows.map Grid.ofRows
theorem box27686_4_gram715_right_eq : splitChild? row27686Orientation.signs box27686_4_gram567_right 0 0 1 7 (-62993015669376) true = box27686_4_gram715_right := by decide +kernel

theorem box27686_4_gram716_run : box27686_4_gram715_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram715_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram715_left

def box27686_4_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram715_left 0 0 1 10 (157471987160355) false).map Grid.toRows)
def box27686_4_gram716_left : Option (Grid 12) := box27686_4_gram716_leftRows.map Grid.ofRows
theorem box27686_4_gram716_left_eq : splitChild? row27686Orientation.signs box27686_4_gram715_left 0 0 1 10 (157471987160355) false = box27686_4_gram716_left := by decide +kernel

def box27686_4_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram715_left 0 0 1 10 (157471987160355) true).map Grid.toRows)
def box27686_4_gram716_right : Option (Grid 12) := box27686_4_gram716_rightRows.map Grid.ofRows
theorem box27686_4_gram716_right_eq : splitChild? row27686Orientation.signs box27686_4_gram715_left 0 0 1 10 (157471987160355) true = box27686_4_gram716_right := by decide +kernel

def box27686_4_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram716_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_4_gram717_run0 : Option (Grid 12) := box27686_4_gram717_run0Rows.map Grid.ofRows
theorem box27686_4_gram717_run0_eq : (box27686_4_gram716_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_4_gram717_run0 := by decide +kernel

theorem box27686_4_gram717_run : box27686_4_gram716_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_4_gram717_run0 :=
  box27686_4_gram717_run0_eq

def box27686_4_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram717_run0 0 0 3 7 (83676461988377) false).map Grid.toRows)
def box27686_4_gram717_left : Option (Grid 12) := box27686_4_gram717_leftRows.map Grid.ofRows
theorem box27686_4_gram717_left_eq : splitChild? row27686Orientation.signs box27686_4_gram717_run0 0 0 3 7 (83676461988377) false = box27686_4_gram717_left := by decide +kernel

def box27686_4_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram717_run0 0 0 3 7 (83676461988377) true).map Grid.toRows)
def box27686_4_gram717_right : Option (Grid 12) := box27686_4_gram717_rightRows.map Grid.ofRows
theorem box27686_4_gram717_right_eq : splitChild? row27686Orientation.signs box27686_4_gram717_run0 0 0 3 7 (83676461988377) true = box27686_4_gram717_right := by decide +kernel

theorem box27686_4_gram773_run : box27686_4_gram715_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram715_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram715_right

def box27686_4_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram715_right 0 0 1 10 (157471987160355) false).map Grid.toRows)
def box27686_4_gram773_left : Option (Grid 12) := box27686_4_gram773_leftRows.map Grid.ofRows
theorem box27686_4_gram773_left_eq : splitChild? row27686Orientation.signs box27686_4_gram715_right 0 0 1 10 (157471987160355) false = box27686_4_gram773_left := by decide +kernel

def box27686_4_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram715_right 0 0 1 10 (157471987160355) true).map Grid.toRows)
def box27686_4_gram773_right : Option (Grid 12) := box27686_4_gram773_rightRows.map Grid.ofRows
theorem box27686_4_gram773_right_eq : splitChild? row27686Orientation.signs box27686_4_gram715_right 0 0 1 10 (157471987160355) true = box27686_4_gram773_right := by decide +kernel

theorem box27686_4_gram774_run : box27686_4_gram773_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram773_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram773_left

def box27686_4_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram773_left 0 0 3 7 (83676461988377) false).map Grid.toRows)
def box27686_4_gram774_left : Option (Grid 12) := box27686_4_gram774_leftRows.map Grid.ofRows
theorem box27686_4_gram774_left_eq : splitChild? row27686Orientation.signs box27686_4_gram773_left 0 0 3 7 (83676461988377) false = box27686_4_gram774_left := by decide +kernel

def box27686_4_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram773_left 0 0 3 7 (83676461988377) true).map Grid.toRows)
def box27686_4_gram774_right : Option (Grid 12) := box27686_4_gram774_rightRows.map Grid.ofRows
theorem box27686_4_gram774_right_eq : splitChild? row27686Orientation.signs box27686_4_gram773_left 0 0 3 7 (83676461988377) true = box27686_4_gram774_right := by decide +kernel

theorem box27686_4_gram775_run : box27686_4_gram774_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram774_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram774_left

def box27686_4_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram774_left 0 0 1 7 (-39373272796631) false).map Grid.toRows)
def box27686_4_gram775_left : Option (Grid 12) := box27686_4_gram775_leftRows.map Grid.ofRows
theorem box27686_4_gram775_left_eq : splitChild? row27686Orientation.signs box27686_4_gram774_left 0 0 1 7 (-39373272796631) false = box27686_4_gram775_left := by decide +kernel

def box27686_4_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram774_left 0 0 1 7 (-39373272796631) true).map Grid.toRows)
def box27686_4_gram775_right : Option (Grid 12) := box27686_4_gram775_rightRows.map Grid.ofRows
theorem box27686_4_gram775_right_eq : splitChild? row27686Orientation.signs box27686_4_gram774_left 0 0 1 7 (-39373272796631) true = box27686_4_gram775_right := by decide +kernel

theorem box27686_4_gram810_run : box27686_4_gram774_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram774_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram774_right

def box27686_4_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram774_right 0 0 1 7 (-39373272796631) false).map Grid.toRows)
def box27686_4_gram810_left : Option (Grid 12) := box27686_4_gram810_leftRows.map Grid.ofRows
theorem box27686_4_gram810_left_eq : splitChild? row27686Orientation.signs box27686_4_gram774_right 0 0 1 7 (-39373272796631) false = box27686_4_gram810_left := by decide +kernel

def box27686_4_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram774_right 0 0 1 7 (-39373272796631) true).map Grid.toRows)
def box27686_4_gram810_right : Option (Grid 12) := box27686_4_gram810_rightRows.map Grid.ofRows
theorem box27686_4_gram810_right_eq : splitChild? row27686Orientation.signs box27686_4_gram774_right 0 0 1 7 (-39373272796631) true = box27686_4_gram810_right := by decide +kernel

theorem box27686_4_gram850_run : box27686_4_gram292_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram292_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram292_right

def box27686_4_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram292_right 0 0 1 10 (110232501414865) false).map Grid.toRows)
def box27686_4_gram850_left : Option (Grid 12) := box27686_4_gram850_leftRows.map Grid.ofRows
theorem box27686_4_gram850_left_eq : splitChild? row27686Orientation.signs box27686_4_gram292_right 0 0 1 10 (110232501414865) false = box27686_4_gram850_left := by decide +kernel

def box27686_4_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram292_right 0 0 1 10 (110232501414865) true).map Grid.toRows)
def box27686_4_gram850_right : Option (Grid 12) := box27686_4_gram850_rightRows.map Grid.ofRows
theorem box27686_4_gram850_right_eq : splitChild? row27686Orientation.signs box27686_4_gram292_right 0 0 1 10 (110232501414865) true = box27686_4_gram850_right := by decide +kernel

theorem box27686_4_gram851_run : box27686_4_gram850_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram850_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram850_left

def box27686_4_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram850_left 0 0 1 7 (-89687122861637) false).map Grid.toRows)
def box27686_4_gram851_left : Option (Grid 12) := box27686_4_gram851_leftRows.map Grid.ofRows
theorem box27686_4_gram851_left_eq : splitChild? row27686Orientation.signs box27686_4_gram850_left 0 0 1 7 (-89687122861637) false = box27686_4_gram851_left := by decide +kernel

def box27686_4_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram850_left 0 0 1 7 (-89687122861637) true).map Grid.toRows)
def box27686_4_gram851_right : Option (Grid 12) := box27686_4_gram851_rightRows.map Grid.ofRows
theorem box27686_4_gram851_right_eq : splitChild? row27686Orientation.signs box27686_4_gram850_left 0 0 1 7 (-89687122861637) true = box27686_4_gram851_right := by decide +kernel

theorem box27686_4_gram853_run : box27686_4_gram851_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram851_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram851_right

def box27686_4_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram851_right 0 0 3 7 (156297468538858) false).map Grid.toRows)
def box27686_4_gram853_left : Option (Grid 12) := box27686_4_gram853_leftRows.map Grid.ofRows
theorem box27686_4_gram853_left_eq : splitChild? row27686Orientation.signs box27686_4_gram851_right 0 0 3 7 (156297468538858) false = box27686_4_gram853_left := by decide +kernel

def box27686_4_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram851_right 0 0 3 7 (156297468538858) true).map Grid.toRows)
def box27686_4_gram853_right : Option (Grid 12) := box27686_4_gram853_rightRows.map Grid.ofRows
theorem box27686_4_gram853_right_eq : splitChild? row27686Orientation.signs box27686_4_gram851_right 0 0 3 7 (156297468538858) true = box27686_4_gram853_right := by decide +kernel

theorem box27686_4_gram854_run : box27686_4_gram853_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram853_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram853_left

def box27686_4_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram853_left 0 0 1 10 (62993015669375) false).map Grid.toRows)
def box27686_4_gram854_left : Option (Grid 12) := box27686_4_gram854_leftRows.map Grid.ofRows
theorem box27686_4_gram854_left_eq : splitChild? row27686Orientation.signs box27686_4_gram853_left 0 0 1 10 (62993015669375) false = box27686_4_gram854_left := by decide +kernel

def box27686_4_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram853_left 0 0 1 10 (62993015669375) true).map Grid.toRows)
def box27686_4_gram854_right : Option (Grid 12) := box27686_4_gram854_rightRows.map Grid.ofRows
theorem box27686_4_gram854_right_eq : splitChild? row27686Orientation.signs box27686_4_gram853_left 0 0 1 10 (62993015669375) true = box27686_4_gram854_right := by decide +kernel

theorem box27686_4_gram864_run : box27686_4_gram854_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram854_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram854_right

def box27686_4_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram854_right 0 0 1 7 (-52720326392762) false).map Grid.toRows)
def box27686_4_gram864_left : Option (Grid 12) := box27686_4_gram864_leftRows.map Grid.ofRows
theorem box27686_4_gram864_left_eq : splitChild? row27686Orientation.signs box27686_4_gram854_right 0 0 1 7 (-52720326392762) false = box27686_4_gram864_left := by decide +kernel

def box27686_4_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram854_right 0 0 1 7 (-52720326392762) true).map Grid.toRows)
def box27686_4_gram864_right : Option (Grid 12) := box27686_4_gram864_rightRows.map Grid.ofRows
theorem box27686_4_gram864_right_eq : splitChild? row27686Orientation.signs box27686_4_gram854_right 0 0 1 7 (-52720326392762) true = box27686_4_gram864_right := by decide +kernel

def box27686_4_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram864_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_4_gram870_run0 : Option (Grid 12) := box27686_4_gram870_run0Rows.map Grid.ofRows
theorem box27686_4_gram870_run0_eq : (box27686_4_gram864_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_4_gram870_run0 := by decide +kernel

theorem box27686_4_gram870_run : box27686_4_gram864_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_4_gram870_run0 :=
  box27686_4_gram870_run0_eq

def box27686_4_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram870_run0 0 0 3 7 (132090466355364) false).map Grid.toRows)
def box27686_4_gram870_left : Option (Grid 12) := box27686_4_gram870_leftRows.map Grid.ofRows
theorem box27686_4_gram870_left_eq : splitChild? row27686Orientation.signs box27686_4_gram870_run0 0 0 3 7 (132090466355364) false = box27686_4_gram870_left := by decide +kernel

def box27686_4_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram870_run0 0 0 3 7 (132090466355364) true).map Grid.toRows)
def box27686_4_gram870_right : Option (Grid 12) := box27686_4_gram870_rightRows.map Grid.ofRows
theorem box27686_4_gram870_right_eq : splitChild? row27686Orientation.signs box27686_4_gram870_run0 0 0 3 7 (132090466355364) true = box27686_4_gram870_right := by decide +kernel

theorem box27686_4_gram871_run : box27686_4_gram870_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram870_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram870_left

def box27686_4_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram870_left 0 0 1 10 (86612758542120) false).map Grid.toRows)
def box27686_4_gram871_left : Option (Grid 12) := box27686_4_gram871_leftRows.map Grid.ofRows
theorem box27686_4_gram871_left_eq : splitChild? row27686Orientation.signs box27686_4_gram870_left 0 0 1 10 (86612758542120) false = box27686_4_gram871_left := by decide +kernel

def box27686_4_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram870_left 0 0 1 10 (86612758542120) true).map Grid.toRows)
def box27686_4_gram871_right : Option (Grid 12) := box27686_4_gram871_rightRows.map Grid.ofRows
theorem box27686_4_gram871_right_eq : splitChild? row27686Orientation.signs box27686_4_gram870_left 0 0 1 10 (86612758542120) true = box27686_4_gram871_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
