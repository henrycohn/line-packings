module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_17_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (206928088347442, 207112806300908)))).map Grid.toRows)
def box27686_17_start : Option (Grid 12) := box27686_17_startRows.map Grid.ofRows
theorem box27686_17_start_eq : (some (angleStart row27686Pattern row27686Cuts (206928088347442, 207112806300908))) = box27686_17_start := by decide +kernel

def box27686_17_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_start.bind (run row27686Orientation.signs 4 0x3210213043909140))).map Grid.toRows)
def box27686_17_gram0_run0 : Option (Grid 12) := box27686_17_gram0_run0Rows.map Grid.ofRows
theorem box27686_17_gram0_run0_eq : (box27686_17_start.bind (run row27686Orientation.signs 4 0x3210213043909140)) = box27686_17_gram0_run0 := by decide +kernel

theorem box27686_17_gram0_run : box27686_17_start.bind (run row27686Orientation.signs 4 0x3210213043909140) = box27686_17_gram0_run0 :=
  box27686_17_gram0_run0_eq

def box27686_17_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram0_run0 0 0 3 7 (16341697610649) false).map Grid.toRows)
def box27686_17_gram0_left : Option (Grid 12) := box27686_17_gram0_leftRows.map Grid.ofRows
theorem box27686_17_gram0_left_eq : splitChild? row27686Orientation.signs box27686_17_gram0_run0 0 0 3 7 (16341697610649) false = box27686_17_gram0_left := by decide +kernel

def box27686_17_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram0_run0 0 0 3 7 (16341697610649) true).map Grid.toRows)
def box27686_17_gram0_right : Option (Grid 12) := box27686_17_gram0_rightRows.map Grid.ofRows
theorem box27686_17_gram0_right_eq : splitChild? row27686Orientation.signs box27686_17_gram0_run0 0 0 3 7 (16341697610649) true = box27686_17_gram0_right := by decide +kernel

theorem box27686_17_gram1_run : box27686_17_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram0_left

def box27686_17_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram0_left 0 0 3 7 (-79043856734480) false).map Grid.toRows)
def box27686_17_gram1_left : Option (Grid 12) := box27686_17_gram1_leftRows.map Grid.ofRows
theorem box27686_17_gram1_left_eq : splitChild? row27686Orientation.signs box27686_17_gram0_left 0 0 3 7 (-79043856734480) false = box27686_17_gram1_left := by decide +kernel

def box27686_17_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram0_left 0 0 3 7 (-79043856734480) true).map Grid.toRows)
def box27686_17_gram1_right : Option (Grid 12) := box27686_17_gram1_rightRows.map Grid.ofRows
theorem box27686_17_gram1_right_eq : splitChild? row27686Orientation.signs box27686_17_gram0_left 0 0 3 7 (-79043856734480) true = box27686_17_gram1_right := by decide +kernel

theorem box27686_17_gram21_run : box27686_17_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1_right

def box27686_17_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1_right 0 0 1 7 (-114943392244299) false).map Grid.toRows)
def box27686_17_gram21_left : Option (Grid 12) := box27686_17_gram21_leftRows.map Grid.ofRows
theorem box27686_17_gram21_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1_right 0 0 1 7 (-114943392244299) false = box27686_17_gram21_left := by decide +kernel

def box27686_17_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1_right 0 0 1 7 (-114943392244299) true).map Grid.toRows)
def box27686_17_gram21_right : Option (Grid 12) := box27686_17_gram21_rightRows.map Grid.ofRows
theorem box27686_17_gram21_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1_right 0 0 1 7 (-114943392244299) true = box27686_17_gram21_right := by decide +kernel

def box27686_17_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_17_gram22_run0 : Option (Grid 12) := box27686_17_gram22_run0Rows.map Grid.ofRows
theorem box27686_17_gram22_run0_eq : (box27686_17_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_17_gram22_run0 := by decide +kernel

theorem box27686_17_gram22_run : box27686_17_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_17_gram22_run0 :=
  box27686_17_gram22_run0_eq

def box27686_17_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram22_run0 0 0 1 10 (114943392244299) false).map Grid.toRows)
def box27686_17_gram22_left : Option (Grid 12) := box27686_17_gram22_leftRows.map Grid.ofRows
theorem box27686_17_gram22_left_eq : splitChild? row27686Orientation.signs box27686_17_gram22_run0 0 0 1 10 (114943392244299) false = box27686_17_gram22_left := by decide +kernel

def box27686_17_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram22_run0 0 0 1 10 (114943392244299) true).map Grid.toRows)
def box27686_17_gram22_right : Option (Grid 12) := box27686_17_gram22_rightRows.map Grid.ofRows
theorem box27686_17_gram22_right_eq : splitChild? row27686Orientation.signs box27686_17_gram22_run0 0 0 1 10 (114943392244299) true = box27686_17_gram22_right := by decide +kernel

theorem box27686_17_gram100_run : box27686_17_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram22_right

def box27686_17_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram22_right 0 0 3 7 (-31351079561916) false).map Grid.toRows)
def box27686_17_gram100_left : Option (Grid 12) := box27686_17_gram100_leftRows.map Grid.ofRows
theorem box27686_17_gram100_left_eq : splitChild? row27686Orientation.signs box27686_17_gram22_right 0 0 3 7 (-31351079561916) false = box27686_17_gram100_left := by decide +kernel

def box27686_17_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram22_right 0 0 3 7 (-31351079561916) true).map Grid.toRows)
def box27686_17_gram100_right : Option (Grid 12) := box27686_17_gram100_rightRows.map Grid.ofRows
theorem box27686_17_gram100_right_eq : splitChild? row27686Orientation.signs box27686_17_gram22_right 0 0 3 7 (-31351079561916) true = box27686_17_gram100_right := by decide +kernel

theorem box27686_17_gram126_run : box27686_17_gram100_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram100_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram100_right

def box27686_17_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram100_right 0 0 1 7 (-161028099272604) false).map Grid.toRows)
def box27686_17_gram126_left : Option (Grid 12) := box27686_17_gram126_leftRows.map Grid.ofRows
theorem box27686_17_gram126_left_eq : splitChild? row27686Orientation.signs box27686_17_gram100_right 0 0 1 7 (-161028099272604) false = box27686_17_gram126_left := by decide +kernel

def box27686_17_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram100_right 0 0 1 7 (-161028099272604) true).map Grid.toRows)
def box27686_17_gram126_right : Option (Grid 12) := box27686_17_gram126_rightRows.map Grid.ofRows
theorem box27686_17_gram126_right_eq : splitChild? row27686Orientation.signs box27686_17_gram100_right 0 0 1 7 (-161028099272604) true = box27686_17_gram126_right := by decide +kernel

theorem box27686_17_gram136_run : box27686_17_gram126_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram126_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram126_right

def box27686_17_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram126_right 0 0 1 10 (161028099272603) false).map Grid.toRows)
def box27686_17_gram136_left : Option (Grid 12) := box27686_17_gram136_leftRows.map Grid.ofRows
theorem box27686_17_gram136_left_eq : splitChild? row27686Orientation.signs box27686_17_gram126_right 0 0 1 10 (161028099272603) false = box27686_17_gram136_left := by decide +kernel

def box27686_17_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram126_right 0 0 1 10 (161028099272603) true).map Grid.toRows)
def box27686_17_gram136_right : Option (Grid 12) := box27686_17_gram136_rightRows.map Grid.ofRows
theorem box27686_17_gram136_right_eq : splitChild? row27686Orientation.signs box27686_17_gram126_right 0 0 1 10 (161028099272603) true = box27686_17_gram136_right := by decide +kernel

def box27686_17_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram136_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
def box27686_17_gram137_run0 : Option (Grid 12) := box27686_17_gram137_run0Rows.map Grid.ofRows
theorem box27686_17_gram137_run0_eq : (box27686_17_gram136_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_17_gram137_run0 := by decide +kernel

theorem box27686_17_gram137_run : box27686_17_gram136_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_17_gram137_run0 :=
  box27686_17_gram137_run0_eq

def box27686_17_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram137_run0 0 0 3 7 (-7504690975634) false).map Grid.toRows)
def box27686_17_gram137_left : Option (Grid 12) := box27686_17_gram137_leftRows.map Grid.ofRows
theorem box27686_17_gram137_left_eq : splitChild? row27686Orientation.signs box27686_17_gram137_run0 0 0 3 7 (-7504690975634) false = box27686_17_gram137_left := by decide +kernel

def box27686_17_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram137_run0 0 0 3 7 (-7504690975634) true).map Grid.toRows)
def box27686_17_gram137_right : Option (Grid 12) := box27686_17_gram137_rightRows.map Grid.ofRows
theorem box27686_17_gram137_right_eq : splitChild? row27686Orientation.signs box27686_17_gram137_run0 0 0 3 7 (-7504690975634) true = box27686_17_gram137_right := by decide +kernel

theorem box27686_17_gram223_run : box27686_17_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram21_right

def box27686_17_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram21_right 0 0 1 10 (114943392244299) false).map Grid.toRows)
def box27686_17_gram223_left : Option (Grid 12) := box27686_17_gram223_leftRows.map Grid.ofRows
theorem box27686_17_gram223_left_eq : splitChild? row27686Orientation.signs box27686_17_gram21_right 0 0 1 10 (114943392244299) false = box27686_17_gram223_left := by decide +kernel

def box27686_17_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram21_right 0 0 1 10 (114943392244299) true).map Grid.toRows)
def box27686_17_gram223_right : Option (Grid 12) := box27686_17_gram223_rightRows.map Grid.ofRows
theorem box27686_17_gram223_right_eq : splitChild? row27686Orientation.signs box27686_17_gram21_right 0 0 1 10 (114943392244299) true = box27686_17_gram223_right := by decide +kernel

theorem box27686_17_gram224_run : box27686_17_gram223_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram223_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram223_left

def box27686_17_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram223_left 0 0 3 7 (-31351079561916) false).map Grid.toRows)
def box27686_17_gram224_left : Option (Grid 12) := box27686_17_gram224_leftRows.map Grid.ofRows
theorem box27686_17_gram224_left_eq : splitChild? row27686Orientation.signs box27686_17_gram223_left 0 0 3 7 (-31351079561916) false = box27686_17_gram224_left := by decide +kernel

def box27686_17_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram223_left 0 0 3 7 (-31351079561916) true).map Grid.toRows)
def box27686_17_gram224_right : Option (Grid 12) := box27686_17_gram224_rightRows.map Grid.ofRows
theorem box27686_17_gram224_right_eq : splitChild? row27686Orientation.signs box27686_17_gram223_left 0 0 3 7 (-31351079561916) true = box27686_17_gram224_right := by decide +kernel

def box27686_17_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram224_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_17_gram248_run0 : Option (Grid 12) := box27686_17_gram248_run0Rows.map Grid.ofRows
theorem box27686_17_gram248_run0_eq : (box27686_17_gram224_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_17_gram248_run0 := by decide +kernel

theorem box27686_17_gram248_run : box27686_17_gram224_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_17_gram248_run0 :=
  box27686_17_gram248_run0_eq

def box27686_17_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram248_run0 0 0 1 7 (-68858685215995) false).map Grid.toRows)
def box27686_17_gram248_left : Option (Grid 12) := box27686_17_gram248_leftRows.map Grid.ofRows
theorem box27686_17_gram248_left_eq : splitChild? row27686Orientation.signs box27686_17_gram248_run0 0 0 1 7 (-68858685215995) false = box27686_17_gram248_left := by decide +kernel

def box27686_17_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram248_run0 0 0 1 7 (-68858685215995) true).map Grid.toRows)
def box27686_17_gram248_right : Option (Grid 12) := box27686_17_gram248_rightRows.map Grid.ofRows
theorem box27686_17_gram248_right_eq : splitChild? row27686Orientation.signs box27686_17_gram248_run0 0 0 1 7 (-68858685215995) true = box27686_17_gram248_right := by decide +kernel

theorem box27686_17_gram249_run : box27686_17_gram248_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram248_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram248_left

def box27686_17_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram248_left 0 0 1 10 (68858685215994) false).map Grid.toRows)
def box27686_17_gram249_left : Option (Grid 12) := box27686_17_gram249_leftRows.map Grid.ofRows
theorem box27686_17_gram249_left_eq : splitChild? row27686Orientation.signs box27686_17_gram248_left 0 0 1 10 (68858685215994) false = box27686_17_gram249_left := by decide +kernel

def box27686_17_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram248_left 0 0 1 10 (68858685215994) true).map Grid.toRows)
def box27686_17_gram249_right : Option (Grid 12) := box27686_17_gram249_rightRows.map Grid.ofRows
theorem box27686_17_gram249_right_eq : splitChild? row27686Orientation.signs box27686_17_gram248_left 0 0 1 10 (68858685215994) true = box27686_17_gram249_right := by decide +kernel

def box27686_17_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram248_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_17_gram290_run0 : Option (Grid 12) := box27686_17_gram290_run0Rows.map Grid.ofRows
theorem box27686_17_gram290_run0_eq : (box27686_17_gram248_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_17_gram290_run0 := by decide +kernel

theorem box27686_17_gram290_run : box27686_17_gram248_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_17_gram290_run0 :=
  box27686_17_gram290_run0_eq

def box27686_17_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram290_run0 0 0 1 10 (68858685215994) false).map Grid.toRows)
def box27686_17_gram290_left : Option (Grid 12) := box27686_17_gram290_leftRows.map Grid.ofRows
theorem box27686_17_gram290_left_eq : splitChild? row27686Orientation.signs box27686_17_gram290_run0 0 0 1 10 (68858685215994) false = box27686_17_gram290_left := by decide +kernel

def box27686_17_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram290_run0 0 0 1 10 (68858685215994) true).map Grid.toRows)
def box27686_17_gram290_right : Option (Grid 12) := box27686_17_gram290_rightRows.map Grid.ofRows
theorem box27686_17_gram290_right_eq : splitChild? row27686Orientation.signs box27686_17_gram290_run0 0 0 1 10 (68858685215994) true = box27686_17_gram290_right := by decide +kernel

theorem box27686_17_gram315_run : box27686_17_gram223_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram223_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram223_right

def box27686_17_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram223_right 0 0 3 7 (-31351079561916) false).map Grid.toRows)
def box27686_17_gram315_left : Option (Grid 12) := box27686_17_gram315_leftRows.map Grid.ofRows
theorem box27686_17_gram315_left_eq : splitChild? row27686Orientation.signs box27686_17_gram223_right 0 0 3 7 (-31351079561916) false = box27686_17_gram315_left := by decide +kernel

def box27686_17_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram223_right 0 0 3 7 (-31351079561916) true).map Grid.toRows)
def box27686_17_gram315_right : Option (Grid 12) := box27686_17_gram315_rightRows.map Grid.ofRows
theorem box27686_17_gram315_right_eq : splitChild? row27686Orientation.signs box27686_17_gram223_right 0 0 3 7 (-31351079561916) true = box27686_17_gram315_right := by decide +kernel

def box27686_17_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram315_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_17_gram329_run0 : Option (Grid 12) := box27686_17_gram329_run0Rows.map Grid.ofRows
theorem box27686_17_gram329_run0_eq : (box27686_17_gram315_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_17_gram329_run0 := by decide +kernel

theorem box27686_17_gram329_run : box27686_17_gram315_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_17_gram329_run0 :=
  box27686_17_gram329_run0_eq

def box27686_17_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram329_run0 0 0 1 7 (-68858685215995) false).map Grid.toRows)
def box27686_17_gram329_left : Option (Grid 12) := box27686_17_gram329_leftRows.map Grid.ofRows
theorem box27686_17_gram329_left_eq : splitChild? row27686Orientation.signs box27686_17_gram329_run0 0 0 1 7 (-68858685215995) false = box27686_17_gram329_left := by decide +kernel

def box27686_17_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram329_run0 0 0 1 7 (-68858685215995) true).map Grid.toRows)
def box27686_17_gram329_right : Option (Grid 12) := box27686_17_gram329_rightRows.map Grid.ofRows
theorem box27686_17_gram329_right_eq : splitChild? row27686Orientation.signs box27686_17_gram329_run0 0 0 1 7 (-68858685215995) true = box27686_17_gram329_right := by decide +kernel

theorem box27686_17_gram330_run : box27686_17_gram329_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram329_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram329_left

def box27686_17_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram329_left 0 0 1 10 (161028099272603) false).map Grid.toRows)
def box27686_17_gram330_left : Option (Grid 12) := box27686_17_gram330_leftRows.map Grid.ofRows
theorem box27686_17_gram330_left_eq : splitChild? row27686Orientation.signs box27686_17_gram329_left 0 0 1 10 (161028099272603) false = box27686_17_gram330_left := by decide +kernel

def box27686_17_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram329_left 0 0 1 10 (161028099272603) true).map Grid.toRows)
def box27686_17_gram330_right : Option (Grid 12) := box27686_17_gram330_rightRows.map Grid.ofRows
theorem box27686_17_gram330_right_eq : splitChild? row27686Orientation.signs box27686_17_gram329_left 0 0 1 10 (161028099272603) true = box27686_17_gram330_right := by decide +kernel

def box27686_17_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram330_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_17_gram331_run0 : Option (Grid 12) := box27686_17_gram331_run0Rows.map Grid.ofRows
theorem box27686_17_gram331_run0_eq : (box27686_17_gram330_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_17_gram331_run0 := by decide +kernel

theorem box27686_17_gram331_run : box27686_17_gram330_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_17_gram331_run0 :=
  box27686_17_gram331_run0_eq

def box27686_17_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram331_run0 0 0 3 7 (-7504690975634) false).map Grid.toRows)
def box27686_17_gram331_left : Option (Grid 12) := box27686_17_gram331_leftRows.map Grid.ofRows
theorem box27686_17_gram331_left_eq : splitChild? row27686Orientation.signs box27686_17_gram331_run0 0 0 3 7 (-7504690975634) false = box27686_17_gram331_left := by decide +kernel

def box27686_17_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram331_run0 0 0 3 7 (-7504690975634) true).map Grid.toRows)
def box27686_17_gram331_right : Option (Grid 12) := box27686_17_gram331_rightRows.map Grid.ofRows
theorem box27686_17_gram331_right_eq : splitChild? row27686Orientation.signs box27686_17_gram331_run0 0 0 3 7 (-7504690975634) true = box27686_17_gram331_right := by decide +kernel

def box27686_17_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram331_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_17_gram332_run0 : Option (Grid 12) := box27686_17_gram332_run0Rows.map Grid.ofRows
theorem box27686_17_gram332_run0_eq : (box27686_17_gram331_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_17_gram332_run0 := by decide +kernel

theorem box27686_17_gram332_run : box27686_17_gram331_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_17_gram332_run0 :=
  box27686_17_gram332_run0_eq

def box27686_17_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram332_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
def box27686_17_gram332_left : Option (Grid 12) := box27686_17_gram332_leftRows.map Grid.ofRows
theorem box27686_17_gram332_left_eq : splitChild? row27686Orientation.signs box27686_17_gram332_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram332_left := by decide +kernel

def box27686_17_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram332_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
def box27686_17_gram332_right : Option (Grid 12) := box27686_17_gram332_rightRows.map Grid.ofRows
theorem box27686_17_gram332_right_eq : splitChild? row27686Orientation.signs box27686_17_gram332_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram332_right := by decide +kernel

def box27686_17_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram332_right.bind (run row27686Orientation.signs 9 0x923032704375a9749574a471547197317031))).map Grid.toRows)
def box27686_17_gram362_run0 : Option (Grid 12) := box27686_17_gram362_run0Rows.map Grid.ofRows
theorem box27686_17_gram362_run0_eq : (box27686_17_gram332_right.bind (run row27686Orientation.signs 9 0x923032704375a9749574a471547197317031)) = box27686_17_gram362_run0 := by decide +kernel

theorem box27686_17_gram362_run : box27686_17_gram332_right.bind (run row27686Orientation.signs 9 0x923032704375a9749574a471547197317031) = box27686_17_gram362_run0 :=
  box27686_17_gram362_run0_eq

def box27686_17_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram362_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram362_left : Option (Grid 12) := box27686_17_gram362_leftRows.map Grid.ofRows
theorem box27686_17_gram362_left_eq : splitChild? row27686Orientation.signs box27686_17_gram362_run0 0 0 1 10 (137985745758451) false = box27686_17_gram362_left := by decide +kernel

def box27686_17_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram362_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram362_right : Option (Grid 12) := box27686_17_gram362_rightRows.map Grid.ofRows
theorem box27686_17_gram362_right_eq : splitChild? row27686Orientation.signs box27686_17_gram362_run0 0 0 1 10 (137985745758451) true = box27686_17_gram362_right := by decide +kernel

theorem box27686_17_gram389_run : box27686_17_gram331_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram331_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram331_right

def box27686_17_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram331_right 0 0 1 7 (-91901038730147) false).map Grid.toRows)
def box27686_17_gram389_left : Option (Grid 12) := box27686_17_gram389_leftRows.map Grid.ofRows
theorem box27686_17_gram389_left_eq : splitChild? row27686Orientation.signs box27686_17_gram331_right 0 0 1 7 (-91901038730147) false = box27686_17_gram389_left := by decide +kernel

def box27686_17_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram331_right 0 0 1 7 (-91901038730147) true).map Grid.toRows)
def box27686_17_gram389_right : Option (Grid 12) := box27686_17_gram389_rightRows.map Grid.ofRows
theorem box27686_17_gram389_right_eq : splitChild? row27686Orientation.signs box27686_17_gram331_right 0 0 1 7 (-91901038730147) true = box27686_17_gram389_right := by decide +kernel

def box27686_17_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram389_left.bind (run row27686Orientation.signs 6 0x9230a94195414375a4715471))).map Grid.toRows)
def box27686_17_gram390_run0 : Option (Grid 12) := box27686_17_gram390_run0Rows.map Grid.ofRows
theorem box27686_17_gram390_run0_eq : (box27686_17_gram389_left.bind (run row27686Orientation.signs 6 0x9230a94195414375a4715471)) = box27686_17_gram390_run0 := by decide +kernel

theorem box27686_17_gram390_run : box27686_17_gram389_left.bind (run row27686Orientation.signs 6 0x9230a94195414375a4715471) = box27686_17_gram390_run0 :=
  box27686_17_gram390_run0_eq

def box27686_17_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram390_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram390_left : Option (Grid 12) := box27686_17_gram390_leftRows.map Grid.ofRows
theorem box27686_17_gram390_left_eq : splitChild? row27686Orientation.signs box27686_17_gram390_run0 0 0 1 10 (137985745758451) false = box27686_17_gram390_left := by decide +kernel

def box27686_17_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram390_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram390_right : Option (Grid 12) := box27686_17_gram390_rightRows.map Grid.ofRows
theorem box27686_17_gram390_right_eq : splitChild? row27686Orientation.signs box27686_17_gram390_run0 0 0 1 10 (137985745758451) true = box27686_17_gram390_right := by decide +kernel

def box27686_17_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram389_right.bind (run row27686Orientation.signs 5 0x923095414375a4715471))).map Grid.toRows)
def box27686_17_gram433_run0 : Option (Grid 12) := box27686_17_gram433_run0Rows.map Grid.ofRows
theorem box27686_17_gram433_run0_eq : (box27686_17_gram389_right.bind (run row27686Orientation.signs 5 0x923095414375a4715471)) = box27686_17_gram433_run0 := by decide +kernel

theorem box27686_17_gram433_run : box27686_17_gram389_right.bind (run row27686Orientation.signs 5 0x923095414375a4715471) = box27686_17_gram433_run0 :=
  box27686_17_gram433_run0_eq

def box27686_17_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram433_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram433_left : Option (Grid 12) := box27686_17_gram433_leftRows.map Grid.ofRows
theorem box27686_17_gram433_left_eq : splitChild? row27686Orientation.signs box27686_17_gram433_run0 0 0 1 10 (137985745758451) false = box27686_17_gram433_left := by decide +kernel

def box27686_17_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram433_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram433_right : Option (Grid 12) := box27686_17_gram433_rightRows.map Grid.ofRows
theorem box27686_17_gram433_right_eq : splitChild? row27686Orientation.signs box27686_17_gram433_run0 0 0 1 10 (137985745758451) true = box27686_17_gram433_right := by decide +kernel

def box27686_17_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram433_right.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
def box27686_17_gram453_run0 : Option (Grid 12) := box27686_17_gram453_run0Rows.map Grid.ofRows
theorem box27686_17_gram453_run0_eq : (box27686_17_gram433_right.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_17_gram453_run0 := by decide +kernel

theorem box27686_17_gram453_run : box27686_17_gram433_right.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_17_gram453_run0 :=
  box27686_17_gram453_run0_eq

def box27686_17_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram453_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
def box27686_17_gram453_left : Option (Grid 12) := box27686_17_gram453_leftRows.map Grid.ofRows
theorem box27686_17_gram453_left_eq : splitChild? row27686Orientation.signs box27686_17_gram453_run0 0 0 3 7 (4418503317507) false = box27686_17_gram453_left := by decide +kernel

def box27686_17_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram453_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
def box27686_17_gram453_right : Option (Grid 12) := box27686_17_gram453_rightRows.map Grid.ofRows
theorem box27686_17_gram453_right_eq : splitChild? row27686Orientation.signs box27686_17_gram453_run0 0 0 3 7 (4418503317507) true = box27686_17_gram453_right := by decide +kernel

def box27686_17_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram330_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
def box27686_17_gram474_run0 : Option (Grid 12) := box27686_17_gram474_run0Rows.map Grid.ofRows
theorem box27686_17_gram474_run0_eq : (box27686_17_gram330_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_17_gram474_run0 := by decide +kernel

theorem box27686_17_gram474_run : box27686_17_gram330_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_17_gram474_run0 :=
  box27686_17_gram474_run0_eq

def box27686_17_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram474_run0 0 0 3 7 (-7504690975634) false).map Grid.toRows)
def box27686_17_gram474_left : Option (Grid 12) := box27686_17_gram474_leftRows.map Grid.ofRows
theorem box27686_17_gram474_left_eq : splitChild? row27686Orientation.signs box27686_17_gram474_run0 0 0 3 7 (-7504690975634) false = box27686_17_gram474_left := by decide +kernel

def box27686_17_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram474_run0 0 0 3 7 (-7504690975634) true).map Grid.toRows)
def box27686_17_gram474_right : Option (Grid 12) := box27686_17_gram474_rightRows.map Grid.ofRows
theorem box27686_17_gram474_right_eq : splitChild? row27686Orientation.signs box27686_17_gram474_run0 0 0 3 7 (-7504690975634) true = box27686_17_gram474_right := by decide +kernel

def box27686_17_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram329_right.bind (run row27686Orientation.signs 10 0x21732130321021733210217321303270a1737031))).map Grid.toRows)
def box27686_17_gram499_run0 : Option (Grid 12) := box27686_17_gram499_run0Rows.map Grid.ofRows
theorem box27686_17_gram499_run0_eq : (box27686_17_gram329_right.bind (run row27686Orientation.signs 10 0x21732130321021733210217321303270a1737031)) = box27686_17_gram499_run0 := by decide +kernel

theorem box27686_17_gram499_run : box27686_17_gram329_right.bind (run row27686Orientation.signs 10 0x21732130321021733210217321303270a1737031) = box27686_17_gram499_run0 :=
  box27686_17_gram499_run0_eq

def box27686_17_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram499_run0 0 0 1 10 (146142249902940) false).map Grid.toRows)
def box27686_17_gram499_left : Option (Grid 12) := box27686_17_gram499_leftRows.map Grid.ofRows
theorem box27686_17_gram499_left_eq : splitChild? row27686Orientation.signs box27686_17_gram499_run0 0 0 1 10 (146142249902940) false = box27686_17_gram499_left := by decide +kernel

def box27686_17_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram499_run0 0 0 1 10 (146142249902940) true).map Grid.toRows)
def box27686_17_gram499_right : Option (Grid 12) := box27686_17_gram499_rightRows.map Grid.ofRows
theorem box27686_17_gram499_right_eq : splitChild? row27686Orientation.signs box27686_17_gram499_run0 0 0 1 10 (146142249902940) true = box27686_17_gram499_right := by decide +kernel

def box27686_17_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram499_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_17_gram500_run0 : Option (Grid 12) := box27686_17_gram500_run0Rows.map Grid.ofRows
theorem box27686_17_gram500_run0_eq : (box27686_17_gram499_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram500_run0 := by decide +kernel

theorem box27686_17_gram500_run : box27686_17_gram499_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram500_run0 :=
  box27686_17_gram500_run0_eq

def box27686_17_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram500_run0 0 0 3 7 (-7504690975634) false).map Grid.toRows)
def box27686_17_gram500_left : Option (Grid 12) := box27686_17_gram500_leftRows.map Grid.ofRows
theorem box27686_17_gram500_left_eq : splitChild? row27686Orientation.signs box27686_17_gram500_run0 0 0 3 7 (-7504690975634) false = box27686_17_gram500_left := by decide +kernel

def box27686_17_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram500_run0 0 0 3 7 (-7504690975634) true).map Grid.toRows)
def box27686_17_gram500_right : Option (Grid 12) := box27686_17_gram500_rightRows.map Grid.ofRows
theorem box27686_17_gram500_right_eq : splitChild? row27686Orientation.signs box27686_17_gram500_run0 0 0 3 7 (-7504690975634) true = box27686_17_gram500_right := by decide +kernel

theorem box27686_17_gram530_run : box27686_17_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram0_right

def box27686_17_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram0_right 0 0 3 7 (111727251955778) false).map Grid.toRows)
def box27686_17_gram530_left : Option (Grid 12) := box27686_17_gram530_leftRows.map Grid.ofRows
theorem box27686_17_gram530_left_eq : splitChild? row27686Orientation.signs box27686_17_gram0_right 0 0 3 7 (111727251955778) false = box27686_17_gram530_left := by decide +kernel

def box27686_17_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram0_right 0 0 3 7 (111727251955778) true).map Grid.toRows)
def box27686_17_gram530_right : Option (Grid 12) := box27686_17_gram530_rightRows.map Grid.ofRows
theorem box27686_17_gram530_right_eq : splitChild? row27686Orientation.signs box27686_17_gram0_right 0 0 3 7 (111727251955778) true = box27686_17_gram530_right := by decide +kernel

theorem box27686_17_gram531_run : box27686_17_gram530_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram530_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram530_left

def box27686_17_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram530_left 0 0 1 7 (-114943392244299) false).map Grid.toRows)
def box27686_17_gram531_left : Option (Grid 12) := box27686_17_gram531_leftRows.map Grid.ofRows
theorem box27686_17_gram531_left_eq : splitChild? row27686Orientation.signs box27686_17_gram530_left 0 0 1 7 (-114943392244299) false = box27686_17_gram531_left := by decide +kernel

def box27686_17_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram530_left 0 0 1 7 (-114943392244299) true).map Grid.toRows)
def box27686_17_gram531_right : Option (Grid 12) := box27686_17_gram531_rightRows.map Grid.ofRows
theorem box27686_17_gram531_right_eq : splitChild? row27686Orientation.signs box27686_17_gram530_left 0 0 1 7 (-114943392244299) true = box27686_17_gram531_right := by decide +kernel

def box27686_17_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram531_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
def box27686_17_gram532_run0 : Option (Grid 12) := box27686_17_gram532_run0Rows.map Grid.ofRows
theorem box27686_17_gram532_run0_eq : (box27686_17_gram531_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_17_gram532_run0 := by decide +kernel

theorem box27686_17_gram532_run : box27686_17_gram531_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_17_gram532_run0 :=
  box27686_17_gram532_run0_eq

def box27686_17_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram532_run0 0 0 1 10 (114943392244299) false).map Grid.toRows)
def box27686_17_gram532_left : Option (Grid 12) := box27686_17_gram532_leftRows.map Grid.ofRows
theorem box27686_17_gram532_left_eq : splitChild? row27686Orientation.signs box27686_17_gram532_run0 0 0 1 10 (114943392244299) false = box27686_17_gram532_left := by decide +kernel

def box27686_17_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram532_run0 0 0 1 10 (114943392244299) true).map Grid.toRows)
def box27686_17_gram532_right : Option (Grid 12) := box27686_17_gram532_rightRows.map Grid.ofRows
theorem box27686_17_gram532_right_eq : splitChild? row27686Orientation.signs box27686_17_gram532_run0 0 0 1 10 (114943392244299) true = box27686_17_gram532_right := by decide +kernel

theorem box27686_17_gram605_run : box27686_17_gram531_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram531_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram531_right

def box27686_17_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram531_right 0 0 1 10 (114943392244299) false).map Grid.toRows)
def box27686_17_gram605_left : Option (Grid 12) := box27686_17_gram605_leftRows.map Grid.ofRows
theorem box27686_17_gram605_left_eq : splitChild? row27686Orientation.signs box27686_17_gram531_right 0 0 1 10 (114943392244299) false = box27686_17_gram605_left := by decide +kernel

def box27686_17_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram531_right 0 0 1 10 (114943392244299) true).map Grid.toRows)
def box27686_17_gram605_right : Option (Grid 12) := box27686_17_gram605_rightRows.map Grid.ofRows
theorem box27686_17_gram605_right_eq : splitChild? row27686Orientation.signs box27686_17_gram531_right 0 0 1 10 (114943392244299) true = box27686_17_gram605_right := by decide +kernel

theorem box27686_17_gram606_run : box27686_17_gram605_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram605_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram605_left

def box27686_17_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram605_left 0 0 3 7 (64034474783213) false).map Grid.toRows)
def box27686_17_gram606_left : Option (Grid 12) := box27686_17_gram606_leftRows.map Grid.ofRows
theorem box27686_17_gram606_left_eq : splitChild? row27686Orientation.signs box27686_17_gram605_left 0 0 3 7 (64034474783213) false = box27686_17_gram606_left := by decide +kernel

def box27686_17_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram605_left 0 0 3 7 (64034474783213) true).map Grid.toRows)
def box27686_17_gram606_right : Option (Grid 12) := box27686_17_gram606_rightRows.map Grid.ofRows
theorem box27686_17_gram606_right_eq : splitChild? row27686Orientation.signs box27686_17_gram605_left 0 0 3 7 (64034474783213) true = box27686_17_gram606_right := by decide +kernel

theorem box27686_17_gram607_run : box27686_17_gram606_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram606_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram606_left

def box27686_17_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram606_left 0 0 1 7 (-68858685215995) false).map Grid.toRows)
def box27686_17_gram607_left : Option (Grid 12) := box27686_17_gram607_leftRows.map Grid.ofRows
theorem box27686_17_gram607_left_eq : splitChild? row27686Orientation.signs box27686_17_gram606_left 0 0 1 7 (-68858685215995) false = box27686_17_gram607_left := by decide +kernel

def box27686_17_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram606_left 0 0 1 7 (-68858685215995) true).map Grid.toRows)
def box27686_17_gram607_right : Option (Grid 12) := box27686_17_gram607_rightRows.map Grid.ofRows
theorem box27686_17_gram607_right_eq : splitChild? row27686Orientation.signs box27686_17_gram606_left 0 0 1 7 (-68858685215995) true = box27686_17_gram607_right := by decide +kernel

theorem box27686_17_gram657_run : box27686_17_gram607_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram607_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram607_right

def box27686_17_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram607_right 0 0 1 10 (68858685215994) false).map Grid.toRows)
def box27686_17_gram657_left : Option (Grid 12) := box27686_17_gram657_leftRows.map Grid.ofRows
theorem box27686_17_gram657_left_eq : splitChild? row27686Orientation.signs box27686_17_gram607_right 0 0 1 10 (68858685215994) false = box27686_17_gram657_left := by decide +kernel

def box27686_17_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram607_right 0 0 1 10 (68858685215994) true).map Grid.toRows)
def box27686_17_gram657_right : Option (Grid 12) := box27686_17_gram657_rightRows.map Grid.ofRows
theorem box27686_17_gram657_right_eq : splitChild? row27686Orientation.signs box27686_17_gram607_right 0 0 1 10 (68858685215994) true = box27686_17_gram657_right := by decide +kernel

theorem box27686_17_gram658_run : box27686_17_gram657_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram657_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram657_left

def box27686_17_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram657_left 0 0 3 7 (40188086196931) false).map Grid.toRows)
def box27686_17_gram658_left : Option (Grid 12) := box27686_17_gram658_leftRows.map Grid.ofRows
theorem box27686_17_gram658_left_eq : splitChild? row27686Orientation.signs box27686_17_gram657_left 0 0 3 7 (40188086196931) false = box27686_17_gram658_left := by decide +kernel

def box27686_17_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram657_left 0 0 3 7 (40188086196931) true).map Grid.toRows)
def box27686_17_gram658_right : Option (Grid 12) := box27686_17_gram658_rightRows.map Grid.ofRows
theorem box27686_17_gram658_right_eq : splitChild? row27686Orientation.signs box27686_17_gram657_left 0 0 3 7 (40188086196931) true = box27686_17_gram658_right := by decide +kernel

theorem box27686_17_gram681_run : box27686_17_gram657_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram657_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram657_right

def box27686_17_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram657_right 0 0 3 7 (40188086196931) false).map Grid.toRows)
def box27686_17_gram681_left : Option (Grid 12) := box27686_17_gram681_leftRows.map Grid.ofRows
theorem box27686_17_gram681_left_eq : splitChild? row27686Orientation.signs box27686_17_gram657_right 0 0 3 7 (40188086196931) false = box27686_17_gram681_left := by decide +kernel

def box27686_17_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram657_right 0 0 3 7 (40188086196931) true).map Grid.toRows)
def box27686_17_gram681_right : Option (Grid 12) := box27686_17_gram681_rightRows.map Grid.ofRows
theorem box27686_17_gram681_right_eq : splitChild? row27686Orientation.signs box27686_17_gram657_right 0 0 3 7 (40188086196931) true = box27686_17_gram681_right := by decide +kernel

def box27686_17_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram681_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031))).map Grid.toRows)
def box27686_17_gram682_run0 : Option (Grid 12) := box27686_17_gram682_run0Rows.map Grid.ofRows
theorem box27686_17_gram682_run0_eq : (box27686_17_gram681_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031)) = box27686_17_gram682_run0 := by decide +kernel

theorem box27686_17_gram682_run : box27686_17_gram681_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031) = box27686_17_gram682_run0 :=
  box27686_17_gram682_run0_eq

def box27686_17_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram682_run0 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram682_left : Option (Grid 12) := box27686_17_gram682_leftRows.map Grid.ofRows
theorem box27686_17_gram682_left_eq : splitChild? row27686Orientation.signs box27686_17_gram682_run0 0 0 1 7 (-45816331701843) false = box27686_17_gram682_left := by decide +kernel

def box27686_17_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram682_run0 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram682_right : Option (Grid 12) := box27686_17_gram682_rightRows.map Grid.ofRows
theorem box27686_17_gram682_right_eq : splitChild? row27686Orientation.signs box27686_17_gram682_run0 0 0 1 7 (-45816331701843) true = box27686_17_gram682_right := by decide +kernel

theorem box27686_17_gram705_run : box27686_17_gram681_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram681_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram681_right

def box27686_17_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram681_right 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram705_left : Option (Grid 12) := box27686_17_gram705_leftRows.map Grid.ofRows
theorem box27686_17_gram705_left_eq : splitChild? row27686Orientation.signs box27686_17_gram681_right 0 0 1 7 (-45816331701843) false = box27686_17_gram705_left := by decide +kernel

def box27686_17_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram681_right 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram705_right : Option (Grid 12) := box27686_17_gram705_rightRows.map Grid.ofRows
theorem box27686_17_gram705_right_eq : splitChild? row27686Orientation.signs box27686_17_gram681_right 0 0 1 7 (-45816331701843) true = box27686_17_gram705_right := by decide +kernel

theorem box27686_17_gram740_run : box27686_17_gram606_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram606_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram606_right

def box27686_17_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram606_right 0 0 1 7 (-68858685215995) false).map Grid.toRows)
def box27686_17_gram740_left : Option (Grid 12) := box27686_17_gram740_leftRows.map Grid.ofRows
theorem box27686_17_gram740_left_eq : splitChild? row27686Orientation.signs box27686_17_gram606_right 0 0 1 7 (-68858685215995) false = box27686_17_gram740_left := by decide +kernel

def box27686_17_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram606_right 0 0 1 7 (-68858685215995) true).map Grid.toRows)
def box27686_17_gram740_right : Option (Grid 12) := box27686_17_gram740_rightRows.map Grid.ofRows
theorem box27686_17_gram740_right_eq : splitChild? row27686Orientation.signs box27686_17_gram606_right 0 0 1 7 (-68858685215995) true = box27686_17_gram740_right := by decide +kernel

theorem box27686_17_gram794_run : box27686_17_gram740_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram740_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram740_right

def box27686_17_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram740_right 0 0 1 10 (68858685215994) false).map Grid.toRows)
def box27686_17_gram794_left : Option (Grid 12) := box27686_17_gram794_leftRows.map Grid.ofRows
theorem box27686_17_gram794_left_eq : splitChild? row27686Orientation.signs box27686_17_gram740_right 0 0 1 10 (68858685215994) false = box27686_17_gram794_left := by decide +kernel

def box27686_17_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram740_right 0 0 1 10 (68858685215994) true).map Grid.toRows)
def box27686_17_gram794_right : Option (Grid 12) := box27686_17_gram794_rightRows.map Grid.ofRows
theorem box27686_17_gram794_right_eq : splitChild? row27686Orientation.signs box27686_17_gram740_right 0 0 1 10 (68858685215994) true = box27686_17_gram794_right := by decide +kernel

theorem box27686_17_gram795_run : box27686_17_gram794_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram794_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram794_left

def box27686_17_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram794_left 0 0 3 7 (87880863369495) false).map Grid.toRows)
def box27686_17_gram795_left : Option (Grid 12) := box27686_17_gram795_leftRows.map Grid.ofRows
theorem box27686_17_gram795_left_eq : splitChild? row27686Orientation.signs box27686_17_gram794_left 0 0 3 7 (87880863369495) false = box27686_17_gram795_left := by decide +kernel

def box27686_17_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram794_left 0 0 3 7 (87880863369495) true).map Grid.toRows)
def box27686_17_gram795_right : Option (Grid 12) := box27686_17_gram795_rightRows.map Grid.ofRows
theorem box27686_17_gram795_right_eq : splitChild? row27686Orientation.signs box27686_17_gram794_left 0 0 3 7 (87880863369495) true = box27686_17_gram795_right := by decide +kernel

def box27686_17_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram795_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
def box27686_17_gram821_run0 : Option (Grid 12) := box27686_17_gram821_run0Rows.map Grid.ofRows
theorem box27686_17_gram821_run0_eq : (box27686_17_gram795_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_17_gram821_run0 := by decide +kernel

theorem box27686_17_gram821_run : box27686_17_gram795_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_17_gram821_run0 :=
  box27686_17_gram821_run0_eq

def box27686_17_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram821_run0 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram821_left : Option (Grid 12) := box27686_17_gram821_leftRows.map Grid.ofRows
theorem box27686_17_gram821_left_eq : splitChild? row27686Orientation.signs box27686_17_gram821_run0 0 0 1 7 (-45816331701843) false = box27686_17_gram821_left := by decide +kernel

def box27686_17_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram821_run0 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram821_right : Option (Grid 12) := box27686_17_gram821_rightRows.map Grid.ofRows
theorem box27686_17_gram821_right_eq : splitChild? row27686Orientation.signs box27686_17_gram821_run0 0 0 1 7 (-45816331701843) true = box27686_17_gram821_right := by decide +kernel

def box27686_17_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram821_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_17_gram823_run0 : Option (Grid 12) := box27686_17_gram823_run0Rows.map Grid.ofRows
theorem box27686_17_gram823_run0_eq : (box27686_17_gram821_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_17_gram823_run0 := by decide +kernel

theorem box27686_17_gram823_run : box27686_17_gram821_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_17_gram823_run0 :=
  box27686_17_gram823_run0_eq

def box27686_17_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram823_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
def box27686_17_gram823_left : Option (Grid 12) := box27686_17_gram823_leftRows.map Grid.ofRows
theorem box27686_17_gram823_left_eq : splitChild? row27686Orientation.signs box27686_17_gram823_run0 0 0 1 10 (45816331701842) false = box27686_17_gram823_left := by decide +kernel

def box27686_17_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram823_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
def box27686_17_gram823_right : Option (Grid 12) := box27686_17_gram823_rightRows.map Grid.ofRows
theorem box27686_17_gram823_right_eq : splitChild? row27686Orientation.signs box27686_17_gram823_run0 0 0 1 10 (45816331701842) true = box27686_17_gram823_right := by decide +kernel

theorem box27686_17_gram848_run : box27686_17_gram794_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram794_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram794_right

def box27686_17_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram794_right 0 0 3 7 (87880863369495) false).map Grid.toRows)
def box27686_17_gram848_left : Option (Grid 12) := box27686_17_gram848_leftRows.map Grid.ofRows
theorem box27686_17_gram848_left_eq : splitChild? row27686Orientation.signs box27686_17_gram794_right 0 0 3 7 (87880863369495) false = box27686_17_gram848_left := by decide +kernel

def box27686_17_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram794_right 0 0 3 7 (87880863369495) true).map Grid.toRows)
def box27686_17_gram848_right : Option (Grid 12) := box27686_17_gram848_rightRows.map Grid.ofRows
theorem box27686_17_gram848_right_eq : splitChild? row27686Orientation.signs box27686_17_gram794_right 0 0 3 7 (87880863369495) true = box27686_17_gram848_right := by decide +kernel

theorem box27686_17_gram849_run : box27686_17_gram848_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram848_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram848_left

def box27686_17_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram848_left 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram849_left : Option (Grid 12) := box27686_17_gram849_leftRows.map Grid.ofRows
theorem box27686_17_gram849_left_eq : splitChild? row27686Orientation.signs box27686_17_gram848_left 0 0 1 7 (-45816331701843) false = box27686_17_gram849_left := by decide +kernel

def box27686_17_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram848_left 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram849_right : Option (Grid 12) := box27686_17_gram849_rightRows.map Grid.ofRows
theorem box27686_17_gram849_right_eq : splitChild? row27686Orientation.signs box27686_17_gram848_left 0 0 1 7 (-45816331701843) true = box27686_17_gram849_right := by decide +kernel

def box27686_17_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram849_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_17_gram861_run0 : Option (Grid 12) := box27686_17_gram861_run0Rows.map Grid.ofRows
theorem box27686_17_gram861_run0_eq : (box27686_17_gram849_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_17_gram861_run0 := by decide +kernel

theorem box27686_17_gram861_run : box27686_17_gram849_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_17_gram861_run0 :=
  box27686_17_gram861_run0_eq

def box27686_17_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram861_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
def box27686_17_gram861_left : Option (Grid 12) := box27686_17_gram861_leftRows.map Grid.ofRows
theorem box27686_17_gram861_left_eq : splitChild? row27686Orientation.signs box27686_17_gram861_run0 0 0 1 10 (91901038730146) false = box27686_17_gram861_left := by decide +kernel

def box27686_17_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram861_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
def box27686_17_gram861_right : Option (Grid 12) := box27686_17_gram861_rightRows.map Grid.ofRows
theorem box27686_17_gram861_right_eq : splitChild? row27686Orientation.signs box27686_17_gram861_run0 0 0 1 10 (91901038730146) true = box27686_17_gram861_right := by decide +kernel

theorem box27686_17_gram877_run : box27686_17_gram861_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram861_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram861_right

def box27686_17_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram861_right 0 0 3 7 (75957669076354) false).map Grid.toRows)
def box27686_17_gram877_left : Option (Grid 12) := box27686_17_gram877_leftRows.map Grid.ofRows
theorem box27686_17_gram877_left_eq : splitChild? row27686Orientation.signs box27686_17_gram861_right 0 0 3 7 (75957669076354) false = box27686_17_gram877_left := by decide +kernel

def box27686_17_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram861_right 0 0 3 7 (75957669076354) true).map Grid.toRows)
def box27686_17_gram877_right : Option (Grid 12) := box27686_17_gram877_rightRows.map Grid.ofRows
theorem box27686_17_gram877_right_eq : splitChild? row27686Orientation.signs box27686_17_gram861_right 0 0 3 7 (75957669076354) true = box27686_17_gram877_right := by decide +kernel

theorem box27686_17_gram900_run : box27686_17_gram848_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram848_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram848_right

def box27686_17_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram848_right 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram900_left : Option (Grid 12) := box27686_17_gram900_leftRows.map Grid.ofRows
theorem box27686_17_gram900_left_eq : splitChild? row27686Orientation.signs box27686_17_gram848_right 0 0 1 7 (-45816331701843) false = box27686_17_gram900_left := by decide +kernel

def box27686_17_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram848_right 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram900_right : Option (Grid 12) := box27686_17_gram900_rightRows.map Grid.ofRows
theorem box27686_17_gram900_right_eq : splitChild? row27686Orientation.signs box27686_17_gram848_right 0 0 1 7 (-45816331701843) true = box27686_17_gram900_right := by decide +kernel

theorem box27686_17_gram912_run : box27686_17_gram900_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram900_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram900_right

def box27686_17_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram900_right 0 0 1 10 (91901038730146) false).map Grid.toRows)
def box27686_17_gram912_left : Option (Grid 12) := box27686_17_gram912_leftRows.map Grid.ofRows
theorem box27686_17_gram912_left_eq : splitChild? row27686Orientation.signs box27686_17_gram900_right 0 0 1 10 (91901038730146) false = box27686_17_gram912_left := by decide +kernel

def box27686_17_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram900_right 0 0 1 10 (91901038730146) true).map Grid.toRows)
def box27686_17_gram912_right : Option (Grid 12) := box27686_17_gram912_rightRows.map Grid.ofRows
theorem box27686_17_gram912_right_eq : splitChild? row27686Orientation.signs box27686_17_gram900_right 0 0 1 10 (91901038730146) true = box27686_17_gram912_right := by decide +kernel

def box27686_17_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram912_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_17_gram913_run0 : Option (Grid 12) := box27686_17_gram913_run0Rows.map Grid.ofRows
theorem box27686_17_gram913_run0_eq : (box27686_17_gram912_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_17_gram913_run0 := by decide +kernel

theorem box27686_17_gram913_run : box27686_17_gram912_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_17_gram913_run0 :=
  box27686_17_gram913_run0_eq

def box27686_17_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram913_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
def box27686_17_gram913_left : Option (Grid 12) := box27686_17_gram913_leftRows.map Grid.ofRows
theorem box27686_17_gram913_left_eq : splitChild? row27686Orientation.signs box27686_17_gram913_run0 0 0 3 7 (99804057662636) false = box27686_17_gram913_left := by decide +kernel

def box27686_17_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram913_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
def box27686_17_gram913_right : Option (Grid 12) := box27686_17_gram913_rightRows.map Grid.ofRows
theorem box27686_17_gram913_right_eq : splitChild? row27686Orientation.signs box27686_17_gram913_run0 0 0 3 7 (99804057662636) true = box27686_17_gram913_right := by decide +kernel

theorem box27686_17_gram942_run : box27686_17_gram912_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram912_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram912_right

def box27686_17_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram912_right 0 0 3 7 (99804057662636) false).map Grid.toRows)
def box27686_17_gram942_left : Option (Grid 12) := box27686_17_gram942_leftRows.map Grid.ofRows
theorem box27686_17_gram942_left_eq : splitChild? row27686Orientation.signs box27686_17_gram912_right 0 0 3 7 (99804057662636) false = box27686_17_gram942_left := by decide +kernel

def box27686_17_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram912_right 0 0 3 7 (99804057662636) true).map Grid.toRows)
def box27686_17_gram942_right : Option (Grid 12) := box27686_17_gram942_rightRows.map Grid.ofRows
theorem box27686_17_gram942_right_eq : splitChild? row27686Orientation.signs box27686_17_gram912_right 0 0 3 7 (99804057662636) true = box27686_17_gram942_right := by decide +kernel

theorem box27686_17_gram979_run : box27686_17_gram605_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram605_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram605_right

def box27686_17_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram605_right 0 0 3 7 (64034474783213) false).map Grid.toRows)
def box27686_17_gram979_left : Option (Grid 12) := box27686_17_gram979_leftRows.map Grid.ofRows
theorem box27686_17_gram979_left_eq : splitChild? row27686Orientation.signs box27686_17_gram605_right 0 0 3 7 (64034474783213) false = box27686_17_gram979_left := by decide +kernel

def box27686_17_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram605_right 0 0 3 7 (64034474783213) true).map Grid.toRows)
def box27686_17_gram979_right : Option (Grid 12) := box27686_17_gram979_rightRows.map Grid.ofRows
theorem box27686_17_gram979_right_eq : splitChild? row27686Orientation.signs box27686_17_gram605_right 0 0 3 7 (64034474783213) true = box27686_17_gram979_right := by decide +kernel

theorem box27686_17_gram980_run : box27686_17_gram979_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram979_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram979_left

def box27686_17_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram979_left 0 0 1 7 (-68858685215995) false).map Grid.toRows)
def box27686_17_gram980_left : Option (Grid 12) := box27686_17_gram980_leftRows.map Grid.ofRows
theorem box27686_17_gram980_left_eq : splitChild? row27686Orientation.signs box27686_17_gram979_left 0 0 1 7 (-68858685215995) false = box27686_17_gram980_left := by decide +kernel

def box27686_17_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram979_left 0 0 1 7 (-68858685215995) true).map Grid.toRows)
def box27686_17_gram980_right : Option (Grid 12) := box27686_17_gram980_rightRows.map Grid.ofRows
theorem box27686_17_gram980_right_eq : splitChild? row27686Orientation.signs box27686_17_gram979_left 0 0 1 7 (-68858685215995) true = box27686_17_gram980_right := by decide +kernel

theorem box27686_17_gram981_run : box27686_17_gram980_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram980_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram980_left

def box27686_17_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram980_left 0 0 1 10 (161028099272603) false).map Grid.toRows)
def box27686_17_gram981_left : Option (Grid 12) := box27686_17_gram981_leftRows.map Grid.ofRows
theorem box27686_17_gram981_left_eq : splitChild? row27686Orientation.signs box27686_17_gram980_left 0 0 1 10 (161028099272603) false = box27686_17_gram981_left := by decide +kernel

def box27686_17_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram980_left 0 0 1 10 (161028099272603) true).map Grid.toRows)
def box27686_17_gram981_right : Option (Grid 12) := box27686_17_gram981_rightRows.map Grid.ofRows
theorem box27686_17_gram981_right_eq : splitChild? row27686Orientation.signs box27686_17_gram980_left 0 0 1 10 (161028099272603) true = box27686_17_gram981_right := by decide +kernel

def box27686_17_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram981_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_17_gram982_run0 : Option (Grid 12) := box27686_17_gram982_run0Rows.map Grid.ofRows
theorem box27686_17_gram982_run0_eq : (box27686_17_gram981_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_17_gram982_run0 := by decide +kernel

theorem box27686_17_gram982_run : box27686_17_gram981_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_17_gram982_run0 :=
  box27686_17_gram982_run0_eq

def box27686_17_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram982_run0 0 0 3 7 (40188086196931) false).map Grid.toRows)
def box27686_17_gram982_left : Option (Grid 12) := box27686_17_gram982_leftRows.map Grid.ofRows
theorem box27686_17_gram982_left_eq : splitChild? row27686Orientation.signs box27686_17_gram982_run0 0 0 3 7 (40188086196931) false = box27686_17_gram982_left := by decide +kernel

def box27686_17_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram982_run0 0 0 3 7 (40188086196931) true).map Grid.toRows)
def box27686_17_gram982_right : Option (Grid 12) := box27686_17_gram982_rightRows.map Grid.ofRows
theorem box27686_17_gram982_right_eq : splitChild? row27686Orientation.signs box27686_17_gram982_run0 0 0 3 7 (40188086196931) true = box27686_17_gram982_right := by decide +kernel

theorem box27686_17_gram983_run : box27686_17_gram982_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram982_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram982_left

def box27686_17_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram982_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
def box27686_17_gram983_left : Option (Grid 12) := box27686_17_gram983_leftRows.map Grid.ofRows
theorem box27686_17_gram983_left_eq : splitChild? row27686Orientation.signs box27686_17_gram982_left 0 0 1 7 (-91901038730147) false = box27686_17_gram983_left := by decide +kernel

def box27686_17_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram982_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
def box27686_17_gram983_right : Option (Grid 12) := box27686_17_gram983_rightRows.map Grid.ofRows
theorem box27686_17_gram983_right_eq : splitChild? row27686Orientation.signs box27686_17_gram982_left 0 0 1 7 (-91901038730147) true = box27686_17_gram983_right := by decide +kernel

def box27686_17_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram983_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371))).map Grid.toRows)
def box27686_17_gram1009_run0 : Option (Grid 12) := box27686_17_gram1009_run0Rows.map Grid.ofRows
theorem box27686_17_gram1009_run0_eq : (box27686_17_gram983_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371)) = box27686_17_gram1009_run0 := by decide +kernel

theorem box27686_17_gram1009_run : box27686_17_gram983_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371) = box27686_17_gram1009_run0 :=
  box27686_17_gram1009_run0_eq

def box27686_17_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1009_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram1009_left : Option (Grid 12) := box27686_17_gram1009_leftRows.map Grid.ofRows
theorem box27686_17_gram1009_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1009_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1009_left := by decide +kernel

def box27686_17_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1009_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram1009_right : Option (Grid 12) := box27686_17_gram1009_rightRows.map Grid.ofRows
theorem box27686_17_gram1009_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1009_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1009_right := by decide +kernel

theorem box27686_17_gram1044_run : box27686_17_gram982_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram982_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram982_right

def box27686_17_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram982_right 0 0 1 7 (-91901038730147) false).map Grid.toRows)
def box27686_17_gram1044_left : Option (Grid 12) := box27686_17_gram1044_leftRows.map Grid.ofRows
theorem box27686_17_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_17_gram982_right 0 0 1 7 (-91901038730147) false = box27686_17_gram1044_left := by decide +kernel

def box27686_17_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram982_right 0 0 1 7 (-91901038730147) true).map Grid.toRows)
def box27686_17_gram1044_right : Option (Grid 12) := box27686_17_gram1044_rightRows.map Grid.ofRows
theorem box27686_17_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_17_gram982_right 0 0 1 7 (-91901038730147) true = box27686_17_gram1044_right := by decide +kernel

def box27686_17_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1044_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_17_gram1064_run0 : Option (Grid 12) := box27686_17_gram1064_run0Rows.map Grid.ofRows
theorem box27686_17_gram1064_run0_eq : (box27686_17_gram1044_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_17_gram1064_run0 := by decide +kernel

theorem box27686_17_gram1064_run : box27686_17_gram1044_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_17_gram1064_run0 :=
  box27686_17_gram1064_run0_eq

def box27686_17_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1064_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram1064_left : Option (Grid 12) := box27686_17_gram1064_leftRows.map Grid.ofRows
theorem box27686_17_gram1064_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1064_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1064_left := by decide +kernel

def box27686_17_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1064_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram1064_right : Option (Grid 12) := box27686_17_gram1064_rightRows.map Grid.ofRows
theorem box27686_17_gram1064_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1064_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1064_right := by decide +kernel

def box27686_17_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram981_right.bind (run row27686Orientation.signs 2 0xa451a351))).map Grid.toRows)
def box27686_17_gram1093_run0 : Option (Grid 12) := box27686_17_gram1093_run0Rows.map Grid.ofRows
theorem box27686_17_gram1093_run0_eq : (box27686_17_gram981_right.bind (run row27686Orientation.signs 2 0xa451a351)) = box27686_17_gram1093_run0 := by decide +kernel

theorem box27686_17_gram1093_run : box27686_17_gram981_right.bind (run row27686Orientation.signs 2 0xa451a351) = box27686_17_gram1093_run0 :=
  box27686_17_gram1093_run0_eq

def box27686_17_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1093_run0 0 0 3 7 (40188086196931) false).map Grid.toRows)
def box27686_17_gram1093_left : Option (Grid 12) := box27686_17_gram1093_leftRows.map Grid.ofRows
theorem box27686_17_gram1093_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1093_run0 0 0 3 7 (40188086196931) false = box27686_17_gram1093_left := by decide +kernel

def box27686_17_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1093_run0 0 0 3 7 (40188086196931) true).map Grid.toRows)
def box27686_17_gram1093_right : Option (Grid 12) := box27686_17_gram1093_rightRows.map Grid.ofRows
theorem box27686_17_gram1093_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1093_run0 0 0 3 7 (40188086196931) true = box27686_17_gram1093_right := by decide +kernel

def box27686_17_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1093_left.bind (run row27686Orientation.signs 1 0x43a7))).map Grid.toRows)
def box27686_17_gram1094_run0 : Option (Grid 12) := box27686_17_gram1094_run0Rows.map Grid.ofRows
theorem box27686_17_gram1094_run0_eq : (box27686_17_gram1093_left.bind (run row27686Orientation.signs 1 0x43a7)) = box27686_17_gram1094_run0 := by decide +kernel

theorem box27686_17_gram1094_run : box27686_17_gram1093_left.bind (run row27686Orientation.signs 1 0x43a7) = box27686_17_gram1094_run0 :=
  box27686_17_gram1094_run0_eq

def box27686_17_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1094_run0 0 0 1 10 (184070452786755) false).map Grid.toRows)
def box27686_17_gram1094_left : Option (Grid 12) := box27686_17_gram1094_leftRows.map Grid.ofRows
theorem box27686_17_gram1094_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1094_run0 0 0 1 10 (184070452786755) false = box27686_17_gram1094_left := by decide +kernel

def box27686_17_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1094_run0 0 0 1 10 (184070452786755) true).map Grid.toRows)
def box27686_17_gram1094_right : Option (Grid 12) := box27686_17_gram1094_rightRows.map Grid.ofRows
theorem box27686_17_gram1094_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1094_run0 0 0 1 10 (184070452786755) true = box27686_17_gram1094_right := by decide +kernel

def box27686_17_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1094_left.bind (run row27686Orientation.signs 2 0xa931a031))).map Grid.toRows)
def box27686_17_gram1095_run0 : Option (Grid 12) := box27686_17_gram1095_run0Rows.map Grid.ofRows
theorem box27686_17_gram1095_run0_eq : (box27686_17_gram1094_left.bind (run row27686Orientation.signs 2 0xa931a031)) = box27686_17_gram1095_run0 := by decide +kernel

theorem box27686_17_gram1095_run : box27686_17_gram1094_left.bind (run row27686Orientation.signs 2 0xa931a031) = box27686_17_gram1095_run0 :=
  box27686_17_gram1095_run0_eq

def box27686_17_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1095_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
def box27686_17_gram1095_left : Option (Grid 12) := box27686_17_gram1095_leftRows.map Grid.ofRows
theorem box27686_17_gram1095_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1095_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram1095_left := by decide +kernel

def box27686_17_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1095_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
def box27686_17_gram1095_right : Option (Grid 12) := box27686_17_gram1095_rightRows.map Grid.ofRows
theorem box27686_17_gram1095_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1095_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram1095_right := by decide +kernel

theorem box27686_17_gram1136_run : box27686_17_gram980_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram980_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram980_right

def box27686_17_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram980_right 0 0 1 10 (160642481442829) false).map Grid.toRows)
def box27686_17_gram1136_left : Option (Grid 12) := box27686_17_gram1136_leftRows.map Grid.ofRows
theorem box27686_17_gram1136_left_eq : splitChild? row27686Orientation.signs box27686_17_gram980_right 0 0 1 10 (160642481442829) false = box27686_17_gram1136_left := by decide +kernel

def box27686_17_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram980_right 0 0 1 10 (160642481442829) true).map Grid.toRows)
def box27686_17_gram1136_right : Option (Grid 12) := box27686_17_gram1136_rightRows.map Grid.ofRows
theorem box27686_17_gram1136_right_eq : splitChild? row27686Orientation.signs box27686_17_gram980_right 0 0 1 10 (160642481442829) true = box27686_17_gram1136_right := by decide +kernel

theorem box27686_17_gram1137_run : box27686_17_gram1136_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1136_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1136_left

def box27686_17_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1136_left 0 0 3 7 (40188086196931) false).map Grid.toRows)
def box27686_17_gram1137_left : Option (Grid 12) := box27686_17_gram1137_leftRows.map Grid.ofRows
theorem box27686_17_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1136_left 0 0 3 7 (40188086196931) false = box27686_17_gram1137_left := by decide +kernel

def box27686_17_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1136_left 0 0 3 7 (40188086196931) true).map Grid.toRows)
def box27686_17_gram1137_right : Option (Grid 12) := box27686_17_gram1137_rightRows.map Grid.ofRows
theorem box27686_17_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1136_left 0 0 3 7 (40188086196931) true = box27686_17_gram1137_right := by decide +kernel

def box27686_17_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1137_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_17_gram1138_run0 : Option (Grid 12) := box27686_17_gram1138_run0Rows.map Grid.ofRows
theorem box27686_17_gram1138_run0_eq : (box27686_17_gram1137_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_17_gram1138_run0 := by decide +kernel

theorem box27686_17_gram1138_run : box27686_17_gram1137_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_17_gram1138_run0 :=
  box27686_17_gram1138_run0_eq

def box27686_17_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1138_run0 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram1138_left : Option (Grid 12) := box27686_17_gram1138_leftRows.map Grid.ofRows
theorem box27686_17_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1138_run0 0 0 1 7 (-45816331701843) false = box27686_17_gram1138_left := by decide +kernel

def box27686_17_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1138_run0 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram1138_right : Option (Grid 12) := box27686_17_gram1138_rightRows.map Grid.ofRows
theorem box27686_17_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1138_run0 0 0 1 7 (-45816331701843) true = box27686_17_gram1138_right := by decide +kernel

def box27686_17_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1138_left.bind (run row27686Orientation.signs 16 0x9230213032102173213032102173213032102173213032102173321021732130))).map Grid.toRows)
def box27686_17_gram1139_run0 : Option (Grid 12) := box27686_17_gram1139_run0Rows.map Grid.ofRows
theorem box27686_17_gram1139_run0_eq : (box27686_17_gram1138_left.bind (run row27686Orientation.signs 16 0x9230213032102173213032102173213032102173213032102173321021732130)) = box27686_17_gram1139_run0 := by decide +kernel

theorem box27686_17_gram1139_run : box27686_17_gram1138_left.bind (run row27686Orientation.signs 16 0x9230213032102173213032102173213032102173213032102173321021732130) = box27686_17_gram1139_run0 :=
  box27686_17_gram1139_run0_eq

def box27686_17_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1139_run0 0 0 1 10 (137792936843564) false).map Grid.toRows)
def box27686_17_gram1139_left : Option (Grid 12) := box27686_17_gram1139_leftRows.map Grid.ofRows
theorem box27686_17_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1139_run0 0 0 1 10 (137792936843564) false = box27686_17_gram1139_left := by decide +kernel

def box27686_17_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1139_run0 0 0 1 10 (137792936843564) true).map Grid.toRows)
def box27686_17_gram1139_right : Option (Grid 12) := box27686_17_gram1139_rightRows.map Grid.ofRows
theorem box27686_17_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1139_run0 0 0 1 10 (137792936843564) true = box27686_17_gram1139_right := by decide +kernel

def box27686_17_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1139_right.bind (run row27686Orientation.signs 2 0xa471a931))).map Grid.toRows)
def box27686_17_gram1155_run0 : Option (Grid 12) := box27686_17_gram1155_run0Rows.map Grid.ofRows
theorem box27686_17_gram1155_run0_eq : (box27686_17_gram1139_right.bind (run row27686Orientation.signs 2 0xa471a931)) = box27686_17_gram1155_run0 := by decide +kernel

theorem box27686_17_gram1155_run : box27686_17_gram1139_right.bind (run row27686Orientation.signs 2 0xa471a931) = box27686_17_gram1155_run0 :=
  box27686_17_gram1155_run0_eq

def box27686_17_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1155_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
def box27686_17_gram1155_left : Option (Grid 12) := box27686_17_gram1155_leftRows.map Grid.ofRows
theorem box27686_17_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1155_run0 0 0 3 7 (28264891903790) false = box27686_17_gram1155_left := by decide +kernel

def box27686_17_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1155_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
def box27686_17_gram1155_right : Option (Grid 12) := box27686_17_gram1155_rightRows.map Grid.ofRows
theorem box27686_17_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1155_run0 0 0 3 7 (28264891903790) true = box27686_17_gram1155_right := by decide +kernel

theorem box27686_17_gram1187_run : box27686_17_gram1137_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1137_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1137_right

def box27686_17_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1137_right 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram1187_left : Option (Grid 12) := box27686_17_gram1187_leftRows.map Grid.ofRows
theorem box27686_17_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1137_right 0 0 1 7 (-45816331701843) false = box27686_17_gram1187_left := by decide +kernel

def box27686_17_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1137_right 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram1187_right : Option (Grid 12) := box27686_17_gram1187_rightRows.map Grid.ofRows
theorem box27686_17_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1137_right 0 0 1 7 (-45816331701843) true = box27686_17_gram1187_right := by decide +kernel

def box27686_17_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1187_left.bind (run row27686Orientation.signs 2 0x92302130))).map Grid.toRows)
def box27686_17_gram1188_run0 : Option (Grid 12) := box27686_17_gram1188_run0Rows.map Grid.ofRows
theorem box27686_17_gram1188_run0_eq : (box27686_17_gram1187_left.bind (run row27686Orientation.signs 2 0x92302130)) = box27686_17_gram1188_run0 := by decide +kernel

theorem box27686_17_gram1188_run : box27686_17_gram1187_left.bind (run row27686Orientation.signs 2 0x92302130) = box27686_17_gram1188_run0 :=
  box27686_17_gram1188_run0_eq

def box27686_17_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1188_run0 0 0 1 10 (137792936843564) false).map Grid.toRows)
def box27686_17_gram1188_left : Option (Grid 12) := box27686_17_gram1188_leftRows.map Grid.ofRows
theorem box27686_17_gram1188_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1188_run0 0 0 1 10 (137792936843564) false = box27686_17_gram1188_left := by decide +kernel

def box27686_17_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1188_run0 0 0 1 10 (137792936843564) true).map Grid.toRows)
def box27686_17_gram1188_right : Option (Grid 12) := box27686_17_gram1188_rightRows.map Grid.ofRows
theorem box27686_17_gram1188_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1188_run0 0 0 1 10 (137792936843564) true = box27686_17_gram1188_right := by decide +kernel

def box27686_17_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1188_right.bind (run row27686Orientation.signs 2 0xa471a931))).map Grid.toRows)
def box27686_17_gram1204_run0 : Option (Grid 12) := box27686_17_gram1204_run0Rows.map Grid.ofRows
theorem box27686_17_gram1204_run0_eq : (box27686_17_gram1188_right.bind (run row27686Orientation.signs 2 0xa471a931)) = box27686_17_gram1204_run0 := by decide +kernel

theorem box27686_17_gram1204_run : box27686_17_gram1188_right.bind (run row27686Orientation.signs 2 0xa471a931) = box27686_17_gram1204_run0 :=
  box27686_17_gram1204_run0_eq

def box27686_17_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1204_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
def box27686_17_gram1204_left : Option (Grid 12) := box27686_17_gram1204_leftRows.map Grid.ofRows
theorem box27686_17_gram1204_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1204_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1204_left := by decide +kernel

def box27686_17_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1204_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
def box27686_17_gram1204_right : Option (Grid 12) := box27686_17_gram1204_rightRows.map Grid.ofRows
theorem box27686_17_gram1204_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1204_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1204_right := by decide +kernel

def box27686_17_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1187_right.bind (run row27686Orientation.signs 10 0x2130217332102173321021739230213032102173))).map Grid.toRows)
def box27686_17_gram1227_run0 : Option (Grid 12) := box27686_17_gram1227_run0Rows.map Grid.ofRows
theorem box27686_17_gram1227_run0_eq : (box27686_17_gram1187_right.bind (run row27686Orientation.signs 10 0x2130217332102173321021739230213032102173)) = box27686_17_gram1227_run0 := by decide +kernel

theorem box27686_17_gram1227_run : box27686_17_gram1187_right.bind (run row27686Orientation.signs 10 0x2130217332102173321021739230213032102173) = box27686_17_gram1227_run0 :=
  box27686_17_gram1227_run0_eq

def box27686_17_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1227_run0 0 0 1 10 (137792936843564) false).map Grid.toRows)
def box27686_17_gram1227_left : Option (Grid 12) := box27686_17_gram1227_leftRows.map Grid.ofRows
theorem box27686_17_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1227_run0 0 0 1 10 (137792936843564) false = box27686_17_gram1227_left := by decide +kernel

def box27686_17_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1227_run0 0 0 1 10 (137792936843564) true).map Grid.toRows)
def box27686_17_gram1227_right : Option (Grid 12) := box27686_17_gram1227_rightRows.map Grid.ofRows
theorem box27686_17_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1227_run0 0 0 1 10 (137792936843564) true = box27686_17_gram1227_right := by decide +kernel

theorem box27686_17_gram1279_run : box27686_17_gram979_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram979_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram979_right

def box27686_17_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram979_right 0 0 1 7 (-68858685215995) false).map Grid.toRows)
def box27686_17_gram1279_left : Option (Grid 12) := box27686_17_gram1279_leftRows.map Grid.ofRows
theorem box27686_17_gram1279_left_eq : splitChild? row27686Orientation.signs box27686_17_gram979_right 0 0 1 7 (-68858685215995) false = box27686_17_gram1279_left := by decide +kernel

def box27686_17_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram979_right 0 0 1 7 (-68858685215995) true).map Grid.toRows)
def box27686_17_gram1279_right : Option (Grid 12) := box27686_17_gram1279_rightRows.map Grid.ofRows
theorem box27686_17_gram1279_right_eq : splitChild? row27686Orientation.signs box27686_17_gram979_right 0 0 1 7 (-68858685215995) true = box27686_17_gram1279_right := by decide +kernel

theorem box27686_17_gram1280_run : box27686_17_gram1279_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1279_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1279_left

def box27686_17_gram1280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1279_left 0 0 1 10 (161028099272603) false).map Grid.toRows)
def box27686_17_gram1280_left : Option (Grid 12) := box27686_17_gram1280_leftRows.map Grid.ofRows
theorem box27686_17_gram1280_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1279_left 0 0 1 10 (161028099272603) false = box27686_17_gram1280_left := by decide +kernel

def box27686_17_gram1280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1279_left 0 0 1 10 (161028099272603) true).map Grid.toRows)
def box27686_17_gram1280_right : Option (Grid 12) := box27686_17_gram1280_rightRows.map Grid.ofRows
theorem box27686_17_gram1280_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1279_left 0 0 1 10 (161028099272603) true = box27686_17_gram1280_right := by decide +kernel

theorem box27686_17_gram1281_run : box27686_17_gram1280_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1280_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1280_left

def box27686_17_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1280_left 0 0 3 7 (87880863369495) false).map Grid.toRows)
def box27686_17_gram1281_left : Option (Grid 12) := box27686_17_gram1281_leftRows.map Grid.ofRows
theorem box27686_17_gram1281_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1280_left 0 0 3 7 (87880863369495) false = box27686_17_gram1281_left := by decide +kernel

def box27686_17_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1280_left 0 0 3 7 (87880863369495) true).map Grid.toRows)
def box27686_17_gram1281_right : Option (Grid 12) := box27686_17_gram1281_rightRows.map Grid.ofRows
theorem box27686_17_gram1281_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1280_left 0 0 3 7 (87880863369495) true = box27686_17_gram1281_right := by decide +kernel

theorem box27686_17_gram1282_run : box27686_17_gram1281_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1281_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1281_left

def box27686_17_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1281_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
def box27686_17_gram1282_left : Option (Grid 12) := box27686_17_gram1282_leftRows.map Grid.ofRows
theorem box27686_17_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1281_left 0 0 1 7 (-91901038730147) false = box27686_17_gram1282_left := by decide +kernel

def box27686_17_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1281_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
def box27686_17_gram1282_right : Option (Grid 12) := box27686_17_gram1282_rightRows.map Grid.ofRows
theorem box27686_17_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1281_left 0 0 1 7 (-91901038730147) true = box27686_17_gram1282_right := by decide +kernel

def box27686_17_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1282_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031))).map Grid.toRows)
def box27686_17_gram1288_run0 : Option (Grid 12) := box27686_17_gram1288_run0Rows.map Grid.ofRows
theorem box27686_17_gram1288_run0_eq : (box27686_17_gram1282_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031)) = box27686_17_gram1288_run0 := by decide +kernel

theorem box27686_17_gram1288_run : box27686_17_gram1282_right.bind (run row27686Orientation.signs 6 0x95415431a974437197317031) = box27686_17_gram1288_run0 :=
  box27686_17_gram1288_run0_eq

def box27686_17_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1288_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram1288_left : Option (Grid 12) := box27686_17_gram1288_leftRows.map Grid.ofRows
theorem box27686_17_gram1288_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1288_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1288_left := by decide +kernel

def box27686_17_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1288_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram1288_right : Option (Grid 12) := box27686_17_gram1288_rightRows.map Grid.ofRows
theorem box27686_17_gram1288_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1288_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1288_right := by decide +kernel

theorem box27686_17_gram1343_run : box27686_17_gram1279_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1279_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1279_right

def box27686_17_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1279_right 0 0 1 10 (161028099272603) false).map Grid.toRows)
def box27686_17_gram1343_left : Option (Grid 12) := box27686_17_gram1343_leftRows.map Grid.ofRows
theorem box27686_17_gram1343_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1279_right 0 0 1 10 (161028099272603) false = box27686_17_gram1343_left := by decide +kernel

def box27686_17_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1279_right 0 0 1 10 (161028099272603) true).map Grid.toRows)
def box27686_17_gram1343_right : Option (Grid 12) := box27686_17_gram1343_rightRows.map Grid.ofRows
theorem box27686_17_gram1343_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1279_right 0 0 1 10 (161028099272603) true = box27686_17_gram1343_right := by decide +kernel

theorem box27686_17_gram1344_run : box27686_17_gram1343_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1343_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1343_left

def box27686_17_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1343_left 0 0 3 7 (87880863369495) false).map Grid.toRows)
def box27686_17_gram1344_left : Option (Grid 12) := box27686_17_gram1344_leftRows.map Grid.ofRows
theorem box27686_17_gram1344_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1343_left 0 0 3 7 (87880863369495) false = box27686_17_gram1344_left := by decide +kernel

def box27686_17_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1343_left 0 0 3 7 (87880863369495) true).map Grid.toRows)
def box27686_17_gram1344_right : Option (Grid 12) := box27686_17_gram1344_rightRows.map Grid.ofRows
theorem box27686_17_gram1344_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1343_left 0 0 3 7 (87880863369495) true = box27686_17_gram1344_right := by decide +kernel

theorem box27686_17_gram1345_run : box27686_17_gram1344_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1344_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1344_left

def box27686_17_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1344_left 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram1345_left : Option (Grid 12) := box27686_17_gram1345_leftRows.map Grid.ofRows
theorem box27686_17_gram1345_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1344_left 0 0 1 7 (-45816331701843) false = box27686_17_gram1345_left := by decide +kernel

def box27686_17_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1344_left 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram1345_right : Option (Grid 12) := box27686_17_gram1345_rightRows.map Grid.ofRows
theorem box27686_17_gram1345_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1344_left 0 0 1 7 (-45816331701843) true = box27686_17_gram1345_right := by decide +kernel

def box27686_17_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1345_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_17_gram1346_run0 : Option (Grid 12) := box27686_17_gram1346_run0Rows.map Grid.ofRows
theorem box27686_17_gram1346_run0_eq : (box27686_17_gram1345_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_17_gram1346_run0 := by decide +kernel

theorem box27686_17_gram1346_run : box27686_17_gram1345_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_17_gram1346_run0 :=
  box27686_17_gram1346_run0_eq

def box27686_17_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1346_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram1346_left : Option (Grid 12) := box27686_17_gram1346_leftRows.map Grid.ofRows
theorem box27686_17_gram1346_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1346_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1346_left := by decide +kernel

def box27686_17_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1346_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram1346_right : Option (Grid 12) := box27686_17_gram1346_rightRows.map Grid.ofRows
theorem box27686_17_gram1346_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1346_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1346_right := by decide +kernel

def box27686_17_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1346_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_17_gram1347_run0 : Option (Grid 12) := box27686_17_gram1347_run0Rows.map Grid.ofRows
theorem box27686_17_gram1347_run0_eq : (box27686_17_gram1346_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_17_gram1347_run0 := by decide +kernel

theorem box27686_17_gram1347_run : box27686_17_gram1346_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_17_gram1347_run0 :=
  box27686_17_gram1347_run0_eq

def box27686_17_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1347_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
def box27686_17_gram1347_left : Option (Grid 12) := box27686_17_gram1347_leftRows.map Grid.ofRows
theorem box27686_17_gram1347_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1347_run0 0 0 3 7 (75957669076354) false = box27686_17_gram1347_left := by decide +kernel

def box27686_17_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1347_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
def box27686_17_gram1347_right : Option (Grid 12) := box27686_17_gram1347_rightRows.map Grid.ofRows
theorem box27686_17_gram1347_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1347_run0 0 0 3 7 (75957669076354) true = box27686_17_gram1347_right := by decide +kernel

def box27686_17_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1345_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
def box27686_17_gram1395_run0 : Option (Grid 12) := box27686_17_gram1395_run0Rows.map Grid.ofRows
theorem box27686_17_gram1395_run0_eq : (box27686_17_gram1345_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_17_gram1395_run0 := by decide +kernel

theorem box27686_17_gram1395_run : box27686_17_gram1345_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_17_gram1395_run0 :=
  box27686_17_gram1395_run0_eq

def box27686_17_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1395_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram1395_left : Option (Grid 12) := box27686_17_gram1395_leftRows.map Grid.ofRows
theorem box27686_17_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1395_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1395_left := by decide +kernel

def box27686_17_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1395_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram1395_right : Option (Grid 12) := box27686_17_gram1395_rightRows.map Grid.ofRows
theorem box27686_17_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1395_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1395_right := by decide +kernel

theorem box27686_17_gram1418_run : box27686_17_gram1344_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1344_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1344_right

def box27686_17_gram1418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1344_right 0 0 1 7 (-45816331701843) false).map Grid.toRows)
def box27686_17_gram1418_left : Option (Grid 12) := box27686_17_gram1418_leftRows.map Grid.ofRows
theorem box27686_17_gram1418_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1344_right 0 0 1 7 (-45816331701843) false = box27686_17_gram1418_left := by decide +kernel

def box27686_17_gram1418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1344_right 0 0 1 7 (-45816331701843) true).map Grid.toRows)
def box27686_17_gram1418_right : Option (Grid 12) := box27686_17_gram1418_rightRows.map Grid.ofRows
theorem box27686_17_gram1418_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1344_right 0 0 1 7 (-45816331701843) true = box27686_17_gram1418_right := by decide +kernel

def box27686_17_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1418_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_17_gram1419_run0 : Option (Grid 12) := box27686_17_gram1419_run0Rows.map Grid.ofRows
theorem box27686_17_gram1419_run0_eq : (box27686_17_gram1418_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_17_gram1419_run0 := by decide +kernel

theorem box27686_17_gram1419_run : box27686_17_gram1418_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_17_gram1419_run0 :=
  box27686_17_gram1419_run0_eq

def box27686_17_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1419_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
def box27686_17_gram1419_left : Option (Grid 12) := box27686_17_gram1419_leftRows.map Grid.ofRows
theorem box27686_17_gram1419_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1419_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1419_left := by decide +kernel

def box27686_17_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1419_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
def box27686_17_gram1419_right : Option (Grid 12) := box27686_17_gram1419_rightRows.map Grid.ofRows
theorem box27686_17_gram1419_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1419_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1419_right := by decide +kernel

theorem box27686_17_gram1480_run : box27686_17_gram530_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram530_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram530_right

def box27686_17_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram530_right 0 0 1 10 (114943392244299) false).map Grid.toRows)
def box27686_17_gram1480_left : Option (Grid 12) := box27686_17_gram1480_leftRows.map Grid.ofRows
theorem box27686_17_gram1480_left_eq : splitChild? row27686Orientation.signs box27686_17_gram530_right 0 0 1 10 (114943392244299) false = box27686_17_gram1480_left := by decide +kernel

def box27686_17_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram530_right 0 0 1 10 (114943392244299) true).map Grid.toRows)
def box27686_17_gram1480_right : Option (Grid 12) := box27686_17_gram1480_rightRows.map Grid.ofRows
theorem box27686_17_gram1480_right_eq : splitChild? row27686Orientation.signs box27686_17_gram530_right 0 0 1 10 (114943392244299) true = box27686_17_gram1480_right := by decide +kernel

theorem box27686_17_gram1481_run : box27686_17_gram1480_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1480_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1480_left

def box27686_17_gram1481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1480_left 0 0 1 7 (-84620288259222) false).map Grid.toRows)
def box27686_17_gram1481_left : Option (Grid 12) := box27686_17_gram1481_leftRows.map Grid.ofRows
theorem box27686_17_gram1481_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1480_left 0 0 1 7 (-84620288259222) false = box27686_17_gram1481_left := by decide +kernel

def box27686_17_gram1481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1480_left 0 0 1 7 (-84620288259222) true).map Grid.toRows)
def box27686_17_gram1481_right : Option (Grid 12) := box27686_17_gram1481_rightRows.map Grid.ofRows
theorem box27686_17_gram1481_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1480_left 0 0 1 7 (-84620288259222) true = box27686_17_gram1481_right := by decide +kernel

theorem box27686_17_gram1483_run : box27686_17_gram1481_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1481_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1481_right

def box27686_17_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1481_right 0 0 3 7 (159420029128343) false).map Grid.toRows)
def box27686_17_gram1483_left : Option (Grid 12) := box27686_17_gram1483_leftRows.map Grid.ofRows
theorem box27686_17_gram1483_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1481_right 0 0 3 7 (159420029128343) false = box27686_17_gram1483_left := by decide +kernel

def box27686_17_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1481_right 0 0 3 7 (159420029128343) true).map Grid.toRows)
def box27686_17_gram1483_right : Option (Grid 12) := box27686_17_gram1483_rightRows.map Grid.ofRows
theorem box27686_17_gram1483_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1481_right 0 0 3 7 (159420029128343) true = box27686_17_gram1483_right := by decide +kernel

theorem box27686_17_gram1484_run : box27686_17_gram1483_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1483_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1483_left

def box27686_17_gram1484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1483_left 0 0 1 10 (68858685215994) false).map Grid.toRows)
def box27686_17_gram1484_left : Option (Grid 12) := box27686_17_gram1484_leftRows.map Grid.ofRows
theorem box27686_17_gram1484_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1483_left 0 0 1 10 (68858685215994) false = box27686_17_gram1484_left := by decide +kernel

def box27686_17_gram1484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1483_left 0 0 1 10 (68858685215994) true).map Grid.toRows)
def box27686_17_gram1484_right : Option (Grid 12) := box27686_17_gram1484_rightRows.map Grid.ofRows
theorem box27686_17_gram1484_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1483_left 0 0 1 10 (68858685215994) true = box27686_17_gram1484_right := by decide +kernel

theorem box27686_17_gram1496_run : box27686_17_gram1484_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1484_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1484_right

def box27686_17_gram1496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1484_right 0 0 1 7 (-53697133223456) false).map Grid.toRows)
def box27686_17_gram1496_left : Option (Grid 12) := box27686_17_gram1496_leftRows.map Grid.ofRows
theorem box27686_17_gram1496_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1484_right 0 0 1 7 (-53697133223456) false = box27686_17_gram1496_left := by decide +kernel

def box27686_17_gram1496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1484_right 0 0 1 7 (-53697133223456) true).map Grid.toRows)
def box27686_17_gram1496_right : Option (Grid 12) := box27686_17_gram1496_rightRows.map Grid.ofRows
theorem box27686_17_gram1496_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1484_right 0 0 1 7 (-53697133223456) true = box27686_17_gram1496_right := by decide +kernel

theorem box27686_17_gram1504_run : box27686_17_gram1496_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1496_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1496_right

def box27686_17_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1496_right 0 0 3 7 (135573640542060) false).map Grid.toRows)
def box27686_17_gram1504_left : Option (Grid 12) := box27686_17_gram1504_leftRows.map Grid.ofRows
theorem box27686_17_gram1504_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1496_right 0 0 3 7 (135573640542060) false = box27686_17_gram1504_left := by decide +kernel

def box27686_17_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1496_right 0 0 3 7 (135573640542060) true).map Grid.toRows)
def box27686_17_gram1504_right : Option (Grid 12) := box27686_17_gram1504_rightRows.map Grid.ofRows
theorem box27686_17_gram1504_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1496_right 0 0 3 7 (135573640542060) true = box27686_17_gram1504_right := by decide +kernel

theorem box27686_17_gram1505_run : box27686_17_gram1504_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1504_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1504_left

def box27686_17_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1504_left 0 0 1 10 (91901038730146) false).map Grid.toRows)
def box27686_17_gram1505_left : Option (Grid 12) := box27686_17_gram1505_leftRows.map Grid.ofRows
theorem box27686_17_gram1505_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1504_left 0 0 1 10 (91901038730146) false = box27686_17_gram1505_left := by decide +kernel

def box27686_17_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1504_left 0 0 1 10 (91901038730146) true).map Grid.toRows)
def box27686_17_gram1505_right : Option (Grid 12) := box27686_17_gram1505_rightRows.map Grid.ofRows
theorem box27686_17_gram1505_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1504_left 0 0 1 10 (91901038730146) true = box27686_17_gram1505_right := by decide +kernel

def box27686_17_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1505_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_17_gram1523_run0 : Option (Grid 12) := box27686_17_gram1523_run0Rows.map Grid.ofRows
theorem box27686_17_gram1523_run0_eq : (box27686_17_gram1505_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_17_gram1523_run0 := by decide +kernel

theorem box27686_17_gram1523_run : box27686_17_gram1505_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_17_gram1523_run0 :=
  box27686_17_gram1523_run0_eq

def box27686_17_gram1523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1523_run0 0 0 1 7 (-38235555705573) false).map Grid.toRows)
def box27686_17_gram1523_left : Option (Grid 12) := box27686_17_gram1523_leftRows.map Grid.ofRows
theorem box27686_17_gram1523_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1523_run0 0 0 1 7 (-38235555705573) false = box27686_17_gram1523_left := by decide +kernel

def box27686_17_gram1523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1523_run0 0 0 1 7 (-38235555705573) true).map Grid.toRows)
def box27686_17_gram1523_right : Option (Grid 12) := box27686_17_gram1523_rightRows.map Grid.ofRows
theorem box27686_17_gram1523_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1523_run0 0 0 1 7 (-38235555705573) true = box27686_17_gram1523_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
