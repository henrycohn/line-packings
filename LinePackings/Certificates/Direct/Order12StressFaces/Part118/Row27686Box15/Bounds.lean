module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (206558652440509, 206743370393976)))).map Grid.toRows)
def box27686_15_start : Option (Grid 12) := box27686_15_startRows.map Grid.ofRows
theorem box27686_15_start_eq : (some (angleStart row27686Pattern row27686Cuts (206558652440509, 206743370393976))) = box27686_15_start := by decide +kernel

def box27686_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_start.bind (run row27686Orientation.signs 4 0x3210213043909140))).map Grid.toRows)
def box27686_15_gram0_run0 : Option (Grid 12) := box27686_15_gram0_run0Rows.map Grid.ofRows
theorem box27686_15_gram0_run0_eq : (box27686_15_start.bind (run row27686Orientation.signs 4 0x3210213043909140)) = box27686_15_gram0_run0 := by decide +kernel

theorem box27686_15_gram0_run : box27686_15_start.bind (run row27686Orientation.signs 4 0x3210213043909140) = box27686_15_gram0_run0 :=
  box27686_15_gram0_run0_eq

def box27686_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram0_run0 0 0 3 7 (15516726010434) false).map Grid.toRows)
def box27686_15_gram0_left : Option (Grid 12) := box27686_15_gram0_leftRows.map Grid.ofRows
theorem box27686_15_gram0_left_eq : splitChild? row27686Orientation.signs box27686_15_gram0_run0 0 0 3 7 (15516726010434) false = box27686_15_gram0_left := by decide +kernel

def box27686_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram0_run0 0 0 3 7 (15516726010434) true).map Grid.toRows)
def box27686_15_gram0_right : Option (Grid 12) := box27686_15_gram0_rightRows.map Grid.ofRows
theorem box27686_15_gram0_right_eq : splitChild? row27686Orientation.signs box27686_15_gram0_run0 0 0 3 7 (15516726010434) true = box27686_15_gram0_right := by decide +kernel

theorem box27686_15_gram1_run : box27686_15_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram0_left

def box27686_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram0_left 0 0 3 7 (-80096596181337) false).map Grid.toRows)
def box27686_15_gram1_left : Option (Grid 12) := box27686_15_gram1_leftRows.map Grid.ofRows
theorem box27686_15_gram1_left_eq : splitChild? row27686Orientation.signs box27686_15_gram0_left 0 0 3 7 (-80096596181337) false = box27686_15_gram1_left := by decide +kernel

def box27686_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram0_left 0 0 3 7 (-80096596181337) true).map Grid.toRows)
def box27686_15_gram1_right : Option (Grid 12) := box27686_15_gram1_rightRows.map Grid.ofRows
theorem box27686_15_gram1_right_eq : splitChild? row27686Orientation.signs box27686_15_gram0_left 0 0 3 7 (-80096596181337) true = box27686_15_gram1_right := by decide +kernel

theorem box27686_15_gram21_run : box27686_15_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1_right

def box27686_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1_right 0 0 1 7 (-114215972943548) false).map Grid.toRows)
def box27686_15_gram21_left : Option (Grid 12) := box27686_15_gram21_leftRows.map Grid.ofRows
theorem box27686_15_gram21_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1_right 0 0 1 7 (-114215972943548) false = box27686_15_gram21_left := by decide +kernel

def box27686_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1_right 0 0 1 7 (-114215972943548) true).map Grid.toRows)
def box27686_15_gram21_right : Option (Grid 12) := box27686_15_gram21_rightRows.map Grid.ofRows
theorem box27686_15_gram21_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1_right 0 0 1 7 (-114215972943548) true = box27686_15_gram21_right := by decide +kernel

def box27686_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_15_gram22_run0 : Option (Grid 12) := box27686_15_gram22_run0Rows.map Grid.ofRows
theorem box27686_15_gram22_run0_eq : (box27686_15_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_15_gram22_run0 := by decide +kernel

theorem box27686_15_gram22_run : box27686_15_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_15_gram22_run0 :=
  box27686_15_gram22_run0_eq

def box27686_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram22_run0 0 0 1 10 (114215972943548) false).map Grid.toRows)
def box27686_15_gram22_left : Option (Grid 12) := box27686_15_gram22_leftRows.map Grid.ofRows
theorem box27686_15_gram22_left_eq : splitChild? row27686Orientation.signs box27686_15_gram22_run0 0 0 1 10 (114215972943548) false = box27686_15_gram22_left := by decide +kernel

def box27686_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram22_run0 0 0 1 10 (114215972943548) true).map Grid.toRows)
def box27686_15_gram22_right : Option (Grid 12) := box27686_15_gram22_rightRows.map Grid.ofRows
theorem box27686_15_gram22_right_eq : splitChild? row27686Orientation.signs box27686_15_gram22_run0 0 0 1 10 (114215972943548) true = box27686_15_gram22_right := by decide +kernel

theorem box27686_15_gram23_run : box27686_15_gram22_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram22_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram22_left

def box27686_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram22_left 0 0 3 7 (-32289935085452) false).map Grid.toRows)
def box27686_15_gram23_left : Option (Grid 12) := box27686_15_gram23_leftRows.map Grid.ofRows
theorem box27686_15_gram23_left_eq : splitChild? row27686Orientation.signs box27686_15_gram22_left 0 0 3 7 (-32289935085452) false = box27686_15_gram23_left := by decide +kernel

def box27686_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram22_left 0 0 3 7 (-32289935085452) true).map Grid.toRows)
def box27686_15_gram23_right : Option (Grid 12) := box27686_15_gram23_rightRows.map Grid.ofRows
theorem box27686_15_gram23_right_eq : splitChild? row27686Orientation.signs box27686_15_gram22_left 0 0 3 7 (-32289935085452) true = box27686_15_gram23_right := by decide +kernel

theorem box27686_15_gram90_run : box27686_15_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram22_right

def box27686_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram22_right 0 0 3 7 (-32289935085452) false).map Grid.toRows)
def box27686_15_gram90_left : Option (Grid 12) := box27686_15_gram90_leftRows.map Grid.ofRows
theorem box27686_15_gram90_left_eq : splitChild? row27686Orientation.signs box27686_15_gram22_right 0 0 3 7 (-32289935085452) false = box27686_15_gram90_left := by decide +kernel

def box27686_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram22_right 0 0 3 7 (-32289935085452) true).map Grid.toRows)
def box27686_15_gram90_right : Option (Grid 12) := box27686_15_gram90_rightRows.map Grid.ofRows
theorem box27686_15_gram90_right_eq : splitChild? row27686Orientation.signs box27686_15_gram22_right 0 0 3 7 (-32289935085452) true = box27686_15_gram90_right := by decide +kernel

theorem box27686_15_gram112_run : box27686_15_gram90_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram90_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram90_right

def box27686_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram90_right 0 0 1 7 (-160479671668762) false).map Grid.toRows)
def box27686_15_gram112_left : Option (Grid 12) := box27686_15_gram112_leftRows.map Grid.ofRows
theorem box27686_15_gram112_left_eq : splitChild? row27686Orientation.signs box27686_15_gram90_right 0 0 1 7 (-160479671668762) false = box27686_15_gram112_left := by decide +kernel

def box27686_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram90_right 0 0 1 7 (-160479671668762) true).map Grid.toRows)
def box27686_15_gram112_right : Option (Grid 12) := box27686_15_gram112_rightRows.map Grid.ofRows
theorem box27686_15_gram112_right_eq : splitChild? row27686Orientation.signs box27686_15_gram90_right 0 0 1 7 (-160479671668762) true = box27686_15_gram112_right := by decide +kernel

theorem box27686_15_gram128_run : box27686_15_gram112_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram112_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram112_right

def box27686_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram112_right 0 0 1 10 (160479671668762) false).map Grid.toRows)
def box27686_15_gram128_left : Option (Grid 12) := box27686_15_gram128_leftRows.map Grid.ofRows
theorem box27686_15_gram128_left_eq : splitChild? row27686Orientation.signs box27686_15_gram112_right 0 0 1 10 (160479671668762) false = box27686_15_gram128_left := by decide +kernel

def box27686_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram112_right 0 0 1 10 (160479671668762) true).map Grid.toRows)
def box27686_15_gram128_right : Option (Grid 12) := box27686_15_gram128_rightRows.map Grid.ofRows
theorem box27686_15_gram128_right_eq : splitChild? row27686Orientation.signs box27686_15_gram112_right 0 0 1 10 (160479671668762) true = box27686_15_gram128_right := by decide +kernel

def box27686_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram128_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471))).map Grid.toRows)
def box27686_15_gram129_run0 : Option (Grid 12) := box27686_15_gram129_run0Rows.map Grid.ofRows
theorem box27686_15_gram129_run0_eq : (box27686_15_gram128_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471)) = box27686_15_gram129_run0 := by decide +kernel

theorem box27686_15_gram129_run : box27686_15_gram128_left.bind (run row27686Orientation.signs 4 0x435175a154a1a471) = box27686_15_gram129_run0 :=
  box27686_15_gram129_run0_eq

def box27686_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram129_run0 0 0 3 7 (-8386604537509) false).map Grid.toRows)
def box27686_15_gram129_left : Option (Grid 12) := box27686_15_gram129_leftRows.map Grid.ofRows
theorem box27686_15_gram129_left_eq : splitChild? row27686Orientation.signs box27686_15_gram129_run0 0 0 3 7 (-8386604537509) false = box27686_15_gram129_left := by decide +kernel

def box27686_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram129_run0 0 0 3 7 (-8386604537509) true).map Grid.toRows)
def box27686_15_gram129_right : Option (Grid 12) := box27686_15_gram129_rightRows.map Grid.ofRows
theorem box27686_15_gram129_right_eq : splitChild? row27686Orientation.signs box27686_15_gram129_run0 0 0 3 7 (-8386604537509) true = box27686_15_gram129_right := by decide +kernel

theorem box27686_15_gram211_run : box27686_15_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram21_right

def box27686_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram21_right 0 0 1 10 (114215972943548) false).map Grid.toRows)
def box27686_15_gram211_left : Option (Grid 12) := box27686_15_gram211_leftRows.map Grid.ofRows
theorem box27686_15_gram211_left_eq : splitChild? row27686Orientation.signs box27686_15_gram21_right 0 0 1 10 (114215972943548) false = box27686_15_gram211_left := by decide +kernel

def box27686_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram21_right 0 0 1 10 (114215972943548) true).map Grid.toRows)
def box27686_15_gram211_right : Option (Grid 12) := box27686_15_gram211_rightRows.map Grid.ofRows
theorem box27686_15_gram211_right_eq : splitChild? row27686Orientation.signs box27686_15_gram21_right 0 0 1 10 (114215972943548) true = box27686_15_gram211_right := by decide +kernel

theorem box27686_15_gram212_run : box27686_15_gram211_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram211_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram211_left

def box27686_15_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram211_left 0 0 3 7 (-32289935085452) false).map Grid.toRows)
def box27686_15_gram212_left : Option (Grid 12) := box27686_15_gram212_leftRows.map Grid.ofRows
theorem box27686_15_gram212_left_eq : splitChild? row27686Orientation.signs box27686_15_gram211_left 0 0 3 7 (-32289935085452) false = box27686_15_gram212_left := by decide +kernel

def box27686_15_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram211_left 0 0 3 7 (-32289935085452) true).map Grid.toRows)
def box27686_15_gram212_right : Option (Grid 12) := box27686_15_gram212_rightRows.map Grid.ofRows
theorem box27686_15_gram212_right_eq : splitChild? row27686Orientation.signs box27686_15_gram211_left 0 0 3 7 (-32289935085452) true = box27686_15_gram212_right := by decide +kernel

def box27686_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram212_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_15_gram236_run0 : Option (Grid 12) := box27686_15_gram236_run0Rows.map Grid.ofRows
theorem box27686_15_gram236_run0_eq : (box27686_15_gram212_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_15_gram236_run0 := by decide +kernel

theorem box27686_15_gram236_run : box27686_15_gram212_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_15_gram236_run0 :=
  box27686_15_gram236_run0_eq

def box27686_15_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram236_run0 0 0 1 7 (-67952274218334) false).map Grid.toRows)
def box27686_15_gram236_left : Option (Grid 12) := box27686_15_gram236_leftRows.map Grid.ofRows
theorem box27686_15_gram236_left_eq : splitChild? row27686Orientation.signs box27686_15_gram236_run0 0 0 1 7 (-67952274218334) false = box27686_15_gram236_left := by decide +kernel

def box27686_15_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram236_run0 0 0 1 7 (-67952274218334) true).map Grid.toRows)
def box27686_15_gram236_right : Option (Grid 12) := box27686_15_gram236_rightRows.map Grid.ofRows
theorem box27686_15_gram236_right_eq : splitChild? row27686Orientation.signs box27686_15_gram236_run0 0 0 1 7 (-67952274218334) true = box27686_15_gram236_right := by decide +kernel

def box27686_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram236_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_15_gram272_run0 : Option (Grid 12) := box27686_15_gram272_run0Rows.map Grid.ofRows
theorem box27686_15_gram272_run0_eq : (box27686_15_gram236_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_15_gram272_run0 := by decide +kernel

theorem box27686_15_gram272_run : box27686_15_gram236_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_15_gram272_run0 :=
  box27686_15_gram272_run0_eq

def box27686_15_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram272_run0 0 0 1 10 (67952274218334) false).map Grid.toRows)
def box27686_15_gram272_left : Option (Grid 12) := box27686_15_gram272_leftRows.map Grid.ofRows
theorem box27686_15_gram272_left_eq : splitChild? row27686Orientation.signs box27686_15_gram272_run0 0 0 1 10 (67952274218334) false = box27686_15_gram272_left := by decide +kernel

def box27686_15_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram272_run0 0 0 1 10 (67952274218334) true).map Grid.toRows)
def box27686_15_gram272_right : Option (Grid 12) := box27686_15_gram272_rightRows.map Grid.ofRows
theorem box27686_15_gram272_right_eq : splitChild? row27686Orientation.signs box27686_15_gram272_run0 0 0 1 10 (67952274218334) true = box27686_15_gram272_right := by decide +kernel

theorem box27686_15_gram293_run : box27686_15_gram211_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram211_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram211_right

def box27686_15_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram211_right 0 0 3 7 (-32289935085452) false).map Grid.toRows)
def box27686_15_gram293_left : Option (Grid 12) := box27686_15_gram293_leftRows.map Grid.ofRows
theorem box27686_15_gram293_left_eq : splitChild? row27686Orientation.signs box27686_15_gram211_right 0 0 3 7 (-32289935085452) false = box27686_15_gram293_left := by decide +kernel

def box27686_15_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram211_right 0 0 3 7 (-32289935085452) true).map Grid.toRows)
def box27686_15_gram293_right : Option (Grid 12) := box27686_15_gram293_rightRows.map Grid.ofRows
theorem box27686_15_gram293_right_eq : splitChild? row27686Orientation.signs box27686_15_gram211_right 0 0 3 7 (-32289935085452) true = box27686_15_gram293_right := by decide +kernel

def box27686_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram293_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_15_gram307_run0 : Option (Grid 12) := box27686_15_gram307_run0Rows.map Grid.ofRows
theorem box27686_15_gram307_run0_eq : (box27686_15_gram293_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_15_gram307_run0 := by decide +kernel

theorem box27686_15_gram307_run : box27686_15_gram293_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_15_gram307_run0 :=
  box27686_15_gram307_run0_eq

def box27686_15_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram307_run0 0 0 1 7 (-67952274218334) false).map Grid.toRows)
def box27686_15_gram307_left : Option (Grid 12) := box27686_15_gram307_leftRows.map Grid.ofRows
theorem box27686_15_gram307_left_eq : splitChild? row27686Orientation.signs box27686_15_gram307_run0 0 0 1 7 (-67952274218334) false = box27686_15_gram307_left := by decide +kernel

def box27686_15_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram307_run0 0 0 1 7 (-67952274218334) true).map Grid.toRows)
def box27686_15_gram307_right : Option (Grid 12) := box27686_15_gram307_rightRows.map Grid.ofRows
theorem box27686_15_gram307_right_eq : splitChild? row27686Orientation.signs box27686_15_gram307_run0 0 0 1 7 (-67952274218334) true = box27686_15_gram307_right := by decide +kernel

theorem box27686_15_gram308_run : box27686_15_gram307_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram307_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram307_left

def box27686_15_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram307_left 0 0 1 10 (160479671668762) false).map Grid.toRows)
def box27686_15_gram308_left : Option (Grid 12) := box27686_15_gram308_leftRows.map Grid.ofRows
theorem box27686_15_gram308_left_eq : splitChild? row27686Orientation.signs box27686_15_gram307_left 0 0 1 10 (160479671668762) false = box27686_15_gram308_left := by decide +kernel

def box27686_15_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram307_left 0 0 1 10 (160479671668762) true).map Grid.toRows)
def box27686_15_gram308_right : Option (Grid 12) := box27686_15_gram308_rightRows.map Grid.ofRows
theorem box27686_15_gram308_right_eq : splitChild? row27686Orientation.signs box27686_15_gram307_left 0 0 1 10 (160479671668762) true = box27686_15_gram308_right := by decide +kernel

def box27686_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram308_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_15_gram309_run0 : Option (Grid 12) := box27686_15_gram309_run0Rows.map Grid.ofRows
theorem box27686_15_gram309_run0_eq : (box27686_15_gram308_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_15_gram309_run0 := by decide +kernel

theorem box27686_15_gram309_run : box27686_15_gram308_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_15_gram309_run0 :=
  box27686_15_gram309_run0_eq

def box27686_15_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram309_run0 0 0 3 7 (-8386604537509) false).map Grid.toRows)
def box27686_15_gram309_left : Option (Grid 12) := box27686_15_gram309_leftRows.map Grid.ofRows
theorem box27686_15_gram309_left_eq : splitChild? row27686Orientation.signs box27686_15_gram309_run0 0 0 3 7 (-8386604537509) false = box27686_15_gram309_left := by decide +kernel

def box27686_15_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram309_run0 0 0 3 7 (-8386604537509) true).map Grid.toRows)
def box27686_15_gram309_right : Option (Grid 12) := box27686_15_gram309_rightRows.map Grid.ofRows
theorem box27686_15_gram309_right_eq : splitChild? row27686Orientation.signs box27686_15_gram309_run0 0 0 3 7 (-8386604537509) true = box27686_15_gram309_right := by decide +kernel

def box27686_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram309_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_15_gram310_run0 : Option (Grid 12) := box27686_15_gram310_run0Rows.map Grid.ofRows
theorem box27686_15_gram310_run0_eq : (box27686_15_gram309_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_15_gram310_run0 := by decide +kernel

theorem box27686_15_gram310_run : box27686_15_gram309_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_15_gram310_run0 :=
  box27686_15_gram310_run0_eq

def box27686_15_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram310_run0 0 0 1 7 (-91084123580941) false).map Grid.toRows)
def box27686_15_gram310_left : Option (Grid 12) := box27686_15_gram310_leftRows.map Grid.ofRows
theorem box27686_15_gram310_left_eq : splitChild? row27686Orientation.signs box27686_15_gram310_run0 0 0 1 7 (-91084123580941) false = box27686_15_gram310_left := by decide +kernel

def box27686_15_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram310_run0 0 0 1 7 (-91084123580941) true).map Grid.toRows)
def box27686_15_gram310_right : Option (Grid 12) := box27686_15_gram310_rightRows.map Grid.ofRows
theorem box27686_15_gram310_right_eq : splitChild? row27686Orientation.signs box27686_15_gram310_run0 0 0 1 7 (-91084123580941) true = box27686_15_gram310_right := by decide +kernel

def box27686_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram310_right.bind (run row27686Orientation.signs 7 0x92303270a9749574a47197317031))).map Grid.toRows)
def box27686_15_gram336_run0 : Option (Grid 12) := box27686_15_gram336_run0Rows.map Grid.ofRows
theorem box27686_15_gram336_run0_eq : (box27686_15_gram310_right.bind (run row27686Orientation.signs 7 0x92303270a9749574a47197317031)) = box27686_15_gram336_run0 := by decide +kernel

theorem box27686_15_gram336_run : box27686_15_gram310_right.bind (run row27686Orientation.signs 7 0x92303270a9749574a47197317031) = box27686_15_gram336_run0 :=
  box27686_15_gram336_run0_eq

def box27686_15_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram336_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
def box27686_15_gram336_left : Option (Grid 12) := box27686_15_gram336_leftRows.map Grid.ofRows
theorem box27686_15_gram336_left_eq : splitChild? row27686Orientation.signs box27686_15_gram336_run0 0 0 1 10 (137347822306155) false = box27686_15_gram336_left := by decide +kernel

def box27686_15_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram336_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
def box27686_15_gram336_right : Option (Grid 12) := box27686_15_gram336_rightRows.map Grid.ofRows
theorem box27686_15_gram336_right_eq : splitChild? row27686Orientation.signs box27686_15_gram336_run0 0 0 1 10 (137347822306155) true = box27686_15_gram336_right := by decide +kernel

theorem box27686_15_gram361_run : box27686_15_gram309_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram309_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram309_right

def box27686_15_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram309_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
def box27686_15_gram361_left : Option (Grid 12) := box27686_15_gram361_leftRows.map Grid.ofRows
theorem box27686_15_gram361_left_eq : splitChild? row27686Orientation.signs box27686_15_gram309_right 0 0 1 7 (-91084123580941) false = box27686_15_gram361_left := by decide +kernel

def box27686_15_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram309_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
def box27686_15_gram361_right : Option (Grid 12) := box27686_15_gram361_rightRows.map Grid.ofRows
theorem box27686_15_gram361_right_eq : splitChild? row27686Orientation.signs box27686_15_gram309_right 0 0 1 7 (-91084123580941) true = box27686_15_gram361_right := by decide +kernel

def box27686_15_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram361_left.bind (run row27686Orientation.signs 6 0x9230914343713270437575a1))).map Grid.toRows)
def box27686_15_gram362_run0 : Option (Grid 12) := box27686_15_gram362_run0Rows.map Grid.ofRows
theorem box27686_15_gram362_run0_eq : (box27686_15_gram361_left.bind (run row27686Orientation.signs 6 0x9230914343713270437575a1)) = box27686_15_gram362_run0 := by decide +kernel

theorem box27686_15_gram362_run : box27686_15_gram361_left.bind (run row27686Orientation.signs 6 0x9230914343713270437575a1) = box27686_15_gram362_run0 :=
  box27686_15_gram362_run0_eq

def box27686_15_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram362_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
def box27686_15_gram362_left : Option (Grid 12) := box27686_15_gram362_leftRows.map Grid.ofRows
theorem box27686_15_gram362_left_eq : splitChild? row27686Orientation.signs box27686_15_gram362_run0 0 0 1 10 (137347822306155) false = box27686_15_gram362_left := by decide +kernel

def box27686_15_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram362_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
def box27686_15_gram362_right : Option (Grid 12) := box27686_15_gram362_rightRows.map Grid.ofRows
theorem box27686_15_gram362_right_eq : splitChild? row27686Orientation.signs box27686_15_gram362_run0 0 0 1 10 (137347822306155) true = box27686_15_gram362_right := by decide +kernel

def box27686_15_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram362_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_15_gram372_run0 : Option (Grid 12) := box27686_15_gram372_run0Rows.map Grid.ofRows
theorem box27686_15_gram372_run0_eq : (box27686_15_gram362_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_15_gram372_run0 := by decide +kernel

theorem box27686_15_gram372_run : box27686_15_gram362_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_15_gram372_run0 :=
  box27686_15_gram372_run0_eq

def box27686_15_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram372_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
def box27686_15_gram372_left : Option (Grid 12) := box27686_15_gram372_leftRows.map Grid.ofRows
theorem box27686_15_gram372_left_eq : splitChild? row27686Orientation.signs box27686_15_gram372_run0 0 0 3 7 (3565060736462) false = box27686_15_gram372_left := by decide +kernel

def box27686_15_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram372_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
def box27686_15_gram372_right : Option (Grid 12) := box27686_15_gram372_rightRows.map Grid.ofRows
theorem box27686_15_gram372_right_eq : splitChild? row27686Orientation.signs box27686_15_gram372_run0 0 0 3 7 (3565060736462) true = box27686_15_gram372_right := by decide +kernel

def box27686_15_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram361_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031))).map Grid.toRows)
def box27686_15_gram401_run0 : Option (Grid 12) := box27686_15_gram401_run0Rows.map Grid.ofRows
theorem box27686_15_gram401_run0_eq : (box27686_15_gram361_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031)) = box27686_15_gram401_run0 := by decide +kernel

theorem box27686_15_gram401_run : box27686_15_gram361_right.bind (run row27686Orientation.signs 8 0x92309541327043a7a4715471a3717031) = box27686_15_gram401_run0 :=
  box27686_15_gram401_run0_eq

def box27686_15_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram401_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
def box27686_15_gram401_left : Option (Grid 12) := box27686_15_gram401_leftRows.map Grid.ofRows
theorem box27686_15_gram401_left_eq : splitChild? row27686Orientation.signs box27686_15_gram401_run0 0 0 1 10 (137347822306155) false = box27686_15_gram401_left := by decide +kernel

def box27686_15_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram401_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
def box27686_15_gram401_right : Option (Grid 12) := box27686_15_gram401_rightRows.map Grid.ofRows
theorem box27686_15_gram401_right_eq : splitChild? row27686Orientation.signs box27686_15_gram401_run0 0 0 1 10 (137347822306155) true = box27686_15_gram401_right := by decide +kernel

def box27686_15_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram401_right.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
def box27686_15_gram417_run0 : Option (Grid 12) := box27686_15_gram417_run0Rows.map Grid.ofRows
theorem box27686_15_gram417_run0_eq : (box27686_15_gram401_right.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_15_gram417_run0 := by decide +kernel

theorem box27686_15_gram417_run : box27686_15_gram401_right.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_15_gram417_run0 :=
  box27686_15_gram417_run0_eq

def box27686_15_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram417_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
def box27686_15_gram417_left : Option (Grid 12) := box27686_15_gram417_leftRows.map Grid.ofRows
theorem box27686_15_gram417_left_eq : splitChild? row27686Orientation.signs box27686_15_gram417_run0 0 0 3 7 (3565060736462) false = box27686_15_gram417_left := by decide +kernel

def box27686_15_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram417_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
def box27686_15_gram417_right : Option (Grid 12) := box27686_15_gram417_rightRows.map Grid.ofRows
theorem box27686_15_gram417_right_eq : splitChild? row27686Orientation.signs box27686_15_gram417_run0 0 0 3 7 (3565060736462) true = box27686_15_gram417_right := by decide +kernel

def box27686_15_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram308_right.bind (run row27686Orientation.signs 4 0x9541547175a1a351))).map Grid.toRows)
def box27686_15_gram432_run0 : Option (Grid 12) := box27686_15_gram432_run0Rows.map Grid.ofRows
theorem box27686_15_gram432_run0_eq : (box27686_15_gram308_right.bind (run row27686Orientation.signs 4 0x9541547175a1a351)) = box27686_15_gram432_run0 := by decide +kernel

theorem box27686_15_gram432_run : box27686_15_gram308_right.bind (run row27686Orientation.signs 4 0x9541547175a1a351) = box27686_15_gram432_run0 :=
  box27686_15_gram432_run0_eq

def box27686_15_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram432_run0 0 0 3 7 (-8386604537509) false).map Grid.toRows)
def box27686_15_gram432_left : Option (Grid 12) := box27686_15_gram432_leftRows.map Grid.ofRows
theorem box27686_15_gram432_left_eq : splitChild? row27686Orientation.signs box27686_15_gram432_run0 0 0 3 7 (-8386604537509) false = box27686_15_gram432_left := by decide +kernel

def box27686_15_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram432_run0 0 0 3 7 (-8386604537509) true).map Grid.toRows)
def box27686_15_gram432_right : Option (Grid 12) := box27686_15_gram432_rightRows.map Grid.ofRows
theorem box27686_15_gram432_right_eq : splitChild? row27686Orientation.signs box27686_15_gram432_run0 0 0 3 7 (-8386604537509) true = box27686_15_gram432_right := by decide +kernel

def box27686_15_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram307_right.bind (run row27686Orientation.signs 7 0x21733210217321303270a1737031))).map Grid.toRows)
def box27686_15_gram457_run0 : Option (Grid 12) := box27686_15_gram457_run0Rows.map Grid.ofRows
theorem box27686_15_gram457_run0_eq : (box27686_15_gram307_right.bind (run row27686Orientation.signs 7 0x21733210217321303270a1737031)) = box27686_15_gram457_run0 := by decide +kernel

theorem box27686_15_gram457_run : box27686_15_gram307_right.bind (run row27686Orientation.signs 7 0x21733210217321303270a1737031) = box27686_15_gram457_run0 :=
  box27686_15_gram457_run0_eq

def box27686_15_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram457_run0 0 0 1 10 (145932354076754) false).map Grid.toRows)
def box27686_15_gram457_left : Option (Grid 12) := box27686_15_gram457_leftRows.map Grid.ofRows
theorem box27686_15_gram457_left_eq : splitChild? row27686Orientation.signs box27686_15_gram457_run0 0 0 1 10 (145932354076754) false = box27686_15_gram457_left := by decide +kernel

def box27686_15_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram457_run0 0 0 1 10 (145932354076754) true).map Grid.toRows)
def box27686_15_gram457_right : Option (Grid 12) := box27686_15_gram457_rightRows.map Grid.ofRows
theorem box27686_15_gram457_right_eq : splitChild? row27686Orientation.signs box27686_15_gram457_run0 0 0 1 10 (145932354076754) true = box27686_15_gram457_right := by decide +kernel

theorem box27686_15_gram482_run : box27686_15_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram0_right

def box27686_15_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram0_right 0 0 3 7 (111130048202205) false).map Grid.toRows)
def box27686_15_gram482_left : Option (Grid 12) := box27686_15_gram482_leftRows.map Grid.ofRows
theorem box27686_15_gram482_left_eq : splitChild? row27686Orientation.signs box27686_15_gram0_right 0 0 3 7 (111130048202205) false = box27686_15_gram482_left := by decide +kernel

def box27686_15_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram0_right 0 0 3 7 (111130048202205) true).map Grid.toRows)
def box27686_15_gram482_right : Option (Grid 12) := box27686_15_gram482_rightRows.map Grid.ofRows
theorem box27686_15_gram482_right_eq : splitChild? row27686Orientation.signs box27686_15_gram0_right 0 0 3 7 (111130048202205) true = box27686_15_gram482_right := by decide +kernel

theorem box27686_15_gram483_run : box27686_15_gram482_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram482_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram482_left

def box27686_15_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram482_left 0 0 1 7 (-114215972943548) false).map Grid.toRows)
def box27686_15_gram483_left : Option (Grid 12) := box27686_15_gram483_leftRows.map Grid.ofRows
theorem box27686_15_gram483_left_eq : splitChild? row27686Orientation.signs box27686_15_gram482_left 0 0 1 7 (-114215972943548) false = box27686_15_gram483_left := by decide +kernel

def box27686_15_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram482_left 0 0 1 7 (-114215972943548) true).map Grid.toRows)
def box27686_15_gram483_right : Option (Grid 12) := box27686_15_gram483_rightRows.map Grid.ofRows
theorem box27686_15_gram483_right_eq : splitChild? row27686Orientation.signs box27686_15_gram482_left 0 0 1 7 (-114215972943548) true = box27686_15_gram483_right := by decide +kernel

def box27686_15_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram483_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_15_gram484_run0 : Option (Grid 12) := box27686_15_gram484_run0Rows.map Grid.ofRows
theorem box27686_15_gram484_run0_eq : (box27686_15_gram483_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_15_gram484_run0 := by decide +kernel

theorem box27686_15_gram484_run : box27686_15_gram483_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_15_gram484_run0 :=
  box27686_15_gram484_run0_eq

def box27686_15_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram484_run0 0 0 1 10 (114215972943548) false).map Grid.toRows)
def box27686_15_gram484_left : Option (Grid 12) := box27686_15_gram484_leftRows.map Grid.ofRows
theorem box27686_15_gram484_left_eq : splitChild? row27686Orientation.signs box27686_15_gram484_run0 0 0 1 10 (114215972943548) false = box27686_15_gram484_left := by decide +kernel

def box27686_15_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram484_run0 0 0 1 10 (114215972943548) true).map Grid.toRows)
def box27686_15_gram484_right : Option (Grid 12) := box27686_15_gram484_rightRows.map Grid.ofRows
theorem box27686_15_gram484_right_eq : splitChild? row27686Orientation.signs box27686_15_gram484_run0 0 0 1 10 (114215972943548) true = box27686_15_gram484_right := by decide +kernel

theorem box27686_15_gram563_run : box27686_15_gram483_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram483_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram483_right

def box27686_15_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram483_right 0 0 1 10 (114215972943548) false).map Grid.toRows)
def box27686_15_gram563_left : Option (Grid 12) := box27686_15_gram563_leftRows.map Grid.ofRows
theorem box27686_15_gram563_left_eq : splitChild? row27686Orientation.signs box27686_15_gram483_right 0 0 1 10 (114215972943548) false = box27686_15_gram563_left := by decide +kernel

def box27686_15_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram483_right 0 0 1 10 (114215972943548) true).map Grid.toRows)
def box27686_15_gram563_right : Option (Grid 12) := box27686_15_gram563_rightRows.map Grid.ofRows
theorem box27686_15_gram563_right_eq : splitChild? row27686Orientation.signs box27686_15_gram483_right 0 0 1 10 (114215972943548) true = box27686_15_gram563_right := by decide +kernel

theorem box27686_15_gram564_run : box27686_15_gram563_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram563_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram563_left

def box27686_15_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram563_left 0 0 3 7 (63323387106319) false).map Grid.toRows)
def box27686_15_gram564_left : Option (Grid 12) := box27686_15_gram564_leftRows.map Grid.ofRows
theorem box27686_15_gram564_left_eq : splitChild? row27686Orientation.signs box27686_15_gram563_left 0 0 3 7 (63323387106319) false = box27686_15_gram564_left := by decide +kernel

def box27686_15_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram563_left 0 0 3 7 (63323387106319) true).map Grid.toRows)
def box27686_15_gram564_right : Option (Grid 12) := box27686_15_gram564_rightRows.map Grid.ofRows
theorem box27686_15_gram564_right_eq : splitChild? row27686Orientation.signs box27686_15_gram563_left 0 0 3 7 (63323387106319) true = box27686_15_gram564_right := by decide +kernel

theorem box27686_15_gram565_run : box27686_15_gram564_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram564_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram564_left

def box27686_15_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram564_left 0 0 1 7 (-67952274218334) false).map Grid.toRows)
def box27686_15_gram565_left : Option (Grid 12) := box27686_15_gram565_leftRows.map Grid.ofRows
theorem box27686_15_gram565_left_eq : splitChild? row27686Orientation.signs box27686_15_gram564_left 0 0 1 7 (-67952274218334) false = box27686_15_gram565_left := by decide +kernel

def box27686_15_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram564_left 0 0 1 7 (-67952274218334) true).map Grid.toRows)
def box27686_15_gram565_right : Option (Grid 12) := box27686_15_gram565_rightRows.map Grid.ofRows
theorem box27686_15_gram565_right_eq : splitChild? row27686Orientation.signs box27686_15_gram564_left 0 0 1 7 (-67952274218334) true = box27686_15_gram565_right := by decide +kernel

theorem box27686_15_gram609_run : box27686_15_gram565_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram565_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram565_right

def box27686_15_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram565_right 0 0 1 10 (67952274218334) false).map Grid.toRows)
def box27686_15_gram609_left : Option (Grid 12) := box27686_15_gram609_leftRows.map Grid.ofRows
theorem box27686_15_gram609_left_eq : splitChild? row27686Orientation.signs box27686_15_gram565_right 0 0 1 10 (67952274218334) false = box27686_15_gram609_left := by decide +kernel

def box27686_15_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram565_right 0 0 1 10 (67952274218334) true).map Grid.toRows)
def box27686_15_gram609_right : Option (Grid 12) := box27686_15_gram609_rightRows.map Grid.ofRows
theorem box27686_15_gram609_right_eq : splitChild? row27686Orientation.signs box27686_15_gram565_right 0 0 1 10 (67952274218334) true = box27686_15_gram609_right := by decide +kernel

theorem box27686_15_gram627_run : box27686_15_gram609_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram609_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram609_right

def box27686_15_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram609_right 0 0 3 7 (39420056558376) false).map Grid.toRows)
def box27686_15_gram627_left : Option (Grid 12) := box27686_15_gram627_leftRows.map Grid.ofRows
theorem box27686_15_gram627_left_eq : splitChild? row27686Orientation.signs box27686_15_gram609_right 0 0 3 7 (39420056558376) false = box27686_15_gram627_left := by decide +kernel

def box27686_15_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram609_right 0 0 3 7 (39420056558376) true).map Grid.toRows)
def box27686_15_gram627_right : Option (Grid 12) := box27686_15_gram627_rightRows.map Grid.ofRows
theorem box27686_15_gram627_right_eq : splitChild? row27686Orientation.signs box27686_15_gram609_right 0 0 3 7 (39420056558376) true = box27686_15_gram627_right := by decide +kernel

theorem box27686_15_gram645_run : box27686_15_gram627_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram627_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram627_right

def box27686_15_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram627_right 0 0 1 7 (-44820424855727) false).map Grid.toRows)
def box27686_15_gram645_left : Option (Grid 12) := box27686_15_gram645_leftRows.map Grid.ofRows
theorem box27686_15_gram645_left_eq : splitChild? row27686Orientation.signs box27686_15_gram627_right 0 0 1 7 (-44820424855727) false = box27686_15_gram645_left := by decide +kernel

def box27686_15_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram627_right 0 0 1 7 (-44820424855727) true).map Grid.toRows)
def box27686_15_gram645_right : Option (Grid 12) := box27686_15_gram645_rightRows.map Grid.ofRows
theorem box27686_15_gram645_right_eq : splitChild? row27686Orientation.signs box27686_15_gram627_right 0 0 1 7 (-44820424855727) true = box27686_15_gram645_right := by decide +kernel

theorem box27686_15_gram670_run : box27686_15_gram564_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram564_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram564_right

def box27686_15_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram564_right 0 0 1 7 (-67952274218334) false).map Grid.toRows)
def box27686_15_gram670_left : Option (Grid 12) := box27686_15_gram670_leftRows.map Grid.ofRows
theorem box27686_15_gram670_left_eq : splitChild? row27686Orientation.signs box27686_15_gram564_right 0 0 1 7 (-67952274218334) false = box27686_15_gram670_left := by decide +kernel

def box27686_15_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram564_right 0 0 1 7 (-67952274218334) true).map Grid.toRows)
def box27686_15_gram670_right : Option (Grid 12) := box27686_15_gram670_rightRows.map Grid.ofRows
theorem box27686_15_gram670_right_eq : splitChild? row27686Orientation.signs box27686_15_gram564_right 0 0 1 7 (-67952274218334) true = box27686_15_gram670_right := by decide +kernel

theorem box27686_15_gram718_run : box27686_15_gram670_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram670_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram670_right

def box27686_15_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram670_right 0 0 1 10 (67952274218334) false).map Grid.toRows)
def box27686_15_gram718_left : Option (Grid 12) := box27686_15_gram718_leftRows.map Grid.ofRows
theorem box27686_15_gram718_left_eq : splitChild? row27686Orientation.signs box27686_15_gram670_right 0 0 1 10 (67952274218334) false = box27686_15_gram718_left := by decide +kernel

def box27686_15_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram670_right 0 0 1 10 (67952274218334) true).map Grid.toRows)
def box27686_15_gram718_right : Option (Grid 12) := box27686_15_gram718_rightRows.map Grid.ofRows
theorem box27686_15_gram718_right_eq : splitChild? row27686Orientation.signs box27686_15_gram670_right 0 0 1 10 (67952274218334) true = box27686_15_gram718_right := by decide +kernel

def box27686_15_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram718_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_15_gram719_run0 : Option (Grid 12) := box27686_15_gram719_run0Rows.map Grid.ofRows
theorem box27686_15_gram719_run0_eq : (box27686_15_gram718_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_15_gram719_run0 := by decide +kernel

theorem box27686_15_gram719_run : box27686_15_gram718_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_15_gram719_run0 :=
  box27686_15_gram719_run0_eq

def box27686_15_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram719_run0 0 0 3 7 (87226717654262) false).map Grid.toRows)
def box27686_15_gram719_left : Option (Grid 12) := box27686_15_gram719_leftRows.map Grid.ofRows
theorem box27686_15_gram719_left_eq : splitChild? row27686Orientation.signs box27686_15_gram719_run0 0 0 3 7 (87226717654262) false = box27686_15_gram719_left := by decide +kernel

def box27686_15_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram719_run0 0 0 3 7 (87226717654262) true).map Grid.toRows)
def box27686_15_gram719_right : Option (Grid 12) := box27686_15_gram719_rightRows.map Grid.ofRows
theorem box27686_15_gram719_right_eq : splitChild? row27686Orientation.signs box27686_15_gram719_run0 0 0 3 7 (87226717654262) true = box27686_15_gram719_right := by decide +kernel

theorem box27686_15_gram766_run : box27686_15_gram718_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram718_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram718_right

def box27686_15_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram718_right 0 0 3 7 (87226717654262) false).map Grid.toRows)
def box27686_15_gram766_left : Option (Grid 12) := box27686_15_gram766_leftRows.map Grid.ofRows
theorem box27686_15_gram766_left_eq : splitChild? row27686Orientation.signs box27686_15_gram718_right 0 0 3 7 (87226717654262) false = box27686_15_gram766_left := by decide +kernel

def box27686_15_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram718_right 0 0 3 7 (87226717654262) true).map Grid.toRows)
def box27686_15_gram766_right : Option (Grid 12) := box27686_15_gram766_rightRows.map Grid.ofRows
theorem box27686_15_gram766_right_eq : splitChild? row27686Orientation.signs box27686_15_gram718_right 0 0 3 7 (87226717654262) true = box27686_15_gram766_right := by decide +kernel

theorem box27686_15_gram767_run : box27686_15_gram766_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram766_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram766_left

def box27686_15_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram766_left 0 0 1 7 (-44820424855727) false).map Grid.toRows)
def box27686_15_gram767_left : Option (Grid 12) := box27686_15_gram767_leftRows.map Grid.ofRows
theorem box27686_15_gram767_left_eq : splitChild? row27686Orientation.signs box27686_15_gram766_left 0 0 1 7 (-44820424855727) false = box27686_15_gram767_left := by decide +kernel

def box27686_15_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram766_left 0 0 1 7 (-44820424855727) true).map Grid.toRows)
def box27686_15_gram767_right : Option (Grid 12) := box27686_15_gram767_rightRows.map Grid.ofRows
theorem box27686_15_gram767_right_eq : splitChild? row27686Orientation.signs box27686_15_gram766_left 0 0 1 7 (-44820424855727) true = box27686_15_gram767_right := by decide +kernel

theorem box27686_15_gram775_run : box27686_15_gram767_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram767_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram767_right

def box27686_15_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram767_right 0 0 1 10 (91084123580941) false).map Grid.toRows)
def box27686_15_gram775_left : Option (Grid 12) := box27686_15_gram775_leftRows.map Grid.ofRows
theorem box27686_15_gram775_left_eq : splitChild? row27686Orientation.signs box27686_15_gram767_right 0 0 1 10 (91084123580941) false = box27686_15_gram775_left := by decide +kernel

def box27686_15_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram767_right 0 0 1 10 (91084123580941) true).map Grid.toRows)
def box27686_15_gram775_right : Option (Grid 12) := box27686_15_gram775_rightRows.map Grid.ofRows
theorem box27686_15_gram775_right_eq : splitChild? row27686Orientation.signs box27686_15_gram767_right 0 0 1 10 (91084123580941) true = box27686_15_gram775_right := by decide +kernel

theorem box27686_15_gram812_run : box27686_15_gram766_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram766_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram766_right

def box27686_15_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram766_right 0 0 1 7 (-44820424855727) false).map Grid.toRows)
def box27686_15_gram812_left : Option (Grid 12) := box27686_15_gram812_leftRows.map Grid.ofRows
theorem box27686_15_gram812_left_eq : splitChild? row27686Orientation.signs box27686_15_gram766_right 0 0 1 7 (-44820424855727) false = box27686_15_gram812_left := by decide +kernel

def box27686_15_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram766_right 0 0 1 7 (-44820424855727) true).map Grid.toRows)
def box27686_15_gram812_right : Option (Grid 12) := box27686_15_gram812_rightRows.map Grid.ofRows
theorem box27686_15_gram812_right_eq : splitChild? row27686Orientation.signs box27686_15_gram766_right 0 0 1 7 (-44820424855727) true = box27686_15_gram812_right := by decide +kernel

theorem box27686_15_gram822_run : box27686_15_gram812_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram812_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram812_right

def box27686_15_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram812_right 0 0 1 10 (91084123580941) false).map Grid.toRows)
def box27686_15_gram822_left : Option (Grid 12) := box27686_15_gram822_leftRows.map Grid.ofRows
theorem box27686_15_gram822_left_eq : splitChild? row27686Orientation.signs box27686_15_gram812_right 0 0 1 10 (91084123580941) false = box27686_15_gram822_left := by decide +kernel

def box27686_15_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram812_right 0 0 1 10 (91084123580941) true).map Grid.toRows)
def box27686_15_gram822_right : Option (Grid 12) := box27686_15_gram822_rightRows.map Grid.ofRows
theorem box27686_15_gram822_right_eq : splitChild? row27686Orientation.signs box27686_15_gram812_right 0 0 1 10 (91084123580941) true = box27686_15_gram822_right := by decide +kernel

def box27686_15_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram822_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_15_gram823_run0 : Option (Grid 12) := box27686_15_gram823_run0Rows.map Grid.ofRows
theorem box27686_15_gram823_run0_eq : (box27686_15_gram822_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_15_gram823_run0 := by decide +kernel

theorem box27686_15_gram823_run : box27686_15_gram822_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_15_gram823_run0 :=
  box27686_15_gram823_run0_eq

def box27686_15_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram823_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
def box27686_15_gram823_left : Option (Grid 12) := box27686_15_gram823_leftRows.map Grid.ofRows
theorem box27686_15_gram823_left_eq : splitChild? row27686Orientation.signs box27686_15_gram823_run0 0 0 3 7 (99178382928233) false = box27686_15_gram823_left := by decide +kernel

def box27686_15_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram823_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
def box27686_15_gram823_right : Option (Grid 12) := box27686_15_gram823_rightRows.map Grid.ofRows
theorem box27686_15_gram823_right_eq : splitChild? row27686Orientation.signs box27686_15_gram823_run0 0 0 3 7 (99178382928233) true = box27686_15_gram823_right := by decide +kernel

theorem box27686_15_gram850_run : box27686_15_gram822_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram822_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram822_right

def box27686_15_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram822_right 0 0 3 7 (99178382928233) false).map Grid.toRows)
def box27686_15_gram850_left : Option (Grid 12) := box27686_15_gram850_leftRows.map Grid.ofRows
theorem box27686_15_gram850_left_eq : splitChild? row27686Orientation.signs box27686_15_gram822_right 0 0 3 7 (99178382928233) false = box27686_15_gram850_left := by decide +kernel

def box27686_15_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram822_right 0 0 3 7 (99178382928233) true).map Grid.toRows)
def box27686_15_gram850_right : Option (Grid 12) := box27686_15_gram850_rightRows.map Grid.ofRows
theorem box27686_15_gram850_right_eq : splitChild? row27686Orientation.signs box27686_15_gram822_right 0 0 3 7 (99178382928233) true = box27686_15_gram850_right := by decide +kernel

theorem box27686_15_gram881_run : box27686_15_gram563_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram563_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram563_right

def box27686_15_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram563_right 0 0 3 7 (63323387106319) false).map Grid.toRows)
def box27686_15_gram881_left : Option (Grid 12) := box27686_15_gram881_leftRows.map Grid.ofRows
theorem box27686_15_gram881_left_eq : splitChild? row27686Orientation.signs box27686_15_gram563_right 0 0 3 7 (63323387106319) false = box27686_15_gram881_left := by decide +kernel

def box27686_15_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram563_right 0 0 3 7 (63323387106319) true).map Grid.toRows)
def box27686_15_gram881_right : Option (Grid 12) := box27686_15_gram881_rightRows.map Grid.ofRows
theorem box27686_15_gram881_right_eq : splitChild? row27686Orientation.signs box27686_15_gram563_right 0 0 3 7 (63323387106319) true = box27686_15_gram881_right := by decide +kernel

theorem box27686_15_gram882_run : box27686_15_gram881_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram881_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram881_left

def box27686_15_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram881_left 0 0 1 7 (-67952274218334) false).map Grid.toRows)
def box27686_15_gram882_left : Option (Grid 12) := box27686_15_gram882_leftRows.map Grid.ofRows
theorem box27686_15_gram882_left_eq : splitChild? row27686Orientation.signs box27686_15_gram881_left 0 0 1 7 (-67952274218334) false = box27686_15_gram882_left := by decide +kernel

def box27686_15_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram881_left 0 0 1 7 (-67952274218334) true).map Grid.toRows)
def box27686_15_gram882_right : Option (Grid 12) := box27686_15_gram882_rightRows.map Grid.ofRows
theorem box27686_15_gram882_right_eq : splitChild? row27686Orientation.signs box27686_15_gram881_left 0 0 1 7 (-67952274218334) true = box27686_15_gram882_right := by decide +kernel

theorem box27686_15_gram883_run : box27686_15_gram882_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram882_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram882_left

def box27686_15_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram882_left 0 0 1 10 (160479671668762) false).map Grid.toRows)
def box27686_15_gram883_left : Option (Grid 12) := box27686_15_gram883_leftRows.map Grid.ofRows
theorem box27686_15_gram883_left_eq : splitChild? row27686Orientation.signs box27686_15_gram882_left 0 0 1 10 (160479671668762) false = box27686_15_gram883_left := by decide +kernel

def box27686_15_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram882_left 0 0 1 10 (160479671668762) true).map Grid.toRows)
def box27686_15_gram883_right : Option (Grid 12) := box27686_15_gram883_rightRows.map Grid.ofRows
theorem box27686_15_gram883_right_eq : splitChild? row27686Orientation.signs box27686_15_gram882_left 0 0 1 10 (160479671668762) true = box27686_15_gram883_right := by decide +kernel

def box27686_15_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram883_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_15_gram884_run0 : Option (Grid 12) := box27686_15_gram884_run0Rows.map Grid.ofRows
theorem box27686_15_gram884_run0_eq : (box27686_15_gram883_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_15_gram884_run0 := by decide +kernel

theorem box27686_15_gram884_run : box27686_15_gram883_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_15_gram884_run0 :=
  box27686_15_gram884_run0_eq

def box27686_15_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram884_run0 0 0 3 7 (39420056558376) false).map Grid.toRows)
def box27686_15_gram884_left : Option (Grid 12) := box27686_15_gram884_leftRows.map Grid.ofRows
theorem box27686_15_gram884_left_eq : splitChild? row27686Orientation.signs box27686_15_gram884_run0 0 0 3 7 (39420056558376) false = box27686_15_gram884_left := by decide +kernel

def box27686_15_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram884_run0 0 0 3 7 (39420056558376) true).map Grid.toRows)
def box27686_15_gram884_right : Option (Grid 12) := box27686_15_gram884_rightRows.map Grid.ofRows
theorem box27686_15_gram884_right_eq : splitChild? row27686Orientation.signs box27686_15_gram884_run0 0 0 3 7 (39420056558376) true = box27686_15_gram884_right := by decide +kernel

theorem box27686_15_gram885_run : box27686_15_gram884_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram884_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram884_left

def box27686_15_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram884_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
def box27686_15_gram885_left : Option (Grid 12) := box27686_15_gram885_leftRows.map Grid.ofRows
theorem box27686_15_gram885_left_eq : splitChild? row27686Orientation.signs box27686_15_gram884_left 0 0 1 7 (-91084123580941) false = box27686_15_gram885_left := by decide +kernel

def box27686_15_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram884_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
def box27686_15_gram885_right : Option (Grid 12) := box27686_15_gram885_rightRows.map Grid.ofRows
theorem box27686_15_gram885_right_eq : splitChild? row27686Orientation.signs box27686_15_gram884_left 0 0 1 7 (-91084123580941) true = box27686_15_gram885_right := by decide +kernel

def box27686_15_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram885_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371))).map Grid.toRows)
def box27686_15_gram911_run0 : Option (Grid 12) := box27686_15_gram911_run0Rows.map Grid.ofRows
theorem box27686_15_gram911_run0_eq : (box27686_15_gram885_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371)) = box27686_15_gram911_run0 := by decide +kernel

theorem box27686_15_gram911_run : box27686_15_gram885_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371) = box27686_15_gram911_run0 :=
  box27686_15_gram911_run0_eq

def box27686_15_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram911_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
def box27686_15_gram911_left : Option (Grid 12) := box27686_15_gram911_leftRows.map Grid.ofRows
theorem box27686_15_gram911_left_eq : splitChild? row27686Orientation.signs box27686_15_gram911_run0 0 0 1 10 (137347822306155) false = box27686_15_gram911_left := by decide +kernel

def box27686_15_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram911_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
def box27686_15_gram911_right : Option (Grid 12) := box27686_15_gram911_rightRows.map Grid.ofRows
theorem box27686_15_gram911_right_eq : splitChild? row27686Orientation.signs box27686_15_gram911_run0 0 0 1 10 (137347822306155) true = box27686_15_gram911_right := by decide +kernel

theorem box27686_15_gram942_run : box27686_15_gram884_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram884_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram884_right

def box27686_15_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram884_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
def box27686_15_gram942_left : Option (Grid 12) := box27686_15_gram942_leftRows.map Grid.ofRows
theorem box27686_15_gram942_left_eq : splitChild? row27686Orientation.signs box27686_15_gram884_right 0 0 1 7 (-91084123580941) false = box27686_15_gram942_left := by decide +kernel

def box27686_15_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram884_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
def box27686_15_gram942_right : Option (Grid 12) := box27686_15_gram942_rightRows.map Grid.ofRows
theorem box27686_15_gram942_right_eq : splitChild? row27686Orientation.signs box27686_15_gram884_right 0 0 1 7 (-91084123580941) true = box27686_15_gram942_right := by decide +kernel

def box27686_15_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram942_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031))).map Grid.toRows)
def box27686_15_gram962_run0 : Option (Grid 12) := box27686_15_gram962_run0Rows.map Grid.ofRows
theorem box27686_15_gram962_run0_eq : (box27686_15_gram942_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031)) = box27686_15_gram962_run0 := by decide +kernel

theorem box27686_15_gram962_run : box27686_15_gram942_right.bind (run row27686Orientation.signs 6 0x954143a7a4715471a3717031) = box27686_15_gram962_run0 :=
  box27686_15_gram962_run0_eq

def box27686_15_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram962_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
def box27686_15_gram962_left : Option (Grid 12) := box27686_15_gram962_leftRows.map Grid.ofRows
theorem box27686_15_gram962_left_eq : splitChild? row27686Orientation.signs box27686_15_gram962_run0 0 0 1 10 (137347822306155) false = box27686_15_gram962_left := by decide +kernel

def box27686_15_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram962_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
def box27686_15_gram962_right : Option (Grid 12) := box27686_15_gram962_rightRows.map Grid.ofRows
theorem box27686_15_gram962_right_eq : splitChild? row27686Orientation.signs box27686_15_gram962_run0 0 0 1 10 (137347822306155) true = box27686_15_gram962_right := by decide +kernel

def box27686_15_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram883_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_15_gram987_run0 : Option (Grid 12) := box27686_15_gram987_run0Rows.map Grid.ofRows
theorem box27686_15_gram987_run0_eq : (box27686_15_gram883_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_15_gram987_run0 := by decide +kernel

theorem box27686_15_gram987_run : box27686_15_gram883_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_15_gram987_run0 :=
  box27686_15_gram987_run0_eq

def box27686_15_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram987_run0 0 0 3 7 (39420056558376) false).map Grid.toRows)
def box27686_15_gram987_left : Option (Grid 12) := box27686_15_gram987_leftRows.map Grid.ofRows
theorem box27686_15_gram987_left_eq : splitChild? row27686Orientation.signs box27686_15_gram987_run0 0 0 3 7 (39420056558376) false = box27686_15_gram987_left := by decide +kernel

def box27686_15_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram987_run0 0 0 3 7 (39420056558376) true).map Grid.toRows)
def box27686_15_gram987_right : Option (Grid 12) := box27686_15_gram987_rightRows.map Grid.ofRows
theorem box27686_15_gram987_right_eq : splitChild? row27686Orientation.signs box27686_15_gram987_run0 0 0 3 7 (39420056558376) true = box27686_15_gram987_right := by decide +kernel

theorem box27686_15_gram988_run : box27686_15_gram987_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram987_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram987_left

def box27686_15_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram987_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
def box27686_15_gram988_left : Option (Grid 12) := box27686_15_gram988_leftRows.map Grid.ofRows
theorem box27686_15_gram988_left_eq : splitChild? row27686Orientation.signs box27686_15_gram987_left 0 0 1 7 (-91084123580941) false = box27686_15_gram988_left := by decide +kernel

def box27686_15_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram987_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
def box27686_15_gram988_right : Option (Grid 12) := box27686_15_gram988_rightRows.map Grid.ofRows
theorem box27686_15_gram988_right_eq : splitChild? row27686Orientation.signs box27686_15_gram987_left 0 0 1 7 (-91084123580941) true = box27686_15_gram988_right := by decide +kernel

theorem box27686_15_gram1030_run : box27686_15_gram882_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram882_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram882_right

def box27686_15_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram882_right 0 0 1 10 (160341247443023) false).map Grid.toRows)
def box27686_15_gram1030_left : Option (Grid 12) := box27686_15_gram1030_leftRows.map Grid.ofRows
theorem box27686_15_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_15_gram882_right 0 0 1 10 (160341247443023) false = box27686_15_gram1030_left := by decide +kernel

def box27686_15_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram882_right 0 0 1 10 (160341247443023) true).map Grid.toRows)
def box27686_15_gram1030_right : Option (Grid 12) := box27686_15_gram1030_rightRows.map Grid.ofRows
theorem box27686_15_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_15_gram882_right 0 0 1 10 (160341247443023) true = box27686_15_gram1030_right := by decide +kernel

theorem box27686_15_gram1031_run : box27686_15_gram1030_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1030_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1030_left

def box27686_15_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1030_left 0 0 3 7 (39420056558376) false).map Grid.toRows)
def box27686_15_gram1031_left : Option (Grid 12) := box27686_15_gram1031_leftRows.map Grid.ofRows
theorem box27686_15_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1030_left 0 0 3 7 (39420056558376) false = box27686_15_gram1031_left := by decide +kernel

def box27686_15_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1030_left 0 0 3 7 (39420056558376) true).map Grid.toRows)
def box27686_15_gram1031_right : Option (Grid 12) := box27686_15_gram1031_rightRows.map Grid.ofRows
theorem box27686_15_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1030_left 0 0 3 7 (39420056558376) true = box27686_15_gram1031_right := by decide +kernel

def box27686_15_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1031_left.bind (run row27686Orientation.signs 10 0x2173213032102130321021733270213070327031))).map Grid.toRows)
def box27686_15_gram1032_run0 : Option (Grid 12) := box27686_15_gram1032_run0Rows.map Grid.ofRows
theorem box27686_15_gram1032_run0_eq : (box27686_15_gram1031_left.bind (run row27686Orientation.signs 10 0x2173213032102130321021733270213070327031)) = box27686_15_gram1032_run0 := by decide +kernel

theorem box27686_15_gram1032_run : box27686_15_gram1031_left.bind (run row27686Orientation.signs 10 0x2173213032102130321021733270213070327031) = box27686_15_gram1032_run0 :=
  box27686_15_gram1032_run0_eq

def box27686_15_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1032_run0 0 0 1 7 (-44820424855727) false).map Grid.toRows)
def box27686_15_gram1032_left : Option (Grid 12) := box27686_15_gram1032_leftRows.map Grid.ofRows
theorem box27686_15_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1032_run0 0 0 1 7 (-44820424855727) false = box27686_15_gram1032_left := by decide +kernel

def box27686_15_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1032_run0 0 0 1 7 (-44820424855727) true).map Grid.toRows)
def box27686_15_gram1032_right : Option (Grid 12) := box27686_15_gram1032_rightRows.map Grid.ofRows
theorem box27686_15_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1032_run0 0 0 1 7 (-44820424855727) true = box27686_15_gram1032_right := by decide +kernel

def box27686_15_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1032_left.bind (run row27686Orientation.signs 3 0x923021303210))).map Grid.toRows)
def box27686_15_gram1033_run0 : Option (Grid 12) := box27686_15_gram1033_run0Rows.map Grid.ofRows
theorem box27686_15_gram1033_run0_eq : (box27686_15_gram1032_left.bind (run row27686Orientation.signs 3 0x923021303210)) = box27686_15_gram1033_run0 := by decide +kernel

theorem box27686_15_gram1033_run : box27686_15_gram1032_left.bind (run row27686Orientation.signs 3 0x923021303210) = box27686_15_gram1033_run0 :=
  box27686_15_gram1033_run0_eq

def box27686_15_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1033_run0 0 0 1 10 (137278610193285) false).map Grid.toRows)
def box27686_15_gram1033_left : Option (Grid 12) := box27686_15_gram1033_leftRows.map Grid.ofRows
theorem box27686_15_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1033_run0 0 0 1 10 (137278610193285) false = box27686_15_gram1033_left := by decide +kernel

def box27686_15_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1033_run0 0 0 1 10 (137278610193285) true).map Grid.toRows)
def box27686_15_gram1033_right : Option (Grid 12) := box27686_15_gram1033_rightRows.map Grid.ofRows
theorem box27686_15_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1033_run0 0 0 1 10 (137278610193285) true = box27686_15_gram1033_right := by decide +kernel

theorem box27686_15_gram1073_run : box27686_15_gram1031_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1031_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1031_right

def box27686_15_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1031_right 0 0 1 7 (-44820424855727) false).map Grid.toRows)
def box27686_15_gram1073_left : Option (Grid 12) := box27686_15_gram1073_leftRows.map Grid.ofRows
theorem box27686_15_gram1073_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1031_right 0 0 1 7 (-44820424855727) false = box27686_15_gram1073_left := by decide +kernel

def box27686_15_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1031_right 0 0 1 7 (-44820424855727) true).map Grid.toRows)
def box27686_15_gram1073_right : Option (Grid 12) := box27686_15_gram1073_rightRows.map Grid.ofRows
theorem box27686_15_gram1073_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1031_right 0 0 1 7 (-44820424855727) true = box27686_15_gram1073_right := by decide +kernel

theorem box27686_15_gram1074_run : box27686_15_gram1073_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1073_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1073_left

def box27686_15_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1073_left 0 0 1 10 (137278610193285) false).map Grid.toRows)
def box27686_15_gram1074_left : Option (Grid 12) := box27686_15_gram1074_leftRows.map Grid.ofRows
theorem box27686_15_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1073_left 0 0 1 10 (137278610193285) false = box27686_15_gram1074_left := by decide +kernel

def box27686_15_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1073_left 0 0 1 10 (137278610193285) true).map Grid.toRows)
def box27686_15_gram1074_right : Option (Grid 12) := box27686_15_gram1074_rightRows.map Grid.ofRows
theorem box27686_15_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1073_left 0 0 1 10 (137278610193285) true = box27686_15_gram1074_right := by decide +kernel

def box27686_15_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1074_right.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
def box27686_15_gram1090_run0 : Option (Grid 12) := box27686_15_gram1090_run0Rows.map Grid.ofRows
theorem box27686_15_gram1090_run0_eq : (box27686_15_gram1074_right.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_15_gram1090_run0 := by decide +kernel

theorem box27686_15_gram1090_run : box27686_15_gram1074_right.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_15_gram1090_run0 :=
  box27686_15_gram1090_run0_eq

def box27686_15_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1090_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
def box27686_15_gram1090_left : Option (Grid 12) := box27686_15_gram1090_leftRows.map Grid.ofRows
theorem box27686_15_gram1090_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1090_run0 0 0 3 7 (51371721832347) false = box27686_15_gram1090_left := by decide +kernel

def box27686_15_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1090_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
def box27686_15_gram1090_right : Option (Grid 12) := box27686_15_gram1090_rightRows.map Grid.ofRows
theorem box27686_15_gram1090_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1090_run0 0 0 3 7 (51371721832347) true = box27686_15_gram1090_right := by decide +kernel

def box27686_15_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1073_right.bind (run row27686Orientation.signs 14 0x213032102173213032102173321021735371923021303210217375a1))).map Grid.toRows)
def box27686_15_gram1107_run0 : Option (Grid 12) := box27686_15_gram1107_run0Rows.map Grid.ofRows
theorem box27686_15_gram1107_run0_eq : (box27686_15_gram1073_right.bind (run row27686Orientation.signs 14 0x213032102173213032102173321021735371923021303210217375a1)) = box27686_15_gram1107_run0 := by decide +kernel

theorem box27686_15_gram1107_run : box27686_15_gram1073_right.bind (run row27686Orientation.signs 14 0x213032102173213032102173321021735371923021303210217375a1) = box27686_15_gram1107_run0 :=
  box27686_15_gram1107_run0_eq

def box27686_15_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1107_run0 0 0 1 10 (137278610193285) false).map Grid.toRows)
def box27686_15_gram1107_left : Option (Grid 12) := box27686_15_gram1107_leftRows.map Grid.ofRows
theorem box27686_15_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1107_run0 0 0 1 10 (137278610193285) false = box27686_15_gram1107_left := by decide +kernel

def box27686_15_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1107_run0 0 0 1 10 (137278610193285) true).map Grid.toRows)
def box27686_15_gram1107_right : Option (Grid 12) := box27686_15_gram1107_rightRows.map Grid.ofRows
theorem box27686_15_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1107_run0 0 0 1 10 (137278610193285) true = box27686_15_gram1107_right := by decide +kernel

theorem box27686_15_gram1153_run : box27686_15_gram881_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram881_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram881_right

def box27686_15_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram881_right 0 0 1 7 (-67952274218334) false).map Grid.toRows)
def box27686_15_gram1153_left : Option (Grid 12) := box27686_15_gram1153_leftRows.map Grid.ofRows
theorem box27686_15_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_15_gram881_right 0 0 1 7 (-67952274218334) false = box27686_15_gram1153_left := by decide +kernel

def box27686_15_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram881_right 0 0 1 7 (-67952274218334) true).map Grid.toRows)
def box27686_15_gram1153_right : Option (Grid 12) := box27686_15_gram1153_rightRows.map Grid.ofRows
theorem box27686_15_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_15_gram881_right 0 0 1 7 (-67952274218334) true = box27686_15_gram1153_right := by decide +kernel

theorem box27686_15_gram1154_run : box27686_15_gram1153_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1153_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1153_left

def box27686_15_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1153_left 0 0 1 10 (160479671668762) false).map Grid.toRows)
def box27686_15_gram1154_left : Option (Grid 12) := box27686_15_gram1154_leftRows.map Grid.ofRows
theorem box27686_15_gram1154_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1153_left 0 0 1 10 (160479671668762) false = box27686_15_gram1154_left := by decide +kernel

def box27686_15_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1153_left 0 0 1 10 (160479671668762) true).map Grid.toRows)
def box27686_15_gram1154_right : Option (Grid 12) := box27686_15_gram1154_rightRows.map Grid.ofRows
theorem box27686_15_gram1154_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1153_left 0 0 1 10 (160479671668762) true = box27686_15_gram1154_right := by decide +kernel

theorem box27686_15_gram1155_run : box27686_15_gram1154_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1154_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1154_left

def box27686_15_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1154_left 0 0 3 7 (87226717654262) false).map Grid.toRows)
def box27686_15_gram1155_left : Option (Grid 12) := box27686_15_gram1155_leftRows.map Grid.ofRows
theorem box27686_15_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1154_left 0 0 3 7 (87226717654262) false = box27686_15_gram1155_left := by decide +kernel

def box27686_15_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1154_left 0 0 3 7 (87226717654262) true).map Grid.toRows)
def box27686_15_gram1155_right : Option (Grid 12) := box27686_15_gram1155_rightRows.map Grid.ofRows
theorem box27686_15_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1154_left 0 0 3 7 (87226717654262) true = box27686_15_gram1155_right := by decide +kernel

theorem box27686_15_gram1156_run : box27686_15_gram1155_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1155_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1155_left

def box27686_15_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1155_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
def box27686_15_gram1156_left : Option (Grid 12) := box27686_15_gram1156_leftRows.map Grid.ofRows
theorem box27686_15_gram1156_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1155_left 0 0 1 7 (-91084123580941) false = box27686_15_gram1156_left := by decide +kernel

def box27686_15_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1155_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
def box27686_15_gram1156_right : Option (Grid 12) := box27686_15_gram1156_rightRows.map Grid.ofRows
theorem box27686_15_gram1156_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1155_left 0 0 1 7 (-91084123580941) true = box27686_15_gram1156_right := by decide +kernel

def box27686_15_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1156_right.bind (run row27686Orientation.signs 7 0xa94195415431a471437197317031))).map Grid.toRows)
def box27686_15_gram1162_run0 : Option (Grid 12) := box27686_15_gram1162_run0Rows.map Grid.ofRows
theorem box27686_15_gram1162_run0_eq : (box27686_15_gram1156_right.bind (run row27686Orientation.signs 7 0xa94195415431a471437197317031)) = box27686_15_gram1162_run0 := by decide +kernel

theorem box27686_15_gram1162_run : box27686_15_gram1156_right.bind (run row27686Orientation.signs 7 0xa94195415431a471437197317031) = box27686_15_gram1162_run0 :=
  box27686_15_gram1162_run0_eq

def box27686_15_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1162_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
def box27686_15_gram1162_left : Option (Grid 12) := box27686_15_gram1162_leftRows.map Grid.ofRows
theorem box27686_15_gram1162_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1162_run0 0 0 1 10 (137347822306155) false = box27686_15_gram1162_left := by decide +kernel

def box27686_15_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1162_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
def box27686_15_gram1162_right : Option (Grid 12) := box27686_15_gram1162_rightRows.map Grid.ofRows
theorem box27686_15_gram1162_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1162_run0 0 0 1 10 (137347822306155) true = box27686_15_gram1162_right := by decide +kernel

theorem box27686_15_gram1213_run : box27686_15_gram1153_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1153_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1153_right

def box27686_15_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1153_right 0 0 1 10 (160479671668762) false).map Grid.toRows)
def box27686_15_gram1213_left : Option (Grid 12) := box27686_15_gram1213_leftRows.map Grid.ofRows
theorem box27686_15_gram1213_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1153_right 0 0 1 10 (160479671668762) false = box27686_15_gram1213_left := by decide +kernel

def box27686_15_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1153_right 0 0 1 10 (160479671668762) true).map Grid.toRows)
def box27686_15_gram1213_right : Option (Grid 12) := box27686_15_gram1213_rightRows.map Grid.ofRows
theorem box27686_15_gram1213_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1153_right 0 0 1 10 (160479671668762) true = box27686_15_gram1213_right := by decide +kernel

theorem box27686_15_gram1214_run : box27686_15_gram1213_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1213_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1213_left

def box27686_15_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1213_left 0 0 3 7 (87226717654262) false).map Grid.toRows)
def box27686_15_gram1214_left : Option (Grid 12) := box27686_15_gram1214_leftRows.map Grid.ofRows
theorem box27686_15_gram1214_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1213_left 0 0 3 7 (87226717654262) false = box27686_15_gram1214_left := by decide +kernel

def box27686_15_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1213_left 0 0 3 7 (87226717654262) true).map Grid.toRows)
def box27686_15_gram1214_right : Option (Grid 12) := box27686_15_gram1214_rightRows.map Grid.ofRows
theorem box27686_15_gram1214_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1213_left 0 0 3 7 (87226717654262) true = box27686_15_gram1214_right := by decide +kernel

theorem box27686_15_gram1215_run : box27686_15_gram1214_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1214_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1214_left

def box27686_15_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1214_left 0 0 1 7 (-44820424855727) false).map Grid.toRows)
def box27686_15_gram1215_left : Option (Grid 12) := box27686_15_gram1215_leftRows.map Grid.ofRows
theorem box27686_15_gram1215_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1214_left 0 0 1 7 (-44820424855727) false = box27686_15_gram1215_left := by decide +kernel

def box27686_15_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1214_left 0 0 1 7 (-44820424855727) true).map Grid.toRows)
def box27686_15_gram1215_right : Option (Grid 12) := box27686_15_gram1215_rightRows.map Grid.ofRows
theorem box27686_15_gram1215_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1214_left 0 0 1 7 (-44820424855727) true = box27686_15_gram1215_right := by decide +kernel

def box27686_15_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1215_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_15_gram1216_run0 : Option (Grid 12) := box27686_15_gram1216_run0Rows.map Grid.ofRows
theorem box27686_15_gram1216_run0_eq : (box27686_15_gram1215_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_15_gram1216_run0 := by decide +kernel

theorem box27686_15_gram1216_run : box27686_15_gram1215_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_15_gram1216_run0 :=
  box27686_15_gram1216_run0_eq

def box27686_15_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1216_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
def box27686_15_gram1216_left : Option (Grid 12) := box27686_15_gram1216_leftRows.map Grid.ofRows
theorem box27686_15_gram1216_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1216_run0 0 0 1 10 (137347822306155) false = box27686_15_gram1216_left := by decide +kernel

def box27686_15_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1216_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
def box27686_15_gram1216_right : Option (Grid 12) := box27686_15_gram1216_rightRows.map Grid.ofRows
theorem box27686_15_gram1216_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1216_run0 0 0 1 10 (137347822306155) true = box27686_15_gram1216_right := by decide +kernel

def box27686_15_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1216_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
def box27686_15_gram1217_run0 : Option (Grid 12) := box27686_15_gram1217_run0Rows.map Grid.ofRows
theorem box27686_15_gram1217_run0_eq : (box27686_15_gram1216_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_15_gram1217_run0 := by decide +kernel

theorem box27686_15_gram1217_run : box27686_15_gram1216_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_15_gram1217_run0 :=
  box27686_15_gram1217_run0_eq

def box27686_15_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1217_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
def box27686_15_gram1217_left : Option (Grid 12) := box27686_15_gram1217_leftRows.map Grid.ofRows
theorem box27686_15_gram1217_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1217_run0 0 0 3 7 (75275052380290) false = box27686_15_gram1217_left := by decide +kernel

def box27686_15_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1217_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
def box27686_15_gram1217_right : Option (Grid 12) := box27686_15_gram1217_rightRows.map Grid.ofRows
theorem box27686_15_gram1217_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1217_run0 0 0 3 7 (75275052380290) true = box27686_15_gram1217_right := by decide +kernel

theorem box27686_15_gram1280_run : box27686_15_gram1214_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1214_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1214_right

def box27686_15_gram1280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1214_right 0 0 1 7 (-44820424855727) false).map Grid.toRows)
def box27686_15_gram1280_left : Option (Grid 12) := box27686_15_gram1280_leftRows.map Grid.ofRows
theorem box27686_15_gram1280_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1214_right 0 0 1 7 (-44820424855727) false = box27686_15_gram1280_left := by decide +kernel

def box27686_15_gram1280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1214_right 0 0 1 7 (-44820424855727) true).map Grid.toRows)
def box27686_15_gram1280_right : Option (Grid 12) := box27686_15_gram1280_rightRows.map Grid.ofRows
theorem box27686_15_gram1280_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1214_right 0 0 1 7 (-44820424855727) true = box27686_15_gram1280_right := by decide +kernel

def box27686_15_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1280_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_15_gram1281_run0 : Option (Grid 12) := box27686_15_gram1281_run0Rows.map Grid.ofRows
theorem box27686_15_gram1281_run0_eq : (box27686_15_gram1280_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_15_gram1281_run0 := by decide +kernel

theorem box27686_15_gram1281_run : box27686_15_gram1280_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_15_gram1281_run0 :=
  box27686_15_gram1281_run0_eq

def box27686_15_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1281_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
def box27686_15_gram1281_left : Option (Grid 12) := box27686_15_gram1281_leftRows.map Grid.ofRows
theorem box27686_15_gram1281_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1281_run0 0 0 1 10 (137347822306155) false = box27686_15_gram1281_left := by decide +kernel

def box27686_15_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1281_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
def box27686_15_gram1281_right : Option (Grid 12) := box27686_15_gram1281_rightRows.map Grid.ofRows
theorem box27686_15_gram1281_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1281_run0 0 0 1 10 (137347822306155) true = box27686_15_gram1281_right := by decide +kernel

theorem box27686_15_gram1340_run : box27686_15_gram482_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram482_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram482_right

def box27686_15_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram482_right 0 0 1 10 (114215972943548) false).map Grid.toRows)
def box27686_15_gram1340_left : Option (Grid 12) := box27686_15_gram1340_leftRows.map Grid.ofRows
theorem box27686_15_gram1340_left_eq : splitChild? row27686Orientation.signs box27686_15_gram482_right 0 0 1 10 (114215972943548) false = box27686_15_gram1340_left := by decide +kernel

def box27686_15_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram482_right 0 0 1 10 (114215972943548) true).map Grid.toRows)
def box27686_15_gram1340_right : Option (Grid 12) := box27686_15_gram1340_rightRows.map Grid.ofRows
theorem box27686_15_gram1340_right_eq : splitChild? row27686Orientation.signs box27686_15_gram482_right 0 0 1 10 (114215972943548) true = box27686_15_gram1340_right := by decide +kernel

theorem box27686_15_gram1341_run : box27686_15_gram1340_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1340_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1340_left

def box27686_15_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1340_left 0 0 1 7 (-85453196053464) false).map Grid.toRows)
def box27686_15_gram1341_left : Option (Grid 12) := box27686_15_gram1341_leftRows.map Grid.ofRows
theorem box27686_15_gram1341_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1340_left 0 0 1 7 (-85453196053464) false = box27686_15_gram1341_left := by decide +kernel

def box27686_15_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1340_left 0 0 1 7 (-85453196053464) true).map Grid.toRows)
def box27686_15_gram1341_right : Option (Grid 12) := box27686_15_gram1341_rightRows.map Grid.ofRows
theorem box27686_15_gram1341_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1340_left 0 0 1 7 (-85453196053464) true = box27686_15_gram1341_right := by decide +kernel

theorem box27686_15_gram1343_run : box27686_15_gram1341_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1341_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1341_right

def box27686_15_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1341_right 0 0 3 7 (158936709298090) false).map Grid.toRows)
def box27686_15_gram1343_left : Option (Grid 12) := box27686_15_gram1343_leftRows.map Grid.ofRows
theorem box27686_15_gram1343_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1341_right 0 0 3 7 (158936709298090) false = box27686_15_gram1343_left := by decide +kernel

def box27686_15_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1341_right 0 0 3 7 (158936709298090) true).map Grid.toRows)
def box27686_15_gram1343_right : Option (Grid 12) := box27686_15_gram1343_rightRows.map Grid.ofRows
theorem box27686_15_gram1343_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1341_right 0 0 3 7 (158936709298090) true = box27686_15_gram1343_right := by decide +kernel

theorem box27686_15_gram1344_run : box27686_15_gram1343_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1343_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1343_left

def box27686_15_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1343_left 0 0 1 10 (67952274218334) false).map Grid.toRows)
def box27686_15_gram1344_left : Option (Grid 12) := box27686_15_gram1344_leftRows.map Grid.ofRows
theorem box27686_15_gram1344_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1343_left 0 0 1 10 (67952274218334) false = box27686_15_gram1344_left := by decide +kernel

def box27686_15_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1343_left 0 0 1 10 (67952274218334) true).map Grid.toRows)
def box27686_15_gram1344_right : Option (Grid 12) := box27686_15_gram1344_rightRows.map Grid.ofRows
theorem box27686_15_gram1344_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1343_left 0 0 1 10 (67952274218334) true = box27686_15_gram1344_right := by decide +kernel

def box27686_15_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1344_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_15_gram1356_run0 : Option (Grid 12) := box27686_15_gram1356_run0Rows.map Grid.ofRows
theorem box27686_15_gram1356_run0_eq : (box27686_15_gram1344_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_15_gram1356_run0 := by decide +kernel

theorem box27686_15_gram1356_run : box27686_15_gram1344_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_15_gram1356_run0 :=
  box27686_15_gram1356_run0_eq

def box27686_15_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1356_run0 0 0 1 7 (-53570885773292) false).map Grid.toRows)
def box27686_15_gram1356_left : Option (Grid 12) := box27686_15_gram1356_leftRows.map Grid.ofRows
theorem box27686_15_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1356_run0 0 0 1 7 (-53570885773292) false = box27686_15_gram1356_left := by decide +kernel

def box27686_15_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1356_run0 0 0 1 7 (-53570885773292) true).map Grid.toRows)
def box27686_15_gram1356_right : Option (Grid 12) := box27686_15_gram1356_rightRows.map Grid.ofRows
theorem box27686_15_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1356_run0 0 0 1 7 (-53570885773292) true = box27686_15_gram1356_right := by decide +kernel

def box27686_15_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1356_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
def box27686_15_gram1364_run0 : Option (Grid 12) := box27686_15_gram1364_run0Rows.map Grid.ofRows
theorem box27686_15_gram1364_run0_eq : (box27686_15_gram1356_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_15_gram1364_run0 := by decide +kernel

theorem box27686_15_gram1364_run : box27686_15_gram1356_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_15_gram1364_run0 :=
  box27686_15_gram1364_run0_eq

def box27686_15_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1364_run0 0 0 3 7 (135033378750147) false).map Grid.toRows)
def box27686_15_gram1364_left : Option (Grid 12) := box27686_15_gram1364_leftRows.map Grid.ofRows
theorem box27686_15_gram1364_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1364_run0 0 0 3 7 (135033378750147) false = box27686_15_gram1364_left := by decide +kernel

def box27686_15_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1364_run0 0 0 3 7 (135033378750147) true).map Grid.toRows)
def box27686_15_gram1364_right : Option (Grid 12) := box27686_15_gram1364_rightRows.map Grid.ofRows
theorem box27686_15_gram1364_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1364_run0 0 0 3 7 (135033378750147) true = box27686_15_gram1364_right := by decide +kernel

theorem box27686_15_gram1365_run : box27686_15_gram1364_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1364_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1364_left

def box27686_15_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1364_left 0 0 1 10 (91084123580941) false).map Grid.toRows)
def box27686_15_gram1365_left : Option (Grid 12) := box27686_15_gram1365_leftRows.map Grid.ofRows
theorem box27686_15_gram1365_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1364_left 0 0 1 10 (91084123580941) false = box27686_15_gram1365_left := by decide +kernel

def box27686_15_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1364_left 0 0 1 10 (91084123580941) true).map Grid.toRows)
def box27686_15_gram1365_right : Option (Grid 12) := box27686_15_gram1365_rightRows.map Grid.ofRows
theorem box27686_15_gram1365_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1364_left 0 0 1 10 (91084123580941) true = box27686_15_gram1365_right := by decide +kernel

theorem box27686_15_gram1381_run : box27686_15_gram1365_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram1365_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram1365_right

def box27686_15_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1365_right 0 0 1 7 (-37629730633206) false).map Grid.toRows)
def box27686_15_gram1381_left : Option (Grid 12) := box27686_15_gram1381_leftRows.map Grid.ofRows
theorem box27686_15_gram1381_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1365_right 0 0 1 7 (-37629730633206) false = box27686_15_gram1381_left := by decide +kernel

def box27686_15_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1365_right 0 0 1 7 (-37629730633206) true).map Grid.toRows)
def box27686_15_gram1381_right : Option (Grid 12) := box27686_15_gram1381_rightRows.map Grid.ofRows
theorem box27686_15_gram1381_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1365_right 0 0 1 7 (-37629730633206) true = box27686_15_gram1381_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
