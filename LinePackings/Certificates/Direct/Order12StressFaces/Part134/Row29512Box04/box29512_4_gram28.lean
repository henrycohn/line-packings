module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box04.Bounds

/-! # Gram checks for row 29512 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_4_gram28_run : box29512_4_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram0_right

private def box29512_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram0_right 0 0 0 8 (114066519206825) false).map Grid.toRows)
private def box29512_4_gram28_left : Option (Grid 12) := box29512_4_gram28_leftRows.map Grid.ofRows
private theorem box29512_4_gram28_left_eq : splitChild? row29512Orientation.signs box29512_4_gram0_right 0 0 0 8 (114066519206825) false = box29512_4_gram28_left := by decide +kernel

private def box29512_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram0_right 0 0 0 8 (114066519206825) true).map Grid.toRows)
private def box29512_4_gram28_right : Option (Grid 12) := box29512_4_gram28_rightRows.map Grid.ofRows
private theorem box29512_4_gram28_right_eq : splitChild? row29512Orientation.signs box29512_4_gram0_right 0 0 0 8 (114066519206825) true = box29512_4_gram28_right := by decide +kernel

private def box29512_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram28_left.bind (run row29512Orientation.signs 16 0x806585a38371854154a0a3748174a074874081408130a7848470837087408720))).map Grid.toRows)
private def box29512_4_gram29_run0 : Option (Grid 12) := box29512_4_gram29_run0Rows.map Grid.ofRows
private theorem box29512_4_gram29_run0_eq : (box29512_4_gram28_left.bind (run row29512Orientation.signs 16 0x806585a38371854154a0a3748174a074874081408130a7848470837087408720)) = box29512_4_gram29_run0 := by decide +kernel

private theorem box29512_4_gram29_run : box29512_4_gram28_left.bind (run row29512Orientation.signs 16 0x806585a38371854154a0a3748174a074874081408130a7848470837087408720) = box29512_4_gram29_run0 :=
  box29512_4_gram29_run0_eq

def box29512_4_gram29 : Tree 12 := .close 16 0x806585a38371854154a0a3748174a074874081408130a7848470837087408720
private theorem box29512_4_gram29_checked : box29512_4_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram29_run (by decide +kernel)

private theorem box29512_4_gram30_run : box29512_4_gram28_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram28_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram28_right

private def box29512_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram28_right 0 0 4 8 (-64837470614227) false).map Grid.toRows)
private def box29512_4_gram30_left : Option (Grid 12) := box29512_4_gram30_leftRows.map Grid.ofRows
private theorem box29512_4_gram30_left_eq : splitChild? row29512Orientation.signs box29512_4_gram28_right 0 0 4 8 (-64837470614227) false = box29512_4_gram30_left := by decide +kernel

private def box29512_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram28_right 0 0 4 8 (-64837470614227) true).map Grid.toRows)
private def box29512_4_gram30_right : Option (Grid 12) := box29512_4_gram30_rightRows.map Grid.ofRows
private theorem box29512_4_gram30_right_eq : splitChild? row29512Orientation.signs box29512_4_gram28_right 0 0 4 8 (-64837470614227) true = box29512_4_gram30_right := by decide +kernel

private theorem box29512_4_gram31_run : box29512_4_gram30_left.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram30_left :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram30_left

private def box29512_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram30_left 0 0 0 8 (159850790940001) false).map Grid.toRows)
private def box29512_4_gram31_left : Option (Grid 12) := box29512_4_gram31_leftRows.map Grid.ofRows
private theorem box29512_4_gram31_left_eq : splitChild? row29512Orientation.signs box29512_4_gram30_left 0 0 0 8 (159850790940001) false = box29512_4_gram31_left := by decide +kernel

private def box29512_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram30_left 0 0 0 8 (159850790940001) true).map Grid.toRows)
private def box29512_4_gram31_right : Option (Grid 12) := box29512_4_gram31_rightRows.map Grid.ofRows
private theorem box29512_4_gram31_right_eq : splitChild? row29512Orientation.signs box29512_4_gram30_left 0 0 0 8 (159850790940001) true = box29512_4_gram31_right := by decide +kernel

private theorem box29512_4_gram32_run : box29512_4_gram31_left.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram31_left :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram31_left

private def box29512_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram31_left 0 0 4 8 (-88303735957386) false).map Grid.toRows)
private def box29512_4_gram32_left : Option (Grid 12) := box29512_4_gram32_leftRows.map Grid.ofRows
private theorem box29512_4_gram32_left_eq : splitChild? row29512Orientation.signs box29512_4_gram31_left 0 0 4 8 (-88303735957386) false = box29512_4_gram32_left := by decide +kernel

private def box29512_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram31_left 0 0 4 8 (-88303735957386) true).map Grid.toRows)
private def box29512_4_gram32_right : Option (Grid 12) := box29512_4_gram32_rightRows.map Grid.ofRows
private theorem box29512_4_gram32_right_eq : splitChild? row29512Orientation.signs box29512_4_gram31_left 0 0 4 8 (-88303735957386) true = box29512_4_gram32_right := by decide +kernel

private theorem box29512_4_gram33_run : box29512_4_gram32_left.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram32_left :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram32_left

private def box29512_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram32_left 0 0 0 8 (136958655073413) false).map Grid.toRows)
private def box29512_4_gram33_left : Option (Grid 12) := box29512_4_gram33_leftRows.map Grid.ofRows
private theorem box29512_4_gram33_left_eq : splitChild? row29512Orientation.signs box29512_4_gram32_left 0 0 0 8 (136958655073413) false = box29512_4_gram33_left := by decide +kernel

private def box29512_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram32_left 0 0 0 8 (136958655073413) true).map Grid.toRows)
private def box29512_4_gram33_right : Option (Grid 12) := box29512_4_gram33_rightRows.map Grid.ofRows
private theorem box29512_4_gram33_right_eq : splitChild? row29512Orientation.signs box29512_4_gram32_left 0 0 0 8 (136958655073413) true = box29512_4_gram33_right := by decide +kernel

private def box29512_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram33_left.bind (run row29512Orientation.signs 8 0xa08770a4a784a084a082874242808720))).map Grid.toRows)
private def box29512_4_gram34_run0 : Option (Grid 12) := box29512_4_gram34_run0Rows.map Grid.ofRows
private theorem box29512_4_gram34_run0_eq : (box29512_4_gram33_left.bind (run row29512Orientation.signs 8 0xa08770a4a784a084a082874242808720)) = box29512_4_gram34_run0 := by decide +kernel

private theorem box29512_4_gram34_run : box29512_4_gram33_left.bind (run row29512Orientation.signs 8 0xa08770a4a784a084a082874242808720) = box29512_4_gram34_run0 :=
  box29512_4_gram34_run0_eq

def box29512_4_gram34 : Tree 12 := .close 8 0xa08770a4a784a084a082874242808720
private theorem box29512_4_gram34_checked : box29512_4_gram34.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram34_run (by decide +kernel)

private def box29512_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram33_right.bind (run row29512Orientation.signs 5 0x40a8a084a082a2844280))).map Grid.toRows)
private def box29512_4_gram35_run0 : Option (Grid 12) := box29512_4_gram35_run0Rows.map Grid.ofRows
private theorem box29512_4_gram35_run0_eq : (box29512_4_gram33_right.bind (run row29512Orientation.signs 5 0x40a8a084a082a2844280)) = box29512_4_gram35_run0 := by decide +kernel

private theorem box29512_4_gram35_run : box29512_4_gram33_right.bind (run row29512Orientation.signs 5 0x40a8a084a082a2844280) = box29512_4_gram35_run0 :=
  box29512_4_gram35_run0_eq

def box29512_4_gram35 : Tree 12 := .close 5 0x40a8a084a082a2844280
private theorem box29512_4_gram35_checked : box29512_4_gram35.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram35_run (by decide +kernel)

def box29512_4_gram33 : Tree 12 := .split 0 0x0 0 8 (136958655073413) box29512_4_gram34 box29512_4_gram35
private theorem box29512_4_gram33_checked : box29512_4_gram33.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram33_run box29512_4_gram33_left_eq box29512_4_gram33_right_eq box29512_4_gram34_checked box29512_4_gram35_checked

private def box29512_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram32_right.bind (run row29512Orientation.signs 7 0x8072874087a4a740a082a2844280))).map Grid.toRows)
private def box29512_4_gram36_run0 : Option (Grid 12) := box29512_4_gram36_run0Rows.map Grid.ofRows
private theorem box29512_4_gram36_run0_eq : (box29512_4_gram32_right.bind (run row29512Orientation.signs 7 0x8072874087a4a740a082a2844280)) = box29512_4_gram36_run0 := by decide +kernel

private theorem box29512_4_gram36_run : box29512_4_gram32_right.bind (run row29512Orientation.signs 7 0x8072874087a4a740a082a2844280) = box29512_4_gram36_run0 :=
  box29512_4_gram36_run0_eq

def box29512_4_gram36 : Tree 12 := .close 7 0x8072874087a4a740a082a2844280
private theorem box29512_4_gram36_checked : box29512_4_gram36.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram36_run (by decide +kernel)

def box29512_4_gram32 : Tree 12 := .split 0 0x0 4 8 (-88303735957386) box29512_4_gram33 box29512_4_gram36
private theorem box29512_4_gram32_checked : box29512_4_gram32.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram32_run box29512_4_gram32_left_eq box29512_4_gram32_right_eq box29512_4_gram33_checked box29512_4_gram36_checked

private theorem box29512_4_gram37_run : box29512_4_gram31_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram31_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram31_right

private def box29512_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram31_right 0 0 4 8 (-88303735957386) false).map Grid.toRows)
private def box29512_4_gram37_left : Option (Grid 12) := box29512_4_gram37_leftRows.map Grid.ofRows
private theorem box29512_4_gram37_left_eq : splitChild? row29512Orientation.signs box29512_4_gram31_right 0 0 4 8 (-88303735957386) false = box29512_4_gram37_left := by decide +kernel

private def box29512_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram31_right 0 0 4 8 (-88303735957386) true).map Grid.toRows)
private def box29512_4_gram37_right : Option (Grid 12) := box29512_4_gram37_rightRows.map Grid.ofRows
private theorem box29512_4_gram37_right_eq : splitChild? row29512Orientation.signs box29512_4_gram31_right 0 0 4 8 (-88303735957386) true = box29512_4_gram37_right := by decide +kernel

private def box29512_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram37_left.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_4_gram38_run0 : Option (Grid 12) := box29512_4_gram38_run0Rows.map Grid.ofRows
private theorem box29512_4_gram38_run0_eq : (box29512_4_gram37_left.bind (run row29512Orientation.signs 1 0x8374)) = box29512_4_gram38_run0 := by decide +kernel

private theorem box29512_4_gram38_run : box29512_4_gram37_left.bind (run row29512Orientation.signs 1 0x8374) = box29512_4_gram38_run0 :=
  box29512_4_gram38_run0_eq

private def box29512_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram38_run0 0 0 0 8 (182742926806589) false).map Grid.toRows)
private def box29512_4_gram38_left : Option (Grid 12) := box29512_4_gram38_leftRows.map Grid.ofRows
private theorem box29512_4_gram38_left_eq : splitChild? row29512Orientation.signs box29512_4_gram38_run0 0 0 0 8 (182742926806589) false = box29512_4_gram38_left := by decide +kernel

private def box29512_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram38_run0 0 0 0 8 (182742926806589) true).map Grid.toRows)
private def box29512_4_gram38_right : Option (Grid 12) := box29512_4_gram38_rightRows.map Grid.ofRows
private theorem box29512_4_gram38_right_eq : splitChild? row29512Orientation.signs box29512_4_gram38_run0 0 0 0 8 (182742926806589) true = box29512_4_gram38_right := by decide +kernel

private def box29512_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram38_left.bind (run row29512Orientation.signs 4 0x8731834081408130))).map Grid.toRows)
private def box29512_4_gram39_run0 : Option (Grid 12) := box29512_4_gram39_run0Rows.map Grid.ofRows
private theorem box29512_4_gram39_run0_eq : (box29512_4_gram38_left.bind (run row29512Orientation.signs 4 0x8731834081408130)) = box29512_4_gram39_run0 := by decide +kernel

private theorem box29512_4_gram39_run : box29512_4_gram38_left.bind (run row29512Orientation.signs 4 0x8731834081408130) = box29512_4_gram39_run0 :=
  box29512_4_gram39_run0_eq

private def box29512_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram39_run0 0 0 4 8 (-100036868628965) false).map Grid.toRows)
private def box29512_4_gram39_left : Option (Grid 12) := box29512_4_gram39_leftRows.map Grid.ofRows
private theorem box29512_4_gram39_left_eq : splitChild? row29512Orientation.signs box29512_4_gram39_run0 0 0 4 8 (-100036868628965) false = box29512_4_gram39_left := by decide +kernel

private def box29512_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram39_run0 0 0 4 8 (-100036868628965) true).map Grid.toRows)
private def box29512_4_gram39_right : Option (Grid 12) := box29512_4_gram39_rightRows.map Grid.ofRows
private theorem box29512_4_gram39_right_eq : splitChild? row29512Orientation.signs box29512_4_gram39_run0 0 0 4 8 (-100036868628965) true = box29512_4_gram39_right := by decide +kernel

private def box29512_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram39_left.bind (run row29512Orientation.signs 17 0xa165a684648161a581a4a1406487a1876187a087a685a78464727681428087408140))).map Grid.toRows)
private def box29512_4_gram40_run0 : Option (Grid 12) := box29512_4_gram40_run0Rows.map Grid.ofRows
private theorem box29512_4_gram40_run0_eq : (box29512_4_gram39_left.bind (run row29512Orientation.signs 17 0xa165a684648161a581a4a1406487a1876187a087a685a78464727681428087408140)) = box29512_4_gram40_run0 := by decide +kernel

private theorem box29512_4_gram40_run : box29512_4_gram39_left.bind (run row29512Orientation.signs 17 0xa165a684648161a581a4a1406487a1876187a087a685a78464727681428087408140) = box29512_4_gram40_run0 :=
  box29512_4_gram40_run0_eq

def box29512_4_gram40 : Tree 12 := .close 17 0xa165a684648161a581a4a1406487a1876187a087a685a78464727681428087408140
private theorem box29512_4_gram40_checked : box29512_4_gram40.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram40_run (by decide +kernel)

private def box29512_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram39_right.bind (run row29512Orientation.signs 15 0xa165a68464816487618761a5a18476818740a187a7846472874242808140))).map Grid.toRows)
private def box29512_4_gram41_run0 : Option (Grid 12) := box29512_4_gram41_run0Rows.map Grid.ofRows
private theorem box29512_4_gram41_run0_eq : (box29512_4_gram39_right.bind (run row29512Orientation.signs 15 0xa165a68464816487618761a5a18476818740a187a7846472874242808140)) = box29512_4_gram41_run0 := by decide +kernel

private theorem box29512_4_gram41_run : box29512_4_gram39_right.bind (run row29512Orientation.signs 15 0xa165a68464816487618761a5a18476818740a187a7846472874242808140) = box29512_4_gram41_run0 :=
  box29512_4_gram41_run0_eq

def box29512_4_gram41 : Tree 12 := .close 15 0xa165a68464816487618761a5a18476818740a187a7846472874242808140
private theorem box29512_4_gram41_checked : box29512_4_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram41_run (by decide +kernel)

def box29512_4_gram39 : Tree 12 := .split 4 0x8731834081408130 4 8 (-100036868628965) box29512_4_gram40 box29512_4_gram41
private theorem box29512_4_gram39_checked : box29512_4_gram39.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram39_run box29512_4_gram39_left_eq box29512_4_gram39_right_eq box29512_4_gram40_checked box29512_4_gram41_checked

private def box29512_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram38_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_4_gram42_run0 : Option (Grid 12) := box29512_4_gram42_run0Rows.map Grid.ofRows
private theorem box29512_4_gram42_run0_eq : (box29512_4_gram38_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_4_gram42_run0 := by decide +kernel

private theorem box29512_4_gram42_run : box29512_4_gram38_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_4_gram42_run0 :=
  box29512_4_gram42_run0_eq

private def box29512_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram42_run0 0 0 4 8 (-100036868628965) false).map Grid.toRows)
private def box29512_4_gram42_left : Option (Grid 12) := box29512_4_gram42_leftRows.map Grid.ofRows
private theorem box29512_4_gram42_left_eq : splitChild? row29512Orientation.signs box29512_4_gram42_run0 0 0 4 8 (-100036868628965) false = box29512_4_gram42_left := by decide +kernel

private def box29512_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram42_run0 0 0 4 8 (-100036868628965) true).map Grid.toRows)
private def box29512_4_gram42_right : Option (Grid 12) := box29512_4_gram42_rightRows.map Grid.ofRows
private theorem box29512_4_gram42_right_eq : splitChild? row29512Orientation.signs box29512_4_gram42_run0 0 0 4 8 (-100036868628965) true = box29512_4_gram42_right := by decide +kernel

private theorem box29512_4_gram43_run : box29512_4_gram42_left.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram42_left :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram42_left

private def box29512_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram42_left 0 0 0 8 (194188994739883) false).map Grid.toRows)
private def box29512_4_gram43_left : Option (Grid 12) := box29512_4_gram43_leftRows.map Grid.ofRows
private theorem box29512_4_gram43_left_eq : splitChild? row29512Orientation.signs box29512_4_gram42_left 0 0 0 8 (194188994739883) false = box29512_4_gram43_left := by decide +kernel

private def box29512_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram42_left 0 0 0 8 (194188994739883) true).map Grid.toRows)
private def box29512_4_gram43_right : Option (Grid 12) := box29512_4_gram43_rightRows.map Grid.ofRows
private theorem box29512_4_gram43_right_eq : splitChild? row29512Orientation.signs box29512_4_gram42_left 0 0 0 8 (194188994739883) true = box29512_4_gram43_right := by decide +kernel

private def box29512_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram43_left.bind (run row29512Orientation.signs 16 0xa165a6846481618761a5a685a184647276818740a187a7848742428081408130))).map Grid.toRows)
private def box29512_4_gram44_run0 : Option (Grid 12) := box29512_4_gram44_run0Rows.map Grid.ofRows
private theorem box29512_4_gram44_run0_eq : (box29512_4_gram43_left.bind (run row29512Orientation.signs 16 0xa165a6846481618761a5a685a184647276818740a187a7848742428081408130)) = box29512_4_gram44_run0 := by decide +kernel

private theorem box29512_4_gram44_run : box29512_4_gram43_left.bind (run row29512Orientation.signs 16 0xa165a6846481618761a5a685a184647276818740a187a7848742428081408130) = box29512_4_gram44_run0 :=
  box29512_4_gram44_run0_eq

def box29512_4_gram44 : Tree 12 := .close 16 0xa165a6846481618761a5a685a184647276818740a187a7848742428081408130
private theorem box29512_4_gram44_checked : box29512_4_gram44.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram44_run (by decide +kernel)

private def box29512_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram43_right.bind (run row29512Orientation.signs 31 0x976176b996b797b661a5a68496817681648196b797b661a5a684968176816481a651618761a5a685a1846472978176818740a187a7848742428081408130))).map Grid.toRows)
private def box29512_4_gram45_run0 : Option (Grid 12) := box29512_4_gram45_run0Rows.map Grid.ofRows
private theorem box29512_4_gram45_run0_eq : (box29512_4_gram43_right.bind (run row29512Orientation.signs 31 0x976176b996b797b661a5a68496817681648196b797b661a5a684968176816481a651618761a5a685a1846472978176818740a187a7848742428081408130)) = box29512_4_gram45_run0 := by decide +kernel

private theorem box29512_4_gram45_run : box29512_4_gram43_right.bind (run row29512Orientation.signs 31 0x976176b996b797b661a5a68496817681648196b797b661a5a684968176816481a651618761a5a685a1846472978176818740a187a7848742428081408130) = box29512_4_gram45_run0 :=
  box29512_4_gram45_run0_eq

def box29512_4_gram45 : Tree 12 := .close 31 0x976176b996b797b661a5a68496817681648196b797b661a5a684968176816481a651618761a5a685a1846472978176818740a187a7848742428081408130
private theorem box29512_4_gram45_checked : box29512_4_gram45.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram45_run (by decide +kernel)

def box29512_4_gram43 : Tree 12 := .split 0 0x0 0 8 (194188994739883) box29512_4_gram44 box29512_4_gram45
private theorem box29512_4_gram43_checked : box29512_4_gram43.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram43_run box29512_4_gram43_left_eq box29512_4_gram43_right_eq box29512_4_gram44_checked box29512_4_gram45_checked

private theorem box29512_4_gram46_run : box29512_4_gram42_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram42_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram42_right

private def box29512_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram42_right 0 0 0 8 (194188994739883) false).map Grid.toRows)
private def box29512_4_gram46_left : Option (Grid 12) := box29512_4_gram46_leftRows.map Grid.ofRows
private theorem box29512_4_gram46_left_eq : splitChild? row29512Orientation.signs box29512_4_gram42_right 0 0 0 8 (194188994739883) false = box29512_4_gram46_left := by decide +kernel

private def box29512_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram42_right 0 0 0 8 (194188994739883) true).map Grid.toRows)
private def box29512_4_gram46_right : Option (Grid 12) := box29512_4_gram46_rightRows.map Grid.ofRows
private theorem box29512_4_gram46_right_eq : splitChild? row29512Orientation.signs box29512_4_gram42_right 0 0 0 8 (194188994739883) true = box29512_4_gram46_right := by decide +kernel

private def box29512_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram46_left.bind (run row29512Orientation.signs 17 0xa165a68464816487618761a5a1848740a187a685a784647287427681428081408130))).map Grid.toRows)
private def box29512_4_gram47_run0 : Option (Grid 12) := box29512_4_gram47_run0Rows.map Grid.ofRows
private theorem box29512_4_gram47_run0_eq : (box29512_4_gram46_left.bind (run row29512Orientation.signs 17 0xa165a68464816487618761a5a1848740a187a685a784647287427681428081408130)) = box29512_4_gram47_run0 := by decide +kernel

private theorem box29512_4_gram47_run : box29512_4_gram46_left.bind (run row29512Orientation.signs 17 0xa165a68464816487618761a5a1848740a187a685a784647287427681428081408130) = box29512_4_gram47_run0 :=
  box29512_4_gram47_run0_eq

def box29512_4_gram47 : Tree 12 := .close 17 0xa165a68464816487618761a5a1848740a187a685a784647287427681428081408130
private theorem box29512_4_gram47_checked : box29512_4_gram47.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram47_run (by decide +kernel)

private def box29512_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram46_right.bind (run row29512Orientation.signs 17 0x76b996b797b696817681618761a5a685a184a17497818740a7848742428081408130))).map Grid.toRows)
private def box29512_4_gram48_run0 : Option (Grid 12) := box29512_4_gram48_run0Rows.map Grid.ofRows
private theorem box29512_4_gram48_run0_eq : (box29512_4_gram46_right.bind (run row29512Orientation.signs 17 0x76b996b797b696817681618761a5a685a184a17497818740a7848742428081408130)) = box29512_4_gram48_run0 := by decide +kernel

private theorem box29512_4_gram48_run : box29512_4_gram46_right.bind (run row29512Orientation.signs 17 0x76b996b797b696817681618761a5a685a184a17497818740a7848742428081408130) = box29512_4_gram48_run0 :=
  box29512_4_gram48_run0_eq

def box29512_4_gram48 : Tree 12 := .close 17 0x76b996b797b696817681618761a5a685a184a17497818740a7848742428081408130
private theorem box29512_4_gram48_checked : box29512_4_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram48_run (by decide +kernel)

def box29512_4_gram46 : Tree 12 := .split 0 0x0 0 8 (194188994739883) box29512_4_gram47 box29512_4_gram48
private theorem box29512_4_gram46_checked : box29512_4_gram46.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram46_run box29512_4_gram46_left_eq box29512_4_gram46_right_eq box29512_4_gram47_checked box29512_4_gram48_checked

def box29512_4_gram42 : Tree 12 := .split 1 0x8320 4 8 (-100036868628965) box29512_4_gram43 box29512_4_gram46
private theorem box29512_4_gram42_checked : box29512_4_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram42_run box29512_4_gram42_left_eq box29512_4_gram42_right_eq box29512_4_gram43_checked box29512_4_gram46_checked

def box29512_4_gram38 : Tree 12 := .split 1 0x8374 0 8 (182742926806589) box29512_4_gram39 box29512_4_gram42
private theorem box29512_4_gram38_checked : box29512_4_gram38.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram38_run box29512_4_gram38_left_eq box29512_4_gram38_right_eq box29512_4_gram39_checked box29512_4_gram42_checked

private theorem box29512_4_gram49_run : box29512_4_gram37_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram37_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram37_right

private def box29512_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram37_right 0 0 0 8 (182742926806589) false).map Grid.toRows)
private def box29512_4_gram49_left : Option (Grid 12) := box29512_4_gram49_leftRows.map Grid.ofRows
private theorem box29512_4_gram49_left_eq : splitChild? row29512Orientation.signs box29512_4_gram37_right 0 0 0 8 (182742926806589) false = box29512_4_gram49_left := by decide +kernel

private def box29512_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram37_right 0 0 0 8 (182742926806589) true).map Grid.toRows)
private def box29512_4_gram49_right : Option (Grid 12) := box29512_4_gram49_rightRows.map Grid.ofRows
private theorem box29512_4_gram49_right_eq : splitChild? row29512Orientation.signs box29512_4_gram37_right 0 0 0 8 (182742926806589) true = box29512_4_gram49_right := by decide +kernel

private def box29512_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram49_left.bind (run row29512Orientation.signs 26 0x87a1a781a740a14081a7718661a5a165a184a084a653a651a7406310a1876187a0876087a7847184768287408731834081408130))).map Grid.toRows)
private def box29512_4_gram50_run0 : Option (Grid 12) := box29512_4_gram50_run0Rows.map Grid.ofRows
private theorem box29512_4_gram50_run0_eq : (box29512_4_gram49_left.bind (run row29512Orientation.signs 26 0x87a1a781a740a14081a7718661a5a165a184a084a653a651a7406310a1876187a0876087a7847184768287408731834081408130)) = box29512_4_gram50_run0 := by decide +kernel

private theorem box29512_4_gram50_run : box29512_4_gram49_left.bind (run row29512Orientation.signs 26 0x87a1a781a740a14081a7718661a5a165a184a084a653a651a7406310a1876187a0876087a7847184768287408731834081408130) = box29512_4_gram50_run0 :=
  box29512_4_gram50_run0_eq

def box29512_4_gram50 : Tree 12 := .close 26 0x87a1a781a740a14081a7718661a5a165a184a084a653a651a7406310a1876187a0876087a7847184768287408731834081408130
private theorem box29512_4_gram50_checked : box29512_4_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram50_run (by decide +kernel)

private def box29512_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram49_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_4_gram51_run0 : Option (Grid 12) := box29512_4_gram51_run0Rows.map Grid.ofRows
private theorem box29512_4_gram51_run0_eq : (box29512_4_gram49_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_4_gram51_run0 := by decide +kernel

private theorem box29512_4_gram51_run : box29512_4_gram49_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_4_gram51_run0 :=
  box29512_4_gram51_run0_eq

private def box29512_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram51_run0 0 0 4 8 (-76570603285807) false).map Grid.toRows)
private def box29512_4_gram51_left : Option (Grid 12) := box29512_4_gram51_leftRows.map Grid.ofRows
private theorem box29512_4_gram51_left_eq : splitChild? row29512Orientation.signs box29512_4_gram51_run0 0 0 4 8 (-76570603285807) false = box29512_4_gram51_left := by decide +kernel

private def box29512_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram51_run0 0 0 4 8 (-76570603285807) true).map Grid.toRows)
private def box29512_4_gram51_right : Option (Grid 12) := box29512_4_gram51_rightRows.map Grid.ofRows
private theorem box29512_4_gram51_right_eq : splitChild? row29512Orientation.signs box29512_4_gram51_run0 0 0 4 8 (-76570603285807) true = box29512_4_gram51_right := by decide +kernel

private def box29512_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram51_left.bind (run row29512Orientation.signs 32 0x619896b797b6817661a5a165a684768496816481a6516487618761a5a184a6539781768164816381a1876187a78471848740872121306320a6858731328083408140))).map Grid.toRows)
private def box29512_4_gram52_run0 : Option (Grid 12) := box29512_4_gram52_run0Rows.map Grid.ofRows
private theorem box29512_4_gram52_run0_eq : (box29512_4_gram51_left.bind (run row29512Orientation.signs 32 0x619896b797b6817661a5a165a684768496816481a6516487618761a5a184a6539781768164816381a1876187a78471848740872121306320a6858731328083408140)) = box29512_4_gram52_run0 := by decide +kernel

private def box29512_4_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram52_run0.bind (run row29512Orientation.signs 1 0x6198))).map Grid.toRows)
private def box29512_4_gram52_run32 : Option (Grid 12) := box29512_4_gram52_run32Rows.map Grid.ofRows
private theorem box29512_4_gram52_run32_eq : (box29512_4_gram52_run0.bind (run row29512Orientation.signs 1 0x6198)) = box29512_4_gram52_run32 := by decide +kernel

private theorem box29512_4_gram52_run : box29512_4_gram51_left.bind (run row29512Orientation.signs 33 0x619896b797b6817661a5a165a684768496816481a6516487618761a5a184a6539781768164816381a1876187a78471848740872121306320a6858731328083408140) = box29512_4_gram52_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x619896b797b6817661a5a165a684768496816481a6516487618761a5a184a6539781768164816381a1876187a78471848740872121306320a6858731328083408140 box29512_4_gram52_run0_eq (box29512_4_gram52_run32_eq)

def box29512_4_gram52 : Tree 12 := .close 33 0x619896b797b6817661a5a165a684768496816481a6516487618761a5a184a6539781768164816381a1876187a78471848740872121306320a6858731328083408140
private theorem box29512_4_gram52_checked : box29512_4_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram52_run (by decide +kernel)

private def box29512_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram51_right.bind (run row29512Orientation.signs 17 0x918797b69681768196b761a5a18497817681a187a685a78471848740873183408140))).map Grid.toRows)
private def box29512_4_gram53_run0 : Option (Grid 12) := box29512_4_gram53_run0Rows.map Grid.ofRows
private theorem box29512_4_gram53_run0_eq : (box29512_4_gram51_right.bind (run row29512Orientation.signs 17 0x918797b69681768196b761a5a18497817681a187a685a78471848740873183408140)) = box29512_4_gram53_run0 := by decide +kernel

private theorem box29512_4_gram53_run : box29512_4_gram51_right.bind (run row29512Orientation.signs 17 0x918797b69681768196b761a5a18497817681a187a685a78471848740873183408140) = box29512_4_gram53_run0 :=
  box29512_4_gram53_run0_eq

def box29512_4_gram53 : Tree 12 := .close 17 0x918797b69681768196b761a5a18497817681a187a685a78471848740873183408140
private theorem box29512_4_gram53_checked : box29512_4_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram53_run (by decide +kernel)

def box29512_4_gram51 : Tree 12 := .split 2 0x81308320 4 8 (-76570603285807) box29512_4_gram52 box29512_4_gram53
private theorem box29512_4_gram51_checked : box29512_4_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram49_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram51_run box29512_4_gram51_left_eq box29512_4_gram51_right_eq box29512_4_gram52_checked box29512_4_gram53_checked

def box29512_4_gram49 : Tree 12 := .split 0 0x0 0 8 (182742926806589) box29512_4_gram50 box29512_4_gram51
private theorem box29512_4_gram49_checked : box29512_4_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram49_run box29512_4_gram49_left_eq box29512_4_gram49_right_eq box29512_4_gram50_checked box29512_4_gram51_checked

def box29512_4_gram37 : Tree 12 := .split 0 0x0 4 8 (-88303735957386) box29512_4_gram38 box29512_4_gram49
private theorem box29512_4_gram37_checked : box29512_4_gram37.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram37_run box29512_4_gram37_left_eq box29512_4_gram37_right_eq box29512_4_gram38_checked box29512_4_gram49_checked

def box29512_4_gram31 : Tree 12 := .split 0 0x0 0 8 (159850790940001) box29512_4_gram32 box29512_4_gram37
private theorem box29512_4_gram31_checked : box29512_4_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram31_run box29512_4_gram31_left_eq box29512_4_gram31_right_eq box29512_4_gram32_checked box29512_4_gram37_checked

private theorem box29512_4_gram54_run : box29512_4_gram30_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram30_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram30_right

private def box29512_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram30_right 0 0 0 8 (159850790940001) false).map Grid.toRows)
private def box29512_4_gram54_left : Option (Grid 12) := box29512_4_gram54_leftRows.map Grid.ofRows
private theorem box29512_4_gram54_left_eq : splitChild? row29512Orientation.signs box29512_4_gram30_right 0 0 0 8 (159850790940001) false = box29512_4_gram54_left := by decide +kernel

private def box29512_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram30_right 0 0 0 8 (159850790940001) true).map Grid.toRows)
private def box29512_4_gram54_right : Option (Grid 12) := box29512_4_gram54_rightRows.map Grid.ofRows
private theorem box29512_4_gram54_right_eq : splitChild? row29512Orientation.signs box29512_4_gram30_right 0 0 0 8 (159850790940001) true = box29512_4_gram54_right := by decide +kernel

private def box29512_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram54_left.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_4_gram55_run0 : Option (Grid 12) := box29512_4_gram55_run0Rows.map Grid.ofRows
private theorem box29512_4_gram55_run0_eq : (box29512_4_gram54_left.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_4_gram55_run0 := by decide +kernel

private theorem box29512_4_gram55_run : box29512_4_gram54_left.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_4_gram55_run0 :=
  box29512_4_gram55_run0_eq

def box29512_4_gram55 : Tree 12 := .close 3 0x847242808740
private theorem box29512_4_gram55_checked : box29512_4_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram55_run (by decide +kernel)

private theorem box29512_4_gram56_run : box29512_4_gram54_right.bind (run row29512Orientation.signs 0 0x0) = box29512_4_gram54_right :=
  run_from_zero row29512Orientation.signs 0 box29512_4_gram54_right

private def box29512_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram54_right 0 0 4 8 (-41371205271069) false).map Grid.toRows)
private def box29512_4_gram56_left : Option (Grid 12) := box29512_4_gram56_leftRows.map Grid.ofRows
private theorem box29512_4_gram56_left_eq : splitChild? row29512Orientation.signs box29512_4_gram54_right 0 0 4 8 (-41371205271069) false = box29512_4_gram56_left := by decide +kernel

private def box29512_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram54_right 0 0 4 8 (-41371205271069) true).map Grid.toRows)
private def box29512_4_gram56_right : Option (Grid 12) := box29512_4_gram56_rightRows.map Grid.ofRows
private theorem box29512_4_gram56_right_eq : splitChild? row29512Orientation.signs box29512_4_gram54_right 0 0 4 8 (-41371205271069) true = box29512_4_gram56_right := by decide +kernel

private def box29512_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram56_left.bind (run row29512Orientation.signs 3 0x837487424280))).map Grid.toRows)
private def box29512_4_gram57_run0 : Option (Grid 12) := box29512_4_gram57_run0Rows.map Grid.ofRows
private theorem box29512_4_gram57_run0_eq : (box29512_4_gram56_left.bind (run row29512Orientation.signs 3 0x837487424280)) = box29512_4_gram57_run0 := by decide +kernel

private theorem box29512_4_gram57_run : box29512_4_gram56_left.bind (run row29512Orientation.signs 3 0x837487424280) = box29512_4_gram57_run0 :=
  box29512_4_gram57_run0_eq

private def box29512_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram57_run0 0 0 0 8 (182742926806589) false).map Grid.toRows)
private def box29512_4_gram57_left : Option (Grid 12) := box29512_4_gram57_leftRows.map Grid.ofRows
private theorem box29512_4_gram57_left_eq : splitChild? row29512Orientation.signs box29512_4_gram57_run0 0 0 0 8 (182742926806589) false = box29512_4_gram57_left := by decide +kernel

private def box29512_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_4_gram57_run0 0 0 0 8 (182742926806589) true).map Grid.toRows)
private def box29512_4_gram57_right : Option (Grid 12) := box29512_4_gram57_rightRows.map Grid.ofRows
private theorem box29512_4_gram57_right_eq : splitChild? row29512Orientation.signs box29512_4_gram57_run0 0 0 0 8 (182742926806589) true = box29512_4_gram57_right := by decide +kernel

private def box29512_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram57_left.bind (run row29512Orientation.signs 32 0xb192b152b532913292815371527175213280217083407340814071407510b3975287508775b685a6b5867586b876b276b1847184a6537682708286728072978163808470874073406340714063106487a68561847084608464826472874276814281854187314280834081408130))).map Grid.toRows)
private def box29512_4_gram58_run0 : Option (Grid 12) := box29512_4_gram58_run0Rows.map Grid.ofRows
private theorem box29512_4_gram58_run0_eq : (box29512_4_gram57_left.bind (run row29512Orientation.signs 32 0xb192b152b532913292815371527175213280217083407340814071407510b3975287508775b685a6b5867586b876b276b1847184a6537682708286728072978163808470874073406340714063106487a68561847084608464826472874276814281854187314280834081408130)) = box29512_4_gram58_run0 := by decide +kernel

private def box29512_4_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram58_run0.bind (run row29512Orientation.signs 23 0xb192b152b532913292815371527175213280217083407340814071407510b3975287508775b685a6b5867586b876))).map Grid.toRows)
private def box29512_4_gram58_run32 : Option (Grid 12) := box29512_4_gram58_run32Rows.map Grid.ofRows
private theorem box29512_4_gram58_run32_eq : (box29512_4_gram58_run0.bind (run row29512Orientation.signs 23 0xb192b152b532913292815371527175213280217083407340814071407510b3975287508775b685a6b5867586b876)) = box29512_4_gram58_run32 := by decide +kernel

private theorem box29512_4_gram58_run : box29512_4_gram57_left.bind (run row29512Orientation.signs 55 0xb192b152b532913292815371527175213280217083407340814071407510b3975287508775b685a6b5867586b876b276b1847184a6537682708286728072978163808470874073406340714063106487a68561847084608464826472874276814281854187314280834081408130) = box29512_4_gram58_run32 :=
  run_from_eq row29512Orientation.signs 32 23 0xb192b152b532913292815371527175213280217083407340814071407510b3975287508775b685a6b5867586b876b276b1847184a6537682708286728072978163808470874073406340714063106487a68561847084608464826472874276814281854187314280834081408130 box29512_4_gram58_run0_eq (box29512_4_gram58_run32_eq)

def box29512_4_gram58 : Tree 12 := .close 55 0xb192b152b532913292815371527175213280217083407340814071407510b3975287508775b685a6b5867586b876b276b1847184a6537682708286728072978163808470874073406340714063106487a68561847084608464826472874276814281854187314280834081408130
private theorem box29512_4_gram58_checked : box29512_4_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box29512_4_gram58_run (by decide +kernel)

private def box29512_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram57_right.bind (run row29512Orientation.signs 19 0x76b996b797b69681768196b761a5a184a187a784718497817681874087318340814081308320))).map Grid.toRows)
private def box29512_4_gram59_run0 : Option (Grid 12) := box29512_4_gram59_run0Rows.map Grid.ofRows
private theorem box29512_4_gram59_run0_eq : (box29512_4_gram57_right.bind (run row29512Orientation.signs 19 0x76b996b797b69681768196b761a5a184a187a784718497817681874087318340814081308320)) = box29512_4_gram59_run0 := by decide +kernel

private theorem box29512_4_gram59_run : box29512_4_gram57_right.bind (run row29512Orientation.signs 19 0x76b996b797b69681768196b761a5a184a187a784718497817681874087318340814081308320) = box29512_4_gram59_run0 :=
  box29512_4_gram59_run0_eq

def box29512_4_gram59 : Tree 12 := .close 19 0x76b996b797b69681768196b761a5a184a187a784718497817681874087318340814081308320
private theorem box29512_4_gram59_checked : box29512_4_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram59_run (by decide +kernel)

def box29512_4_gram57 : Tree 12 := .split 3 0x837487424280 0 8 (182742926806589) box29512_4_gram58 box29512_4_gram59
private theorem box29512_4_gram57_checked : box29512_4_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box29512_4_gram57_run box29512_4_gram57_left_eq box29512_4_gram57_right_eq box29512_4_gram58_checked box29512_4_gram59_checked

private def box29512_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram56_right.bind (run row29512Orientation.signs 32 0xb192b152b532913292815371527175213270b170217073408140714052a8b398a287b08775b6b5867586b876b276a78470848374768286728072874087919743948181408130837487424280))).map Grid.toRows)
private def box29512_4_gram60_run0 : Option (Grid 12) := box29512_4_gram60_run0Rows.map Grid.ofRows
private theorem box29512_4_gram60_run0_eq : (box29512_4_gram56_right.bind (run row29512Orientation.signs 32 0xb192b152b532913292815371527175213270b170217073408140714052a8b398a287b08775b6b5867586b876b276a78470848374768286728072874087919743948181408130837487424280)) = box29512_4_gram60_run0 := by decide +kernel

private def box29512_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_4_gram60_run0.bind (run row29512Orientation.signs 6 0xb192b152b532913292815371))).map Grid.toRows)
private def box29512_4_gram60_run32 : Option (Grid 12) := box29512_4_gram60_run32Rows.map Grid.ofRows
private theorem box29512_4_gram60_run32_eq : (box29512_4_gram60_run0.bind (run row29512Orientation.signs 6 0xb192b152b532913292815371)) = box29512_4_gram60_run32 := by decide +kernel

private theorem box29512_4_gram60_run : box29512_4_gram56_right.bind (run row29512Orientation.signs 38 0xb192b152b532913292815371527175213270b170217073408140714052a8b398a287b08775b6b5867586b876b276a78470848374768286728072874087919743948181408130837487424280) = box29512_4_gram60_run32 :=
  run_from_eq row29512Orientation.signs 32 6 0xb192b152b532913292815371527175213270b170217073408140714052a8b398a287b08775b6b5867586b876b276a78470848374768286728072874087919743948181408130837487424280 box29512_4_gram60_run0_eq (box29512_4_gram60_run32_eq)

def box29512_4_gram60 : Tree 12 := .close 38 0xb192b152b532913292815371527175213270b170217073408140714052a8b398a287b08775b6b5867586b876b276a78470848374768286728072874087919743948181408130837487424280
private theorem box29512_4_gram60_checked : box29512_4_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram56_right = true :=
  Tree.checkToFrom_close_eq box29512_4_gram60_run (by decide +kernel)

def box29512_4_gram56 : Tree 12 := .split 0 0x0 4 8 (-41371205271069) box29512_4_gram57 box29512_4_gram60
private theorem box29512_4_gram56_checked : box29512_4_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram54_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram56_run box29512_4_gram56_left_eq box29512_4_gram56_right_eq box29512_4_gram57_checked box29512_4_gram60_checked

def box29512_4_gram54 : Tree 12 := .split 0 0x0 0 8 (159850790940001) box29512_4_gram55 box29512_4_gram56
private theorem box29512_4_gram54_checked : box29512_4_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram54_run box29512_4_gram54_left_eq box29512_4_gram54_right_eq box29512_4_gram55_checked box29512_4_gram56_checked

def box29512_4_gram30 : Tree 12 := .split 0 0x0 4 8 (-64837470614227) box29512_4_gram31 box29512_4_gram54
private theorem box29512_4_gram30_checked : box29512_4_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram30_run box29512_4_gram30_left_eq box29512_4_gram30_right_eq box29512_4_gram31_checked box29512_4_gram54_checked

def box29512_4_gram28 : Tree 12 := .split 0 0x0 0 8 (114066519206825) box29512_4_gram29 box29512_4_gram30
theorem box29512_4_gram28_checked : box29512_4_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_4_gram28_run box29512_4_gram28_left_eq box29512_4_gram28_right_eq box29512_4_gram29_checked box29512_4_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
