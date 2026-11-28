module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram192_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_6_gram236_run0 : Option (Grid 12) := box12112_6_gram236_run0Rows.map Grid.ofRows
private theorem box12112_6_gram236_run0_eq : (box12112_6_gram192_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_6_gram236_run0 := by decide +kernel

private theorem box12112_6_gram236_run : box12112_6_gram192_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_6_gram236_run0 :=
  box12112_6_gram236_run0_eq

private def box12112_6_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram236_run0 0 0 2 8 (-63891426070676) false).map Grid.toRows)
private def box12112_6_gram236_left : Option (Grid 12) := box12112_6_gram236_leftRows.map Grid.ofRows
private theorem box12112_6_gram236_left_eq : splitChild? row12112Orientation.signs box12112_6_gram236_run0 0 0 2 8 (-63891426070676) false = box12112_6_gram236_left := by decide +kernel

private def box12112_6_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram236_run0 0 0 2 8 (-63891426070676) true).map Grid.toRows)
private def box12112_6_gram236_right : Option (Grid 12) := box12112_6_gram236_rightRows.map Grid.ofRows
private theorem box12112_6_gram236_right_eq : splitChild? row12112Orientation.signs box12112_6_gram236_run0 0 0 2 8 (-63891426070676) true = box12112_6_gram236_right := by decide +kernel

private theorem box12112_6_gram237_run : box12112_6_gram236_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram236_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram236_left

private def box12112_6_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram236_left 0 0 2 3 (49942702785355) false).map Grid.toRows)
private def box12112_6_gram237_left : Option (Grid 12) := box12112_6_gram237_leftRows.map Grid.ofRows
private theorem box12112_6_gram237_left_eq : splitChild? row12112Orientation.signs box12112_6_gram236_left 0 0 2 3 (49942702785355) false = box12112_6_gram237_left := by decide +kernel

private def box12112_6_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram236_left 0 0 2 3 (49942702785355) true).map Grid.toRows)
private def box12112_6_gram237_right : Option (Grid 12) := box12112_6_gram237_rightRows.map Grid.ofRows
private theorem box12112_6_gram237_right_eq : splitChild? row12112Orientation.signs box12112_6_gram236_left 0 0 2 3 (49942702785355) true = box12112_6_gram237_right := by decide +kernel

private def box12112_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram237_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_6_gram238_run0 : Option (Grid 12) := box12112_6_gram238_run0Rows.map Grid.ofRows
private theorem box12112_6_gram238_run0_eq : (box12112_6_gram237_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_6_gram238_run0 := by decide +kernel

private theorem box12112_6_gram238_run : box12112_6_gram237_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_6_gram238_run0 :=
  box12112_6_gram238_run0_eq

private def box12112_6_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram238_run0 0 0 3 6 (-12295930791605) false).map Grid.toRows)
private def box12112_6_gram238_left : Option (Grid 12) := box12112_6_gram238_leftRows.map Grid.ofRows
private theorem box12112_6_gram238_left_eq : splitChild? row12112Orientation.signs box12112_6_gram238_run0 0 0 3 6 (-12295930791605) false = box12112_6_gram238_left := by decide +kernel

private def box12112_6_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram238_run0 0 0 3 6 (-12295930791605) true).map Grid.toRows)
private def box12112_6_gram238_right : Option (Grid 12) := box12112_6_gram238_rightRows.map Grid.ofRows
private theorem box12112_6_gram238_right_eq : splitChild? row12112Orientation.signs box12112_6_gram238_run0 0 0 3 6 (-12295930791605) true = box12112_6_gram238_right := by decide +kernel

private def box12112_6_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram238_left.bind (run row12112Orientation.signs 21 0x76b37683863263b7b3877683b873b863863263b7b3767683863263b77683863263b77683863263b77683))).map Grid.toRows)
private def box12112_6_gram239_run0 : Option (Grid 12) := box12112_6_gram239_run0Rows.map Grid.ofRows
private theorem box12112_6_gram239_run0_eq : (box12112_6_gram238_left.bind (run row12112Orientation.signs 21 0x76b37683863263b7b3877683b873b863863263b7b3767683863263b77683863263b77683863263b77683)) = box12112_6_gram239_run0 := by decide +kernel

private theorem box12112_6_gram239_run : box12112_6_gram238_left.bind (run row12112Orientation.signs 21 0x76b37683863263b7b3877683b873b863863263b7b3767683863263b77683863263b77683863263b77683) = box12112_6_gram239_run0 :=
  box12112_6_gram239_run0_eq

def box12112_6_gram239 : Tree 12 := .close 21 0x76b37683863263b7b3877683b873b863863263b7b3767683863263b77683863263b77683863263b77683
private theorem box12112_6_gram239_checked : box12112_6_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram238_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram239_run (by decide +kernel)

private def box12112_6_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram238_right.bind (run row12112Orientation.signs 15 0xb273b26363b7b38776837283b873b8637263863263b73286b37676838632))).map Grid.toRows)
private def box12112_6_gram240_run0 : Option (Grid 12) := box12112_6_gram240_run0Rows.map Grid.ofRows
private theorem box12112_6_gram240_run0_eq : (box12112_6_gram238_right.bind (run row12112Orientation.signs 15 0xb273b26363b7b38776837283b873b8637263863263b73286b37676838632)) = box12112_6_gram240_run0 := by decide +kernel

private theorem box12112_6_gram240_run : box12112_6_gram238_right.bind (run row12112Orientation.signs 15 0xb273b26363b7b38776837283b873b8637263863263b73286b37676838632) = box12112_6_gram240_run0 :=
  box12112_6_gram240_run0_eq

def box12112_6_gram240 : Tree 12 := .close 15 0xb273b26363b7b38776837283b873b8637263863263b73286b37676838632
private theorem box12112_6_gram240_checked : box12112_6_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram238_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram240_run (by decide +kernel)

def box12112_6_gram238 : Tree 12 := .split 3 0x863286526532 3 6 (-12295930791605) box12112_6_gram239 box12112_6_gram240
private theorem box12112_6_gram238_checked : box12112_6_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram238_run box12112_6_gram238_left_eq box12112_6_gram238_right_eq box12112_6_gram239_checked box12112_6_gram240_checked

private def box12112_6_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram237_right.bind (run row12112Orientation.signs 4 0x5120506360322130))).map Grid.toRows)
private def box12112_6_gram241_run0 : Option (Grid 12) := box12112_6_gram241_run0Rows.map Grid.ofRows
private theorem box12112_6_gram241_run0_eq : (box12112_6_gram237_right.bind (run row12112Orientation.signs 4 0x5120506360322130)) = box12112_6_gram241_run0 := by decide +kernel

private theorem box12112_6_gram241_run : box12112_6_gram237_right.bind (run row12112Orientation.signs 4 0x5120506360322130) = box12112_6_gram241_run0 :=
  box12112_6_gram241_run0_eq

private def box12112_6_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram241_run0 0 0 3 6 (-12295930791605) false).map Grid.toRows)
private def box12112_6_gram241_left : Option (Grid 12) := box12112_6_gram241_leftRows.map Grid.ofRows
private theorem box12112_6_gram241_left_eq : splitChild? row12112Orientation.signs box12112_6_gram241_run0 0 0 3 6 (-12295930791605) false = box12112_6_gram241_left := by decide +kernel

private def box12112_6_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram241_run0 0 0 3 6 (-12295930791605) true).map Grid.toRows)
private def box12112_6_gram241_right : Option (Grid 12) := box12112_6_gram241_rightRows.map Grid.ofRows
private theorem box12112_6_gram241_right_eq : splitChild? row12112Orientation.signs box12112_6_gram241_run0 0 0 3 6 (-12295930791605) true = box12112_6_gram241_right := by decide +kernel

private def box12112_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram241_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_6_gram242_run0 : Option (Grid 12) := box12112_6_gram242_run0Rows.map Grid.ofRows
private theorem box12112_6_gram242_run0_eq : (box12112_6_gram241_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_6_gram242_run0 := by decide +kernel

private theorem box12112_6_gram242_run : box12112_6_gram241_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_6_gram242_run0 :=
  box12112_6_gram242_run0_eq

private def box12112_6_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram242_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram242_left : Option (Grid 12) := box12112_6_gram242_leftRows.map Grid.ofRows
private theorem box12112_6_gram242_left_eq : splitChild? row12112Orientation.signs box12112_6_gram242_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram242_left := by decide +kernel

private def box12112_6_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram242_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram242_right : Option (Grid 12) := box12112_6_gram242_rightRows.map Grid.ofRows
private theorem box12112_6_gram242_right_eq : splitChild? row12112Orientation.signs box12112_6_gram242_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram242_right := by decide +kernel

private def box12112_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram242_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_6_gram243_run0 : Option (Grid 12) := box12112_6_gram243_run0Rows.map Grid.ofRows
private theorem box12112_6_gram243_run0_eq : (box12112_6_gram242_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_6_gram243_run0 := by decide +kernel

private theorem box12112_6_gram243_run : box12112_6_gram242_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_6_gram243_run0 :=
  box12112_6_gram243_run0_eq

private def box12112_6_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram243_run0 0 0 2 3 (66499921599711) false).map Grid.toRows)
private def box12112_6_gram243_left : Option (Grid 12) := box12112_6_gram243_leftRows.map Grid.ofRows
private theorem box12112_6_gram243_left_eq : splitChild? row12112Orientation.signs box12112_6_gram243_run0 0 0 2 3 (66499921599711) false = box12112_6_gram243_left := by decide +kernel

private def box12112_6_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram243_run0 0 0 2 3 (66499921599711) true).map Grid.toRows)
private def box12112_6_gram243_right : Option (Grid 12) := box12112_6_gram243_rightRows.map Grid.ofRows
private theorem box12112_6_gram243_right_eq : splitChild? row12112Orientation.signs box12112_6_gram243_run0 0 0 2 3 (66499921599711) true = box12112_6_gram243_right := by decide +kernel

private def box12112_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram243_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b8b3879286a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130))).map Grid.toRows)
private def box12112_6_gram244_run0 : Option (Grid 12) := box12112_6_gram244_run0Rows.map Grid.ofRows
private theorem box12112_6_gram244_run0_eq : (box12112_6_gram243_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b8b3879286a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130)) = box12112_6_gram244_run0 := by decide +kernel

private def box12112_6_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram244_run0.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b8b3879286a8b586b3b873b563b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_6_gram244_run32 : Option (Grid 12) := box12112_6_gram244_run32Rows.map Grid.ofRows
private theorem box12112_6_gram244_run32_eq : (box12112_6_gram244_run0.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b8b3879286a8b586b3b873b563b263b832b387b873b263b832)) = box12112_6_gram244_run32 := by decide +kernel

private theorem box12112_6_gram244_run : box12112_6_gram243_left.bind (run row12112Orientation.signs 54 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b8b3879286a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130) = box12112_6_gram244_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b8b3879286a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130 box12112_6_gram244_run0_eq (box12112_6_gram244_run32_eq)

def box12112_6_gram244 : Tree 12 := .close 54 0x51baa1b8a8b5b1a5a1949182a152b532b132a2b8b3879286a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b372b263b372b276b16576838632728353825182865265328132613251322130
private theorem box12112_6_gram244_checked : box12112_6_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram243_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram244_run (by decide +kernel)

private def box12112_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram243_right.bind (run row12112Orientation.signs 19 0x8690907190218673907391827632813271327032728372639362815251328032603292712130))).map Grid.toRows)
private def box12112_6_gram245_run0 : Option (Grid 12) := box12112_6_gram245_run0Rows.map Grid.ofRows
private theorem box12112_6_gram245_run0_eq : (box12112_6_gram243_right.bind (run row12112Orientation.signs 19 0x8690907190218673907391827632813271327032728372639362815251328032603292712130)) = box12112_6_gram245_run0 := by decide +kernel

private theorem box12112_6_gram245_run : box12112_6_gram243_right.bind (run row12112Orientation.signs 19 0x8690907190218673907391827632813271327032728372639362815251328032603292712130) = box12112_6_gram245_run0 :=
  box12112_6_gram245_run0_eq

private def box12112_6_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram245_run0 0 0 3 6 (-24372421880738) false).map Grid.toRows)
private def box12112_6_gram245_left : Option (Grid 12) := box12112_6_gram245_leftRows.map Grid.ofRows
private theorem box12112_6_gram245_left_eq : splitChild? row12112Orientation.signs box12112_6_gram245_run0 0 0 3 6 (-24372421880738) false = box12112_6_gram245_left := by decide +kernel

private def box12112_6_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram245_run0 0 0 3 6 (-24372421880738) true).map Grid.toRows)
private def box12112_6_gram245_right : Option (Grid 12) := box12112_6_gram245_rightRows.map Grid.ofRows
private theorem box12112_6_gram245_right_eq : splitChild? row12112Orientation.signs box12112_6_gram245_run0 0 0 3 6 (-24372421880738) true = box12112_6_gram245_right := by decide +kernel

private def box12112_6_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram245_left.bind (run row12112Orientation.signs 32 0x91849182849184618690816380639182869092866194906380639362869064809286906380639362927186909286906380639362869092868063869080638690906380639362863261326032))).map Grid.toRows)
private def box12112_6_gram246_run0 : Option (Grid 12) := box12112_6_gram246_run0Rows.map Grid.ofRows
private theorem box12112_6_gram246_run0_eq : (box12112_6_gram245_left.bind (run row12112Orientation.signs 32 0x91849182849184618690816380639182869092866194906380639362869064809286906380639362927186909286906380639362869092868063869080638690906380639362863261326032)) = box12112_6_gram246_run0 := by decide +kernel

private def box12112_6_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram246_run0.bind (run row12112Orientation.signs 6 0x918491828491846186908163))).map Grid.toRows)
private def box12112_6_gram246_run32 : Option (Grid 12) := box12112_6_gram246_run32Rows.map Grid.ofRows
private theorem box12112_6_gram246_run32_eq : (box12112_6_gram246_run0.bind (run row12112Orientation.signs 6 0x918491828491846186908163)) = box12112_6_gram246_run32 := by decide +kernel

private theorem box12112_6_gram246_run : box12112_6_gram245_left.bind (run row12112Orientation.signs 38 0x91849182849184618690816380639182869092866194906380639362869064809286906380639362927186909286906380639362869092868063869080638690906380639362863261326032) = box12112_6_gram246_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x91849182849184618690816380639182869092866194906380639362869064809286906380639362927186909286906380639362869092868063869080638690906380639362863261326032 box12112_6_gram246_run0_eq (box12112_6_gram246_run32_eq)

def box12112_6_gram246 : Tree 12 := .close 38 0x91849182849184618690816380639182869092866194906380639362869064809286906380639362927186909286906380639362869092868063869080638690906380639362863261326032
private theorem box12112_6_gram246_checked : box12112_6_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram246_run (by decide +kernel)

private def box12112_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram245_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3767683b162863265326132))).map Grid.toRows)
private def box12112_6_gram247_run0 : Option (Grid 12) := box12112_6_gram247_run0Rows.map Grid.ofRows
private theorem box12112_6_gram247_run0_eq : (box12112_6_gram245_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3767683b162863265326132)) = box12112_6_gram247_run0 := by decide +kernel

private theorem box12112_6_gram247_run : box12112_6_gram245_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3767683b162863265326132) = box12112_6_gram247_run0 :=
  box12112_6_gram247_run0_eq

private def box12112_6_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram247_run0 0 0 2 8 (-99188796756202) false).map Grid.toRows)
private def box12112_6_gram247_left : Option (Grid 12) := box12112_6_gram247_leftRows.map Grid.ofRows
private theorem box12112_6_gram247_left_eq : splitChild? row12112Orientation.signs box12112_6_gram247_run0 0 0 2 8 (-99188796756202) false = box12112_6_gram247_left := by decide +kernel

private def box12112_6_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram247_run0 0 0 2 8 (-99188796756202) true).map Grid.toRows)
private def box12112_6_gram247_right : Option (Grid 12) := box12112_6_gram247_rightRows.map Grid.ofRows
private theorem box12112_6_gram247_right_eq : splitChild? row12112Orientation.signs box12112_6_gram247_run0 0 0 2 8 (-99188796756202) true = box12112_6_gram247_right := by decide +kernel

private def box12112_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram247_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b2636582538291825182b3728132))).map Grid.toRows)
private def box12112_6_gram248_run0 : Option (Grid 12) := box12112_6_gram248_run0Rows.map Grid.ofRows
private theorem box12112_6_gram248_run0_eq : (box12112_6_gram247_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b2636582538291825182b3728132)) = box12112_6_gram248_run0 := by decide +kernel

private theorem box12112_6_gram248_run : box12112_6_gram247_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b2636582538291825182b3728132) = box12112_6_gram248_run0 :=
  box12112_6_gram248_run0_eq

def box12112_6_gram248 : Tree 12 := .close 13 0x21b7b1a5a19472837183b563b2636582538291825182b3728132
private theorem box12112_6_gram248_checked : box12112_6_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram247_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram248_run (by decide +kernel)

private def box12112_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram247_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a194b563b263658291825182b37286328132))).map Grid.toRows)
private def box12112_6_gram249_run0 : Option (Grid 12) := box12112_6_gram249_run0Rows.map Grid.ofRows
private theorem box12112_6_gram249_run0_eq : (box12112_6_gram247_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a194b563b263658291825182b37286328132)) = box12112_6_gram249_run0 := by decide +kernel

private theorem box12112_6_gram249_run : box12112_6_gram247_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a194b563b263658291825182b37286328132) = box12112_6_gram249_run0 :=
  box12112_6_gram249_run0_eq

def box12112_6_gram249 : Tree 12 := .close 11 0x21b7b1a5a194b563b263658291825182b37286328132
private theorem box12112_6_gram249_checked : box12112_6_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram249_run (by decide +kernel)

def box12112_6_gram247 : Tree 12 := .split 11 0xb263b372b263b372b263b3767683b162863265326132 2 8 (-99188796756202) box12112_6_gram248 box12112_6_gram249
private theorem box12112_6_gram247_checked : box12112_6_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram247_run box12112_6_gram247_left_eq box12112_6_gram247_right_eq box12112_6_gram248_checked box12112_6_gram249_checked

def box12112_6_gram245 : Tree 12 := .split 19 0x8690907190218673907391827632813271327032728372639362815251328032603292712130 3 6 (-24372421880738) box12112_6_gram246 box12112_6_gram247
private theorem box12112_6_gram245_checked : box12112_6_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram245_run box12112_6_gram245_left_eq box12112_6_gram245_right_eq box12112_6_gram246_checked box12112_6_gram247_checked

def box12112_6_gram243 : Tree 12 := .split 1 0x7283 2 3 (66499921599711) box12112_6_gram244 box12112_6_gram245
private theorem box12112_6_gram243_checked : box12112_6_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram242_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram243_run box12112_6_gram243_left_eq box12112_6_gram243_right_eq box12112_6_gram244_checked box12112_6_gram245_checked

private def box12112_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram242_right.bind (run row12112Orientation.signs 2 0x86328652))).map Grid.toRows)
private def box12112_6_gram250_run0 : Option (Grid 12) := box12112_6_gram250_run0Rows.map Grid.ofRows
private theorem box12112_6_gram250_run0_eq : (box12112_6_gram242_right.bind (run row12112Orientation.signs 2 0x86328652)) = box12112_6_gram250_run0 := by decide +kernel

private theorem box12112_6_gram250_run : box12112_6_gram242_right.bind (run row12112Orientation.signs 2 0x86328652) = box12112_6_gram250_run0 :=
  box12112_6_gram250_run0_eq

private def box12112_6_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram250_run0 0 0 2 3 (66499921599711) false).map Grid.toRows)
private def box12112_6_gram250_left : Option (Grid 12) := box12112_6_gram250_leftRows.map Grid.ofRows
private theorem box12112_6_gram250_left_eq : splitChild? row12112Orientation.signs box12112_6_gram250_run0 0 0 2 3 (66499921599711) false = box12112_6_gram250_left := by decide +kernel

private def box12112_6_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram250_run0 0 0 2 3 (66499921599711) true).map Grid.toRows)
private def box12112_6_gram250_right : Option (Grid 12) := box12112_6_gram250_rightRows.map Grid.ofRows
private theorem box12112_6_gram250_right_eq : splitChild? row12112Orientation.signs box12112_6_gram250_run0 0 0 2 3 (66499921599711) true = box12112_6_gram250_right := by decide +kernel

private def box12112_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram250_left.bind (run row12112Orientation.signs 8 0x81949182846192868632813261322130))).map Grid.toRows)
private def box12112_6_gram251_run0 : Option (Grid 12) := box12112_6_gram251_run0Rows.map Grid.ofRows
private theorem box12112_6_gram251_run0_eq : (box12112_6_gram250_left.bind (run row12112Orientation.signs 8 0x81949182846192868632813261322130)) = box12112_6_gram251_run0 := by decide +kernel

private theorem box12112_6_gram251_run : box12112_6_gram250_left.bind (run row12112Orientation.signs 8 0x81949182846192868632813261322130) = box12112_6_gram251_run0 :=
  box12112_6_gram251_run0_eq

def box12112_6_gram251 : Tree 12 := .close 8 0x81949182846192868632813261322130
private theorem box12112_6_gram251_checked : box12112_6_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram251_run (by decide +kernel)

private def box12112_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram250_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130))).map Grid.toRows)
private def box12112_6_gram252_run0 : Option (Grid 12) := box12112_6_gram252_run0Rows.map Grid.ofRows
private theorem box12112_6_gram252_run0_eq : (box12112_6_gram250_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130)) = box12112_6_gram252_run0 := by decide +kernel

private theorem box12112_6_gram252_run : box12112_6_gram250_right.bind (run row12112Orientation.signs 11 0x61949184846161946480806391828132613260322130) = box12112_6_gram252_run0 :=
  box12112_6_gram252_run0_eq

def box12112_6_gram252 : Tree 12 := .close 11 0x61949184846161946480806391828132613260322130
private theorem box12112_6_gram252_checked : box12112_6_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram252_run (by decide +kernel)

def box12112_6_gram250 : Tree 12 := .split 2 0x86328652 2 3 (66499921599711) box12112_6_gram251 box12112_6_gram252
private theorem box12112_6_gram250_checked : box12112_6_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram242_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram250_run box12112_6_gram250_left_eq box12112_6_gram250_right_eq box12112_6_gram251_checked box12112_6_gram252_checked

def box12112_6_gram242 : Tree 12 := .split 1 0x7263 2 8 (-87423006527693) box12112_6_gram243 box12112_6_gram250
private theorem box12112_6_gram242_checked : box12112_6_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram241_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram242_run box12112_6_gram242_left_eq box12112_6_gram242_right_eq box12112_6_gram243_checked box12112_6_gram250_checked

private def box12112_6_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram241_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_6_gram253_run0 : Option (Grid 12) := box12112_6_gram253_run0Rows.map Grid.ofRows
private theorem box12112_6_gram253_run0_eq : (box12112_6_gram241_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_6_gram253_run0 := by decide +kernel

private theorem box12112_6_gram253_run : box12112_6_gram241_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_6_gram253_run0 :=
  box12112_6_gram253_run0_eq

private def box12112_6_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram253_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram253_left : Option (Grid 12) := box12112_6_gram253_leftRows.map Grid.ofRows
private theorem box12112_6_gram253_left_eq : splitChild? row12112Orientation.signs box12112_6_gram253_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram253_left := by decide +kernel

private def box12112_6_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram253_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram253_right : Option (Grid 12) := box12112_6_gram253_rightRows.map Grid.ofRows
private theorem box12112_6_gram253_right_eq : splitChild? row12112Orientation.signs box12112_6_gram253_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram253_right := by decide +kernel

private def box12112_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram253_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_6_gram254_run0 : Option (Grid 12) := box12112_6_gram254_run0Rows.map Grid.ofRows
private theorem box12112_6_gram254_run0_eq : (box12112_6_gram253_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_6_gram254_run0 := by decide +kernel

private theorem box12112_6_gram254_run : box12112_6_gram253_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_6_gram254_run0 :=
  box12112_6_gram254_run0_eq

private def box12112_6_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram254_run0 0 0 2 3 (66499921599711) false).map Grid.toRows)
private def box12112_6_gram254_left : Option (Grid 12) := box12112_6_gram254_leftRows.map Grid.ofRows
private theorem box12112_6_gram254_left_eq : splitChild? row12112Orientation.signs box12112_6_gram254_run0 0 0 2 3 (66499921599711) false = box12112_6_gram254_left := by decide +kernel

private def box12112_6_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram254_run0 0 0 2 3 (66499921599711) true).map Grid.toRows)
private def box12112_6_gram254_right : Option (Grid 12) := box12112_6_gram254_rightRows.map Grid.ofRows
private theorem box12112_6_gram254_right_eq : splitChild? row12112Orientation.signs box12112_6_gram254_run0 0 0 2 3 (66499921599711) true = box12112_6_gram254_right := by decide +kernel

private def box12112_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram254_left.bind (run row12112Orientation.signs 24 0xb273b263b321b387b1a5b863b563b26365325132b3875386b873b863b372b16286327283b26372638652653261322130))).map Grid.toRows)
private def box12112_6_gram255_run0 : Option (Grid 12) := box12112_6_gram255_run0Rows.map Grid.ofRows
private theorem box12112_6_gram255_run0_eq : (box12112_6_gram254_left.bind (run row12112Orientation.signs 24 0xb273b263b321b387b1a5b863b563b26365325132b3875386b873b863b372b16286327283b26372638652653261322130)) = box12112_6_gram255_run0 := by decide +kernel

private theorem box12112_6_gram255_run : box12112_6_gram254_left.bind (run row12112Orientation.signs 24 0xb273b263b321b387b1a5b863b563b26365325132b3875386b873b863b372b16286327283b26372638652653261322130) = box12112_6_gram255_run0 :=
  box12112_6_gram255_run0_eq

def box12112_6_gram255 : Tree 12 := .close 24 0xb273b263b321b387b1a5b863b563b26365325132b3875386b873b863b372b16286327283b26372638652653261322130
private theorem box12112_6_gram255_checked : box12112_6_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram254_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram255_run (by decide +kernel)

private def box12112_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram254_right.bind (run row12112Orientation.signs 30 0xb263b372b263b3728690b263b372907190217283b26370327281a1949182518286528132728390639362b16281526132513280326032927172302130))).map Grid.toRows)
private def box12112_6_gram256_run0 : Option (Grid 12) := box12112_6_gram256_run0Rows.map Grid.ofRows
private theorem box12112_6_gram256_run0_eq : (box12112_6_gram254_right.bind (run row12112Orientation.signs 30 0xb263b372b263b3728690b263b372907190217283b26370327281a1949182518286528132728390639362b16281526132513280326032927172302130)) = box12112_6_gram256_run0 := by decide +kernel

private theorem box12112_6_gram256_run : box12112_6_gram254_right.bind (run row12112Orientation.signs 30 0xb263b372b263b3728690b263b372907190217283b26370327281a1949182518286528132728390639362b16281526132513280326032927172302130) = box12112_6_gram256_run0 :=
  box12112_6_gram256_run0_eq

private def box12112_6_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram256_run0 0 0 3 6 (-219439702473) false).map Grid.toRows)
private def box12112_6_gram256_left : Option (Grid 12) := box12112_6_gram256_leftRows.map Grid.ofRows
private theorem box12112_6_gram256_left_eq : splitChild? row12112Orientation.signs box12112_6_gram256_run0 0 0 3 6 (-219439702473) false = box12112_6_gram256_left := by decide +kernel

private def box12112_6_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram256_run0 0 0 3 6 (-219439702473) true).map Grid.toRows)
private def box12112_6_gram256_right : Option (Grid 12) := box12112_6_gram256_rightRows.map Grid.ofRows
private theorem box12112_6_gram256_right_eq : splitChild? row12112Orientation.signs box12112_6_gram256_run0 0 0 3 6 (-219439702473) true = box12112_6_gram256_right := by decide +kernel

private def box12112_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram256_left.bind (run row12112Orientation.signs 5 0xb263b372b263b372b263))).map Grid.toRows)
private def box12112_6_gram257_run0 : Option (Grid 12) := box12112_6_gram257_run0Rows.map Grid.ofRows
private theorem box12112_6_gram257_run0_eq : (box12112_6_gram256_left.bind (run row12112Orientation.signs 5 0xb263b372b263b372b263)) = box12112_6_gram257_run0 := by decide +kernel

private theorem box12112_6_gram257_run : box12112_6_gram256_left.bind (run row12112Orientation.signs 5 0xb263b372b263b372b263) = box12112_6_gram257_run0 :=
  box12112_6_gram257_run0_eq

private def box12112_6_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram257_run0 0 0 2 8 (-99188796756202) false).map Grid.toRows)
private def box12112_6_gram257_left : Option (Grid 12) := box12112_6_gram257_leftRows.map Grid.ofRows
private theorem box12112_6_gram257_left_eq : splitChild? row12112Orientation.signs box12112_6_gram257_run0 0 0 2 8 (-99188796756202) false = box12112_6_gram257_left := by decide +kernel

private def box12112_6_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram257_run0 0 0 2 8 (-99188796756202) true).map Grid.toRows)
private def box12112_6_gram257_right : Option (Grid 12) := box12112_6_gram257_rightRows.map Grid.ofRows
private theorem box12112_6_gram257_right_eq : splitChild? row12112Orientation.signs box12112_6_gram257_run0 0 0 2 8 (-99188796756202) true = box12112_6_gram257_right := by decide +kernel

private def box12112_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram257_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563658253829182518286326532b1328132))).map Grid.toRows)
private def box12112_6_gram258_run0 : Option (Grid 12) := box12112_6_gram258_run0Rows.map Grid.ofRows
private theorem box12112_6_gram258_run0_eq : (box12112_6_gram257_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563658253829182518286326532b1328132)) = box12112_6_gram258_run0 := by decide +kernel

private theorem box12112_6_gram258_run : box12112_6_gram257_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563658253829182518286326532b1328132) = box12112_6_gram258_run0 :=
  box12112_6_gram258_run0_eq

def box12112_6_gram258 : Tree 12 := .close 11 0xb1a5a194b563658253829182518286326532b1328132
private theorem box12112_6_gram258_checked : box12112_6_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram258_run (by decide +kernel)

private def box12112_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram257_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582918251828632b1328132))).map Grid.toRows)
private def box12112_6_gram259_run0 : Option (Grid 12) := box12112_6_gram259_run0Rows.map Grid.ofRows
private theorem box12112_6_gram259_run0_eq : (box12112_6_gram257_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582918251828632b1328132)) = box12112_6_gram259_run0 := by decide +kernel

private theorem box12112_6_gram259_run : box12112_6_gram257_right.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582918251828632b1328132) = box12112_6_gram259_run0 :=
  box12112_6_gram259_run0_eq

def box12112_6_gram259 : Tree 12 := .close 9 0xb1a5a194b5636582918251828632b1328132
private theorem box12112_6_gram259_checked : box12112_6_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram259_run (by decide +kernel)

def box12112_6_gram257 : Tree 12 := .split 5 0xb263b372b263b372b263 2 8 (-99188796756202) box12112_6_gram258 box12112_6_gram259
private theorem box12112_6_gram257_checked : box12112_6_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram257_run box12112_6_gram257_left_eq box12112_6_gram257_right_eq box12112_6_gram258_checked box12112_6_gram259_checked

private def box12112_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram256_right.bind (run row12112Orientation.signs 32 0xb1a5a19491838152b13251bab1a5b563b263b372a1526532b132a2b15386b1a58673b563b2637263b372a1526532b1325386a28576b38673b2637263b37265325386a8b576b3b8738673b863b563b2637263b37276b3b2637263b3726532538676b3b263b372936286326532))).map Grid.toRows)
private def box12112_6_gram260_run0 : Option (Grid 12) := box12112_6_gram260_run0Rows.map Grid.ofRows
private theorem box12112_6_gram260_run0_eq : (box12112_6_gram256_right.bind (run row12112Orientation.signs 32 0xb1a5a19491838152b13251bab1a5b563b263b372a1526532b132a2b15386b1a58673b563b2637263b372a1526532b1325386a28576b38673b2637263b37265325386a8b576b3b8738673b863b563b2637263b37276b3b2637263b3726532538676b3b263b372936286326532)) = box12112_6_gram260_run0 := by decide +kernel

private def box12112_6_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram260_run0.bind (run row12112Orientation.signs 22 0xb1a5a19491838152b13251bab1a5b563b263b372a1526532b132a2b15386b1a58673b563b2637263b372a152))).map Grid.toRows)
private def box12112_6_gram260_run32 : Option (Grid 12) := box12112_6_gram260_run32Rows.map Grid.ofRows
private theorem box12112_6_gram260_run32_eq : (box12112_6_gram260_run0.bind (run row12112Orientation.signs 22 0xb1a5a19491838152b13251bab1a5b563b263b372a1526532b132a2b15386b1a58673b563b2637263b372a152)) = box12112_6_gram260_run32 := by decide +kernel

private theorem box12112_6_gram260_run : box12112_6_gram256_right.bind (run row12112Orientation.signs 54 0xb1a5a19491838152b13251bab1a5b563b263b372a1526532b132a2b15386b1a58673b563b2637263b372a1526532b1325386a28576b38673b2637263b37265325386a8b576b3b8738673b863b563b2637263b37276b3b2637263b3726532538676b3b263b372936286326532) = box12112_6_gram260_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a5a19491838152b13251bab1a5b563b263b372a1526532b132a2b15386b1a58673b563b2637263b372a1526532b1325386a28576b38673b2637263b37265325386a8b576b3b8738673b863b563b2637263b37276b3b2637263b3726532538676b3b263b372936286326532 box12112_6_gram260_run0_eq (box12112_6_gram260_run32_eq)

def box12112_6_gram260 : Tree 12 := .close 54 0xb1a5a19491838152b13251bab1a5b563b263b372a1526532b132a2b15386b1a58673b563b2637263b372a1526532b1325386a28576b38673b2637263b37265325386a8b576b3b8738673b863b563b2637263b37276b3b2637263b3726532538676b3b263b372936286326532
private theorem box12112_6_gram260_checked : box12112_6_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram260_run (by decide +kernel)

def box12112_6_gram256 : Tree 12 := .split 30 0xb263b372b263b3728690b263b372907190217283b26370327281a1949182518286528132728390639362b16281526132513280326032927172302130 3 6 (-219439702473) box12112_6_gram257 box12112_6_gram260
private theorem box12112_6_gram256_checked : box12112_6_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram256_run box12112_6_gram256_left_eq box12112_6_gram256_right_eq box12112_6_gram257_checked box12112_6_gram260_checked

def box12112_6_gram254 : Tree 12 := .split 1 0x7283 2 3 (66499921599711) box12112_6_gram255 box12112_6_gram256
private theorem box12112_6_gram254_checked : box12112_6_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram253_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram254_run box12112_6_gram254_left_eq box12112_6_gram254_right_eq box12112_6_gram255_checked box12112_6_gram256_checked

private def box12112_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram253_right.bind (run row12112Orientation.signs 28 0x4321439842858461425161305496958661946082513264805386806391826082936265325386928681638063658261826082863286528132))).map Grid.toRows)
private def box12112_6_gram261_run0 : Option (Grid 12) := box12112_6_gram261_run0Rows.map Grid.ofRows
private theorem box12112_6_gram261_run0_eq : (box12112_6_gram253_right.bind (run row12112Orientation.signs 28 0x4321439842858461425161305496958661946082513264805386806391826082936265325386928681638063658261826082863286528132)) = box12112_6_gram261_run0 := by decide +kernel

private theorem box12112_6_gram261_run : box12112_6_gram253_right.bind (run row12112Orientation.signs 28 0x4321439842858461425161305496958661946082513264805386806391826082936265325386928681638063658261826082863286528132) = box12112_6_gram261_run0 :=
  box12112_6_gram261_run0_eq

def box12112_6_gram261 : Tree 12 := .close 28 0x4321439842858461425161305496958661946082513264805386806391826082936265325386928681638063658261826082863286528132
private theorem box12112_6_gram261_checked : box12112_6_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram253_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram261_run (by decide +kernel)

def box12112_6_gram253 : Tree 12 := .split 1 0x6532 2 8 (-87423006527693) box12112_6_gram254 box12112_6_gram261
private theorem box12112_6_gram253_checked : box12112_6_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram241_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram253_run box12112_6_gram253_left_eq box12112_6_gram253_right_eq box12112_6_gram254_checked box12112_6_gram261_checked

def box12112_6_gram241 : Tree 12 := .split 4 0x5120506360322130 3 6 (-12295930791605) box12112_6_gram242 box12112_6_gram253
private theorem box12112_6_gram241_checked : box12112_6_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram237_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram241_run box12112_6_gram241_left_eq box12112_6_gram241_right_eq box12112_6_gram242_checked box12112_6_gram253_checked

def box12112_6_gram237 : Tree 12 := .split 0 0x0 2 3 (49942702785355) box12112_6_gram238 box12112_6_gram241
private theorem box12112_6_gram237_checked : box12112_6_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram236_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram237_run box12112_6_gram237_left_eq box12112_6_gram237_right_eq box12112_6_gram238_checked box12112_6_gram241_checked

private def box12112_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram236_right.bind (run row12112Orientation.signs 32 0x846284524281843143216480218043104210806363826082813240312180431032868263806363826082438140314310806386526532813240314310328682634381403181324381218063826082865265328132213032864285826363828652))).map Grid.toRows)
private def box12112_6_gram262_run0 : Option (Grid 12) := box12112_6_gram262_run0Rows.map Grid.ofRows
private theorem box12112_6_gram262_run0_eq : (box12112_6_gram236_right.bind (run row12112Orientation.signs 32 0x846284524281843143216480218043104210806363826082813240312180431032868263806363826082438140314310806386526532813240314310328682634381403181324381218063826082865265328132213032864285826363828652)) = box12112_6_gram262_run0 := by decide +kernel

private def box12112_6_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram262_run0.bind (run row12112Orientation.signs 16 0x8462845242818431432164802180431042108063638260828132403121804310))).map Grid.toRows)
private def box12112_6_gram262_run32 : Option (Grid 12) := box12112_6_gram262_run32Rows.map Grid.ofRows
private theorem box12112_6_gram262_run32_eq : (box12112_6_gram262_run0.bind (run row12112Orientation.signs 16 0x8462845242818431432164802180431042108063638260828132403121804310)) = box12112_6_gram262_run32 := by decide +kernel

private theorem box12112_6_gram262_run : box12112_6_gram236_right.bind (run row12112Orientation.signs 48 0x846284524281843143216480218043104210806363826082813240312180431032868263806363826082438140314310806386526532813240314310328682634381403181324381218063826082865265328132213032864285826363828652) = box12112_6_gram262_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x846284524281843143216480218043104210806363826082813240312180431032868263806363826082438140314310806386526532813240314310328682634381403181324381218063826082865265328132213032864285826363828652 box12112_6_gram262_run0_eq (box12112_6_gram262_run32_eq)

def box12112_6_gram262 : Tree 12 := .close 48 0x846284524281843143216480218043104210806363826082813240312180431032868263806363826082438140314310806386526532813240314310328682634381403181324381218063826082865265328132213032864285826363828652
private theorem box12112_6_gram262_checked : box12112_6_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram262_run (by decide +kernel)

def box12112_6_gram236 : Tree 12 := .split 2 0x65326130 2 8 (-63891426070676) box12112_6_gram237 box12112_6_gram262
theorem box12112_6_gram236_checked : box12112_6_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram192_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram236_run box12112_6_gram236_left_eq box12112_6_gram236_right_eq box12112_6_gram237_checked box12112_6_gram262_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
