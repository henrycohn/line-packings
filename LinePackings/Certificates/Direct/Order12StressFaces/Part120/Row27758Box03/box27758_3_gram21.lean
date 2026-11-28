module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.Bounds

/-! # Gram checks for row 27758 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram20_left.bind (run row27758Orientation.signs 2 0x95405091))).map Grid.toRows)
private def box27758_3_gram21_run0 : Option (Grid 12) := box27758_3_gram21_run0Rows.map Grid.ofRows
private theorem box27758_3_gram21_run0_eq : (box27758_3_gram20_left.bind (run row27758Orientation.signs 2 0x95405091)) = box27758_3_gram21_run0 := by decide +kernel

private theorem box27758_3_gram21_run : box27758_3_gram20_left.bind (run row27758Orientation.signs 2 0x95405091) = box27758_3_gram21_run0 :=
  box27758_3_gram21_run0_eq

private def box27758_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram21_run0 0 0 4 6 (-67434296973385) false).map Grid.toRows)
private def box27758_3_gram21_left : Option (Grid 12) := box27758_3_gram21_leftRows.map Grid.ofRows
private theorem box27758_3_gram21_left_eq : splitChild? row27758Orientation.signs box27758_3_gram21_run0 0 0 4 6 (-67434296973385) false = box27758_3_gram21_left := by decide +kernel

private def box27758_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram21_run0 0 0 4 6 (-67434296973385) true).map Grid.toRows)
private def box27758_3_gram21_right : Option (Grid 12) := box27758_3_gram21_rightRows.map Grid.ofRows
private theorem box27758_3_gram21_right_eq : splitChild? row27758Orientation.signs box27758_3_gram21_run0 0 0 4 6 (-67434296973385) true = box27758_3_gram21_right := by decide +kernel

private theorem box27758_3_gram22_run : box27758_3_gram21_left.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram21_left :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram21_left

private def box27758_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram21_left 0 0 1 9 (86656386907810) false).map Grid.toRows)
private def box27758_3_gram22_left : Option (Grid 12) := box27758_3_gram22_leftRows.map Grid.ofRows
private theorem box27758_3_gram22_left_eq : splitChild? row27758Orientation.signs box27758_3_gram21_left 0 0 1 9 (86656386907810) false = box27758_3_gram22_left := by decide +kernel

private def box27758_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram21_left 0 0 1 9 (86656386907810) true).map Grid.toRows)
private def box27758_3_gram22_right : Option (Grid 12) := box27758_3_gram22_rightRows.map Grid.ofRows
private theorem box27758_3_gram22_right_eq : splitChild? row27758Orientation.signs box27758_3_gram21_left 0 0 1 9 (86656386907810) true = box27758_3_gram22_right := by decide +kernel

private def box27758_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram22_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591539150919741))).map Grid.toRows)
private def box27758_3_gram23_run0 : Option (Grid 12) := box27758_3_gram23_run0Rows.map Grid.ofRows
private theorem box27758_3_gram23_run0_eq : (box27758_3_gram22_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591539150919741)) = box27758_3_gram23_run0 := by decide +kernel

private theorem box27758_3_gram23_run : box27758_3_gram22_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591539150919741) = box27758_3_gram23_run0 :=
  box27758_3_gram23_run0_eq

def box27758_3_gram23 : Tree 12 := .close 9 0x706276946094705490537591539150919741
private theorem box27758_3_gram23_checked : box27758_3_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram23_run (by decide +kernel)

private def box27758_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram22_right.bind (run row27758Orientation.signs 8 0x90535341403195409053439150919541))).map Grid.toRows)
private def box27758_3_gram24_run0 : Option (Grid 12) := box27758_3_gram24_run0Rows.map Grid.ofRows
private theorem box27758_3_gram24_run0_eq : (box27758_3_gram22_right.bind (run row27758Orientation.signs 8 0x90535341403195409053439150919541)) = box27758_3_gram24_run0 := by decide +kernel

private theorem box27758_3_gram24_run : box27758_3_gram22_right.bind (run row27758Orientation.signs 8 0x90535341403195409053439150919541) = box27758_3_gram24_run0 :=
  box27758_3_gram24_run0_eq

private def box27758_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram24_run0 0 0 4 6 (-90406185272195) false).map Grid.toRows)
private def box27758_3_gram24_left : Option (Grid 12) := box27758_3_gram24_leftRows.map Grid.ofRows
private theorem box27758_3_gram24_left_eq : splitChild? row27758Orientation.signs box27758_3_gram24_run0 0 0 4 6 (-90406185272195) false = box27758_3_gram24_left := by decide +kernel

private def box27758_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram24_run0 0 0 4 6 (-90406185272195) true).map Grid.toRows)
private def box27758_3_gram24_right : Option (Grid 12) := box27758_3_gram24_rightRows.map Grid.ofRows
private theorem box27758_3_gram24_right_eq : splitChild? row27758Orientation.signs box27758_3_gram24_run0 0 0 4 6 (-90406185272195) true = box27758_3_gram24_right := by decide +kernel

private def box27758_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram24_left.bind (run row27758Orientation.signs 16 0x7194976476207054759197647620705475919764762070547062759160949764))).map Grid.toRows)
private def box27758_3_gram25_run0 : Option (Grid 12) := box27758_3_gram25_run0Rows.map Grid.ofRows
private theorem box27758_3_gram25_run0_eq : (box27758_3_gram24_left.bind (run row27758Orientation.signs 16 0x7194976476207054759197647620705475919764762070547062759160949764)) = box27758_3_gram25_run0 := by decide +kernel

private theorem box27758_3_gram25_run : box27758_3_gram24_left.bind (run row27758Orientation.signs 16 0x7194976476207054759197647620705475919764762070547062759160949764) = box27758_3_gram25_run0 :=
  box27758_3_gram25_run0_eq

private def box27758_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram25_run0 0 0 1 9 (106424593550882) false).map Grid.toRows)
private def box27758_3_gram25_left : Option (Grid 12) := box27758_3_gram25_leftRows.map Grid.ofRows
private theorem box27758_3_gram25_left_eq : splitChild? row27758Orientation.signs box27758_3_gram25_run0 0 0 1 9 (106424593550882) false = box27758_3_gram25_left := by decide +kernel

private def box27758_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram25_run0 0 0 1 9 (106424593550882) true).map Grid.toRows)
private def box27758_3_gram25_right : Option (Grid 12) := box27758_3_gram25_rightRows.map Grid.ofRows
private theorem box27758_3_gram25_right_eq : splitChild? row27758Orientation.signs box27758_3_gram25_run0 0 0 1 9 (106424593550882) true = box27758_3_gram25_right := by decide +kernel

private def box27758_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram25_left.bind (run row27758Orientation.signs 3 0x706276949741))).map Grid.toRows)
private def box27758_3_gram26_run0 : Option (Grid 12) := box27758_3_gram26_run0Rows.map Grid.ofRows
private theorem box27758_3_gram26_run0_eq : (box27758_3_gram25_left.bind (run row27758Orientation.signs 3 0x706276949741)) = box27758_3_gram26_run0 := by decide +kernel

private theorem box27758_3_gram26_run : box27758_3_gram25_left.bind (run row27758Orientation.signs 3 0x706276949741) = box27758_3_gram26_run0 :=
  box27758_3_gram26_run0_eq

def box27758_3_gram26 : Tree 12 := .close 3 0x706276949741
private theorem box27758_3_gram26_checked : box27758_3_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram26_run (by decide +kernel)

private def box27758_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram25_right.bind (run row27758Orientation.signs 32 0xa2818271a261874121606197829692762176a1657694719465746174976460729741754192706540762076947194976460727062974176207194609497647054905360727062869153414031762076946194609470548193439150914091974195419031))).map Grid.toRows)
private def box27758_3_gram27_run0 : Option (Grid 12) := box27758_3_gram27_run0Rows.map Grid.ofRows
private theorem box27758_3_gram27_run0_eq : (box27758_3_gram25_right.bind (run row27758Orientation.signs 32 0xa2818271a261874121606197829692762176a1657694719465746174976460729741754192706540762076947194976460727062974176207194609497647054905360727062869153414031762076946194609470548193439150914091974195419031)) = box27758_3_gram27_run0 := by decide +kernel

private def box27758_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram27_run0.bind (run row27758Orientation.signs 18 0xa2818271a261874121606197829692762176a16576947194657461749764607297417541))).map Grid.toRows)
private def box27758_3_gram27_run32 : Option (Grid 12) := box27758_3_gram27_run32Rows.map Grid.ofRows
private theorem box27758_3_gram27_run32_eq : (box27758_3_gram27_run0.bind (run row27758Orientation.signs 18 0xa2818271a261874121606197829692762176a16576947194657461749764607297417541)) = box27758_3_gram27_run32 := by decide +kernel

private theorem box27758_3_gram27_run : box27758_3_gram25_right.bind (run row27758Orientation.signs 50 0xa2818271a261874121606197829692762176a1657694719465746174976460729741754192706540762076947194976460727062974176207194609497647054905360727062869153414031762076946194609470548193439150914091974195419031) = box27758_3_gram27_run32 :=
  run_from_eq row27758Orientation.signs 32 18 0xa2818271a261874121606197829692762176a1657694719465746174976460729741754192706540762076947194976460727062974176207194609497647054905360727062869153414031762076946194609470548193439150914091974195419031 box27758_3_gram27_run0_eq (box27758_3_gram27_run32_eq)

def box27758_3_gram27 : Tree 12 := .close 50 0xa2818271a261874121606197829692762176a1657694719465746174976460729741754192706540762076947194976460727062974176207194609497647054905360727062869153414031762076946194609470548193439150914091974195419031
private theorem box27758_3_gram27_checked : box27758_3_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram27_run (by decide +kernel)

def box27758_3_gram25 : Tree 12 := .split 16 0x7194976476207054759197647620705475919764762070547062759160949764 1 9 (106424593550882) box27758_3_gram26 box27758_3_gram27
private theorem box27758_3_gram25_checked : box27758_3_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram25_run box27758_3_gram25_left_eq box27758_3_gram25_right_eq box27758_3_gram26_checked box27758_3_gram27_checked

private theorem box27758_3_gram28_run : box27758_3_gram24_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram24_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram24_right

private def box27758_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram24_right 0 0 1 9 (106424593550882) false).map Grid.toRows)
private def box27758_3_gram28_left : Option (Grid 12) := box27758_3_gram28_leftRows.map Grid.ofRows
private theorem box27758_3_gram28_left_eq : splitChild? row27758Orientation.signs box27758_3_gram24_right 0 0 1 9 (106424593550882) false = box27758_3_gram28_left := by decide +kernel

private def box27758_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram24_right 0 0 1 9 (106424593550882) true).map Grid.toRows)
private def box27758_3_gram28_right : Option (Grid 12) := box27758_3_gram28_rightRows.map Grid.ofRows
private theorem box27758_3_gram28_right_eq : splitChild? row27758Orientation.signs box27758_3_gram24_right 0 0 1 9 (106424593550882) true = box27758_3_gram28_right := by decide +kernel

private def box27758_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram28_left.bind (run row27758Orientation.signs 29 0x40969053607276949741719497647054759195407620709460949764705490537591978153414031762060947054819390537591439150919741))).map Grid.toRows)
private def box27758_3_gram29_run0 : Option (Grid 12) := box27758_3_gram29_run0Rows.map Grid.ofRows
private theorem box27758_3_gram29_run0_eq : (box27758_3_gram28_left.bind (run row27758Orientation.signs 29 0x40969053607276949741719497647054759195407620709460949764705490537591978153414031762060947054819390537591439150919741)) = box27758_3_gram29_run0 := by decide +kernel

private theorem box27758_3_gram29_run : box27758_3_gram28_left.bind (run row27758Orientation.signs 29 0x40969053607276949741719497647054759195407620709460949764705490537591978153414031762060947054819390537591439150919741) = box27758_3_gram29_run0 :=
  box27758_3_gram29_run0_eq

def box27758_3_gram29 : Tree 12 := .close 29 0x40969053607276949741719497647054759195407620709460949764705490537591978153414031762060947054819390537591439150919741
private theorem box27758_3_gram29_checked : box27758_3_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram29_run (by decide +kernel)

private def box27758_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram28_right.bind (run row27758Orientation.signs 25 0x7620705475919764706276206094b58470548593905370627591809197815341403160948493819343915091409195419031))).map Grid.toRows)
private def box27758_3_gram30_run0 : Option (Grid 12) := box27758_3_gram30_run0Rows.map Grid.ofRows
private theorem box27758_3_gram30_run0_eq : (box27758_3_gram28_right.bind (run row27758Orientation.signs 25 0x7620705475919764706276206094b58470548593905370627591809197815341403160948493819343915091409195419031)) = box27758_3_gram30_run0 := by decide +kernel

private theorem box27758_3_gram30_run : box27758_3_gram28_right.bind (run row27758Orientation.signs 25 0x7620705475919764706276206094b58470548593905370627591809197815341403160948493819343915091409195419031) = box27758_3_gram30_run0 :=
  box27758_3_gram30_run0_eq

private def box27758_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram30_run0 0 0 4 6 (-78920241122790) false).map Grid.toRows)
private def box27758_3_gram30_left : Option (Grid 12) := box27758_3_gram30_leftRows.map Grid.ofRows
private theorem box27758_3_gram30_left_eq : splitChild? row27758Orientation.signs box27758_3_gram30_run0 0 0 4 6 (-78920241122790) false = box27758_3_gram30_left := by decide +kernel

private def box27758_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram30_run0 0 0 4 6 (-78920241122790) true).map Grid.toRows)
private def box27758_3_gram30_right : Option (Grid 12) := box27758_3_gram30_rightRows.map Grid.ofRows
private theorem box27758_3_gram30_right_eq : splitChild? row27758Orientation.signs box27758_3_gram30_run0 0 0 4 6 (-78920241122790) true = box27758_3_gram30_right := by decide +kernel

private def box27758_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram30_left.bind (run row27758Orientation.signs 20 0x9154958185baa841a450a1656574a461a0617620a1656574a0627062754176207194619460949764))).map Grid.toRows)
private def box27758_3_gram31_run0 : Option (Grid 12) := box27758_3_gram31_run0Rows.map Grid.ofRows
private theorem box27758_3_gram31_run0_eq : (box27758_3_gram30_left.bind (run row27758Orientation.signs 20 0x9154958185baa841a450a1656574a461a0617620a1656574a0627062754176207194619460949764)) = box27758_3_gram31_run0 := by decide +kernel

private theorem box27758_3_gram31_run : box27758_3_gram30_left.bind (run row27758Orientation.signs 20 0x9154958185baa841a450a1656574a461a0617620a1656574a0627062754176207194619460949764) = box27758_3_gram31_run0 :=
  box27758_3_gram31_run0_eq

def box27758_3_gram31 : Tree 12 := .close 20 0x9154958185baa841a450a1656574a461a0617620a1656574a0627062754176207194619460949764
private theorem box27758_3_gram31_checked : box27758_3_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram31_run (by decide +kernel)

private def box27758_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram30_right.bind (run row27758Orientation.signs 22 0x41a5a185a1848451a841a45085baa084a154a841a450a461a061a1656574a062759176207194619460949764))).map Grid.toRows)
private def box27758_3_gram32_run0 : Option (Grid 12) := box27758_3_gram32_run0Rows.map Grid.ofRows
private theorem box27758_3_gram32_run0_eq : (box27758_3_gram30_right.bind (run row27758Orientation.signs 22 0x41a5a185a1848451a841a45085baa084a154a841a450a461a061a1656574a062759176207194619460949764)) = box27758_3_gram32_run0 := by decide +kernel

private theorem box27758_3_gram32_run : box27758_3_gram30_right.bind (run row27758Orientation.signs 22 0x41a5a185a1848451a841a45085baa084a154a841a450a461a061a1656574a062759176207194619460949764) = box27758_3_gram32_run0 :=
  box27758_3_gram32_run0_eq

def box27758_3_gram32 : Tree 12 := .close 22 0x41a5a185a1848451a841a45085baa084a154a841a450a461a061a1656574a062759176207194619460949764
private theorem box27758_3_gram32_checked : box27758_3_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram32_run (by decide +kernel)

def box27758_3_gram30 : Tree 12 := .split 25 0x7620705475919764706276206094b58470548593905370627591809197815341403160948493819343915091409195419031 4 6 (-78920241122790) box27758_3_gram31 box27758_3_gram32
private theorem box27758_3_gram30_checked : box27758_3_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram30_run box27758_3_gram30_left_eq box27758_3_gram30_right_eq box27758_3_gram31_checked box27758_3_gram32_checked

def box27758_3_gram28 : Tree 12 := .split 0 0x0 1 9 (106424593550882) box27758_3_gram29 box27758_3_gram30
private theorem box27758_3_gram28_checked : box27758_3_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram28_run box27758_3_gram28_left_eq box27758_3_gram28_right_eq box27758_3_gram29_checked box27758_3_gram30_checked

def box27758_3_gram24 : Tree 12 := .split 8 0x90535341403195409053439150919541 4 6 (-90406185272195) box27758_3_gram25 box27758_3_gram28
private theorem box27758_3_gram24_checked : box27758_3_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram24_run box27758_3_gram24_left_eq box27758_3_gram24_right_eq box27758_3_gram25_checked box27758_3_gram28_checked

def box27758_3_gram22 : Tree 12 := .split 0 0x0 1 9 (86656386907810) box27758_3_gram23 box27758_3_gram24
private theorem box27758_3_gram22_checked : box27758_3_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram22_run box27758_3_gram22_left_eq box27758_3_gram22_right_eq box27758_3_gram23_checked box27758_3_gram24_checked

private theorem box27758_3_gram33_run : box27758_3_gram21_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram21_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram21_right

private def box27758_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram21_right 0 0 1 9 (86656386907810) false).map Grid.toRows)
private def box27758_3_gram33_left : Option (Grid 12) := box27758_3_gram33_leftRows.map Grid.ofRows
private theorem box27758_3_gram33_left_eq : splitChild? row27758Orientation.signs box27758_3_gram21_right 0 0 1 9 (86656386907810) false = box27758_3_gram33_left := by decide +kernel

private def box27758_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram21_right 0 0 1 9 (86656386907810) true).map Grid.toRows)
private def box27758_3_gram33_right : Option (Grid 12) := box27758_3_gram33_rightRows.map Grid.ofRows
private theorem box27758_3_gram33_right_eq : splitChild? row27758Orientation.signs box27758_3_gram21_right 0 0 1 9 (86656386907810) true = box27758_3_gram33_right := by decide +kernel

private def box27758_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram33_left.bind (run row27758Orientation.signs 32 0xa896a051a95032505210a154a45021308593a05153414031732052a66594a15470546593a062759132509540521052a6a4958694659460939053b0728491439150919781974153414031a9509540819391539053a0624391a05153414031609391539053539143915091))).map Grid.toRows)
private def box27758_3_gram34_run0 : Option (Grid 12) := box27758_3_gram34_run0Rows.map Grid.ofRows
private theorem box27758_3_gram34_run0_eq : (box27758_3_gram33_left.bind (run row27758Orientation.signs 32 0xa896a051a95032505210a154a45021308593a05153414031732052a66594a15470546593a062759132509540521052a6a4958694659460939053b0728491439150919781974153414031a9509540819391539053a0624391a05153414031609391539053539143915091)) = box27758_3_gram34_run0 := by decide +kernel

private def box27758_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram34_run0.bind (run row27758Orientation.signs 21 0xa896a051a95032505210a154a45021308593a05153414031732052a66594a15470546593a06275913250))).map Grid.toRows)
private def box27758_3_gram34_run32 : Option (Grid 12) := box27758_3_gram34_run32Rows.map Grid.ofRows
private theorem box27758_3_gram34_run32_eq : (box27758_3_gram34_run0.bind (run row27758Orientation.signs 21 0xa896a051a95032505210a154a45021308593a05153414031732052a66594a15470546593a06275913250)) = box27758_3_gram34_run32 := by decide +kernel

private theorem box27758_3_gram34_run : box27758_3_gram33_left.bind (run row27758Orientation.signs 53 0xa896a051a95032505210a154a45021308593a05153414031732052a66594a15470546593a062759132509540521052a6a4958694659460939053b0728491439150919781974153414031a9509540819391539053a0624391a05153414031609391539053539143915091) = box27758_3_gram34_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0xa896a051a95032505210a154a45021308593a05153414031732052a66594a15470546593a062759132509540521052a6a4958694659460939053b0728491439150919781974153414031a9509540819391539053a0624391a05153414031609391539053539143915091 box27758_3_gram34_run0_eq (box27758_3_gram34_run32_eq)

private def box27758_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram34_run32 0 0 4 6 (-44462408674575) false).map Grid.toRows)
private def box27758_3_gram34_left : Option (Grid 12) := box27758_3_gram34_leftRows.map Grid.ofRows
private theorem box27758_3_gram34_left_eq : splitChild? row27758Orientation.signs box27758_3_gram34_run32 0 0 4 6 (-44462408674575) false = box27758_3_gram34_left := by decide +kernel

private def box27758_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram34_run32 0 0 4 6 (-44462408674575) true).map Grid.toRows)
private def box27758_3_gram34_right : Option (Grid 12) := box27758_3_gram34_rightRows.map Grid.ofRows
private theorem box27758_3_gram34_right_eq : splitChild? row27758Orientation.signs box27758_3_gram34_run32 0 0 4 6 (-44462408674575) true = box27758_3_gram34_right := by decide +kernel

private def box27758_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram34_left.bind (run row27758Orientation.signs 10 0x85bab590b9a8a896a950a062a0516094a154a450))).map Grid.toRows)
private def box27758_3_gram35_run0 : Option (Grid 12) := box27758_3_gram35_run0Rows.map Grid.ofRows
private theorem box27758_3_gram35_run0_eq : (box27758_3_gram34_left.bind (run row27758Orientation.signs 10 0x85bab590b9a8a896a950a062a0516094a154a450)) = box27758_3_gram35_run0 := by decide +kernel

private theorem box27758_3_gram35_run : box27758_3_gram34_left.bind (run row27758Orientation.signs 10 0x85bab590b9a8a896a950a062a0516094a154a450) = box27758_3_gram35_run0 :=
  box27758_3_gram35_run0_eq

def box27758_3_gram35 : Tree 12 := .close 10 0x85bab590b9a8a896a950a062a0516094a154a450
private theorem box27758_3_gram35_checked : box27758_3_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram35_run (by decide +kernel)

private def box27758_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram34_right.bind (run row27758Orientation.signs 23 0x539885a6a89686a56574a8647632a951a45132505210a19852a6a896a986a486869465947364a154a950a4502130))).map Grid.toRows)
private def box27758_3_gram36_run0 : Option (Grid 12) := box27758_3_gram36_run0Rows.map Grid.ofRows
private theorem box27758_3_gram36_run0_eq : (box27758_3_gram34_right.bind (run row27758Orientation.signs 23 0x539885a6a89686a56574a8647632a951a45132505210a19852a6a896a986a486869465947364a154a950a4502130)) = box27758_3_gram36_run0 := by decide +kernel

private theorem box27758_3_gram36_run : box27758_3_gram34_right.bind (run row27758Orientation.signs 23 0x539885a6a89686a56574a8647632a951a45132505210a19852a6a896a986a486869465947364a154a950a4502130) = box27758_3_gram36_run0 :=
  box27758_3_gram36_run0_eq

def box27758_3_gram36 : Tree 12 := .close 23 0x539885a6a89686a56574a8647632a951a45132505210a19852a6a896a986a486869465947364a154a950a4502130
private theorem box27758_3_gram36_checked : box27758_3_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram36_run (by decide +kernel)

def box27758_3_gram34 : Tree 12 := .split 53 0xa896a051a95032505210a154a45021308593a05153414031732052a66594a15470546593a062759132509540521052a6a4958694659460939053b0728491439150919781974153414031a9509540819391539053a0624391a05153414031609391539053539143915091 4 6 (-44462408674575) box27758_3_gram35 box27758_3_gram36
private theorem box27758_3_gram34_checked : box27758_3_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram34_run box27758_3_gram34_left_eq box27758_3_gram34_right_eq box27758_3_gram35_checked box27758_3_gram36_checked

private def box27758_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram33_right.bind (run row27758Orientation.signs 3 0x819361934391))).map Grid.toRows)
private def box27758_3_gram37_run0 : Option (Grid 12) := box27758_3_gram37_run0Rows.map Grid.ofRows
private theorem box27758_3_gram37_run0_eq : (box27758_3_gram33_right.bind (run row27758Orientation.signs 3 0x819361934391)) = box27758_3_gram37_run0 := by decide +kernel

private theorem box27758_3_gram37_run : box27758_3_gram33_right.bind (run row27758Orientation.signs 3 0x819361934391) = box27758_3_gram37_run0 :=
  box27758_3_gram37_run0_eq

private def box27758_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram37_run0 0 0 4 6 (-44462408674575) false).map Grid.toRows)
private def box27758_3_gram37_left : Option (Grid 12) := box27758_3_gram37_leftRows.map Grid.ofRows
private theorem box27758_3_gram37_left_eq : splitChild? row27758Orientation.signs box27758_3_gram37_run0 0 0 4 6 (-44462408674575) false = box27758_3_gram37_left := by decide +kernel

private def box27758_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram37_run0 0 0 4 6 (-44462408674575) true).map Grid.toRows)
private def box27758_3_gram37_right : Option (Grid 12) := box27758_3_gram37_rightRows.map Grid.ofRows
private theorem box27758_3_gram37_right_eq : splitChild? row27758Orientation.signs box27758_3_gram37_run0 0 0 4 6 (-44462408674575) true = box27758_3_gram37_right := by decide +kernel

private def box27758_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram37_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_3_gram38_run0 : Option (Grid 12) := box27758_3_gram38_run0Rows.map Grid.ofRows
private theorem box27758_3_gram38_run0_eq : (box27758_3_gram37_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_3_gram38_run0 := by decide +kernel

private theorem box27758_3_gram38_run : box27758_3_gram37_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_3_gram38_run0 :=
  box27758_3_gram38_run0_eq

private def box27758_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram38_run0 0 0 1 9 (106424593550882) false).map Grid.toRows)
private def box27758_3_gram38_left : Option (Grid 12) := box27758_3_gram38_leftRows.map Grid.ofRows
private theorem box27758_3_gram38_left_eq : splitChild? row27758Orientation.signs box27758_3_gram38_run0 0 0 1 9 (106424593550882) false = box27758_3_gram38_left := by decide +kernel

private def box27758_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram38_run0 0 0 1 9 (106424593550882) true).map Grid.toRows)
private def box27758_3_gram38_right : Option (Grid 12) := box27758_3_gram38_rightRows.map Grid.ofRows
private theorem box27758_3_gram38_right_eq : splitChild? row27758Orientation.signs box27758_3_gram38_run0 0 0 1 9 (106424593550882) true = box27758_3_gram38_right := by decide +kernel

private def box27758_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram38_left.bind (run row27758Orientation.signs 32 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a06276328091a871a0518741a8213250213052a6a2968296a16571946094657497647364859352639253763275413250954061988695a4957194657497647364859352735263905376323250736452735263763275913250954052a697647364654076207094609470546593905375918491978153414031521061948193439150919541))).map Grid.toRows)
private def box27758_3_gram39_run0 : Option (Grid 12) := box27758_3_gram39_run0Rows.map Grid.ofRows
private theorem box27758_3_gram39_run0_eq : (box27758_3_gram38_left.bind (run row27758Orientation.signs 32 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a06276328091a871a0518741a8213250213052a6a2968296a16571946094657497647364859352639253763275413250954061988695a4957194657497647364859352735263905376323250736452735263763275913250954052a697647364654076207094609470546593905375918491978153414031521061948193439150919541)) = box27758_3_gram39_run0 := by decide +kernel

private def box27758_3_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram39_run0.bind (run row27758Orientation.signs 32 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a06276328091a871a0518741a8213250213052a6a2968296a16571946094657497647364859352639253763275413250954061988695a495719465749764736485935273))).map Grid.toRows)
private def box27758_3_gram39_run32 : Option (Grid 12) := box27758_3_gram39_run32Rows.map Grid.ofRows
private theorem box27758_3_gram39_run32_eq : (box27758_3_gram39_run0.bind (run row27758Orientation.signs 32 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a06276328091a871a0518741a8213250213052a6a2968296a16571946094657497647364859352639253763275413250954061988695a495719465749764736485935273)) = box27758_3_gram39_run32 := by decide +kernel

private def box27758_3_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram39_run32.bind (run row27758Orientation.signs 21 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a0627632))).map Grid.toRows)
private def box27758_3_gram39_run64 : Option (Grid 12) := box27758_3_gram39_run64Rows.map Grid.ofRows
private theorem box27758_3_gram39_run64_eq : (box27758_3_gram39_run32.bind (run row27758Orientation.signs 21 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a0627632)) = box27758_3_gram39_run64 := by decide +kernel

private theorem box27758_3_gram39_run : box27758_3_gram38_left.bind (run row27758Orientation.signs 85 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a06276328091a871a0518741a8213250213052a6a2968296a16571946094657497647364859352639253763275413250954061988695a4957194657497647364859352735263905376323250736452735263763275913250954052a697647364654076207094609470546593905375918491978153414031521061948193439150919541) = box27758_3_gram39_run64 :=
  run_from_eq row27758Orientation.signs 32 53 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a06276328091a871a0518741a8213250213052a6a2968296a16571946094657497647364859352639253763275413250954061988695a4957194657497647364859352735263905376323250736452735263763275913250954052a697647364654076207094609470546593905375918491978153414031521061948193439150919541 box27758_3_gram39_run0_eq (run_from_eq row27758Orientation.signs 32 21 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a06276328091a871a0518741a8213250213052a6a2968296a16571946094657497647364859352639253763275413250954061988695a495719465749764736485935273 box27758_3_gram39_run32_eq (box27758_3_gram39_run64_eq))

def box27758_3_gram39 : Tree 12 := .close 85 0x108686a560a5a085a0846574a0647632a841a450325085a652a68695a1656574617473645263a06276328091a871a0518741a8213250213052a6a2968296a16571946094657497647364859352639253763275413250954061988695a4957194657497647364859352735263905376323250736452735263763275913250954052a697647364654076207094609470546593905375918491978153414031521061948193439150919541
private theorem box27758_3_gram39_checked : box27758_3_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram39_run (by decide +kernel)

private def box27758_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram38_right.bind (run row27758Orientation.signs 30 0x73647632325052a67364654076207054605380915261a8957094609475846593905387418541534150414031a4957394619484938193439150919541))).map Grid.toRows)
private def box27758_3_gram40_run0 : Option (Grid 12) := box27758_3_gram40_run0Rows.map Grid.ofRows
private theorem box27758_3_gram40_run0_eq : (box27758_3_gram38_right.bind (run row27758Orientation.signs 30 0x73647632325052a67364654076207054605380915261a8957094609475846593905387418541534150414031a4957394619484938193439150919541)) = box27758_3_gram40_run0 := by decide +kernel

private theorem box27758_3_gram40_run : box27758_3_gram38_right.bind (run row27758Orientation.signs 30 0x73647632325052a67364654076207054605380915261a8957094609475846593905387418541534150414031a4957394619484938193439150919541) = box27758_3_gram40_run0 :=
  box27758_3_gram40_run0_eq

private def box27758_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram40_run0 0 0 4 6 (-55948352823980) false).map Grid.toRows)
private def box27758_3_gram40_left : Option (Grid 12) := box27758_3_gram40_leftRows.map Grid.ofRows
private theorem box27758_3_gram40_left_eq : splitChild? row27758Orientation.signs box27758_3_gram40_run0 0 0 4 6 (-55948352823980) false = box27758_3_gram40_left := by decide +kernel

private def box27758_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram40_run0 0 0 4 6 (-55948352823980) true).map Grid.toRows)
private def box27758_3_gram40_right : Option (Grid 12) := box27758_3_gram40_rightRows.map Grid.ofRows
private theorem box27758_3_gram40_right_eq : splitChild? row27758Orientation.signs box27758_3_gram40_run0 0 0 4 6 (-55948352823980) true = box27758_3_gram40_right := by decide +kernel

private def box27758_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram40_left.bind (run row27758Orientation.signs 31 0x65a3a350a398a896a98686a5a0846574a864a06476327591a061a841a950a4503250a165976473645273a0627632a0616540a16586946194609473647632))).map Grid.toRows)
private def box27758_3_gram41_run0 : Option (Grid 12) := box27758_3_gram41_run0Rows.map Grid.ofRows
private theorem box27758_3_gram41_run0_eq : (box27758_3_gram40_left.bind (run row27758Orientation.signs 31 0x65a3a350a398a896a98686a5a0846574a864a06476327591a061a841a950a4503250a165976473645273a0627632a0616540a16586946194609473647632)) = box27758_3_gram41_run0 := by decide +kernel

private theorem box27758_3_gram41_run : box27758_3_gram40_left.bind (run row27758Orientation.signs 31 0x65a3a350a398a896a98686a5a0846574a864a06476327591a061a841a950a4503250a165976473645273a0627632a0616540a16586946194609473647632) = box27758_3_gram41_run0 :=
  box27758_3_gram41_run0_eq

def box27758_3_gram41 : Tree 12 := .close 31 0x65a3a350a398a896a98686a5a0846574a864a06476327591a061a841a950a4503250a165976473645273a0627632a0616540a16586946194609473647632
private theorem box27758_3_gram41_checked : box27758_3_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram41_run (by decide +kernel)

private def box27758_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram40_right.bind (run row27758Orientation.signs 14 0x539885a68694859365938493a87165404396a1656394619460946540))).map Grid.toRows)
private def box27758_3_gram42_run0 : Option (Grid 12) := box27758_3_gram42_run0Rows.map Grid.ofRows
private theorem box27758_3_gram42_run0_eq : (box27758_3_gram40_right.bind (run row27758Orientation.signs 14 0x539885a68694859365938493a87165404396a1656394619460946540)) = box27758_3_gram42_run0 := by decide +kernel

private theorem box27758_3_gram42_run : box27758_3_gram40_right.bind (run row27758Orientation.signs 14 0x539885a68694859365938493a87165404396a1656394619460946540) = box27758_3_gram42_run0 :=
  box27758_3_gram42_run0_eq

def box27758_3_gram42 : Tree 12 := .close 14 0x539885a68694859365938493a87165404396a1656394619460946540
private theorem box27758_3_gram42_checked : box27758_3_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram42_run (by decide +kernel)

def box27758_3_gram40 : Tree 12 := .split 30 0x73647632325052a67364654076207054605380915261a8957094609475846593905387418541534150414031a4957394619484938193439150919541 4 6 (-55948352823980) box27758_3_gram41 box27758_3_gram42
private theorem box27758_3_gram40_checked : box27758_3_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram40_run box27758_3_gram40_left_eq box27758_3_gram40_right_eq box27758_3_gram41_checked box27758_3_gram42_checked

def box27758_3_gram38 : Tree 12 := .split 1 0x9764 1 9 (106424593550882) box27758_3_gram39 box27758_3_gram40
private theorem box27758_3_gram38_checked : box27758_3_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram38_run box27758_3_gram38_left_eq box27758_3_gram38_right_eq box27758_3_gram39_checked box27758_3_gram40_checked

private def box27758_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram37_right.bind (run row27758Orientation.signs 32 0x73647632736476327364763273647632736476327364526332505263325052633250521052a6a16565402130605332507320521052a6709460946184659390535341504140316540619843968694769460949764))).map Grid.toRows)
private def box27758_3_gram43_run0 : Option (Grid 12) := box27758_3_gram43_run0Rows.map Grid.ofRows
private theorem box27758_3_gram43_run0_eq : (box27758_3_gram37_right.bind (run row27758Orientation.signs 32 0x73647632736476327364763273647632736476327364526332505263325052633250521052a6a16565402130605332507320521052a6709460946184659390535341504140316540619843968694769460949764)) = box27758_3_gram43_run0 := by decide +kernel

private def box27758_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram43_run0.bind (run row27758Orientation.signs 10 0x7364763273647632736476327364763273647632))).map Grid.toRows)
private def box27758_3_gram43_run32 : Option (Grid 12) := box27758_3_gram43_run32Rows.map Grid.ofRows
private theorem box27758_3_gram43_run32_eq : (box27758_3_gram43_run0.bind (run row27758Orientation.signs 10 0x7364763273647632736476327364763273647632)) = box27758_3_gram43_run32 := by decide +kernel

private theorem box27758_3_gram43_run : box27758_3_gram37_right.bind (run row27758Orientation.signs 42 0x73647632736476327364763273647632736476327364526332505263325052633250521052a6a16565402130605332507320521052a6709460946184659390535341504140316540619843968694769460949764) = box27758_3_gram43_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x73647632736476327364763273647632736476327364526332505263325052633250521052a6a16565402130605332507320521052a6709460946184659390535341504140316540619843968694769460949764 box27758_3_gram43_run0_eq (box27758_3_gram43_run32_eq)

private def box27758_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram43_run32 0 0 1 9 (106424593550882) false).map Grid.toRows)
private def box27758_3_gram43_left : Option (Grid 12) := box27758_3_gram43_leftRows.map Grid.ofRows
private theorem box27758_3_gram43_left_eq : splitChild? row27758Orientation.signs box27758_3_gram43_run32 0 0 1 9 (106424593550882) false = box27758_3_gram43_left := by decide +kernel

private def box27758_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram43_run32 0 0 1 9 (106424593550882) true).map Grid.toRows)
private def box27758_3_gram43_right : Option (Grid 12) := box27758_3_gram43_rightRows.map Grid.ofRows
private theorem box27758_3_gram43_right_eq : splitChild? row27758Orientation.signs box27758_3_gram43_run32 0 0 1 9 (106424593550882) true = box27758_3_gram43_right := by decide +kernel

private def box27758_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram43_left.bind (run row27758Orientation.signs 32 0x80a5a085a865a0656574a864a0648593659380537632a821a450325095402130539885a652a6a896a29682968694639460946574736485937563526392539053a0627632a0618490a9503250954052a6a495a16573646593609352639053a062763284918091a0615341403132509540654061984396869463946184736484938193609390537632439150919541))).map Grid.toRows)
private def box27758_3_gram44_run0 : Option (Grid 12) := box27758_3_gram44_run0Rows.map Grid.ofRows
private theorem box27758_3_gram44_run0_eq : (box27758_3_gram43_left.bind (run row27758Orientation.signs 32 0x80a5a085a865a0656574a864a0648593659380537632a821a450325095402130539885a652a6a896a29682968694639460946574736485937563526392539053a0627632a0618490a9503250954052a6a495a16573646593609352639053a062763284918091a0615341403132509540654061984396869463946184736484938193609390537632439150919541)) = box27758_3_gram44_run0 := by decide +kernel

private def box27758_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram44_run0.bind (run row27758Orientation.signs 32 0x80a5a085a865a0656574a864a0648593659380537632a821a450325095402130539885a652a6a896a29682968694639460946574736485937563526392539053a0627632a0618490a95032509540))).map Grid.toRows)
private def box27758_3_gram44_run32 : Option (Grid 12) := box27758_3_gram44_run32Rows.map Grid.ofRows
private theorem box27758_3_gram44_run32_eq : (box27758_3_gram44_run0.bind (run row27758Orientation.signs 32 0x80a5a085a865a0656574a864a0648593659380537632a821a450325095402130539885a652a6a896a29682968694639460946574736485937563526392539053a0627632a0618490a95032509540)) = box27758_3_gram44_run32 := by decide +kernel

private def box27758_3_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram44_run32.bind (run row27758Orientation.signs 7 0x80a5a085a865a0656574a864a064))).map Grid.toRows)
private def box27758_3_gram44_run64 : Option (Grid 12) := box27758_3_gram44_run64Rows.map Grid.ofRows
private theorem box27758_3_gram44_run64_eq : (box27758_3_gram44_run32.bind (run row27758Orientation.signs 7 0x80a5a085a865a0656574a864a064)) = box27758_3_gram44_run64 := by decide +kernel

private theorem box27758_3_gram44_run : box27758_3_gram43_left.bind (run row27758Orientation.signs 71 0x80a5a085a865a0656574a864a0648593659380537632a821a450325095402130539885a652a6a896a29682968694639460946574736485937563526392539053a0627632a0618490a9503250954052a6a495a16573646593609352639053a062763284918091a0615341403132509540654061984396869463946184736484938193609390537632439150919541) = box27758_3_gram44_run64 :=
  run_from_eq row27758Orientation.signs 32 39 0x80a5a085a865a0656574a864a0648593659380537632a821a450325095402130539885a652a6a896a29682968694639460946574736485937563526392539053a0627632a0618490a9503250954052a6a495a16573646593609352639053a062763284918091a0615341403132509540654061984396869463946184736484938193609390537632439150919541 box27758_3_gram44_run0_eq (run_from_eq row27758Orientation.signs 32 7 0x80a5a085a865a0656574a864a0648593659380537632a821a450325095402130539885a652a6a896a29682968694639460946574736485937563526392539053a0627632a0618490a95032509540 box27758_3_gram44_run32_eq (box27758_3_gram44_run64_eq))

def box27758_3_gram44 : Tree 12 := .close 71 0x80a5a085a865a0656574a864a0648593659380537632a821a450325095402130539885a652a6a896a29682968694639460946574736485937563526392539053a0627632a0618490a9503250954052a6a495a16573646593609352639053a062763284918091a0615341403132509540654061984396869463946184736484938193609390537632439150919541
private theorem box27758_3_gram44_checked : box27758_3_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram43_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram44_run (by decide +kernel)

private def box27758_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram43_right.bind (run row27758Orientation.signs 10 0x5431539885a6a896869485938493539143919541))).map Grid.toRows)
private def box27758_3_gram45_run0 : Option (Grid 12) := box27758_3_gram45_run0Rows.map Grid.ofRows
private theorem box27758_3_gram45_run0_eq : (box27758_3_gram43_right.bind (run row27758Orientation.signs 10 0x5431539885a6a896869485938493539143919541)) = box27758_3_gram45_run0 := by decide +kernel

private theorem box27758_3_gram45_run : box27758_3_gram43_right.bind (run row27758Orientation.signs 10 0x5431539885a6a896869485938493539143919541) = box27758_3_gram45_run0 :=
  box27758_3_gram45_run0_eq

def box27758_3_gram45 : Tree 12 := .close 10 0x5431539885a6a896869485938493539143919541
private theorem box27758_3_gram45_checked : box27758_3_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram45_run (by decide +kernel)

def box27758_3_gram43 : Tree 12 := .split 42 0x73647632736476327364763273647632736476327364526332505263325052633250521052a6a16565402130605332507320521052a6709460946184659390535341504140316540619843968694769460949764 1 9 (106424593550882) box27758_3_gram44 box27758_3_gram45
private theorem box27758_3_gram43_checked : box27758_3_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram43_run box27758_3_gram43_left_eq box27758_3_gram43_right_eq box27758_3_gram44_checked box27758_3_gram45_checked

def box27758_3_gram37 : Tree 12 := .split 3 0x819361934391 4 6 (-44462408674575) box27758_3_gram38 box27758_3_gram43
private theorem box27758_3_gram37_checked : box27758_3_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram37_run box27758_3_gram37_left_eq box27758_3_gram37_right_eq box27758_3_gram38_checked box27758_3_gram43_checked

def box27758_3_gram33 : Tree 12 := .split 0 0x0 1 9 (86656386907810) box27758_3_gram34 box27758_3_gram37
private theorem box27758_3_gram33_checked : box27758_3_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram33_run box27758_3_gram33_left_eq box27758_3_gram33_right_eq box27758_3_gram34_checked box27758_3_gram37_checked

def box27758_3_gram21 : Tree 12 := .split 2 0x95405091 4 6 (-67434296973385) box27758_3_gram22 box27758_3_gram33
theorem box27758_3_gram21_checked : box27758_3_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram21_run box27758_3_gram21_left_eq box27758_3_gram21_right_eq box27758_3_gram22_checked box27758_3_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
