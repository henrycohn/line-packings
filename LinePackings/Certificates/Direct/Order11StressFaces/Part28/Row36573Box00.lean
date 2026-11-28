module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part28.Row36573Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part28.Row36573Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36573 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36573_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36573Pattern row36573Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
private def box36573_0_start : Option (Grid 11) := box36573_0_startRows.map Grid.ofRows
private theorem box36573_0_start_eq : (some (angleStart row36573Pattern row36573Cuts (194217733930352, 194647598996347))) = box36573_0_start := by decide +kernel

private def box36573_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_start.bind (run row36573Orientation.signs 7 0x64a893a7a184915496a350724251))).map Grid.toRows)
private def box36573_0_gram0_run0 : Option (Grid 11) := box36573_0_gram0_run0Rows.map Grid.ofRows
private theorem box36573_0_gram0_run0_eq : (box36573_0_start.bind (run row36573Orientation.signs 7 0x64a893a7a184915496a350724251)) = box36573_0_gram0_run0 := by decide +kernel

private theorem box36573_0_gram0_run : box36573_0_start.bind (run row36573Orientation.signs 7 0x64a893a7a184915496a350724251) = box36573_0_gram0_run0 :=
  box36573_0_gram0_run0_eq

private def box36573_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram0_run0 0 0 3 5 (-94090350652408) false).map Grid.toRows)
private def box36573_0_gram0_left : Option (Grid 11) := box36573_0_gram0_leftRows.map Grid.ofRows
private theorem box36573_0_gram0_left_eq : splitChild? row36573Orientation.signs box36573_0_gram0_run0 0 0 3 5 (-94090350652408) false = box36573_0_gram0_left := by decide +kernel

private def box36573_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram0_run0 0 0 3 5 (-94090350652408) true).map Grid.toRows)
private def box36573_0_gram0_right : Option (Grid 11) := box36573_0_gram0_rightRows.map Grid.ofRows
private theorem box36573_0_gram0_right_eq : splitChild? row36573Orientation.signs box36573_0_gram0_run0 0 0 3 5 (-94090350652408) true = box36573_0_gram0_right := by decide +kernel

private theorem box36573_0_gram1_run : box36573_0_gram0_left.bind (run row36573Orientation.signs 0 0x0) = box36573_0_gram0_left :=
  run_from_zero row36573Orientation.signs 0 box36573_0_gram0_left

private def box36573_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram0_left 0 0 0 5 (90617524011820) false).map Grid.toRows)
private def box36573_0_gram1_left : Option (Grid 11) := box36573_0_gram1_leftRows.map Grid.ofRows
private theorem box36573_0_gram1_left_eq : splitChild? row36573Orientation.signs box36573_0_gram0_left 0 0 0 5 (90617524011820) false = box36573_0_gram1_left := by decide +kernel

private def box36573_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram0_left 0 0 0 5 (90617524011820) true).map Grid.toRows)
private def box36573_0_gram1_right : Option (Grid 11) := box36573_0_gram1_rightRows.map Grid.ofRows
private theorem box36573_0_gram1_right_eq : splitChild? row36573Orientation.signs box36573_0_gram0_left 0 0 0 5 (90617524011820) true = box36573_0_gram1_right := by decide +kernel

private def box36573_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram1_left.bind (run row36573Orientation.signs 8 0x95719041712092a6a2868254905440512150))).map Grid.toRows)
private def box36573_0_gram2_run0 : Option (Grid 11) := box36573_0_gram2_run0Rows.map Grid.ofRows
private theorem box36573_0_gram2_run0_eq : (box36573_0_gram1_left.bind (run row36573Orientation.signs 8 0x95719041712092a6a2868254905440512150)) = box36573_0_gram2_run0 := by decide +kernel

private def box36573_0_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram2_run0.bind (run row36573Orientation.signs 1 0x9571))).map Grid.toRows)
private def box36573_0_gram2_run8 : Option (Grid 11) := box36573_0_gram2_run8Rows.map Grid.ofRows
private theorem box36573_0_gram2_run8_eq : (box36573_0_gram2_run0.bind (run row36573Orientation.signs 1 0x9571)) = box36573_0_gram2_run8 := by decide +kernel

private theorem box36573_0_gram2_run : box36573_0_gram1_left.bind (run row36573Orientation.signs 9 0x95719041712092a6a2868254905440512150) = box36573_0_gram2_run8 :=
  run_from_eq row36573Orientation.signs 8 1 0x95719041712092a6a2868254905440512150 box36573_0_gram2_run0_eq (box36573_0_gram2_run8_eq)

private def box36573_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram2_run8 0 0 3 5 (-144368974824378) false).map Grid.toRows)
private def box36573_0_gram2_left : Option (Grid 11) := box36573_0_gram2_leftRows.map Grid.ofRows
private theorem box36573_0_gram2_left_eq : splitChild? row36573Orientation.signs box36573_0_gram2_run8 0 0 3 5 (-144368974824378) false = box36573_0_gram2_left := by decide +kernel

private def box36573_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram2_run8 0 0 3 5 (-144368974824378) true).map Grid.toRows)
private def box36573_0_gram2_right : Option (Grid 11) := box36573_0_gram2_rightRows.map Grid.ofRows
private theorem box36573_0_gram2_right_eq : splitChild? row36573Orientation.signs box36573_0_gram2_run8 0 0 3 5 (-144368974824378) true = box36573_0_gram2_right := by decide +kernel

private def box36573_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram2_left.bind (run row36573Orientation.signs 8 0x92a696a365316120a06260324381803132753175))).map Grid.toRows)
private def box36573_0_gram3_run0 : Option (Grid 11) := box36573_0_gram3_run0Rows.map Grid.ofRows
private theorem box36573_0_gram3_run0_eq : (box36573_0_gram2_left.bind (run row36573Orientation.signs 8 0x92a696a365316120a06260324381803132753175)) = box36573_0_gram3_run0 := by decide +kernel

private def box36573_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram3_run0.bind (run row36573Orientation.signs 2 0x92a696a3))).map Grid.toRows)
private def box36573_0_gram3_run8 : Option (Grid 11) := box36573_0_gram3_run8Rows.map Grid.ofRows
private theorem box36573_0_gram3_run8_eq : (box36573_0_gram3_run0.bind (run row36573Orientation.signs 2 0x92a696a3)) = box36573_0_gram3_run8 := by decide +kernel

private theorem box36573_0_gram3_run : box36573_0_gram2_left.bind (run row36573Orientation.signs 10 0x92a696a365316120a06260324381803132753175) = box36573_0_gram3_run8 :=
  run_from_eq row36573Orientation.signs 8 2 0x92a696a365316120a06260324381803132753175 box36573_0_gram3_run0_eq (box36573_0_gram3_run8_eq)

private def box36573_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram3_run8 0 0 0 5 (47320516740905) false).map Grid.toRows)
private def box36573_0_gram3_left : Option (Grid 11) := box36573_0_gram3_leftRows.map Grid.ofRows
private theorem box36573_0_gram3_left_eq : splitChild? row36573Orientation.signs box36573_0_gram3_run8 0 0 0 5 (47320516740905) false = box36573_0_gram3_left := by decide +kernel

private def box36573_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram3_run8 0 0 0 5 (47320516740905) true).map Grid.toRows)
private def box36573_0_gram3_right : Option (Grid 11) := box36573_0_gram3_rightRows.map Grid.ofRows
private theorem box36573_0_gram3_right_eq : splitChild? row36573Orientation.signs box36573_0_gram3_run8 0 0 0 5 (47320516740905) true = box36573_0_gram3_right := by decide +kernel

private def box36573_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram3_left.bind (run row36573Orientation.signs 8 0xa073a063a792a09270926092a0729072a79072909270a086609592759065905440519570))).map Grid.toRows)
private def box36573_0_gram4_run0 : Option (Grid 11) := box36573_0_gram4_run0Rows.map Grid.ofRows
private theorem box36573_0_gram4_run0_eq : (box36573_0_gram3_left.bind (run row36573Orientation.signs 8 0xa073a063a792a09270926092a0729072a79072909270a086609592759065905440519570)) = box36573_0_gram4_run0 := by decide +kernel

private def box36573_0_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram4_run0.bind (run row36573Orientation.signs 8 0xa073a063a792a09270926092a0729072a7907290))).map Grid.toRows)
private def box36573_0_gram4_run8 : Option (Grid 11) := box36573_0_gram4_run8Rows.map Grid.ofRows
private theorem box36573_0_gram4_run8_eq : (box36573_0_gram4_run0.bind (run row36573Orientation.signs 8 0xa073a063a792a09270926092a0729072a7907290)) = box36573_0_gram4_run8 := by decide +kernel

private def box36573_0_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram4_run8.bind (run row36573Orientation.signs 2 0xa073a063))).map Grid.toRows)
private def box36573_0_gram4_run16 : Option (Grid 11) := box36573_0_gram4_run16Rows.map Grid.ofRows
private theorem box36573_0_gram4_run16_eq : (box36573_0_gram4_run8.bind (run row36573Orientation.signs 2 0xa073a063)) = box36573_0_gram4_run16 := by decide +kernel

private theorem box36573_0_gram4_run : box36573_0_gram3_left.bind (run row36573Orientation.signs 18 0xa073a063a792a09270926092a0729072a79072909270a086609592759065905440519570) = box36573_0_gram4_run16 :=
  run_from_eq row36573Orientation.signs 8 10 0xa073a063a792a09270926092a0729072a79072909270a086609592759065905440519570 box36573_0_gram4_run0_eq (run_from_eq row36573Orientation.signs 8 2 0xa073a063a792a09270926092a0729072a7907290 box36573_0_gram4_run8_eq (box36573_0_gram4_run16_eq))

def box36573_0_gram4 : Tree 11 := .close 18 0xa073a063a792a09270926092a0729072a79072909270a086609592759065905440519570
private theorem box36573_0_gram4_checked : box36573_0_gram4.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram4_run (by decide +kernel)

private def box36573_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram3_right.bind (run row36573Orientation.signs 8 0x95713270645064307120605370512150))).map Grid.toRows)
private def box36573_0_gram5_run0 : Option (Grid 11) := box36573_0_gram5_run0Rows.map Grid.ofRows
private theorem box36573_0_gram5_run0_eq : (box36573_0_gram3_right.bind (run row36573Orientation.signs 8 0x95713270645064307120605370512150)) = box36573_0_gram5_run0 := by decide +kernel

private theorem box36573_0_gram5_run : box36573_0_gram3_right.bind (run row36573Orientation.signs 8 0x95713270645064307120605370512150) = box36573_0_gram5_run0 :=
  box36573_0_gram5_run0_eq

private def box36573_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram5_run0 0 0 3 5 (-169508286910363) false).map Grid.toRows)
private def box36573_0_gram5_left : Option (Grid 11) := box36573_0_gram5_leftRows.map Grid.ofRows
private theorem box36573_0_gram5_left_eq : splitChild? row36573Orientation.signs box36573_0_gram5_run0 0 0 3 5 (-169508286910363) false = box36573_0_gram5_left := by decide +kernel

private def box36573_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram5_run0 0 0 3 5 (-169508286910363) true).map Grid.toRows)
private def box36573_0_gram5_right : Option (Grid 11) := box36573_0_gram5_rightRows.map Grid.ofRows
private theorem box36573_0_gram5_right_eq : splitChild? row36573Orientation.signs box36573_0_gram5_run0 0 0 3 5 (-169508286910363) true = box36573_0_gram5_right := by decide +kernel

private def box36573_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram5_left.bind (run row36573Orientation.signs 1 0x5130))).map Grid.toRows)
private def box36573_0_gram6_run0 : Option (Grid 11) := box36573_0_gram6_run0Rows.map Grid.ofRows
private theorem box36573_0_gram6_run0_eq : (box36573_0_gram5_left.bind (run row36573Orientation.signs 1 0x5130)) = box36573_0_gram6_run0 := by decide +kernel

private theorem box36573_0_gram6_run : box36573_0_gram5_left.bind (run row36573Orientation.signs 1 0x5130) = box36573_0_gram6_run0 :=
  box36573_0_gram6_run0_eq

def box36573_0_gram6 : Tree 11 := .close 1 0x5130
private theorem box36573_0_gram6_checked : box36573_0_gram6.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram6_run (by decide +kernel)

private def box36573_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram5_right.bind (run row36573Orientation.signs 8 0x209792a6927596549054957090659654905490739372957093a7905492a36573a732768140816120a286328582758073875361536053))).map Grid.toRows)
private def box36573_0_gram7_run0 : Option (Grid 11) := box36573_0_gram7_run0Rows.map Grid.ofRows
private theorem box36573_0_gram7_run0_eq : (box36573_0_gram5_right.bind (run row36573Orientation.signs 8 0x209792a6927596549054957090659654905490739372957093a7905492a36573a732768140816120a286328582758073875361536053)) = box36573_0_gram7_run0 := by decide +kernel

private def box36573_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram7_run0.bind (run row36573Orientation.signs 8 0x209792a6927596549054957090659654905490739372957093a7905492a36573a73276814081))).map Grid.toRows)
private def box36573_0_gram7_run8 : Option (Grid 11) := box36573_0_gram7_run8Rows.map Grid.ofRows
private theorem box36573_0_gram7_run8_eq : (box36573_0_gram7_run0.bind (run row36573Orientation.signs 8 0x209792a6927596549054957090659654905490739372957093a7905492a36573a73276814081)) = box36573_0_gram7_run8 := by decide +kernel

private def box36573_0_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram7_run8.bind (run row36573Orientation.signs 8 0x209792a6927596549054957090659654905490739372))).map Grid.toRows)
private def box36573_0_gram7_run16 : Option (Grid 11) := box36573_0_gram7_run16Rows.map Grid.ofRows
private theorem box36573_0_gram7_run16_eq : (box36573_0_gram7_run8.bind (run row36573Orientation.signs 8 0x209792a6927596549054957090659654905490739372)) = box36573_0_gram7_run16 := by decide +kernel

private def box36573_0_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram7_run16.bind (run row36573Orientation.signs 3 0x209792a69275))).map Grid.toRows)
private def box36573_0_gram7_run24 : Option (Grid 11) := box36573_0_gram7_run24Rows.map Grid.ofRows
private theorem box36573_0_gram7_run24_eq : (box36573_0_gram7_run16.bind (run row36573Orientation.signs 3 0x209792a69275)) = box36573_0_gram7_run24 := by decide +kernel

private theorem box36573_0_gram7_run : box36573_0_gram5_right.bind (run row36573Orientation.signs 27 0x209792a6927596549054957090659654905490739372957093a7905492a36573a732768140816120a286328582758073875361536053) = box36573_0_gram7_run24 :=
  run_from_eq row36573Orientation.signs 8 19 0x209792a6927596549054957090659654905490739372957093a7905492a36573a732768140816120a286328582758073875361536053 box36573_0_gram7_run0_eq (run_from_eq row36573Orientation.signs 8 11 0x209792a6927596549054957090659654905490739372957093a7905492a36573a73276814081 box36573_0_gram7_run8_eq (run_from_eq row36573Orientation.signs 8 3 0x209792a6927596549054957090659654905490739372 box36573_0_gram7_run16_eq (box36573_0_gram7_run24_eq)))

def box36573_0_gram7 : Tree 11 := .close 27 0x209792a6927596549054957090659654905490739372957093a7905492a36573a732768140816120a286328582758073875361536053
private theorem box36573_0_gram7_checked : box36573_0_gram7.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box36573_0_gram7_run (by decide +kernel)

def box36573_0_gram5 : Tree 11 := .split 8 0x95713270645064307120605370512150 3 5 (-169508286910363) box36573_0_gram6 box36573_0_gram7
private theorem box36573_0_gram5_checked : box36573_0_gram5.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box36573_0_gram5_run box36573_0_gram5_left_eq box36573_0_gram5_right_eq box36573_0_gram6_checked box36573_0_gram7_checked

def box36573_0_gram3 : Tree 11 := .split 10 0x92a696a365316120a06260324381803132753175 0 5 (47320516740905) box36573_0_gram4 box36573_0_gram5
private theorem box36573_0_gram3_checked : box36573_0_gram3.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box36573_0_gram3_run box36573_0_gram3_left_eq box36573_0_gram3_right_eq box36573_0_gram4_checked box36573_0_gram5_checked

private def box36573_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram2_right.bind (run row36573Orientation.signs 4 0x6083438180313175))).map Grid.toRows)
private def box36573_0_gram8_run0 : Option (Grid 11) := box36573_0_gram8_run0Rows.map Grid.ofRows
private theorem box36573_0_gram8_run0_eq : (box36573_0_gram2_right.bind (run row36573Orientation.signs 4 0x6083438180313175)) = box36573_0_gram8_run0 := by decide +kernel

private theorem box36573_0_gram8_run : box36573_0_gram2_right.bind (run row36573Orientation.signs 4 0x6083438180313175) = box36573_0_gram8_run0 :=
  box36573_0_gram8_run0_eq

private def box36573_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram8_run0 0 0 0 5 (47320516740905) false).map Grid.toRows)
private def box36573_0_gram8_left : Option (Grid 11) := box36573_0_gram8_leftRows.map Grid.ofRows
private theorem box36573_0_gram8_left_eq : splitChild? row36573Orientation.signs box36573_0_gram8_run0 0 0 0 5 (47320516740905) false = box36573_0_gram8_left := by decide +kernel

private def box36573_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram8_run0 0 0 0 5 (47320516740905) true).map Grid.toRows)
private def box36573_0_gram8_right : Option (Grid 11) := box36573_0_gram8_rightRows.map Grid.ofRows
private theorem box36573_0_gram8_right_eq : splitChild? row36573Orientation.signs box36573_0_gram8_run0 0 0 0 5 (47320516740905) true = box36573_0_gram8_right := by decide +kernel

private def box36573_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram8_left.bind (run row36573Orientation.signs 8 0x92a6a294927496547254648374926542a4329570643042103210429743759275905442514051957074502150))).map Grid.toRows)
private def box36573_0_gram9_run0 : Option (Grid 11) := box36573_0_gram9_run0Rows.map Grid.ofRows
private theorem box36573_0_gram9_run0_eq : (box36573_0_gram8_left.bind (run row36573Orientation.signs 8 0x92a6a294927496547254648374926542a4329570643042103210429743759275905442514051957074502150)) = box36573_0_gram9_run0 := by decide +kernel

private def box36573_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram9_run0.bind (run row36573Orientation.signs 8 0x92a6a294927496547254648374926542a43295706430421032104297))).map Grid.toRows)
private def box36573_0_gram9_run8 : Option (Grid 11) := box36573_0_gram9_run8Rows.map Grid.ofRows
private theorem box36573_0_gram9_run8_eq : (box36573_0_gram9_run0.bind (run row36573Orientation.signs 8 0x92a6a294927496547254648374926542a43295706430421032104297)) = box36573_0_gram9_run8 := by decide +kernel

private def box36573_0_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram9_run8.bind (run row36573Orientation.signs 6 0x92a6a2949274965472546483))).map Grid.toRows)
private def box36573_0_gram9_run16 : Option (Grid 11) := box36573_0_gram9_run16Rows.map Grid.ofRows
private theorem box36573_0_gram9_run16_eq : (box36573_0_gram9_run8.bind (run row36573Orientation.signs 6 0x92a6a2949274965472546483)) = box36573_0_gram9_run16 := by decide +kernel

private theorem box36573_0_gram9_run : box36573_0_gram8_left.bind (run row36573Orientation.signs 22 0x92a6a294927496547254648374926542a4329570643042103210429743759275905442514051957074502150) = box36573_0_gram9_run16 :=
  run_from_eq row36573Orientation.signs 8 14 0x92a6a294927496547254648374926542a4329570643042103210429743759275905442514051957074502150 box36573_0_gram9_run0_eq (run_from_eq row36573Orientation.signs 8 6 0x92a6a294927496547254648374926542a43295706430421032104297 box36573_0_gram9_run8_eq (box36573_0_gram9_run16_eq))

def box36573_0_gram9 : Tree 11 := .close 22 0x92a6a294927496547254648374926542a4329570643042103210429743759275905442514051957074502150
private theorem box36573_0_gram9_checked : box36573_0_gram9.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram9_run (by decide +kernel)

private def box36573_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram8_right.bind (run row36573Orientation.signs 3 0xa58670512150))).map Grid.toRows)
private def box36573_0_gram10_run0 : Option (Grid 11) := box36573_0_gram10_run0Rows.map Grid.ofRows
private theorem box36573_0_gram10_run0_eq : (box36573_0_gram8_right.bind (run row36573Orientation.signs 3 0xa58670512150)) = box36573_0_gram10_run0 := by decide +kernel

private theorem box36573_0_gram10_run : box36573_0_gram8_right.bind (run row36573Orientation.signs 3 0xa58670512150) = box36573_0_gram10_run0 :=
  box36573_0_gram10_run0_eq

private def box36573_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram10_run0 0 0 3 5 (-119229662738393) false).map Grid.toRows)
private def box36573_0_gram10_left : Option (Grid 11) := box36573_0_gram10_leftRows.map Grid.ofRows
private theorem box36573_0_gram10_left_eq : splitChild? row36573Orientation.signs box36573_0_gram10_run0 0 0 3 5 (-119229662738393) false = box36573_0_gram10_left := by decide +kernel

private def box36573_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram10_run0 0 0 3 5 (-119229662738393) true).map Grid.toRows)
private def box36573_0_gram10_right : Option (Grid 11) := box36573_0_gram10_rightRows.map Grid.ofRows
private theorem box36573_0_gram10_right_eq : splitChild? row36573Orientation.signs box36573_0_gram10_run0 0 0 3 5 (-119229662738393) true = box36573_0_gram10_right := by decide +kernel

private def box36573_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram10_left.bind (run row36573Orientation.signs 5 0x65736481762061206053))).map Grid.toRows)
private def box36573_0_gram11_run0 : Option (Grid 11) := box36573_0_gram11_run0Rows.map Grid.ofRows
private theorem box36573_0_gram11_run0_eq : (box36573_0_gram10_left.bind (run row36573Orientation.signs 5 0x65736481762061206053)) = box36573_0_gram11_run0 := by decide +kernel

private theorem box36573_0_gram11_run : box36573_0_gram10_left.bind (run row36573Orientation.signs 5 0x65736481762061206053) = box36573_0_gram11_run0 :=
  box36573_0_gram11_run0_eq

private def box36573_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram11_run0 0 0 0 5 (68969020376362) false).map Grid.toRows)
private def box36573_0_gram11_left : Option (Grid 11) := box36573_0_gram11_leftRows.map Grid.ofRows
private theorem box36573_0_gram11_left_eq : splitChild? row36573Orientation.signs box36573_0_gram11_run0 0 0 0 5 (68969020376362) false = box36573_0_gram11_left := by decide +kernel

private def box36573_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram11_run0 0 0 0 5 (68969020376362) true).map Grid.toRows)
private def box36573_0_gram11_right : Option (Grid 11) := box36573_0_gram11_rightRows.map Grid.ofRows
private theorem box36573_0_gram11_right_eq : splitChild? row36573Orientation.signs box36573_0_gram11_run0 0 0 0 5 (68969020376362) true = box36573_0_gram11_right := by decide +kernel

private def box36573_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram11_left.bind (run row36573Orientation.signs 8 0x209792a690659054657390739372603295703270965076209275905460547051405195703250))).map Grid.toRows)
private def box36573_0_gram12_run0 : Option (Grid 11) := box36573_0_gram12_run0Rows.map Grid.ofRows
private theorem box36573_0_gram12_run0_eq : (box36573_0_gram11_left.bind (run row36573Orientation.signs 8 0x209792a690659054657390739372603295703270965076209275905460547051405195703250)) = box36573_0_gram12_run0 := by decide +kernel

private def box36573_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram12_run0.bind (run row36573Orientation.signs 8 0x209792a6906590546573907393726032957032709650))).map Grid.toRows)
private def box36573_0_gram12_run8 : Option (Grid 11) := box36573_0_gram12_run8Rows.map Grid.ofRows
private theorem box36573_0_gram12_run8_eq : (box36573_0_gram12_run0.bind (run row36573Orientation.signs 8 0x209792a6906590546573907393726032957032709650)) = box36573_0_gram12_run8 := by decide +kernel

private def box36573_0_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram12_run8.bind (run row36573Orientation.signs 3 0x209792a69065))).map Grid.toRows)
private def box36573_0_gram12_run16 : Option (Grid 11) := box36573_0_gram12_run16Rows.map Grid.ofRows
private theorem box36573_0_gram12_run16_eq : (box36573_0_gram12_run8.bind (run row36573Orientation.signs 3 0x209792a69065)) = box36573_0_gram12_run16 := by decide +kernel

private theorem box36573_0_gram12_run : box36573_0_gram11_left.bind (run row36573Orientation.signs 19 0x209792a690659054657390739372603295703270965076209275905460547051405195703250) = box36573_0_gram12_run16 :=
  run_from_eq row36573Orientation.signs 8 11 0x209792a690659054657390739372603295703270965076209275905460547051405195703250 box36573_0_gram12_run0_eq (run_from_eq row36573Orientation.signs 8 3 0x209792a6906590546573907393726032957032709650 box36573_0_gram12_run8_eq (box36573_0_gram12_run16_eq))

def box36573_0_gram12 : Tree 11 := .close 19 0x209792a690659054657390739372603295703270965076209275905460547051405195703250
private theorem box36573_0_gram12_checked : box36573_0_gram12.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram12_run (by decide +kernel)

private def box36573_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram11_right.bind (run row36573Orientation.signs 8 0x9542425195709270421092a654866495927590659654905490739372a231957064506520a18692759054607395707620605395717051325071502150))).map Grid.toRows)
private def box36573_0_gram13_run0 : Option (Grid 11) := box36573_0_gram13_run0Rows.map Grid.ofRows
private theorem box36573_0_gram13_run0_eq : (box36573_0_gram11_right.bind (run row36573Orientation.signs 8 0x9542425195709270421092a654866495927590659654905490739372a231957064506520a18692759054607395707620605395717051325071502150)) = box36573_0_gram13_run0 := by decide +kernel

private def box36573_0_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram13_run0.bind (run row36573Orientation.signs 8 0x9542425195709270421092a654866495927590659654905490739372a231957064506520a186927590546073))).map Grid.toRows)
private def box36573_0_gram13_run8 : Option (Grid 11) := box36573_0_gram13_run8Rows.map Grid.ofRows
private theorem box36573_0_gram13_run8_eq : (box36573_0_gram13_run0.bind (run row36573Orientation.signs 8 0x9542425195709270421092a654866495927590659654905490739372a231957064506520a186927590546073)) = box36573_0_gram13_run8 := by decide +kernel

private def box36573_0_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram13_run8.bind (run row36573Orientation.signs 8 0x9542425195709270421092a654866495927590659654905490739372))).map Grid.toRows)
private def box36573_0_gram13_run16 : Option (Grid 11) := box36573_0_gram13_run16Rows.map Grid.ofRows
private theorem box36573_0_gram13_run16_eq : (box36573_0_gram13_run8.bind (run row36573Orientation.signs 8 0x9542425195709270421092a654866495927590659654905490739372)) = box36573_0_gram13_run16 := by decide +kernel

private def box36573_0_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram13_run16.bind (run row36573Orientation.signs 6 0x9542425195709270421092a6))).map Grid.toRows)
private def box36573_0_gram13_run24 : Option (Grid 11) := box36573_0_gram13_run24Rows.map Grid.ofRows
private theorem box36573_0_gram13_run24_eq : (box36573_0_gram13_run16.bind (run row36573Orientation.signs 6 0x9542425195709270421092a6)) = box36573_0_gram13_run24 := by decide +kernel

private theorem box36573_0_gram13_run : box36573_0_gram11_right.bind (run row36573Orientation.signs 30 0x9542425195709270421092a654866495927590659654905490739372a231957064506520a18692759054607395707620605395717051325071502150) = box36573_0_gram13_run24 :=
  run_from_eq row36573Orientation.signs 8 22 0x9542425195709270421092a654866495927590659654905490739372a231957064506520a18692759054607395707620605395717051325071502150 box36573_0_gram13_run0_eq (run_from_eq row36573Orientation.signs 8 14 0x9542425195709270421092a654866495927590659654905490739372a231957064506520a186927590546073 box36573_0_gram13_run8_eq (run_from_eq row36573Orientation.signs 8 6 0x9542425195709270421092a654866495927590659654905490739372 box36573_0_gram13_run16_eq (box36573_0_gram13_run24_eq)))

def box36573_0_gram13 : Tree 11 := .close 30 0x9542425195709270421092a654866495927590659654905490739372a231957064506520a18692759054607395707620605395717051325071502150
private theorem box36573_0_gram13_checked : box36573_0_gram13.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box36573_0_gram13_run (by decide +kernel)

def box36573_0_gram11 : Tree 11 := .split 5 0x65736481762061206053 0 5 (68969020376362) box36573_0_gram12 box36573_0_gram13
private theorem box36573_0_gram11_checked : box36573_0_gram11.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box36573_0_gram11_run box36573_0_gram11_left_eq box36573_0_gram11_right_eq box36573_0_gram12_checked box36573_0_gram13_checked

private def box36573_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram10_right.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620712092a6905496a37083805360324081321093a7a286827531758075a7538753))).map Grid.toRows)
private def box36573_0_gram14_run0 : Option (Grid 11) := box36573_0_gram14_run0Rows.map Grid.ofRows
private theorem box36573_0_gram14_run0_eq : (box36573_0_gram10_right.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620712092a6905496a37083805360324081321093a7a286827531758075a7538753)) = box36573_0_gram14_run0 := by decide +kernel

private def box36573_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram14_run0.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620712092a6905496a37083805360324081))).map Grid.toRows)
private def box36573_0_gram14_run8 : Option (Grid 11) := box36573_0_gram14_run8Rows.map Grid.ofRows
private theorem box36573_0_gram14_run8_eq : (box36573_0_gram14_run0.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620712092a6905496a37083805360324081)) = box36573_0_gram14_run8 := by decide +kernel

private def box36573_0_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram14_run8.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620))).map Grid.toRows)
private def box36573_0_gram14_run16 : Option (Grid 11) := box36573_0_gram14_run16Rows.map Grid.ofRows
private theorem box36573_0_gram14_run16_eq : (box36573_0_gram14_run8.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620)) = box36573_0_gram14_run16 := by decide +kernel

private def box36573_0_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram14_run16.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a36483907374929372605274814381957093704210))).map Grid.toRows)
private def box36573_0_gram14_run24 : Option (Grid 11) := box36573_0_gram14_run24Rows.map Grid.ofRows
private theorem box36573_0_gram14_run24_eq : (box36573_0_gram14_run16.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a36483907374929372605274814381957093704210)) = box36573_0_gram14_run24 := by decide +kernel

private def box36573_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram14_run24.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a364839073))).map Grid.toRows)
private def box36573_0_gram14_run32 : Option (Grid 11) := box36573_0_gram14_run32Rows.map Grid.ofRows
private theorem box36573_0_gram14_run32_eq : (box36573_0_gram14_run24.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a364839073)) = box36573_0_gram14_run32 := by decide +kernel

private def box36573_0_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram14_run32.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a36573906374929372957093704270643076204210))).map Grid.toRows)
private def box36573_0_gram14_run40 : Option (Grid 11) := box36573_0_gram14_run40Rows.map Grid.ofRows
private theorem box36573_0_gram14_run40_eq : (box36573_0_gram14_run32.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a36573906374929372957093704270643076204210)) = box36573_0_gram14_run40 := by decide +kernel

private def box36573_0_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram14_run40.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a365739063))).map Grid.toRows)
private def box36573_0_gram14_run48 : Option (Grid 11) := box36573_0_gram14_run48Rows.map Grid.ofRows
private theorem box36573_0_gram14_run48_eq : (box36573_0_gram14_run40.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a365739063)) = box36573_0_gram14_run48 := by decide +kernel

private def box36573_0_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram14_run48.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a6649542954075))).map Grid.toRows)
private def box36573_0_gram14_run56 : Option (Grid 11) := box36573_0_gram14_run56Rows.map Grid.ofRows
private theorem box36573_0_gram14_run56_eq : (box36573_0_gram14_run48.bind (run row36573Orientation.signs 8 0x60536092509290726542957092704270643092a6649542954075)) = box36573_0_gram14_run56 := by decide +kernel

private def box36573_0_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram14_run56.bind (run row36573Orientation.signs 5 0x60536092509290726542))).map Grid.toRows)
private def box36573_0_gram14_run64 : Option (Grid 11) := box36573_0_gram14_run64Rows.map Grid.ofRows
private theorem box36573_0_gram14_run64_eq : (box36573_0_gram14_run56.bind (run row36573Orientation.signs 5 0x60536092509290726542)) = box36573_0_gram14_run64 := by decide +kernel

private theorem box36573_0_gram14_run : box36573_0_gram10_right.bind (run row36573Orientation.signs 69 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620712092a6905496a37083805360324081321093a7a286827531758075a7538753) = box36573_0_gram14_run64 :=
  run_from_eq row36573Orientation.signs 8 61 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620712092a6905496a37083805360324081321093a7a286827531758075a7538753 box36573_0_gram14_run0_eq (run_from_eq row36573Orientation.signs 8 53 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620712092a6905496a37083805360324081 box36573_0_gram14_run8_eq (run_from_eq row36573Orientation.signs 8 45 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620 box36573_0_gram14_run16_eq (run_from_eq row36573Orientation.signs 8 37 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a36483907374929372605274814381957093704210 box36573_0_gram14_run24_eq (run_from_eq row36573Orientation.signs 8 29 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a364839073 box36573_0_gram14_run32_eq (run_from_eq row36573Orientation.signs 8 21 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a36573906374929372957093704270643076204210 box36573_0_gram14_run40_eq (run_from_eq row36573Orientation.signs 8 13 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a365739063 box36573_0_gram14_run48_eq (run_from_eq row36573Orientation.signs 8 5 0x60536092509290726542957092704270643092a6649542954075 box36573_0_gram14_run56_eq (box36573_0_gram14_run64_eq))))))))

def box36573_0_gram14 : Tree 11 := .close 69 0x60536092509290726542957092704270643092a66495429540759254725490547054605496a3657390637492937295709370427064307620421092a6927540759054605496a3648390737492937260527481438195709370421092758175317590546573408195707620712092a6905496a37083805360324081321093a7a286827531758075a7538753
private theorem box36573_0_gram14_checked : box36573_0_gram14.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box36573_0_gram14_run (by decide +kernel)

def box36573_0_gram10 : Tree 11 := .split 3 0xa58670512150 3 5 (-119229662738393) box36573_0_gram11 box36573_0_gram14
private theorem box36573_0_gram10_checked : box36573_0_gram10.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box36573_0_gram10_run box36573_0_gram10_left_eq box36573_0_gram10_right_eq box36573_0_gram11_checked box36573_0_gram14_checked

def box36573_0_gram8 : Tree 11 := .split 4 0x6083438180313175 0 5 (47320516740905) box36573_0_gram9 box36573_0_gram10
private theorem box36573_0_gram8_checked : box36573_0_gram8.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box36573_0_gram8_run box36573_0_gram8_left_eq box36573_0_gram8_right_eq box36573_0_gram9_checked box36573_0_gram10_checked

def box36573_0_gram2 : Tree 11 := .split 9 0x95719041712092a6a2868254905440512150 3 5 (-144368974824378) box36573_0_gram3 box36573_0_gram8
private theorem box36573_0_gram2_checked : box36573_0_gram2.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box36573_0_gram2_run box36573_0_gram2_left_eq box36573_0_gram2_right_eq box36573_0_gram3_checked box36573_0_gram8_checked

private def box36573_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram1_right.bind (run row36573Orientation.signs 2 0x60524051))).map Grid.toRows)
private def box36573_0_gram15_run0 : Option (Grid 11) := box36573_0_gram15_run0Rows.map Grid.ofRows
private theorem box36573_0_gram15_run0_eq : (box36573_0_gram1_right.bind (run row36573Orientation.signs 2 0x60524051)) = box36573_0_gram15_run0 := by decide +kernel

private theorem box36573_0_gram15_run : box36573_0_gram1_right.bind (run row36573Orientation.signs 2 0x60524051) = box36573_0_gram15_run0 :=
  box36573_0_gram15_run0_eq

private def box36573_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram15_run0 0 0 0 5 (133914531282735) false).map Grid.toRows)
private def box36573_0_gram15_left : Option (Grid 11) := box36573_0_gram15_leftRows.map Grid.ofRows
private theorem box36573_0_gram15_left_eq : splitChild? row36573Orientation.signs box36573_0_gram15_run0 0 0 0 5 (133914531282735) false = box36573_0_gram15_left := by decide +kernel

private def box36573_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram15_run0 0 0 0 5 (133914531282735) true).map Grid.toRows)
private def box36573_0_gram15_right : Option (Grid 11) := box36573_0_gram15_rightRows.map Grid.ofRows
private theorem box36573_0_gram15_right_eq : splitChild? row36573Orientation.signs box36573_0_gram15_run0 0 0 0 5 (133914531282735) true = box36573_0_gram15_right := by decide +kernel

private def box36573_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram15_left.bind (run row36573Orientation.signs 5 0x70517120605353702150))).map Grid.toRows)
private def box36573_0_gram16_run0 : Option (Grid 11) := box36573_0_gram16_run0Rows.map Grid.ofRows
private theorem box36573_0_gram16_run0_eq : (box36573_0_gram15_left.bind (run row36573Orientation.signs 5 0x70517120605353702150)) = box36573_0_gram16_run0 := by decide +kernel

private theorem box36573_0_gram16_run : box36573_0_gram15_left.bind (run row36573Orientation.signs 5 0x70517120605353702150) = box36573_0_gram16_run0 :=
  box36573_0_gram16_run0_eq

private def box36573_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram16_run0 0 0 3 5 (-129230471022094) false).map Grid.toRows)
private def box36573_0_gram16_left : Option (Grid 11) := box36573_0_gram16_leftRows.map Grid.ofRows
private theorem box36573_0_gram16_left_eq : splitChild? row36573Orientation.signs box36573_0_gram16_run0 0 0 3 5 (-129230471022094) false = box36573_0_gram16_left := by decide +kernel

private def box36573_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram16_run0 0 0 3 5 (-129230471022094) true).map Grid.toRows)
private def box36573_0_gram16_right : Option (Grid 11) := box36573_0_gram16_rightRows.map Grid.ofRows
private theorem box36573_0_gram16_right_eq : splitChild? row36573Orientation.signs box36573_0_gram16_run0 0 0 3 5 (-129230471022094) true = box36573_0_gram16_right := by decide +kernel

private def box36573_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram16_left.bind (run row36573Orientation.signs 1 0x6053))).map Grid.toRows)
private def box36573_0_gram17_run0 : Option (Grid 11) := box36573_0_gram17_run0Rows.map Grid.ofRows
private theorem box36573_0_gram17_run0_eq : (box36573_0_gram16_left.bind (run row36573Orientation.signs 1 0x6053)) = box36573_0_gram17_run0 := by decide +kernel

private theorem box36573_0_gram17_run : box36573_0_gram16_left.bind (run row36573Orientation.signs 1 0x6053) = box36573_0_gram17_run0 :=
  box36573_0_gram17_run0_eq

def box36573_0_gram17 : Tree 11 := .close 1 0x6053
private theorem box36573_0_gram17_checked : box36573_0_gram17.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram17_run (by decide +kernel)

private def box36573_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram16_right.bind (run row36573Orientation.signs 8 0x4081a586a18642853175826580a3a06264813270715065206120a28670638753615360537620))).map Grid.toRows)
private def box36573_0_gram18_run0 : Option (Grid 11) := box36573_0_gram18_run0Rows.map Grid.ofRows
private theorem box36573_0_gram18_run0_eq : (box36573_0_gram16_right.bind (run row36573Orientation.signs 8 0x4081a586a18642853175826580a3a06264813270715065206120a28670638753615360537620)) = box36573_0_gram18_run0 := by decide +kernel

private def box36573_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram18_run0.bind (run row36573Orientation.signs 8 0x4081a586a18642853175826580a3a062648132707150))).map Grid.toRows)
private def box36573_0_gram18_run8 : Option (Grid 11) := box36573_0_gram18_run8Rows.map Grid.ofRows
private theorem box36573_0_gram18_run8_eq : (box36573_0_gram18_run0.bind (run row36573Orientation.signs 8 0x4081a586a18642853175826580a3a062648132707150)) = box36573_0_gram18_run8 := by decide +kernel

private def box36573_0_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram18_run8.bind (run row36573Orientation.signs 3 0x4081a586a186))).map Grid.toRows)
private def box36573_0_gram18_run16 : Option (Grid 11) := box36573_0_gram18_run16Rows.map Grid.ofRows
private theorem box36573_0_gram18_run16_eq : (box36573_0_gram18_run8.bind (run row36573Orientation.signs 3 0x4081a586a186)) = box36573_0_gram18_run16 := by decide +kernel

private theorem box36573_0_gram18_run : box36573_0_gram16_right.bind (run row36573Orientation.signs 19 0x4081a586a18642853175826580a3a06264813270715065206120a28670638753615360537620) = box36573_0_gram18_run16 :=
  run_from_eq row36573Orientation.signs 8 11 0x4081a586a18642853175826580a3a06264813270715065206120a28670638753615360537620 box36573_0_gram18_run0_eq (run_from_eq row36573Orientation.signs 8 3 0x4081a586a18642853175826580a3a062648132707150 box36573_0_gram18_run8_eq (box36573_0_gram18_run16_eq))

private def box36573_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram18_run16 0 0 0 5 (112266027647277) false).map Grid.toRows)
private def box36573_0_gram18_left : Option (Grid 11) := box36573_0_gram18_leftRows.map Grid.ofRows
private theorem box36573_0_gram18_left_eq : splitChild? row36573Orientation.signs box36573_0_gram18_run16 0 0 0 5 (112266027647277) false = box36573_0_gram18_left := by decide +kernel

private def box36573_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram18_run16 0 0 0 5 (112266027647277) true).map Grid.toRows)
private def box36573_0_gram18_right : Option (Grid 11) := box36573_0_gram18_rightRows.map Grid.ofRows
private theorem box36573_0_gram18_right_eq : splitChild? row36573Orientation.signs box36573_0_gram18_run16 0 0 0 5 (112266027647277) true = box36573_0_gram18_right := by decide +kernel

private def box36573_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram18_left.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a231327072507150421042a8a486a28631758075406582546054425170516450325071502150))).map Grid.toRows)
private def box36573_0_gram19_run0 : Option (Grid 11) := box36573_0_gram19_run0Rows.map Grid.ofRows
private theorem box36573_0_gram19_run0_eq : (box36573_0_gram18_left.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a231327072507150421042a8a486a28631758075406582546054425170516450325071502150)) = box36573_0_gram19_run0 := by decide +kernel

private def box36573_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram19_run0.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a231327072507150421042a8a486a286317580754065))).map Grid.toRows)
private def box36573_0_gram19_run8 : Option (Grid 11) := box36573_0_gram19_run8Rows.map Grid.ofRows
private theorem box36573_0_gram19_run8_eq : (box36573_0_gram19_run0.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a231327072507150421042a8a486a286317580754065)) = box36573_0_gram19_run8 := by decide +kernel

private def box36573_0_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram19_run8.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a23132707250))).map Grid.toRows)
private def box36573_0_gram19_run16 : Option (Grid 11) := box36573_0_gram19_run16Rows.map Grid.ofRows
private theorem box36573_0_gram19_run16_eq : (box36573_0_gram19_run8.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a23132707250)) = box36573_0_gram19_run16 := by decide +kernel

private def box36573_0_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram19_run16.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a062))).map Grid.toRows)
private def box36573_0_gram19_run24 : Option (Grid 11) := box36573_0_gram19_run24Rows.map Grid.ofRows
private theorem box36573_0_gram19_run24_eq : (box36573_0_gram19_run16.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a062)) = box36573_0_gram19_run24 := by decide +kernel

private def box36573_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram19_run24.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6))).map Grid.toRows)
private def box36573_0_gram19_run32 : Option (Grid 11) := box36573_0_gram19_run32Rows.map Grid.ofRows
private theorem box36573_0_gram19_run32_eq : (box36573_0_gram19_run24.bind (run row36573Orientation.signs 8 0x90529542904240a1a04190419570421042a892a691a6)) = box36573_0_gram19_run32 := by decide +kernel

private def box36573_0_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram19_run32.bind (run row36573Orientation.signs 3 0x905295429042))).map Grid.toRows)
private def box36573_0_gram19_run40 : Option (Grid 11) := box36573_0_gram19_run40Rows.map Grid.ofRows
private theorem box36573_0_gram19_run40_eq : (box36573_0_gram19_run32.bind (run row36573Orientation.signs 3 0x905295429042)) = box36573_0_gram19_run40 := by decide +kernel

private theorem box36573_0_gram19_run : box36573_0_gram18_left.bind (run row36573Orientation.signs 43 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a231327072507150421042a8a486a28631758075406582546054425170516450325071502150) = box36573_0_gram19_run40 :=
  run_from_eq row36573Orientation.signs 8 35 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a231327072507150421042a8a486a28631758075406582546054425170516450325071502150 box36573_0_gram19_run0_eq (run_from_eq row36573Orientation.signs 8 27 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a231327072507150421042a8a486a286317580754065 box36573_0_gram19_run8_eq (run_from_eq row36573Orientation.signs 8 19 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a23132707250 box36573_0_gram19_run16_eq (run_from_eq row36573Orientation.signs 8 11 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a062 box36573_0_gram19_run24_eq (run_from_eq row36573Orientation.signs 8 3 0x90529542904240a1a04190419570421042a892a691a6 box36573_0_gram19_run32_eq (box36573_0_gram19_run40_eq)))))

def box36573_0_gram19 : Tree 11 := .close 43 0x90529542904240a1a04190419570421042a892a691a6a194a284a084965482549054a462a06240526542a13295719041a231327072507150421042a8a486a28631758075406582546054425170516450325071502150
private theorem box36573_0_gram19_checked : box36573_0_gram19.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram19_run (by decide +kernel)

private def box36573_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram18_right.bind (run row36573Orientation.signs 8 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a380737063a0536053a0626052a1326032425170514051a2316450325021506520))).map Grid.toRows)
private def box36573_0_gram20_run0 : Option (Grid 11) := box36573_0_gram20_run0Rows.map Grid.ofRows
private theorem box36573_0_gram20_run0_eq : (box36573_0_gram18_right.bind (run row36573Orientation.signs 8 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a380737063a0536053a0626052a1326032425170514051a2316450325021506520)) = box36573_0_gram20_run0 := by decide +kernel

private def box36573_0_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram20_run0.bind (run row36573Orientation.signs 8 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a380737063a0536053a0626052a1326032))).map Grid.toRows)
private def box36573_0_gram20_run8 : Option (Grid 11) := box36573_0_gram20_run8Rows.map Grid.ofRows
private theorem box36573_0_gram20_run8_eq : (box36573_0_gram20_run0.bind (run row36573Orientation.signs 8 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a380737063a0536053a0626052a1326032)) = box36573_0_gram20_run8 := by decide +kernel

private def box36573_0_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram20_run8.bind (run row36573Orientation.signs 8 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a3))).map Grid.toRows)
private def box36573_0_gram20_run16 : Option (Grid 11) := box36573_0_gram20_run16Rows.map Grid.ofRows
private theorem box36573_0_gram20_run16_eq : (box36573_0_gram20_run8.bind (run row36573Orientation.signs 8 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a3)) = box36573_0_gram20_run16 := by decide +kernel

private def box36573_0_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram20_run16.bind (run row36573Orientation.signs 8 0xa052a542a041a531a23131a0a4805370327072503120a410))).map Grid.toRows)
private def box36573_0_gram20_run24 : Option (Grid 11) := box36573_0_gram20_run24Rows.map Grid.ofRows
private theorem box36573_0_gram20_run24_eq : (box36573_0_gram20_run16.bind (run row36573Orientation.signs 8 0xa052a542a041a531a23131a0a4805370327072503120a410)) = box36573_0_gram20_run24 := by decide +kernel

private def box36573_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram20_run24.bind (run row36573Orientation.signs 4 0xa052a542a041a531))).map Grid.toRows)
private def box36573_0_gram20_run32 : Option (Grid 11) := box36573_0_gram20_run32Rows.map Grid.ofRows
private theorem box36573_0_gram20_run32_eq : (box36573_0_gram20_run24.bind (run row36573Orientation.signs 4 0xa052a542a041a531)) = box36573_0_gram20_run32 := by decide +kernel

private theorem box36573_0_gram20_run : box36573_0_gram18_right.bind (run row36573Orientation.signs 36 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a380737063a0536053a0626052a1326032425170514051a2316450325021506520) = box36573_0_gram20_run32 :=
  run_from_eq row36573Orientation.signs 8 28 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a380737063a0536053a0626052a1326032425170514051a2316450325021506520 box36573_0_gram20_run0_eq (run_from_eq row36573Orientation.signs 8 20 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a380737063a0536053a0626052a1326032 box36573_0_gram20_run8_eq (run_from_eq row36573Orientation.signs 8 12 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a3 box36573_0_gram20_run16_eq (run_from_eq row36573Orientation.signs 8 4 0xa052a542a041a531a23131a0a4805370327072503120a410 box36573_0_gram20_run24_eq (box36573_0_gram20_run32_eq))))

def box36573_0_gram20 : Tree 11 := .close 36 0xa052a542a041a531a23131a0a4805370327072503120a410421042a840a8a48680758265825421a380737063a0536053a0626052a1326032425170514051a2316450325021506520
private theorem box36573_0_gram20_checked : box36573_0_gram20.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box36573_0_gram20_run (by decide +kernel)

def box36573_0_gram18 : Tree 11 := .split 19 0x4081a586a18642853175826580a3a06264813270715065206120a28670638753615360537620 0 5 (112266027647277) box36573_0_gram19 box36573_0_gram20
private theorem box36573_0_gram18_checked : box36573_0_gram18.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box36573_0_gram18_run box36573_0_gram18_left_eq box36573_0_gram18_right_eq box36573_0_gram19_checked box36573_0_gram20_checked

def box36573_0_gram16 : Tree 11 := .split 5 0x70517120605353702150 3 5 (-129230471022094) box36573_0_gram17 box36573_0_gram18
private theorem box36573_0_gram16_checked : box36573_0_gram16.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box36573_0_gram16_run box36573_0_gram16_left_eq box36573_0_gram16_right_eq box36573_0_gram17_checked box36573_0_gram18_checked

private def box36573_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram15_right.bind (run row36573Orientation.signs 1 0x5130))).map Grid.toRows)
private def box36573_0_gram21_run0 : Option (Grid 11) := box36573_0_gram21_run0Rows.map Grid.ofRows
private theorem box36573_0_gram21_run0_eq : (box36573_0_gram15_right.bind (run row36573Orientation.signs 1 0x5130)) = box36573_0_gram21_run0 := by decide +kernel

private theorem box36573_0_gram21_run : box36573_0_gram15_right.bind (run row36573Orientation.signs 1 0x5130) = box36573_0_gram21_run0 :=
  box36573_0_gram21_run0_eq

def box36573_0_gram21 : Tree 11 := .close 1 0x5130
private theorem box36573_0_gram21_checked : box36573_0_gram21.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box36573_0_gram21_run (by decide +kernel)

def box36573_0_gram15 : Tree 11 := .split 2 0x60524051 0 5 (133914531282735) box36573_0_gram16 box36573_0_gram21
private theorem box36573_0_gram15_checked : box36573_0_gram15.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box36573_0_gram15_run box36573_0_gram15_left_eq box36573_0_gram15_right_eq box36573_0_gram16_checked box36573_0_gram21_checked

def box36573_0_gram1 : Tree 11 := .split 0 0x0 0 5 (90617524011820) box36573_0_gram2 box36573_0_gram15
private theorem box36573_0_gram1_checked : box36573_0_gram1.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box36573_0_gram1_run box36573_0_gram1_left_eq box36573_0_gram1_right_eq box36573_0_gram2_checked box36573_0_gram15_checked

private def box36573_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram0_right.bind (run row36573Orientation.signs 8 0x8265658274834385a783a5838753a453))).map Grid.toRows)
private def box36573_0_gram22_run0 : Option (Grid 11) := box36573_0_gram22_run0Rows.map Grid.ofRows
private theorem box36573_0_gram22_run0_eq : (box36573_0_gram0_right.bind (run row36573Orientation.signs 8 0x8265658274834385a783a5838753a453)) = box36573_0_gram22_run0 := by decide +kernel

private theorem box36573_0_gram22_run : box36573_0_gram0_right.bind (run row36573Orientation.signs 8 0x8265658274834385a783a5838753a453) = box36573_0_gram22_run0 :=
  box36573_0_gram22_run0_eq

private def box36573_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram22_run0 0 0 0 5 (99335554233169) false).map Grid.toRows)
private def box36573_0_gram22_left : Option (Grid 11) := box36573_0_gram22_leftRows.map Grid.ofRows
private theorem box36573_0_gram22_left_eq : splitChild? row36573Orientation.signs box36573_0_gram22_run0 0 0 0 5 (99335554233169) false = box36573_0_gram22_left := by decide +kernel

private def box36573_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram22_run0 0 0 0 5 (99335554233169) true).map Grid.toRows)
private def box36573_0_gram22_right : Option (Grid 11) := box36573_0_gram22_rightRows.map Grid.ofRows
private theorem box36573_0_gram22_right_eq : splitChild? row36573Orientation.signs box36573_0_gram22_run0 0 0 0 5 (99335554233169) true = box36573_0_gram22_right := by decide +kernel

private def box36573_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram22_left.bind (run row36573Orientation.signs 4 0x9041712040512150))).map Grid.toRows)
private def box36573_0_gram23_run0 : Option (Grid 11) := box36573_0_gram23_run0Rows.map Grid.ofRows
private theorem box36573_0_gram23_run0_eq : (box36573_0_gram22_left.bind (run row36573Orientation.signs 4 0x9041712040512150)) = box36573_0_gram23_run0 := by decide +kernel

private theorem box36573_0_gram23_run : box36573_0_gram22_left.bind (run row36573Orientation.signs 4 0x9041712040512150) = box36573_0_gram23_run0 :=
  box36573_0_gram23_run0_eq

private def box36573_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram23_run0 0 0 3 5 (-43811726480439) false).map Grid.toRows)
private def box36573_0_gram23_left : Option (Grid 11) := box36573_0_gram23_leftRows.map Grid.ofRows
private theorem box36573_0_gram23_left_eq : splitChild? row36573Orientation.signs box36573_0_gram23_run0 0 0 3 5 (-43811726480439) false = box36573_0_gram23_left := by decide +kernel

private def box36573_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram23_run0 0 0 3 5 (-43811726480439) true).map Grid.toRows)
private def box36573_0_gram23_right : Option (Grid 11) := box36573_0_gram23_rightRows.map Grid.ofRows
private theorem box36573_0_gram23_right_eq : splitChild? row36573Orientation.signs box36573_0_gram23_run0 0 0 3 5 (-43811726480439) true = box36573_0_gram23_right := by decide +kernel

private def box36573_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram23_left.bind (run row36573Orientation.signs 2 0x40818075))).map Grid.toRows)
private def box36573_0_gram24_run0 : Option (Grid 11) := box36573_0_gram24_run0Rows.map Grid.ofRows
private theorem box36573_0_gram24_run0_eq : (box36573_0_gram23_left.bind (run row36573Orientation.signs 2 0x40818075)) = box36573_0_gram24_run0 := by decide +kernel

private theorem box36573_0_gram24_run : box36573_0_gram23_left.bind (run row36573Orientation.signs 2 0x40818075) = box36573_0_gram24_run0 :=
  box36573_0_gram24_run0_eq

private def box36573_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram24_run0 0 0 0 5 (51679531851580) false).map Grid.toRows)
private def box36573_0_gram24_left : Option (Grid 11) := box36573_0_gram24_leftRows.map Grid.ofRows
private theorem box36573_0_gram24_left_eq : splitChild? row36573Orientation.signs box36573_0_gram24_run0 0 0 0 5 (51679531851580) false = box36573_0_gram24_left := by decide +kernel

private def box36573_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram24_run0 0 0 0 5 (51679531851580) true).map Grid.toRows)
private def box36573_0_gram24_right : Option (Grid 11) := box36573_0_gram24_rightRows.map Grid.ofRows
private theorem box36573_0_gram24_right_eq : splitChild? row36573Orientation.signs box36573_0_gram24_run0 0 0 0 5 (51679531851580) true = box36573_0_gram24_right := by decide +kernel

private def box36573_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram24_left.bind (run row36573Orientation.signs 3 0x504340514350))).map Grid.toRows)
private def box36573_0_gram25_run0 : Option (Grid 11) := box36573_0_gram25_run0Rows.map Grid.ofRows
private theorem box36573_0_gram25_run0_eq : (box36573_0_gram24_left.bind (run row36573Orientation.signs 3 0x504340514350)) = box36573_0_gram25_run0 := by decide +kernel

private theorem box36573_0_gram25_run : box36573_0_gram24_left.bind (run row36573Orientation.signs 3 0x504340514350) = box36573_0_gram25_run0 :=
  box36573_0_gram25_run0_eq

def box36573_0_gram25 : Tree 11 := .close 3 0x504340514350
private theorem box36573_0_gram25_checked : box36573_0_gram25.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram25_run (by decide +kernel)

private def box36573_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram24_right.bind (run row36573Orientation.signs 6 0x803131203270705174502150))).map Grid.toRows)
private def box36573_0_gram26_run0 : Option (Grid 11) := box36573_0_gram26_run0Rows.map Grid.ofRows
private theorem box36573_0_gram26_run0_eq : (box36573_0_gram24_right.bind (run row36573Orientation.signs 6 0x803131203270705174502150)) = box36573_0_gram26_run0 := by decide +kernel

private theorem box36573_0_gram26_run : box36573_0_gram24_right.bind (run row36573Orientation.signs 6 0x803131203270705174502150) = box36573_0_gram26_run0 :=
  box36573_0_gram26_run0_eq

private def box36573_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram26_run0 0 0 3 5 (-68951038566424) false).map Grid.toRows)
private def box36573_0_gram26_left : Option (Grid 11) := box36573_0_gram26_leftRows.map Grid.ofRows
private theorem box36573_0_gram26_left_eq : splitChild? row36573Orientation.signs box36573_0_gram26_run0 0 0 3 5 (-68951038566424) false = box36573_0_gram26_left := by decide +kernel

private def box36573_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram26_run0 0 0 3 5 (-68951038566424) true).map Grid.toRows)
private def box36573_0_gram26_right : Option (Grid 11) := box36573_0_gram26_rightRows.map Grid.ofRows
private theorem box36573_0_gram26_right_eq : splitChild? row36573Orientation.signs box36573_0_gram26_run0 0 0 3 5 (-68951038566424) true = box36573_0_gram26_right := by decide +kernel

private def box36573_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram26_left.bind (run row36573Orientation.signs 8 0x97529542729095709270427042a892a6a28692758254905496a370834083a47280319570937043708270427031707450a7858075905474837083408387538053))).map Grid.toRows)
private def box36573_0_gram27_run0 : Option (Grid 11) := box36573_0_gram27_run0Rows.map Grid.ofRows
private theorem box36573_0_gram27_run0_eq : (box36573_0_gram26_left.bind (run row36573Orientation.signs 8 0x97529542729095709270427042a892a6a28692758254905496a370834083a47280319570937043708270427031707450a7858075905474837083408387538053)) = box36573_0_gram27_run0 := by decide +kernel

private def box36573_0_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram27_run0.bind (run row36573Orientation.signs 8 0x97529542729095709270427042a892a6a28692758254905496a370834083a47280319570937043708270427031707450))).map Grid.toRows)
private def box36573_0_gram27_run8 : Option (Grid 11) := box36573_0_gram27_run8Rows.map Grid.ofRows
private theorem box36573_0_gram27_run8_eq : (box36573_0_gram27_run0.bind (run row36573Orientation.signs 8 0x97529542729095709270427042a892a6a28692758254905496a370834083a47280319570937043708270427031707450)) = box36573_0_gram27_run8 := by decide +kernel

private def box36573_0_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram27_run8.bind (run row36573Orientation.signs 8 0x97529542729095709270427042a892a6a28692758254905496a370834083a472))).map Grid.toRows)
private def box36573_0_gram27_run16 : Option (Grid 11) := box36573_0_gram27_run16Rows.map Grid.ofRows
private theorem box36573_0_gram27_run16_eq : (box36573_0_gram27_run8.bind (run row36573Orientation.signs 8 0x97529542729095709270427042a892a6a28692758254905496a370834083a472)) = box36573_0_gram27_run16 := by decide +kernel

private def box36573_0_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram27_run16.bind (run row36573Orientation.signs 8 0x97529542729095709270427042a892a6))).map Grid.toRows)
private def box36573_0_gram27_run24 : Option (Grid 11) := box36573_0_gram27_run24Rows.map Grid.ofRows
private theorem box36573_0_gram27_run24_eq : (box36573_0_gram27_run16.bind (run row36573Orientation.signs 8 0x97529542729095709270427042a892a6)) = box36573_0_gram27_run24 := by decide +kernel

private theorem box36573_0_gram27_run : box36573_0_gram26_left.bind (run row36573Orientation.signs 32 0x97529542729095709270427042a892a6a28692758254905496a370834083a47280319570937043708270427031707450a7858075905474837083408387538053) = box36573_0_gram27_run24 :=
  run_from_eq row36573Orientation.signs 8 24 0x97529542729095709270427042a892a6a28692758254905496a370834083a47280319570937043708270427031707450a7858075905474837083408387538053 box36573_0_gram27_run0_eq (run_from_eq row36573Orientation.signs 8 16 0x97529542729095709270427042a892a6a28692758254905496a370834083a47280319570937043708270427031707450 box36573_0_gram27_run8_eq (run_from_eq row36573Orientation.signs 8 8 0x97529542729095709270427042a892a6a28692758254905496a370834083a472 box36573_0_gram27_run16_eq (box36573_0_gram27_run24_eq)))

def box36573_0_gram27 : Tree 11 := .close 32 0x97529542729095709270427042a892a6a28692758254905496a370834083a47280319570937043708270427031707450a7858075905474837083408387538053
private theorem box36573_0_gram27_checked : box36573_0_gram27.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram27_run (by decide +kernel)

private def box36573_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram26_right.bind (run row36573Orientation.signs 5 0x43505430438543754053))).map Grid.toRows)
private def box36573_0_gram28_run0 : Option (Grid 11) := box36573_0_gram28_run0Rows.map Grid.ofRows
private theorem box36573_0_gram28_run0_eq : (box36573_0_gram26_right.bind (run row36573Orientation.signs 5 0x43505430438543754053)) = box36573_0_gram28_run0 := by decide +kernel

private theorem box36573_0_gram28_run : box36573_0_gram26_right.bind (run row36573Orientation.signs 5 0x43505430438543754053) = box36573_0_gram28_run0 :=
  box36573_0_gram28_run0_eq

def box36573_0_gram28 : Tree 11 := .close 5 0x43505430438543754053
private theorem box36573_0_gram28_checked : box36573_0_gram28.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box36573_0_gram28_run (by decide +kernel)

def box36573_0_gram26 : Tree 11 := .split 6 0x803131203270705174502150 3 5 (-68951038566424) box36573_0_gram27 box36573_0_gram28
private theorem box36573_0_gram26_checked : box36573_0_gram26.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box36573_0_gram26_run box36573_0_gram26_left_eq box36573_0_gram26_right_eq box36573_0_gram27_checked box36573_0_gram28_checked

def box36573_0_gram24 : Tree 11 := .split 2 0x40818075 0 5 (51679531851580) box36573_0_gram25 box36573_0_gram26
private theorem box36573_0_gram24_checked : box36573_0_gram24.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box36573_0_gram24_run box36573_0_gram24_left_eq box36573_0_gram24_right_eq box36573_0_gram25_checked box36573_0_gram26_checked

private def box36573_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram23_right.bind (run row36573Orientation.signs 2 0x40534350))).map Grid.toRows)
private def box36573_0_gram29_run0 : Option (Grid 11) := box36573_0_gram29_run0Rows.map Grid.ofRows
private theorem box36573_0_gram29_run0_eq : (box36573_0_gram23_right.bind (run row36573Orientation.signs 2 0x40534350)) = box36573_0_gram29_run0 := by decide +kernel

private theorem box36573_0_gram29_run : box36573_0_gram23_right.bind (run row36573Orientation.signs 2 0x40534350) = box36573_0_gram29_run0 :=
  box36573_0_gram29_run0_eq

def box36573_0_gram29 : Tree 11 := .close 2 0x40534350
private theorem box36573_0_gram29_checked : box36573_0_gram29.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box36573_0_gram29_run (by decide +kernel)

def box36573_0_gram23 : Tree 11 := .split 4 0x9041712040512150 3 5 (-43811726480439) box36573_0_gram24 box36573_0_gram29
private theorem box36573_0_gram23_checked : box36573_0_gram23.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box36573_0_gram23_run box36573_0_gram23_left_eq box36573_0_gram23_right_eq box36573_0_gram24_checked box36573_0_gram29_checked

private def box36573_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram22_right.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180a47042a8a286a084825450814081a4704270805480a3a083a063605280514051))).map Grid.toRows)
private def box36573_0_gram30_run0 : Option (Grid 11) := box36573_0_gram30_run0Rows.map Grid.ofRows
private theorem box36573_0_gram30_run0_eq : (box36573_0_gram22_right.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180a47042a8a286a084825450814081a4704270805480a3a083a063605280514051)) = box36573_0_gram30_run0 := by decide +kernel

private def box36573_0_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run0.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180a47042a8a286a084825450814081a470))).map Grid.toRows)
private def box36573_0_gram30_run8 : Option (Grid 11) := box36573_0_gram30_run8Rows.map Grid.ofRows
private theorem box36573_0_gram30_run8_eq : (box36573_0_gram30_run0.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180a47042a8a286a084825450814081a470)) = box36573_0_gram30_run8 := by decide +kernel

private def box36573_0_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run8.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180))).map Grid.toRows)
private def box36573_0_gram30_run16 : Option (Grid 11) := box36573_0_gram30_run16Rows.map Grid.ofRows
private theorem box36573_0_gram30_run16_eq : (box36573_0_gram30_run8.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180)) = box36573_0_gram30_run16 := by decide +kernel

private def box36573_0_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run16.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8))).map Grid.toRows)
private def box36573_0_gram30_run24 : Option (Grid 11) := box36573_0_gram30_run24Rows.map Grid.ofRows
private theorem box36573_0_gram30_run24_eq : (box36573_0_gram30_run16.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8)) = box36573_0_gram30_run24 := by decide +kernel

private def box36573_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run24.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041))).map Grid.toRows)
private def box36573_0_gram30_run32 : Option (Grid 11) := box36573_0_gram30_run32Rows.map Grid.ofRows
private theorem box36573_0_gram30_run32_eq : (box36573_0_gram30_run24.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041)) = box36573_0_gram30_run32 := by decide +kernel

private def box36573_0_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run32.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a0848254))).map Grid.toRows)
private def box36573_0_gram30_run40 : Option (Grid 11) := box36573_0_gram30_run40Rows.map Grid.ofRows
private theorem box36573_0_gram30_run40_eq : (box36573_0_gram30_run32.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a0848254)) = box36573_0_gram30_run40 := by decide +kernel

private def box36573_0_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run40.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a062))).map Grid.toRows)
private def box36573_0_gram30_run48 : Option (Grid 11) := box36573_0_gram30_run48Rows.map Grid.ofRows
private theorem box36573_0_gram30_run48_eq : (box36573_0_gram30_run40.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a062)) = box36573_0_gram30_run48 := by decide +kernel

private def box36573_0_gram30_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run48.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a8))).map Grid.toRows)
private def box36573_0_gram30_run56 : Option (Grid 11) := box36573_0_gram30_run56Rows.map Grid.ofRows
private theorem box36573_0_gram30_run56_eq : (box36573_0_gram30_run48.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a8)) = box36573_0_gram30_run56 := by decide +kernel

private def box36573_0_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run56.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083))).map Grid.toRows)
private def box36573_0_gram30_run64 : Option (Grid 11) := box36573_0_gram30_run64Rows.map Grid.ofRows
private theorem box36573_0_gram30_run64_eq : (box36573_0_gram30_run56.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083)) = box36573_0_gram30_run64 := by decide +kernel

private def box36573_0_gram30_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run64.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a270))).map Grid.toRows)
private def box36573_0_gram30_run72 : Option (Grid 11) := box36573_0_gram30_run72Rows.map Grid.ofRows
private theorem box36573_0_gram30_run72_eq : (box36573_0_gram30_run64.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a270)) = box36573_0_gram30_run72 := by decide +kernel

private def box36573_0_gram30_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run72.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a08490548054))).map Grid.toRows)
private def box36573_0_gram30_run80 : Option (Grid 11) := box36573_0_gram30_run80Rows.map Grid.ofRows
private theorem box36573_0_gram30_run80_eq : (box36573_0_gram30_run72.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a08490548054)) = box36573_0_gram30_run80 := by decide +kernel

private def box36573_0_gram30_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run80.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041))).map Grid.toRows)
private def box36573_0_gram30_run88 : Option (Grid 11) := box36573_0_gram30_run88Rows.map Grid.ofRows
private theorem box36573_0_gram30_run88_eq : (box36573_0_gram30_run80.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041)) = box36573_0_gram30_run88 := by decide +kernel

private def box36573_0_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run88.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184))).map Grid.toRows)
private def box36573_0_gram30_run96 : Option (Grid 11) := box36573_0_gram30_run96Rows.map Grid.ofRows
private theorem box36573_0_gram30_run96_eq : (box36573_0_gram30_run88.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184)) = box36573_0_gram30_run96 := by decide +kernel

private def box36573_0_gram30_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run96.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0))).map Grid.toRows)
private def box36573_0_gram30_run104 : Option (Grid 11) := box36573_0_gram30_run104Rows.map Grid.ofRows
private theorem box36573_0_gram30_run104_eq : (box36573_0_gram30_run96.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0)) = box36573_0_gram30_run104 := by decide +kernel

private def box36573_0_gram30_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run104.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a084825490548054))).map Grid.toRows)
private def box36573_0_gram30_run112 : Option (Grid 11) := box36573_0_gram30_run112Rows.map Grid.ofRows
private theorem box36573_0_gram30_run112_eq : (box36573_0_gram30_run104.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a084825490548054)) = box36573_0_gram30_run112 := by decide +kernel

private def box36573_0_gram30_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run112.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790))).map Grid.toRows)
private def box36573_0_gram30_run120 : Option (Grid 11) := box36573_0_gram30_run120Rows.map Grid.ofRows
private theorem box36573_0_gram30_run120_eq : (box36573_0_gram30_run112.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790)) = box36573_0_gram30_run120 := by decide +kernel

private def box36573_0_gram30_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run120.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a37483))).map Grid.toRows)
private def box36573_0_gram30_run128 : Option (Grid 11) := box36573_0_gram30_run128Rows.map Grid.ofRows
private theorem box36573_0_gram30_run128_eq : (box36573_0_gram30_run120.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a37483)) = box36573_0_gram30_run128 := by decide +kernel

private def box36573_0_gram30_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run128.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a47021506520))).map Grid.toRows)
private def box36573_0_gram30_run136 : Option (Grid 11) := box36573_0_gram30_run136Rows.map Grid.ofRows
private theorem box36573_0_gram30_run136_eq : (box36573_0_gram30_run128.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a47021506520)) = box36573_0_gram30_run136 := by decide +kernel

private def box36573_0_gram30_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run136.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a0724052))).map Grid.toRows)
private def box36573_0_gram30_run144 : Option (Grid 11) := box36573_0_gram30_run144Rows.map Grid.ofRows
private theorem box36573_0_gram30_run144_eq : (box36573_0_gram30_run136.bind (run row36573Orientation.signs 8 0x42a88265a08482549054805480a3748360838753a0724052)) = box36573_0_gram30_run144 := by decide +kernel

private def box36573_0_gram30_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_run144.bind (run row36573Orientation.signs 4 0x42a88265a0848254))).map Grid.toRows)
private def box36573_0_gram30_run152 : Option (Grid 11) := box36573_0_gram30_run152Rows.map Grid.ofRows
private theorem box36573_0_gram30_run152_eq : (box36573_0_gram30_run144.bind (run row36573Orientation.signs 4 0x42a88265a0848254)) = box36573_0_gram30_run152 := by decide +kernel

private theorem box36573_0_gram30_run : box36573_0_gram22_right.bind (run row36573Orientation.signs 156 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180a47042a8a286a084825450814081a4704270805480a3a083a063605280514051) = box36573_0_gram30_run152 :=
  run_from_eq row36573Orientation.signs 8 148 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180a47042a8a286a084825450814081a4704270805480a3a083a063605280514051 box36573_0_gram30_run0_eq (run_from_eq row36573Orientation.signs 8 140 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180a47042a8a286a084825450814081a470 box36573_0_gram30_run8_eq (run_from_eq row36573Orientation.signs 8 132 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180 box36573_0_gram30_run16_eq (run_from_eq row36573Orientation.signs 8 124 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8 box36573_0_gram30_run24_eq (run_from_eq row36573Orientation.signs 8 116 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041 box36573_0_gram30_run32_eq (run_from_eq row36573Orientation.signs 8 108 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a0848254 box36573_0_gram30_run40_eq (run_from_eq row36573Orientation.signs 8 100 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a062 box36573_0_gram30_run48_eq (run_from_eq row36573Orientation.signs 8 92 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a8 box36573_0_gram30_run56_eq (run_from_eq row36573Orientation.signs 8 84 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083 box36573_0_gram30_run64_eq (run_from_eq row36573Orientation.signs 8 76 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a270 box36573_0_gram30_run72_eq (run_from_eq row36573Orientation.signs 8 68 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a08490548054 box36573_0_gram30_run80_eq (run_from_eq row36573Orientation.signs 8 60 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041 box36573_0_gram30_run88_eq (run_from_eq row36573Orientation.signs 8 52 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184 box36573_0_gram30_run96_eq (run_from_eq row36573Orientation.signs 8 44 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0 box36573_0_gram30_run104_eq (run_from_eq row36573Orientation.signs 8 36 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a084825490548054 box36573_0_gram30_run112_eq (run_from_eq row36573Orientation.signs 8 28 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790 box36573_0_gram30_run120_eq (run_from_eq row36573Orientation.signs 8 20 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a37483 box36573_0_gram30_run128_eq (run_from_eq row36573Orientation.signs 8 12 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a47021506520 box36573_0_gram30_run136_eq (run_from_eq row36573Orientation.signs 8 4 0x42a88265a08482549054805480a3748360838753a0724052 box36573_0_gram30_run144_eq (box36573_0_gram30_run152_eq)))))))))))))))))))

private def box36573_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram30_run152 0 0 3 5 (-50477555842792) false).map Grid.toRows)
private def box36573_0_gram30_left : Option (Grid 11) := box36573_0_gram30_leftRows.map Grid.ofRows
private theorem box36573_0_gram30_left_eq : splitChild? row36573Orientation.signs box36573_0_gram30_run152 0 0 3 5 (-50477555842792) false = box36573_0_gram30_left := by decide +kernel

private def box36573_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36573Orientation.signs box36573_0_gram30_run152 0 0 3 5 (-50477555842792) true).map Grid.toRows)
private def box36573_0_gram30_right : Option (Grid 11) := box36573_0_gram30_rightRows.map Grid.ofRows
private theorem box36573_0_gram30_right_eq : splitChild? row36573Orientation.signs box36573_0_gram30_run152 0 0 3 5 (-50477555842792) true = box36573_0_gram30_right := by decide +kernel

private def box36573_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_left.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a621858265a194a184a0849054805480a370a374838753a0724052a790a470a2706520))).map Grid.toRows)
private def box36573_0_gram31_run0 : Option (Grid 11) := box36573_0_gram31_run0Rows.map Grid.ofRows
private theorem box36573_0_gram31_run0_eq : (box36573_0_gram30_left.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a621858265a194a184a0849054805480a370a374838753a0724052a790a470a2706520)) = box36573_0_gram31_run0 := by decide +kernel

private def box36573_0_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run0.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a621858265a194a184a0849054805480a370a3))).map Grid.toRows)
private def box36573_0_gram31_run8 : Option (Grid 11) := box36573_0_gram31_run8Rows.map Grid.ofRows
private theorem box36573_0_gram31_run8_eq : (box36573_0_gram31_run0.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a621858265a194a184a0849054805480a370a3)) = box36573_0_gram31_run8 := by decide +kernel

private def box36573_0_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run8.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a62185))).map Grid.toRows)
private def box36573_0_gram31_run16 : Option (Grid 11) := box36573_0_gram31_run16Rows.map Grid.ofRows
private theorem box36573_0_gram31_run16_eq : (box36573_0_gram31_run8.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a62185)) = box36573_0_gram31_run16 := by decide +kernel

private def box36573_0_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run16.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a0725041))).map Grid.toRows)
private def box36573_0_gram31_run24 : Option (Grid 11) := box36573_0_gram31_run24Rows.map Grid.ofRows
private theorem box36573_0_gram31_run24_eq : (box36573_0_gram31_run16.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a0725041)) = box36573_0_gram31_run24 := by decide +kernel

private def box36573_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run24.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a084))).map Grid.toRows)
private def box36573_0_gram31_run32 : Option (Grid 11) := box36573_0_gram31_run32Rows.map Grid.ofRows
private theorem box36573_0_gram31_run32_eq : (box36573_0_gram31_run24.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a084)) = box36573_0_gram31_run32 := by decide +kernel

private def box36573_0_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run32.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470))).map Grid.toRows)
private def box36573_0_gram31_run40 : Option (Grid 11) := box36573_0_gram31_run40Rows.map Grid.ofRows
private theorem box36573_0_gram31_run40_eq : (box36573_0_gram31_run32.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470)) = box36573_0_gram31_run40 := by decide +kernel

private def box36573_0_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run40.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a3))).map Grid.toRows)
private def box36573_0_gram31_run48 : Option (Grid 11) := box36573_0_gram31_run48Rows.map Grid.ofRows
private theorem box36573_0_gram31_run48_eq : (box36573_0_gram31_run40.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a3)) = box36573_0_gram31_run48 := by decide +kernel

private def box36573_0_gram31_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run48.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a8))).map Grid.toRows)
private def box36573_0_gram31_run56 : Option (Grid 11) := box36573_0_gram31_run56Rows.map Grid.ofRows
private theorem box36573_0_gram31_run56_eq : (box36573_0_gram31_run48.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a8)) = box36573_0_gram31_run56 := by decide +kernel

private def box36573_0_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run56.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492))).map Grid.toRows)
private def box36573_0_gram31_run64 : Option (Grid 11) := box36573_0_gram31_run64Rows.map Grid.ofRows
private theorem box36573_0_gram31_run64_eq : (box36573_0_gram31_run56.bind (run row36573Orientation.signs 8 0x209792a6725496a392a390a370a390637492)) = box36573_0_gram31_run64 := by decide +kernel

private def box36573_0_gram31_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram31_run64.bind (run row36573Orientation.signs 1 0x2097))).map Grid.toRows)
private def box36573_0_gram31_run72 : Option (Grid 11) := box36573_0_gram31_run72Rows.map Grid.ofRows
private theorem box36573_0_gram31_run72_eq : (box36573_0_gram31_run64.bind (run row36573Orientation.signs 1 0x2097)) = box36573_0_gram31_run72 := by decide +kernel

private theorem box36573_0_gram31_run : box36573_0_gram30_left.bind (run row36573Orientation.signs 73 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a621858265a194a184a0849054805480a370a374838753a0724052a790a470a2706520) = box36573_0_gram31_run72 :=
  run_from_eq row36573Orientation.signs 8 65 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a621858265a194a184a0849054805480a370a374838753a0724052a790a470a2706520 box36573_0_gram31_run0_eq (run_from_eq row36573Orientation.signs 8 57 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a621858265a194a184a0849054805480a370a3 box36573_0_gram31_run8_eq (run_from_eq row36573Orientation.signs 8 49 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a62185 box36573_0_gram31_run16_eq (run_from_eq row36573Orientation.signs 8 41 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a0725041 box36573_0_gram31_run24_eq (run_from_eq row36573Orientation.signs 8 33 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a084 box36573_0_gram31_run32_eq (run_from_eq row36573Orientation.signs 8 25 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470 box36573_0_gram31_run40_eq (run_from_eq row36573Orientation.signs 8 17 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a3 box36573_0_gram31_run48_eq (run_from_eq row36573Orientation.signs 8 9 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a8 box36573_0_gram31_run56_eq (run_from_eq row36573Orientation.signs 8 1 0x209792a6725496a392a390a370a390637492 box36573_0_gram31_run64_eq (box36573_0_gram31_run72_eq)))))))))

def box36573_0_gram31 : Tree 11 := .close 73 0x209792a6725496a392a390a370a390637492a07293a092a0a7909370a270421042a832a792a632a6a08482549054805421a380a370a3a153a072405231a0a790a470a2702150421042a893a7a194a184a0848254905496a321a380a370a3a072504131a0a790a47093704270215032a621858265a194a184a0849054805480a370a374838753a0724052a790a470a2706520
private theorem box36573_0_gram31_checked : box36573_0_gram31.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box36573_0_gram31_run (by decide +kernel)

private def box36573_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram30_right.bind (run row36573Orientation.signs 8 0x321032a72186a7857285618531858265a583658387536120))).map Grid.toRows)
private def box36573_0_gram32_run0 : Option (Grid 11) := box36573_0_gram32_run0Rows.map Grid.ofRows
private theorem box36573_0_gram32_run0_eq : (box36573_0_gram30_right.bind (run row36573Orientation.signs 8 0x321032a72186a7857285618531858265a583658387536120)) = box36573_0_gram32_run0 := by decide +kernel

private def box36573_0_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36573_0_gram32_run0.bind (run row36573Orientation.signs 4 0x321032a72186a785))).map Grid.toRows)
private def box36573_0_gram32_run8 : Option (Grid 11) := box36573_0_gram32_run8Rows.map Grid.ofRows
private theorem box36573_0_gram32_run8_eq : (box36573_0_gram32_run0.bind (run row36573Orientation.signs 4 0x321032a72186a785)) = box36573_0_gram32_run8 := by decide +kernel

private theorem box36573_0_gram32_run : box36573_0_gram30_right.bind (run row36573Orientation.signs 12 0x321032a72186a7857285618531858265a583658387536120) = box36573_0_gram32_run8 :=
  run_from_eq row36573Orientation.signs 8 4 0x321032a72186a7857285618531858265a583658387536120 box36573_0_gram32_run0_eq (box36573_0_gram32_run8_eq)

def box36573_0_gram32 : Tree 11 := .close 12 0x321032a72186a7857285618531858265a583658387536120
private theorem box36573_0_gram32_checked : box36573_0_gram32.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box36573_0_gram32_run (by decide +kernel)

def box36573_0_gram30 : Tree 11 := .split 156 0x42a88265a08482549054805480a3748360838753a072405253814251504131a0a790a4702150652042a8a184a08482549054805480a3748360838753a07240525381504131a0a790a47042a88265a184a08482549054805480a374838753a06240525381425131a0a790a470a2702150652042a88265a184a0848254905480a36083a06242515041a790a470a27021506520a0849054805480a36083a06240525041a790a470a27042a88265a08482549054805480a36083a06240525041a790a470a270652042a88265a08482549054805480a36083a06240525041a790a470652042a8a08482549054805480a36083a062405290415041a79090548054608340529041504142a8a2868265a08482548054658240523180a47042a8a286a084825450814081a4704270805480a3a083a063605280514051 3 5 (-50477555842792) box36573_0_gram31 box36573_0_gram32
private theorem box36573_0_gram30_checked : box36573_0_gram30.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box36573_0_gram30_run box36573_0_gram30_left_eq box36573_0_gram30_right_eq box36573_0_gram31_checked box36573_0_gram32_checked

def box36573_0_gram22 : Tree 11 := .split 8 0x8265658274834385a783a5838753a453 0 5 (99335554233169) box36573_0_gram23 box36573_0_gram30
private theorem box36573_0_gram22_checked : box36573_0_gram22.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box36573_0_gram22_run box36573_0_gram22_left_eq box36573_0_gram22_right_eq box36573_0_gram23_checked box36573_0_gram30_checked

def box36573_0_gram0 : Tree 11 := .split 7 0x64a893a7a184915496a350724251 3 5 (-94090350652408) box36573_0_gram1 box36573_0_gram22
private theorem box36573_0_gram0_checked : box36573_0_gram0.checkToFrom row36573Orientation.signs (fun _ => false) box36573_0_start = true :=
  Tree.checkToFrom_split_eq box36573_0_gram0_run box36573_0_gram0_left_eq box36573_0_gram0_right_eq box36573_0_gram1_checked box36573_0_gram22_checked

def box36573_0 : CoherenceTree 11 := .box box36573_0_gram0

theorem box36573_0_checked : box36573_0.withAngles row36573Pattern row36573Orientation.signs row36573Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36573Pattern) (s := row36573Orientation.signs) (cuts := row36573Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box36573_0_gram0)
    box36573_0_start_eq box36573_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
