module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram284_left.bind (run row12112Orientation.signs 4 0x8652653260322130))).map Grid.toRows)
private def box12112_17_gram285_run0 : Option (Grid 12) := box12112_17_gram285_run0Rows.map Grid.ofRows
private theorem box12112_17_gram285_run0_eq : (box12112_17_gram284_left.bind (run row12112Orientation.signs 4 0x8652653260322130)) = box12112_17_gram285_run0 := by decide +kernel

private theorem box12112_17_gram285_run : box12112_17_gram284_left.bind (run row12112Orientation.signs 4 0x8652653260322130) = box12112_17_gram285_run0 :=
  box12112_17_gram285_run0_eq

private def box12112_17_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram285_run0 0 0 3 6 (-55197468148198) false).map Grid.toRows)
private def box12112_17_gram285_left : Option (Grid 12) := box12112_17_gram285_leftRows.map Grid.ofRows
private theorem box12112_17_gram285_left_eq : splitChild? row12112Orientation.signs box12112_17_gram285_run0 0 0 3 6 (-55197468148198) false = box12112_17_gram285_left := by decide +kernel

private def box12112_17_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram285_run0 0 0 3 6 (-55197468148198) true).map Grid.toRows)
private def box12112_17_gram285_right : Option (Grid 12) := box12112_17_gram285_rightRows.map Grid.ofRows
private theorem box12112_17_gram285_right_eq : splitChild? row12112Orientation.signs box12112_17_gram285_run0 0 0 3 6 (-55197468148198) true = box12112_17_gram285_right := by decide +kernel

private def box12112_17_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram285_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_17_gram286_run0 : Option (Grid 12) := box12112_17_gram286_run0Rows.map Grid.ofRows
private theorem box12112_17_gram286_run0_eq : (box12112_17_gram285_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_17_gram286_run0 := by decide +kernel

private theorem box12112_17_gram286_run : box12112_17_gram285_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_17_gram286_run0 :=
  box12112_17_gram286_run0_eq

private def box12112_17_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram286_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram286_left : Option (Grid 12) := box12112_17_gram286_leftRows.map Grid.ofRows
private theorem box12112_17_gram286_left_eq : splitChild? row12112Orientation.signs box12112_17_gram286_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram286_left := by decide +kernel

private def box12112_17_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram286_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram286_right : Option (Grid 12) := box12112_17_gram286_rightRows.map Grid.ofRows
private theorem box12112_17_gram286_right_eq : splitChild? row12112Orientation.signs box12112_17_gram286_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram286_right := by decide +kernel

private def box12112_17_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram286_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_17_gram287_run0 : Option (Grid 12) := box12112_17_gram287_run0Rows.map Grid.ofRows
private theorem box12112_17_gram287_run0_eq : (box12112_17_gram286_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_17_gram287_run0 := by decide +kernel

private theorem box12112_17_gram287_run : box12112_17_gram286_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_17_gram287_run0 :=
  box12112_17_gram287_run0_eq

private def box12112_17_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram287_run0 0 0 2 3 (38959756246149) false).map Grid.toRows)
private def box12112_17_gram287_left : Option (Grid 12) := box12112_17_gram287_leftRows.map Grid.ofRows
private theorem box12112_17_gram287_left_eq : splitChild? row12112Orientation.signs box12112_17_gram287_run0 0 0 2 3 (38959756246149) false = box12112_17_gram287_left := by decide +kernel

private def box12112_17_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram287_run0 0 0 2 3 (38959756246149) true).map Grid.toRows)
private def box12112_17_gram287_right : Option (Grid 12) := box12112_17_gram287_rightRows.map Grid.ofRows
private theorem box12112_17_gram287_right_eq : splitChild? row12112Orientation.signs box12112_17_gram287_run0 0 0 2 3 (38959756246149) true = box12112_17_gram287_right := by decide +kernel

private def box12112_17_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram287_left.bind (run row12112Orientation.signs 32 0x84324396648343824281843143214263648043104296843142314031648043104296403164804310403192639362438192839362813292868163863261322130))).map Grid.toRows)
private def box12112_17_gram288_run0 : Option (Grid 12) := box12112_17_gram288_run0Rows.map Grid.ofRows
private theorem box12112_17_gram288_run0_eq : (box12112_17_gram287_left.bind (run row12112Orientation.signs 32 0x84324396648343824281843143214263648043104296843142314031648043104296403164804310403192639362438192839362813292868163863261322130)) = box12112_17_gram288_run0 := by decide +kernel

private theorem box12112_17_gram288_run : box12112_17_gram287_left.bind (run row12112Orientation.signs 32 0x84324396648343824281843143214263648043104296843142314031648043104296403164804310403192639362438192839362813292868163863261322130) = box12112_17_gram288_run0 :=
  box12112_17_gram288_run0_eq

def box12112_17_gram288 : Tree 12 := .close 32 0x84324396648343824281843143214263648043104296843142314031648043104296403164804310403192639362438192839362813292868163863261322130
private theorem box12112_17_gram288_checked : box12112_17_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram287_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram288_run (by decide +kernel)

private def box12112_17_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram287_right.bind (run row12112Orientation.signs 9 0x958292837283538293625162613292712130))).map Grid.toRows)
private def box12112_17_gram289_run0 : Option (Grid 12) := box12112_17_gram289_run0Rows.map Grid.ofRows
private theorem box12112_17_gram289_run0_eq : (box12112_17_gram287_right.bind (run row12112Orientation.signs 9 0x958292837283538293625162613292712130)) = box12112_17_gram289_run0 := by decide +kernel

private theorem box12112_17_gram289_run : box12112_17_gram287_right.bind (run row12112Orientation.signs 9 0x958292837283538293625162613292712130) = box12112_17_gram289_run0 :=
  box12112_17_gram289_run0_eq

private def box12112_17_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram289_run0 0 0 3 6 (-67120662441339) false).map Grid.toRows)
private def box12112_17_gram289_left : Option (Grid 12) := box12112_17_gram289_leftRows.map Grid.ofRows
private theorem box12112_17_gram289_left_eq : splitChild? row12112Orientation.signs box12112_17_gram289_run0 0 0 3 6 (-67120662441339) false = box12112_17_gram289_left := by decide +kernel

private def box12112_17_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram289_run0 0 0 3 6 (-67120662441339) true).map Grid.toRows)
private def box12112_17_gram289_right : Option (Grid 12) := box12112_17_gram289_rightRows.map Grid.ofRows
private theorem box12112_17_gram289_right_eq : splitChild? row12112Orientation.signs box12112_17_gram289_run0 0 0 3 6 (-67120662441339) true = box12112_17_gram289_right := by decide +kernel

private def box12112_17_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram289_left.bind (run row12112Orientation.signs 8 0x82969286927692857683956386326532))).map Grid.toRows)
private def box12112_17_gram290_run0 : Option (Grid 12) := box12112_17_gram290_run0Rows.map Grid.ofRows
private theorem box12112_17_gram290_run0_eq : (box12112_17_gram289_left.bind (run row12112Orientation.signs 8 0x82969286927692857683956386326532)) = box12112_17_gram290_run0 := by decide +kernel

private theorem box12112_17_gram290_run : box12112_17_gram289_left.bind (run row12112Orientation.signs 8 0x82969286927692857683956386326532) = box12112_17_gram290_run0 :=
  box12112_17_gram290_run0_eq

def box12112_17_gram290 : Tree 12 := .close 8 0x82969286927692857683956386326532
private theorem box12112_17_gram290_checked : box12112_17_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram290_run (by decide +kernel)

private def box12112_17_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram289_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_17_gram291_run0 : Option (Grid 12) := box12112_17_gram291_run0Rows.map Grid.ofRows
private theorem box12112_17_gram291_run0_eq : (box12112_17_gram289_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_17_gram291_run0 := by decide +kernel

private theorem box12112_17_gram291_run : box12112_17_gram289_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_17_gram291_run0 :=
  box12112_17_gram291_run0_eq

private def box12112_17_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram291_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram291_left : Option (Grid 12) := box12112_17_gram291_leftRows.map Grid.ofRows
private theorem box12112_17_gram291_left_eq : splitChild? row12112Orientation.signs box12112_17_gram291_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram291_left := by decide +kernel

private def box12112_17_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram291_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram291_right : Option (Grid 12) := box12112_17_gram291_rightRows.map Grid.ofRows
private theorem box12112_17_gram291_right_eq : splitChild? row12112Orientation.signs box12112_17_gram291_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram291_right := by decide +kernel

private def box12112_17_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram291_left.bind (run row12112Orientation.signs 6 0x829692869285956353828632))).map Grid.toRows)
private def box12112_17_gram292_run0 : Option (Grid 12) := box12112_17_gram292_run0Rows.map Grid.ofRows
private theorem box12112_17_gram292_run0_eq : (box12112_17_gram291_left.bind (run row12112Orientation.signs 6 0x829692869285956353828632)) = box12112_17_gram292_run0 := by decide +kernel

private theorem box12112_17_gram292_run : box12112_17_gram291_left.bind (run row12112Orientation.signs 6 0x829692869285956353828632) = box12112_17_gram292_run0 :=
  box12112_17_gram292_run0_eq

def box12112_17_gram292 : Tree 12 := .close 6 0x829692869285956353828632
private theorem box12112_17_gram292_checked : box12112_17_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram292_run (by decide +kernel)

private def box12112_17_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram291_right.bind (run row12112Orientation.signs 14 0x61946482845242314381425154964285956365829182518286328132))).map Grid.toRows)
private def box12112_17_gram293_run0 : Option (Grid 12) := box12112_17_gram293_run0Rows.map Grid.ofRows
private theorem box12112_17_gram293_run0_eq : (box12112_17_gram291_right.bind (run row12112Orientation.signs 14 0x61946482845242314381425154964285956365829182518286328132)) = box12112_17_gram293_run0 := by decide +kernel

private theorem box12112_17_gram293_run : box12112_17_gram291_right.bind (run row12112Orientation.signs 14 0x61946482845242314381425154964285956365829182518286328132) = box12112_17_gram293_run0 :=
  box12112_17_gram293_run0_eq

def box12112_17_gram293 : Tree 12 := .close 14 0x61946482845242314381425154964285956365829182518286328132
private theorem box12112_17_gram293_checked : box12112_17_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram293_run (by decide +kernel)

def box12112_17_gram291 : Tree 12 := .split 1 0x6532 2 8 (-103422215487223) box12112_17_gram292 box12112_17_gram293
private theorem box12112_17_gram291_checked : box12112_17_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram291_run box12112_17_gram291_left_eq box12112_17_gram291_right_eq box12112_17_gram292_checked box12112_17_gram293_checked

def box12112_17_gram289 : Tree 12 := .split 9 0x958292837283538293625162613292712130 3 6 (-67120662441339) box12112_17_gram290 box12112_17_gram291
private theorem box12112_17_gram289_checked : box12112_17_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram287_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram289_run box12112_17_gram289_left_eq box12112_17_gram289_right_eq box12112_17_gram290_checked box12112_17_gram291_checked

def box12112_17_gram287 : Tree 12 := .split 1 0x7283 2 3 (38959756246149) box12112_17_gram288 box12112_17_gram289
private theorem box12112_17_gram287_checked : box12112_17_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram286_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram287_run box12112_17_gram287_left_eq box12112_17_gram287_right_eq box12112_17_gram288_checked box12112_17_gram289_checked

private def box12112_17_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram286_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_17_gram294_run0 : Option (Grid 12) := box12112_17_gram294_run0Rows.map Grid.ofRows
private theorem box12112_17_gram294_run0_eq : (box12112_17_gram286_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_17_gram294_run0 := by decide +kernel

private theorem box12112_17_gram294_run : box12112_17_gram286_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_17_gram294_run0 :=
  box12112_17_gram294_run0_eq

private def box12112_17_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram294_run0 0 0 2 3 (38959756246149) false).map Grid.toRows)
private def box12112_17_gram294_left : Option (Grid 12) := box12112_17_gram294_leftRows.map Grid.ofRows
private theorem box12112_17_gram294_left_eq : splitChild? row12112Orientation.signs box12112_17_gram294_run0 0 0 2 3 (38959756246149) false = box12112_17_gram294_left := by decide +kernel

private def box12112_17_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram294_run0 0 0 2 3 (38959756246149) true).map Grid.toRows)
private def box12112_17_gram294_right : Option (Grid 12) := box12112_17_gram294_rightRows.map Grid.ofRows
private theorem box12112_17_gram294_right_eq : splitChild? row12112Orientation.signs box12112_17_gram294_run0 0 0 2 3 (38959756246149) true = box12112_17_gram294_right := by decide +kernel

private def box12112_17_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram294_left.bind (run row12112Orientation.signs 18 0x32b772b6b2767683b273863263b7b3877683b873b832863263b7b376b276768372838632))).map Grid.toRows)
private def box12112_17_gram295_run0 : Option (Grid 12) := box12112_17_gram295_run0Rows.map Grid.ofRows
private theorem box12112_17_gram295_run0_eq : (box12112_17_gram294_left.bind (run row12112Orientation.signs 18 0x32b772b6b2767683b273863263b7b3877683b873b832863263b7b376b276768372838632)) = box12112_17_gram295_run0 := by decide +kernel

private theorem box12112_17_gram295_run : box12112_17_gram294_left.bind (run row12112Orientation.signs 18 0x32b772b6b2767683b273863263b7b3877683b873b832863263b7b376b276768372838632) = box12112_17_gram295_run0 :=
  box12112_17_gram295_run0_eq

def box12112_17_gram295 : Tree 12 := .close 18 0x32b772b6b2767683b273863263b7b3877683b873b832863263b7b376b276768372838632
private theorem box12112_17_gram295_checked : box12112_17_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram294_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram295_run (by decide +kernel)

private def box12112_17_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram294_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_17_gram296_run0 : Option (Grid 12) := box12112_17_gram296_run0Rows.map Grid.ofRows
private theorem box12112_17_gram296_run0_eq : (box12112_17_gram294_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_17_gram296_run0 := by decide +kernel

private theorem box12112_17_gram296_run : box12112_17_gram294_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_17_gram296_run0 :=
  box12112_17_gram296_run0_eq

def box12112_17_gram296 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_17_gram296_checked : box12112_17_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram294_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram296_run (by decide +kernel)

def box12112_17_gram294 : Tree 12 := .split 3 0x863242858652 2 3 (38959756246149) box12112_17_gram295 box12112_17_gram296
private theorem box12112_17_gram294_checked : box12112_17_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram286_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram294_run box12112_17_gram294_left_eq box12112_17_gram294_right_eq box12112_17_gram295_checked box12112_17_gram296_checked

def box12112_17_gram286 : Tree 12 := .split 2 0x61306032 2 8 (-91901038730147) box12112_17_gram287 box12112_17_gram294
private theorem box12112_17_gram286_checked : box12112_17_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram285_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram286_run box12112_17_gram286_left_eq box12112_17_gram286_right_eq box12112_17_gram287_checked box12112_17_gram294_checked

private def box12112_17_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram285_right.bind (run row12112Orientation.signs 4 0x8652653261326130))).map Grid.toRows)
private def box12112_17_gram297_run0 : Option (Grid 12) := box12112_17_gram297_run0Rows.map Grid.ofRows
private theorem box12112_17_gram297_run0_eq : (box12112_17_gram285_right.bind (run row12112Orientation.signs 4 0x8652653261326130)) = box12112_17_gram297_run0 := by decide +kernel

private theorem box12112_17_gram297_run : box12112_17_gram285_right.bind (run row12112Orientation.signs 4 0x8652653261326130) = box12112_17_gram297_run0 :=
  box12112_17_gram297_run0_eq

private def box12112_17_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram297_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram297_left : Option (Grid 12) := box12112_17_gram297_leftRows.map Grid.ofRows
private theorem box12112_17_gram297_left_eq : splitChild? row12112Orientation.signs box12112_17_gram297_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram297_left := by decide +kernel

private def box12112_17_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram297_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram297_right : Option (Grid 12) := box12112_17_gram297_rightRows.map Grid.ofRows
private theorem box12112_17_gram297_right_eq : splitChild? row12112Orientation.signs box12112_17_gram297_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram297_right := by decide +kernel

private def box12112_17_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram297_left.bind (run row12112Orientation.signs 4 0x9286768372838632))).map Grid.toRows)
private def box12112_17_gram298_run0 : Option (Grid 12) := box12112_17_gram298_run0Rows.map Grid.ofRows
private theorem box12112_17_gram298_run0_eq : (box12112_17_gram297_left.bind (run row12112Orientation.signs 4 0x9286768372838632)) = box12112_17_gram298_run0 := by decide +kernel

private theorem box12112_17_gram298_run : box12112_17_gram297_left.bind (run row12112Orientation.signs 4 0x9286768372838632) = box12112_17_gram298_run0 :=
  box12112_17_gram298_run0_eq

private def box12112_17_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram298_run0 0 0 2 3 (38959756246149) false).map Grid.toRows)
private def box12112_17_gram298_left : Option (Grid 12) := box12112_17_gram298_leftRows.map Grid.ofRows
private theorem box12112_17_gram298_left_eq : splitChild? row12112Orientation.signs box12112_17_gram298_run0 0 0 2 3 (38959756246149) false = box12112_17_gram298_left := by decide +kernel

private def box12112_17_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram298_run0 0 0 2 3 (38959756246149) true).map Grid.toRows)
private def box12112_17_gram298_right : Option (Grid 12) := box12112_17_gram298_rightRows.map Grid.ofRows
private theorem box12112_17_gram298_right_eq : splitChild? row12112Orientation.signs box12112_17_gram298_run0 0 0 2 3 (38959756246149) true = box12112_17_gram298_right := by decide +kernel

private def box12112_17_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram298_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873a182b832b5327532b432b1325132431075b8b3875386a8b586b3a2b3b873b273b563b263b832b5324031a3b7b3875386b873b273b263b83265324381b387b873b173b863b2635163b372813242104298b2767683928372838163538293625162a352863261322130))).map Grid.toRows)
private def box12112_17_gram299_run0 : Option (Grid 12) := box12112_17_gram299_run0Rows.map Grid.ofRows
private theorem box12112_17_gram299_run0_eq : (box12112_17_gram298_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873a182b832b5327532b432b1325132431075b8b3875386a8b586b3a2b3b873b273b563b263b832b5324031a3b7b3875386b873b273b263b83265324381b387b873b173b863b2635163b372813242104298b2767683928372838163538293625162a352863261322130)) = box12112_17_gram299_run0 := by decide +kernel

private def box12112_17_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram299_run0.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a4b873a182b832b5327532b432b1325132431075b8b3875386a8b586b3a2b3b873b273b563b263b832b532))).map Grid.toRows)
private def box12112_17_gram299_run32 : Option (Grid 12) := box12112_17_gram299_run32Rows.map Grid.ofRows
private theorem box12112_17_gram299_run32_eq : (box12112_17_gram299_run0.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a4b873a182b832b5327532b432b1325132431075b8b3875386a8b586b3a2b3b873b273b563b263b832b532)) = box12112_17_gram299_run32 := by decide +kernel

private theorem box12112_17_gram299_run : box12112_17_gram298_left.bind (run row12112Orientation.signs 59 0x51baa1b8a187a8b5a7b5b1a4b873a182b832b5327532b432b1325132431075b8b3875386a8b586b3a2b3b873b273b563b263b832b5324031a3b7b3875386b873b273b263b83265324381b387b873b173b863b2635163b372813242104298b2767683928372838163538293625162a352863261322130) = box12112_17_gram299_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x51baa1b8a187a8b5a7b5b1a4b873a182b832b5327532b432b1325132431075b8b3875386a8b586b3a2b3b873b273b563b263b832b5324031a3b7b3875386b873b273b263b83265324381b387b873b173b863b2635163b372813242104298b2767683928372838163538293625162a352863261322130 box12112_17_gram299_run0_eq (box12112_17_gram299_run32_eq)

def box12112_17_gram299 : Tree 12 := .close 59 0x51baa1b8a187a8b5a7b5b1a4b873a182b832b5327532b432b1325132431075b8b3875386a8b586b3a2b3b873b273b563b263b832b5324031a3b7b3875386b873b273b263b83265324381b387b873b173b863b2635163b372813242104298b2767683928372838163538293625162a352863261322130
private theorem box12112_17_gram299_checked : box12112_17_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram299_run (by decide +kernel)

private def box12112_17_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram298_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3728132b263b37281525132b2769283728353829362b1625162613292712130))).map Grid.toRows)
private def box12112_17_gram300_run0 : Option (Grid 12) := box12112_17_gram300_run0Rows.map Grid.ofRows
private theorem box12112_17_gram300_run0_eq : (box12112_17_gram298_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3728132b263b37281525132b2769283728353829362b1625162613292712130)) = box12112_17_gram300_run0 := by decide +kernel

private theorem box12112_17_gram300_run : box12112_17_gram298_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3728132b263b37281525132b2769283728353829362b1625162613292712130) = box12112_17_gram300_run0 :=
  box12112_17_gram300_run0_eq

private def box12112_17_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram300_run0 0 0 3 6 (-43274273855057) false).map Grid.toRows)
private def box12112_17_gram300_left : Option (Grid 12) := box12112_17_gram300_leftRows.map Grid.ofRows
private theorem box12112_17_gram300_left_eq : splitChild? row12112Orientation.signs box12112_17_gram300_run0 0 0 3 6 (-43274273855057) false = box12112_17_gram300_left := by decide +kernel

private def box12112_17_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram300_run0 0 0 3 6 (-43274273855057) true).map Grid.toRows)
private def box12112_17_gram300_right : Option (Grid 12) := box12112_17_gram300_rightRows.map Grid.ofRows
private theorem box12112_17_gram300_right_eq : splitChild? row12112Orientation.signs box12112_17_gram300_run0 0 0 3 6 (-43274273855057) true = box12112_17_gram300_right := by decide +kernel

private def box12112_17_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram300_left.bind (run row12112Orientation.signs 24 0xb387b873b387b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2639263b37265326132))).map Grid.toRows)
private def box12112_17_gram301_run0 : Option (Grid 12) := box12112_17_gram301_run0Rows.map Grid.ofRows
private theorem box12112_17_gram301_run0_eq : (box12112_17_gram300_left.bind (run row12112Orientation.signs 24 0xb387b873b387b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2639263b37265326132)) = box12112_17_gram301_run0 := by decide +kernel

private theorem box12112_17_gram301_run : box12112_17_gram300_left.bind (run row12112Orientation.signs 24 0xb387b873b387b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2639263b37265326132) = box12112_17_gram301_run0 :=
  box12112_17_gram301_run0_eq

private def box12112_17_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram301_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram301_left : Option (Grid 12) := box12112_17_gram301_leftRows.map Grid.ofRows
private theorem box12112_17_gram301_left_eq : splitChild? row12112Orientation.signs box12112_17_gram301_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram301_left := by decide +kernel

private def box12112_17_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram301_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram301_right : Option (Grid 12) := box12112_17_gram301_rightRows.map Grid.ofRows
private theorem box12112_17_gram301_right_eq : splitChild? row12112Orientation.signs box12112_17_gram301_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram301_right := by decide +kernel

private def box12112_17_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram301_left.bind (run row12112Orientation.signs 32 0xb1a5b563a182b132a251a821b32151bab387a8b5b1a5a285b873b563b263a182b372b832b1325132a251a8215398a8b5b873b563b2639582a182b3725132a2515398a8b59285a194b873b863b5639563b26395829182b3729362513292867283b2636582538286328132))).map Grid.toRows)
private def box12112_17_gram302_run0 : Option (Grid 12) := box12112_17_gram302_run0Rows.map Grid.ofRows
private theorem box12112_17_gram302_run0_eq : (box12112_17_gram301_left.bind (run row12112Orientation.signs 32 0xb1a5b563a182b132a251a821b32151bab387a8b5b1a5a285b873b563b263a182b372b832b1325132a251a8215398a8b5b873b563b2639582a182b3725132a2515398a8b59285a194b873b863b5639563b26395829182b3729362513292867283b2636582538286328132)) = box12112_17_gram302_run0 := by decide +kernel

private def box12112_17_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram302_run0.bind (run row12112Orientation.signs 21 0xb1a5b563a182b132a251a821b32151bab387a8b5b1a5a285b873b563b263a182b372b832b1325132a251))).map Grid.toRows)
private def box12112_17_gram302_run32 : Option (Grid 12) := box12112_17_gram302_run32Rows.map Grid.ofRows
private theorem box12112_17_gram302_run32_eq : (box12112_17_gram302_run0.bind (run row12112Orientation.signs 21 0xb1a5b563a182b132a251a821b32151bab387a8b5b1a5a285b873b563b263a182b372b832b1325132a251)) = box12112_17_gram302_run32 := by decide +kernel

private theorem box12112_17_gram302_run : box12112_17_gram301_left.bind (run row12112Orientation.signs 53 0xb1a5b563a182b132a251a821b32151bab387a8b5b1a5a285b873b563b263a182b372b832b1325132a251a8215398a8b5b873b563b2639582a182b3725132a2515398a8b59285a194b873b863b5639563b26395829182b3729362513292867283b2636582538286328132) = box12112_17_gram302_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a5b563a182b132a251a821b32151bab387a8b5b1a5a285b873b563b263a182b372b832b1325132a251a8215398a8b5b873b563b2639582a182b3725132a2515398a8b59285a194b873b863b5639563b26395829182b3729362513292867283b2636582538286328132 box12112_17_gram302_run0_eq (box12112_17_gram302_run32_eq)

def box12112_17_gram302 : Tree 12 := .close 53 0xb1a5b563a182b132a251a821b32151bab387a8b5b1a5a285b873b563b263a182b372b832b1325132a251a8215398a8b5b873b563b2639582a182b3725132a2515398a8b59285a194b873b863b5639563b26395829182b3729362513292867283b2636582538286328132
private theorem box12112_17_gram302_checked : box12112_17_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram301_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram302_run (by decide +kernel)

private def box12112_17_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram301_right.bind (run row12112Orientation.signs 15 0x432143104398428584614251405154969563958265825182508286328132))).map Grid.toRows)
private def box12112_17_gram303_run0 : Option (Grid 12) := box12112_17_gram303_run0Rows.map Grid.ofRows
private theorem box12112_17_gram303_run0_eq : (box12112_17_gram301_right.bind (run row12112Orientation.signs 15 0x432143104398428584614251405154969563958265825182508286328132)) = box12112_17_gram303_run0 := by decide +kernel

private theorem box12112_17_gram303_run : box12112_17_gram301_right.bind (run row12112Orientation.signs 15 0x432143104398428584614251405154969563958265825182508286328132) = box12112_17_gram303_run0 :=
  box12112_17_gram303_run0_eq

def box12112_17_gram303 : Tree 12 := .close 15 0x432143104398428584614251405154969563958265825182508286328132
private theorem box12112_17_gram303_checked : box12112_17_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram303_run (by decide +kernel)

def box12112_17_gram301 : Tree 12 := .split 24 0xb387b873b387b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b2639263b37265326132 2 8 (-103422215487223) box12112_17_gram302 box12112_17_gram303
private theorem box12112_17_gram301_checked : box12112_17_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram300_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram301_run box12112_17_gram301_left_eq box12112_17_gram301_right_eq box12112_17_gram302_checked box12112_17_gram303_checked

private def box12112_17_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram300_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b873b5639182a1526532b1325132b38753869286a285b87386738163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b372863265326132))).map Grid.toRows)
private def box12112_17_gram304_run0 : Option (Grid 12) := box12112_17_gram304_run0Rows.map Grid.ofRows
private theorem box12112_17_gram304_run0_eq : (box12112_17_gram300_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b873b5639182a1526532b1325132b38753869286a285b87386738163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b372863265326132)) = box12112_17_gram304_run0 := by decide +kernel

private def box12112_17_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram304_run0.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5a194b873b5639182a1526532b1325132b38753869286a285b873))).map Grid.toRows)
private def box12112_17_gram304_run32 : Option (Grid 12) := box12112_17_gram304_run32Rows.map Grid.ofRows
private theorem box12112_17_gram304_run32_eq : (box12112_17_gram304_run0.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a5a194b873b5639182a1526532b1325132b38753869286a285b873)) = box12112_17_gram304_run32 := by decide +kernel

private theorem box12112_17_gram304_run : box12112_17_gram300_right.bind (run row12112Orientation.signs 49 0x51baa1b8a8b5b1a5a194b873b5639182a1526532b1325132b38753869286a285b87386738163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b372863265326132) = box12112_17_gram304_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x51baa1b8a8b5b1a5a194b873b5639182a1526532b1325132b38753869286a285b87386738163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b372863265326132 box12112_17_gram304_run0_eq (box12112_17_gram304_run32_eq)

def box12112_17_gram304 : Tree 12 := .close 49 0x51baa1b8a8b5b1a5a194b873b5639182a1526532b1325132b38753869286a285b87386738163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b372863265326132
private theorem box12112_17_gram304_checked : box12112_17_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram304_run (by decide +kernel)

def box12112_17_gram300 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b3728132b263b37281525132b2769283728353829362b1625162613292712130 3 6 (-43274273855057) box12112_17_gram301 box12112_17_gram304
private theorem box12112_17_gram300_checked : box12112_17_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram300_run box12112_17_gram300_left_eq box12112_17_gram300_right_eq box12112_17_gram301_checked box12112_17_gram304_checked

def box12112_17_gram298 : Tree 12 := .split 4 0x9286768372838632 2 3 (38959756246149) box12112_17_gram299 box12112_17_gram300
private theorem box12112_17_gram298_checked : box12112_17_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram298_run box12112_17_gram298_left_eq box12112_17_gram298_right_eq box12112_17_gram299_checked box12112_17_gram300_checked

private def box12112_17_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram297_right.bind (run row12112Orientation.signs 32 0x864386b263b2b3824381843143212130431032b84298b283b873b263b83281324031b387b873b863b26343812180b387b873b8638132b387b873b863816381535132b387b8735163b83261305120538692865086b376b27642857683728360828632))).map Grid.toRows)
private def box12112_17_gram305_run0 : Option (Grid 12) := box12112_17_gram305_run0Rows.map Grid.ofRows
private theorem box12112_17_gram305_run0_eq : (box12112_17_gram297_right.bind (run row12112Orientation.signs 32 0x864386b263b2b3824381843143212130431032b84298b283b873b263b83281324031b387b873b863b26343812180b387b873b8638132b387b873b863816381535132b387b8735163b83261305120538692865086b376b27642857683728360828632)) = box12112_17_gram305_run0 := by decide +kernel

private def box12112_17_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram305_run0.bind (run row12112Orientation.signs 17 0x864386b263b2b3824381843143212130431032b84298b283b873b263b83281324031))).map Grid.toRows)
private def box12112_17_gram305_run32 : Option (Grid 12) := box12112_17_gram305_run32Rows.map Grid.ofRows
private theorem box12112_17_gram305_run32_eq : (box12112_17_gram305_run0.bind (run row12112Orientation.signs 17 0x864386b263b2b3824381843143212130431032b84298b283b873b263b83281324031)) = box12112_17_gram305_run32 := by decide +kernel

private theorem box12112_17_gram305_run : box12112_17_gram297_right.bind (run row12112Orientation.signs 49 0x864386b263b2b3824381843143212130431032b84298b283b873b263b83281324031b387b873b863b26343812180b387b873b8638132b387b873b863816381535132b387b8735163b83261305120538692865086b376b27642857683728360828632) = box12112_17_gram305_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x864386b263b2b3824381843143212130431032b84298b283b873b263b83281324031b387b873b863b26343812180b387b873b8638132b387b873b863816381535132b387b8735163b83261305120538692865086b376b27642857683728360828632 box12112_17_gram305_run0_eq (box12112_17_gram305_run32_eq)

def box12112_17_gram305 : Tree 12 := .close 49 0x864386b263b2b3824381843143212130431032b84298b283b873b263b83281324031b387b873b863b26343812180b387b873b8638132b387b873b863816381535132b387b8735163b83261305120538692865086b376b27642857683728360828632
private theorem box12112_17_gram305_checked : box12112_17_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram297_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram305_run (by decide +kernel)

def box12112_17_gram297 : Tree 12 := .split 4 0x8652653261326130 2 8 (-91901038730147) box12112_17_gram298 box12112_17_gram305
private theorem box12112_17_gram297_checked : box12112_17_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram297_run box12112_17_gram297_left_eq box12112_17_gram297_right_eq box12112_17_gram298_checked box12112_17_gram305_checked

def box12112_17_gram285 : Tree 12 := .split 4 0x8652653260322130 3 6 (-55197468148198) box12112_17_gram286 box12112_17_gram297
theorem box12112_17_gram285_checked : box12112_17_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram284_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram285_run box12112_17_gram285_left_eq box12112_17_gram285_right_eq box12112_17_gram286_checked box12112_17_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
