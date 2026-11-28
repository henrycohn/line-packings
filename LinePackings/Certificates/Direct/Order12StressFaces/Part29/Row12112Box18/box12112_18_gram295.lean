module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram294_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_18_gram295_run0 : Option (Grid 12) := box12112_18_gram295_run0Rows.map Grid.ofRows
private theorem box12112_18_gram295_run0_eq : (box12112_18_gram294_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_18_gram295_run0 := by decide +kernel

private theorem box12112_18_gram295_run : box12112_18_gram294_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_18_gram295_run0 :=
  box12112_18_gram295_run0_eq

private def box12112_18_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram295_run0 0 0 3 6 (-54697365799326) false).map Grid.toRows)
private def box12112_18_gram295_left : Option (Grid 12) := box12112_18_gram295_leftRows.map Grid.ofRows
private theorem box12112_18_gram295_left_eq : splitChild? row12112Orientation.signs box12112_18_gram295_run0 0 0 3 6 (-54697365799326) false = box12112_18_gram295_left := by decide +kernel

private def box12112_18_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram295_run0 0 0 3 6 (-54697365799326) true).map Grid.toRows)
private def box12112_18_gram295_right : Option (Grid 12) := box12112_18_gram295_rightRows.map Grid.ofRows
private theorem box12112_18_gram295_right_eq : splitChild? row12112Orientation.signs box12112_18_gram295_run0 0 0 3 6 (-54697365799326) true = box12112_18_gram295_right := by decide +kernel

private def box12112_18_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram295_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_18_gram296_run0 : Option (Grid 12) := box12112_18_gram296_run0Rows.map Grid.ofRows
private theorem box12112_18_gram296_run0_eq : (box12112_18_gram295_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_18_gram296_run0 := by decide +kernel

private theorem box12112_18_gram296_run : box12112_18_gram295_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_18_gram296_run0 :=
  box12112_18_gram296_run0_eq

private def box12112_18_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram296_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram296_left : Option (Grid 12) := box12112_18_gram296_leftRows.map Grid.ofRows
private theorem box12112_18_gram296_left_eq : splitChild? row12112Orientation.signs box12112_18_gram296_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram296_left := by decide +kernel

private def box12112_18_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram296_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram296_right : Option (Grid 12) := box12112_18_gram296_rightRows.map Grid.ofRows
private theorem box12112_18_gram296_right_eq : splitChild? row12112Orientation.signs box12112_18_gram296_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram296_right := by decide +kernel

private def box12112_18_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram296_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_18_gram297_run0 : Option (Grid 12) := box12112_18_gram297_run0Rows.map Grid.ofRows
private theorem box12112_18_gram297_run0_eq : (box12112_18_gram296_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_18_gram297_run0 := by decide +kernel

private theorem box12112_18_gram297_run : box12112_18_gram296_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_18_gram297_run0 :=
  box12112_18_gram297_run0_eq

private def box12112_18_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram297_run0 0 0 2 3 (39469235746160) false).map Grid.toRows)
private def box12112_18_gram297_left : Option (Grid 12) := box12112_18_gram297_leftRows.map Grid.ofRows
private theorem box12112_18_gram297_left_eq : splitChild? row12112Orientation.signs box12112_18_gram297_run0 0 0 2 3 (39469235746160) false = box12112_18_gram297_left := by decide +kernel

private def box12112_18_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram297_run0 0 0 2 3 (39469235746160) true).map Grid.toRows)
private def box12112_18_gram297_right : Option (Grid 12) := box12112_18_gram297_rightRows.map Grid.ofRows
private theorem box12112_18_gram297_right_eq : splitChild? row12112Orientation.signs box12112_18_gram297_run0 0 0 2 3 (39469235746160) true = box12112_18_gram297_right := by decide +kernel

private def box12112_18_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram297_left.bind (run row12112Orientation.signs 32 0x84324396648343824281843143214263432142634231648043104296843140316480431084314031431040319362438192839362813292868163863261322130))).map Grid.toRows)
private def box12112_18_gram298_run0 : Option (Grid 12) := box12112_18_gram298_run0Rows.map Grid.ofRows
private theorem box12112_18_gram298_run0_eq : (box12112_18_gram297_left.bind (run row12112Orientation.signs 32 0x84324396648343824281843143214263432142634231648043104296843140316480431084314031431040319362438192839362813292868163863261322130)) = box12112_18_gram298_run0 := by decide +kernel

private theorem box12112_18_gram298_run : box12112_18_gram297_left.bind (run row12112Orientation.signs 32 0x84324396648343824281843143214263432142634231648043104296843140316480431084314031431040319362438192839362813292868163863261322130) = box12112_18_gram298_run0 :=
  box12112_18_gram298_run0_eq

def box12112_18_gram298 : Tree 12 := .close 32 0x84324396648343824281843143214263432142634231648043104296843140316480431084314031431040319362438192839362813292868163863261322130
private theorem box12112_18_gram298_checked : box12112_18_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram297_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram298_run (by decide +kernel)

private def box12112_18_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram297_right.bind (run row12112Orientation.signs 10 0x9562928372835382936251626532613292712130))).map Grid.toRows)
private def box12112_18_gram299_run0 : Option (Grid 12) := box12112_18_gram299_run0Rows.map Grid.ofRows
private theorem box12112_18_gram299_run0_eq : (box12112_18_gram297_right.bind (run row12112Orientation.signs 10 0x9562928372835382936251626532613292712130)) = box12112_18_gram299_run0 := by decide +kernel

private theorem box12112_18_gram299_run : box12112_18_gram297_right.bind (run row12112Orientation.signs 10 0x9562928372835382936251626532613292712130) = box12112_18_gram299_run0 :=
  box12112_18_gram299_run0_eq

private def box12112_18_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram299_run0 0 0 3 6 (-66606224438131) false).map Grid.toRows)
private def box12112_18_gram299_left : Option (Grid 12) := box12112_18_gram299_leftRows.map Grid.ofRows
private theorem box12112_18_gram299_left_eq : splitChild? row12112Orientation.signs box12112_18_gram299_run0 0 0 3 6 (-66606224438131) false = box12112_18_gram299_left := by decide +kernel

private def box12112_18_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram299_run0 0 0 3 6 (-66606224438131) true).map Grid.toRows)
private def box12112_18_gram299_right : Option (Grid 12) := box12112_18_gram299_rightRows.map Grid.ofRows
private theorem box12112_18_gram299_right_eq : splitChild? row12112Orientation.signs box12112_18_gram299_run0 0 0 3 6 (-66606224438131) true = box12112_18_gram299_right := by decide +kernel

private def box12112_18_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram299_left.bind (run row12112Orientation.signs 9 0x829692869276928576839563936286326532))).map Grid.toRows)
private def box12112_18_gram300_run0 : Option (Grid 12) := box12112_18_gram300_run0Rows.map Grid.ofRows
private theorem box12112_18_gram300_run0_eq : (box12112_18_gram299_left.bind (run row12112Orientation.signs 9 0x829692869276928576839563936286326532)) = box12112_18_gram300_run0 := by decide +kernel

private theorem box12112_18_gram300_run : box12112_18_gram299_left.bind (run row12112Orientation.signs 9 0x829692869276928576839563936286326532) = box12112_18_gram300_run0 :=
  box12112_18_gram300_run0_eq

def box12112_18_gram300 : Tree 12 := .close 9 0x829692869276928576839563936286326532
private theorem box12112_18_gram300_checked : box12112_18_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram299_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram300_run (by decide +kernel)

private theorem box12112_18_gram301_run : box12112_18_gram299_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram299_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram299_right

private def box12112_18_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram299_right 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram301_left : Option (Grid 12) := box12112_18_gram301_leftRows.map Grid.ofRows
private theorem box12112_18_gram301_left_eq : splitChild? row12112Orientation.signs box12112_18_gram299_right 0 0 2 8 (-103808708221116) false = box12112_18_gram301_left := by decide +kernel

private def box12112_18_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram299_right 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram301_right : Option (Grid 12) := box12112_18_gram301_rightRows.map Grid.ofRows
private theorem box12112_18_gram301_right_eq : splitChild? row12112Orientation.signs box12112_18_gram299_right 0 0 2 8 (-103808708221116) true = box12112_18_gram301_right := by decide +kernel

private def box12112_18_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram301_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632))).map Grid.toRows)
private def box12112_18_gram302_run0 : Option (Grid 12) := box12112_18_gram302_run0Rows.map Grid.ofRows
private theorem box12112_18_gram302_run0_eq : (box12112_18_gram301_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632)) = box12112_18_gram302_run0 := by decide +kernel

private theorem box12112_18_gram302_run : box12112_18_gram301_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632) = box12112_18_gram302_run0 :=
  box12112_18_gram302_run0_eq

def box12112_18_gram302 : Tree 12 := .close 7 0x8296928692859563958265828632
private theorem box12112_18_gram302_checked : box12112_18_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram301_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram302_run (by decide +kernel)

private def box12112_18_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram301_right.bind (run row12112Orientation.signs 14 0x61946482845242314381425154964285956365829182518286328132))).map Grid.toRows)
private def box12112_18_gram303_run0 : Option (Grid 12) := box12112_18_gram303_run0Rows.map Grid.ofRows
private theorem box12112_18_gram303_run0_eq : (box12112_18_gram301_right.bind (run row12112Orientation.signs 14 0x61946482845242314381425154964285956365829182518286328132)) = box12112_18_gram303_run0 := by decide +kernel

private theorem box12112_18_gram303_run : box12112_18_gram301_right.bind (run row12112Orientation.signs 14 0x61946482845242314381425154964285956365829182518286328132) = box12112_18_gram303_run0 :=
  box12112_18_gram303_run0_eq

def box12112_18_gram303 : Tree 12 := .close 14 0x61946482845242314381425154964285956365829182518286328132
private theorem box12112_18_gram303_checked : box12112_18_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram303_run (by decide +kernel)

def box12112_18_gram301 : Tree 12 := .split 0 0x0 2 8 (-103808708221116) box12112_18_gram302 box12112_18_gram303
private theorem box12112_18_gram301_checked : box12112_18_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram299_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram301_run box12112_18_gram301_left_eq box12112_18_gram301_right_eq box12112_18_gram302_checked box12112_18_gram303_checked

def box12112_18_gram299 : Tree 12 := .split 10 0x9562928372835382936251626532613292712130 3 6 (-66606224438131) box12112_18_gram300 box12112_18_gram301
private theorem box12112_18_gram299_checked : box12112_18_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram299_run box12112_18_gram299_left_eq box12112_18_gram299_right_eq box12112_18_gram300_checked box12112_18_gram301_checked

def box12112_18_gram297 : Tree 12 := .split 1 0x7283 2 3 (39469235746160) box12112_18_gram298 box12112_18_gram299
private theorem box12112_18_gram297_checked : box12112_18_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram296_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram297_run box12112_18_gram297_left_eq box12112_18_gram297_right_eq box12112_18_gram298_checked box12112_18_gram299_checked

private def box12112_18_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram296_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_18_gram304_run0 : Option (Grid 12) := box12112_18_gram304_run0Rows.map Grid.ofRows
private theorem box12112_18_gram304_run0_eq : (box12112_18_gram296_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_18_gram304_run0 := by decide +kernel

private theorem box12112_18_gram304_run : box12112_18_gram296_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_18_gram304_run0 :=
  box12112_18_gram304_run0_eq

private def box12112_18_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram304_run0 0 0 2 3 (39469235746160) false).map Grid.toRows)
private def box12112_18_gram304_left : Option (Grid 12) := box12112_18_gram304_leftRows.map Grid.ofRows
private theorem box12112_18_gram304_left_eq : splitChild? row12112Orientation.signs box12112_18_gram304_run0 0 0 2 3 (39469235746160) false = box12112_18_gram304_left := by decide +kernel

private def box12112_18_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram304_run0 0 0 2 3 (39469235746160) true).map Grid.toRows)
private def box12112_18_gram304_right : Option (Grid 12) := box12112_18_gram304_rightRows.map Grid.ofRows
private theorem box12112_18_gram304_right_eq : splitChild? row12112Orientation.signs box12112_18_gram304_run0 0 0 2 3 (39469235746160) true = box12112_18_gram304_right := by decide +kernel

private def box12112_18_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram304_left.bind (run row12112Orientation.signs 19 0x32b772b67683b273b263863263b7b3877683b873b372b832863263b7b376b276768372838632))).map Grid.toRows)
private def box12112_18_gram305_run0 : Option (Grid 12) := box12112_18_gram305_run0Rows.map Grid.ofRows
private theorem box12112_18_gram305_run0_eq : (box12112_18_gram304_left.bind (run row12112Orientation.signs 19 0x32b772b67683b273b263863263b7b3877683b873b372b832863263b7b376b276768372838632)) = box12112_18_gram305_run0 := by decide +kernel

private theorem box12112_18_gram305_run : box12112_18_gram304_left.bind (run row12112Orientation.signs 19 0x32b772b67683b273b263863263b7b3877683b873b372b832863263b7b376b276768372838632) = box12112_18_gram305_run0 :=
  box12112_18_gram305_run0_eq

def box12112_18_gram305 : Tree 12 := .close 19 0x32b772b67683b273b263863263b7b3877683b873b372b832863263b7b376b276768372838632
private theorem box12112_18_gram305_checked : box12112_18_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram305_run (by decide +kernel)

private def box12112_18_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram304_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_18_gram306_run0 : Option (Grid 12) := box12112_18_gram306_run0Rows.map Grid.ofRows
private theorem box12112_18_gram306_run0_eq : (box12112_18_gram304_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_18_gram306_run0 := by decide +kernel

private theorem box12112_18_gram306_run : box12112_18_gram304_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_18_gram306_run0 :=
  box12112_18_gram306_run0_eq

def box12112_18_gram306 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_18_gram306_checked : box12112_18_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram306_run (by decide +kernel)

def box12112_18_gram304 : Tree 12 := .split 3 0x863242858652 2 3 (39469235746160) box12112_18_gram305 box12112_18_gram306
private theorem box12112_18_gram304_checked : box12112_18_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram296_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram304_run box12112_18_gram304_left_eq box12112_18_gram304_right_eq box12112_18_gram305_checked box12112_18_gram306_checked

def box12112_18_gram296 : Tree 12 := .split 3 0x6130b2636032 2 8 (-92309950884087) box12112_18_gram297 box12112_18_gram304
private theorem box12112_18_gram296_checked : box12112_18_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram295_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram296_run box12112_18_gram296_left_eq box12112_18_gram296_right_eq box12112_18_gram297_checked box12112_18_gram304_checked

private def box12112_18_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram295_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_18_gram307_run0 : Option (Grid 12) := box12112_18_gram307_run0Rows.map Grid.ofRows
private theorem box12112_18_gram307_run0_eq : (box12112_18_gram295_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_18_gram307_run0 := by decide +kernel

private theorem box12112_18_gram307_run : box12112_18_gram295_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_18_gram307_run0 :=
  box12112_18_gram307_run0_eq

private def box12112_18_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram307_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram307_left : Option (Grid 12) := box12112_18_gram307_leftRows.map Grid.ofRows
private theorem box12112_18_gram307_left_eq : splitChild? row12112Orientation.signs box12112_18_gram307_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram307_left := by decide +kernel

private def box12112_18_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram307_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram307_right : Option (Grid 12) := box12112_18_gram307_rightRows.map Grid.ofRows
private theorem box12112_18_gram307_right_eq : splitChild? row12112Orientation.signs box12112_18_gram307_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram307_right := by decide +kernel

private def box12112_18_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram307_left.bind (run row12112Orientation.signs 4 0x9286768372838632))).map Grid.toRows)
private def box12112_18_gram308_run0 : Option (Grid 12) := box12112_18_gram308_run0Rows.map Grid.ofRows
private theorem box12112_18_gram308_run0_eq : (box12112_18_gram307_left.bind (run row12112Orientation.signs 4 0x9286768372838632)) = box12112_18_gram308_run0 := by decide +kernel

private theorem box12112_18_gram308_run : box12112_18_gram307_left.bind (run row12112Orientation.signs 4 0x9286768372838632) = box12112_18_gram308_run0 :=
  box12112_18_gram308_run0_eq

private def box12112_18_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram308_run0 0 0 2 3 (39469235746160) false).map Grid.toRows)
private def box12112_18_gram308_left : Option (Grid 12) := box12112_18_gram308_leftRows.map Grid.ofRows
private theorem box12112_18_gram308_left_eq : splitChild? row12112Orientation.signs box12112_18_gram308_run0 0 0 2 3 (39469235746160) false = box12112_18_gram308_left := by decide +kernel

private def box12112_18_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram308_run0 0 0 2 3 (39469235746160) true).map Grid.toRows)
private def box12112_18_gram308_right : Option (Grid 12) := box12112_18_gram308_rightRows.map Grid.ofRows
private theorem box12112_18_gram308_right_eq : splitChild? row12112Orientation.signs box12112_18_gram308_run0 0 0 2 3 (39469235746160) true = box12112_18_gram308_right := by decide +kernel

private def box12112_18_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram308_left.bind (run row12112Orientation.signs 32 0xb1a4a182b432b1324310a2b8b38742969286a8b586b382b3b873b273b263b832b532403164804310b3875386b873b273b263b83265324031b387b873b263b8324381b38753869283b873b173b863b263b372936265328132b2767683728381638632613260322130))).map Grid.toRows)
private def box12112_18_gram309_run0 : Option (Grid 12) := box12112_18_gram309_run0Rows.map Grid.ofRows
private theorem box12112_18_gram309_run0_eq : (box12112_18_gram308_left.bind (run row12112Orientation.signs 32 0xb1a4a182b432b1324310a2b8b38742969286a8b586b382b3b873b273b263b832b532403164804310b3875386b873b273b263b83265324031b387b873b263b8324381b38753869283b873b173b863b263b372936265328132b2767683728381638632613260322130)) = box12112_18_gram309_run0 := by decide +kernel

private def box12112_18_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram309_run0.bind (run row12112Orientation.signs 20 0xb1a4a182b432b1324310a2b8b38742969286a8b586b382b3b873b273b263b832b532403164804310))).map Grid.toRows)
private def box12112_18_gram309_run32 : Option (Grid 12) := box12112_18_gram309_run32Rows.map Grid.ofRows
private theorem box12112_18_gram309_run32_eq : (box12112_18_gram309_run0.bind (run row12112Orientation.signs 20 0xb1a4a182b432b1324310a2b8b38742969286a8b586b382b3b873b273b263b832b532403164804310)) = box12112_18_gram309_run32 := by decide +kernel

private theorem box12112_18_gram309_run : box12112_18_gram308_left.bind (run row12112Orientation.signs 52 0xb1a4a182b432b1324310a2b8b38742969286a8b586b382b3b873b273b263b832b532403164804310b3875386b873b273b263b83265324031b387b873b263b8324381b38753869283b873b173b863b263b372936265328132b2767683728381638632613260322130) = box12112_18_gram309_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a4a182b432b1324310a2b8b38742969286a8b586b382b3b873b273b263b832b532403164804310b3875386b873b273b263b83265324031b387b873b263b8324381b38753869283b873b173b863b263b372936265328132b2767683728381638632613260322130 box12112_18_gram309_run0_eq (box12112_18_gram309_run32_eq)

def box12112_18_gram309 : Tree 12 := .close 52 0xb1a4a182b432b1324310a2b8b38742969286a8b586b382b3b873b273b263b832b532403164804310b3875386b873b273b263b83265324031b387b873b263b8324381b38753869283b873b173b863b263b372936265328132b2767683728381638632613260322130
private theorem box12112_18_gram309_checked : box12112_18_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram308_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram309_run (by decide +kernel)

private def box12112_18_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram308_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130))).map Grid.toRows)
private def box12112_18_gram310_run0 : Option (Grid 12) := box12112_18_gram310_run0Rows.map Grid.ofRows
private theorem box12112_18_gram310_run0_eq : (box12112_18_gram308_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130)) = box12112_18_gram310_run0 := by decide +kernel

private theorem box12112_18_gram310_run : box12112_18_gram308_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130) = box12112_18_gram310_run0 :=
  box12112_18_gram310_run0_eq

private def box12112_18_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram310_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram310_left : Option (Grid 12) := box12112_18_gram310_leftRows.map Grid.ofRows
private theorem box12112_18_gram310_left_eq : splitChild? row12112Orientation.signs box12112_18_gram310_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram310_left := by decide +kernel

private def box12112_18_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram310_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram310_right : Option (Grid 12) := box12112_18_gram310_rightRows.map Grid.ofRows
private theorem box12112_18_gram310_right_eq : splitChild? row12112Orientation.signs box12112_18_gram310_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram310_right := by decide +kernel

private def box12112_18_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram310_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_18_gram311_run0 : Option (Grid 12) := box12112_18_gram311_run0Rows.map Grid.ofRows
private theorem box12112_18_gram311_run0_eq : (box12112_18_gram310_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_18_gram311_run0 := by decide +kernel

private theorem box12112_18_gram311_run : box12112_18_gram310_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_18_gram311_run0 :=
  box12112_18_gram311_run0_eq

private def box12112_18_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram311_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram311_left : Option (Grid 12) := box12112_18_gram311_leftRows.map Grid.ofRows
private theorem box12112_18_gram311_left_eq : splitChild? row12112Orientation.signs box12112_18_gram311_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram311_left := by decide +kernel

private def box12112_18_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram311_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram311_right : Option (Grid 12) := box12112_18_gram311_rightRows.map Grid.ofRows
private theorem box12112_18_gram311_right_eq : splitChild? row12112Orientation.signs box12112_18_gram311_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram311_right := by decide +kernel

private def box12112_18_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram311_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a182a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821b263b372a251a194b2639182b372513292867283b26365825382b37286328132))).map Grid.toRows)
private def box12112_18_gram312_run0 : Option (Grid 12) := box12112_18_gram312_run0Rows.map Grid.ofRows
private theorem box12112_18_gram312_run0_eq : (box12112_18_gram311_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a182a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821b263b372a251a194b2639182b372513292867283b26365825382b37286328132)) = box12112_18_gram312_run0 := by decide +kernel

private def box12112_18_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram312_run0.bind (run row12112Orientation.signs 2 0x61a4a6b3))).map Grid.toRows)
private def box12112_18_gram312_run32 : Option (Grid 12) := box12112_18_gram312_run32Rows.map Grid.ofRows
private theorem box12112_18_gram312_run32_eq : (box12112_18_gram312_run0.bind (run row12112Orientation.signs 2 0x61a4a6b3)) = box12112_18_gram312_run32 := by decide +kernel

private theorem box12112_18_gram312_run : box12112_18_gram311_left.bind (run row12112Orientation.signs 34 0x61a4a6b3a653a182a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821b263b372a251a194b2639182b372513292867283b26365825382b37286328132) = box12112_18_gram312_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x61a4a6b3a653a182a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821b263b372a251a194b2639182b372513292867283b26365825382b37286328132 box12112_18_gram312_run0_eq (box12112_18_gram312_run32_eq)

def box12112_18_gram312 : Tree 12 := .close 34 0x61a4a6b3a653a182a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821b263b372a251a194b2639182b372513292867283b26365825382b37286328132
private theorem box12112_18_gram312_checked : box12112_18_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram312_run (by decide +kernel)

private def box12112_18_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram311_right.bind (run row12112Orientation.signs 15 0x619464828452423143814251549642859563958265829182518286328132))).map Grid.toRows)
private def box12112_18_gram313_run0 : Option (Grid 12) := box12112_18_gram313_run0Rows.map Grid.ofRows
private theorem box12112_18_gram313_run0_eq : (box12112_18_gram311_right.bind (run row12112Orientation.signs 15 0x619464828452423143814251549642859563958265829182518286328132)) = box12112_18_gram313_run0 := by decide +kernel

private theorem box12112_18_gram313_run : box12112_18_gram311_right.bind (run row12112Orientation.signs 15 0x619464828452423143814251549642859563958265829182518286328132) = box12112_18_gram313_run0 :=
  box12112_18_gram313_run0_eq

def box12112_18_gram313 : Tree 12 := .close 15 0x619464828452423143814251549642859563958265829182518286328132
private theorem box12112_18_gram313_checked : box12112_18_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram311_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram313_run (by decide +kernel)

def box12112_18_gram311 : Tree 12 := .split 2 0x65326132 2 8 (-103808708221116) box12112_18_gram312 box12112_18_gram313
private theorem box12112_18_gram311_checked : box12112_18_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram310_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram311_run box12112_18_gram311_left_eq box12112_18_gram311_right_eq box12112_18_gram312_checked box12112_18_gram313_checked

private def box12112_18_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram310_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b8739182a152b832b532b1325132a251b38753869286a285a194b8738673b26381639182a152b83265325132b38753869286a8b5a28576b3b8738673b563b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b372863265326132))).map Grid.toRows)
private def box12112_18_gram314_run0 : Option (Grid 12) := box12112_18_gram314_run0Rows.map Grid.ofRows
private theorem box12112_18_gram314_run0_eq : (box12112_18_gram310_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b8739182a152b832b532b1325132a251b38753869286a285a194b8738673b26381639182a152b83265325132b38753869286a8b5a28576b3b8738673b563b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b372863265326132)) = box12112_18_gram314_run0 := by decide +kernel

private def box12112_18_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram314_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b8739182a152b832b532b1325132a251b38753869286a285a194b8738673b26381639182a152b83265325132b38753869286a8b5a28576b3b8738673b563b2638163b832))).map Grid.toRows)
private def box12112_18_gram314_run32 : Option (Grid 12) := box12112_18_gram314_run32Rows.map Grid.ofRows
private theorem box12112_18_gram314_run32_eq : (box12112_18_gram314_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b8739182a152b832b532b1325132a251b38753869286a285a194b8738673b26381639182a152b83265325132b38753869286a8b5a28576b3b8738673b563b2638163b832)) = box12112_18_gram314_run32 := by decide +kernel

private def box12112_18_gram314_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram314_run32.bind (run row12112Orientation.signs 7 0x51baa1b8a8b5b1a5a194b8739182))).map Grid.toRows)
private def box12112_18_gram314_run64 : Option (Grid 12) := box12112_18_gram314_run64Rows.map Grid.ofRows
private theorem box12112_18_gram314_run64_eq : (box12112_18_gram314_run32.bind (run row12112Orientation.signs 7 0x51baa1b8a8b5b1a5a194b8739182)) = box12112_18_gram314_run64 := by decide +kernel

private theorem box12112_18_gram314_run : box12112_18_gram310_right.bind (run row12112Orientation.signs 71 0x51baa1b8a8b5b1a5a194b8739182a152b832b532b1325132a251b38753869286a285a194b8738673b26381639182a152b83265325132b38753869286a8b5a28576b3b8738673b563b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b372863265326132) = box12112_18_gram314_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0x51baa1b8a8b5b1a5a194b8739182a152b832b532b1325132a251b38753869286a285a194b8738673b26381639182a152b83265325132b38753869286a8b5a28576b3b8738673b563b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b372863265326132 box12112_18_gram314_run0_eq (run_from_eq row12112Orientation.signs 32 7 0x51baa1b8a8b5b1a5a194b8739182a152b832b532b1325132a251b38753869286a285a194b8738673b26381639182a152b83265325132b38753869286a8b5a28576b3b8738673b563b2638163b832 box12112_18_gram314_run32_eq (box12112_18_gram314_run64_eq))

def box12112_18_gram314 : Tree 12 := .close 71 0x51baa1b8a8b5b1a5a194b8739182a152b832b532b1325132a251b38753869286a285a194b8738673b26381639182a152b83265325132b38753869286a8b5a28576b3b8738673b563b2638163b8326532b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b372863265326132
private theorem box12112_18_gram314_checked : box12112_18_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram310_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram314_run (by decide +kernel)

def box12112_18_gram310 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b3728132b263b37281525132b27692837283b2639362b1625162613292712130 3 6 (-42788507160522) box12112_18_gram311 box12112_18_gram314
private theorem box12112_18_gram310_checked : box12112_18_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram308_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram310_run box12112_18_gram310_left_eq box12112_18_gram310_right_eq box12112_18_gram311_checked box12112_18_gram314_checked

def box12112_18_gram308 : Tree 12 := .split 4 0x9286768372838632 2 3 (39469235746160) box12112_18_gram309 box12112_18_gram310
private theorem box12112_18_gram308_checked : box12112_18_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram307_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram308_run box12112_18_gram308_left_eq box12112_18_gram308_right_eq box12112_18_gram309_checked box12112_18_gram310_checked

private def box12112_18_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram307_right.bind (run row12112Orientation.signs 26 0x82b682b3b283b873b263b387b873b863b387b873b863b387b873b863b387b873b863b832b387b873b832b376b276768372838632))).map Grid.toRows)
private def box12112_18_gram315_run0 : Option (Grid 12) := box12112_18_gram315_run0Rows.map Grid.ofRows
private theorem box12112_18_gram315_run0_eq : (box12112_18_gram307_right.bind (run row12112Orientation.signs 26 0x82b682b3b283b873b263b387b873b863b387b873b863b387b873b863b387b873b863b832b387b873b832b376b276768372838632)) = box12112_18_gram315_run0 := by decide +kernel

private theorem box12112_18_gram315_run : box12112_18_gram307_right.bind (run row12112Orientation.signs 26 0x82b682b3b283b873b263b387b873b863b387b873b863b387b873b863b387b873b863b832b387b873b832b376b276768372838632) = box12112_18_gram315_run0 :=
  box12112_18_gram315_run0_eq

def box12112_18_gram315 : Tree 12 := .close 26 0x82b682b3b283b873b263b387b873b863b387b873b863b387b873b863b387b873b863b832b387b873b832b376b276768372838632
private theorem box12112_18_gram315_checked : box12112_18_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram307_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram315_run (by decide +kernel)

def box12112_18_gram307 : Tree 12 := .split 3 0x865265326130 2 8 (-92309950884087) box12112_18_gram308 box12112_18_gram315
private theorem box12112_18_gram307_checked : box12112_18_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram307_run box12112_18_gram307_left_eq box12112_18_gram307_right_eq box12112_18_gram308_checked box12112_18_gram315_checked

def box12112_18_gram295 : Tree 12 := .split 3 0x865265326032 3 6 (-54697365799326) box12112_18_gram296 box12112_18_gram307
theorem box12112_18_gram295_checked : box12112_18_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram294_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram295_run box12112_18_gram295_left_eq box12112_18_gram295_right_eq box12112_18_gram296_checked box12112_18_gram307_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
