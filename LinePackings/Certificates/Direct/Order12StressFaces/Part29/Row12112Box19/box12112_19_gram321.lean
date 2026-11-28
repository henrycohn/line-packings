module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram320_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_19_gram321_run0 : Option (Grid 12) := box12112_19_gram321_run0Rows.map Grid.ofRows
private theorem box12112_19_gram321_run0_eq : (box12112_19_gram320_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_19_gram321_run0 := by decide +kernel

private theorem box12112_19_gram321_run : box12112_19_gram320_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_19_gram321_run0 :=
  box12112_19_gram321_run0_eq

private def box12112_19_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram321_run0 0 0 3 6 (-54195792629854) false).map Grid.toRows)
private def box12112_19_gram321_left : Option (Grid 12) := box12112_19_gram321_leftRows.map Grid.ofRows
private theorem box12112_19_gram321_left_eq : splitChild? row12112Orientation.signs box12112_19_gram321_run0 0 0 3 6 (-54195792629854) false = box12112_19_gram321_left := by decide +kernel

private def box12112_19_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram321_run0 0 0 3 6 (-54195792629854) true).map Grid.toRows)
private def box12112_19_gram321_right : Option (Grid 12) := box12112_19_gram321_rightRows.map Grid.ofRows
private theorem box12112_19_gram321_right_eq : splitChild? row12112Orientation.signs box12112_19_gram321_run0 0 0 3 6 (-54195792629854) true = box12112_19_gram321_right := by decide +kernel

private def box12112_19_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram321_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_19_gram322_run0 : Option (Grid 12) := box12112_19_gram322_run0Rows.map Grid.ofRows
private theorem box12112_19_gram322_run0_eq : (box12112_19_gram321_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_19_gram322_run0 := by decide +kernel

private theorem box12112_19_gram322_run : box12112_19_gram321_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_19_gram322_run0 :=
  box12112_19_gram322_run0_eq

private def box12112_19_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram322_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram322_left : Option (Grid 12) := box12112_19_gram322_leftRows.map Grid.ofRows
private theorem box12112_19_gram322_left_eq : splitChild? row12112Orientation.signs box12112_19_gram322_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram322_left := by decide +kernel

private def box12112_19_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram322_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram322_right : Option (Grid 12) := box12112_19_gram322_rightRows.map Grid.ofRows
private theorem box12112_19_gram322_right_eq : splitChild? row12112Orientation.signs box12112_19_gram322_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram322_right := by decide +kernel

private def box12112_19_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram322_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram323_run0 : Option (Grid 12) := box12112_19_gram323_run0Rows.map Grid.ofRows
private theorem box12112_19_gram323_run0_eq : (box12112_19_gram322_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram323_run0 := by decide +kernel

private theorem box12112_19_gram323_run : box12112_19_gram322_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram323_run0 :=
  box12112_19_gram323_run0_eq

private def box12112_19_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram323_run0 0 0 2 3 (39979169825334) false).map Grid.toRows)
private def box12112_19_gram323_left : Option (Grid 12) := box12112_19_gram323_leftRows.map Grid.ofRows
private theorem box12112_19_gram323_left_eq : splitChild? row12112Orientation.signs box12112_19_gram323_run0 0 0 2 3 (39979169825334) false = box12112_19_gram323_left := by decide +kernel

private def box12112_19_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram323_run0 0 0 2 3 (39979169825334) true).map Grid.toRows)
private def box12112_19_gram323_right : Option (Grid 12) := box12112_19_gram323_rightRows.map Grid.ofRows
private theorem box12112_19_gram323_right_eq : splitChild? row12112Orientation.signs box12112_19_gram323_run0 0 0 2 3 (39979169825334) true = box12112_19_gram323_right := by decide +kernel

private def box12112_19_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram323_left.bind (run row12112Orientation.signs 32 0x843243966483438284314321426364324281843143214263432142634310429642314031648043104296843140316480431040314310403193624381928393628132928681638632613260322130))).map Grid.toRows)
private def box12112_19_gram324_run0 : Option (Grid 12) := box12112_19_gram324_run0Rows.map Grid.ofRows
private theorem box12112_19_gram324_run0_eq : (box12112_19_gram323_left.bind (run row12112Orientation.signs 32 0x843243966483438284314321426364324281843143214263432142634310429642314031648043104296843140316480431040314310403193624381928393628132928681638632613260322130)) = box12112_19_gram324_run0 := by decide +kernel

private def box12112_19_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram324_run0.bind (run row12112Orientation.signs 7 0x8432439664834382843143214263))).map Grid.toRows)
private def box12112_19_gram324_run32 : Option (Grid 12) := box12112_19_gram324_run32Rows.map Grid.ofRows
private theorem box12112_19_gram324_run32_eq : (box12112_19_gram324_run0.bind (run row12112Orientation.signs 7 0x8432439664834382843143214263)) = box12112_19_gram324_run32 := by decide +kernel

private theorem box12112_19_gram324_run : box12112_19_gram323_left.bind (run row12112Orientation.signs 39 0x843243966483438284314321426364324281843143214263432142634310429642314031648043104296843140316480431040314310403193624381928393628132928681638632613260322130) = box12112_19_gram324_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x843243966483438284314321426364324281843143214263432142634310429642314031648043104296843140316480431040314310403193624381928393628132928681638632613260322130 box12112_19_gram324_run0_eq (box12112_19_gram324_run32_eq)

def box12112_19_gram324 : Tree 12 := .close 39 0x843243966483438284314321426364324281843143214263432142634310429642314031648043104296843140316480431040314310403193624381928393628132928681638632613260322130
private theorem box12112_19_gram324_checked : box12112_19_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram323_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram324_run (by decide +kernel)

private def box12112_19_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram323_right.bind (run row12112Orientation.signs 9 0x956292835382936251626532613292712130))).map Grid.toRows)
private def box12112_19_gram325_run0 : Option (Grid 12) := box12112_19_gram325_run0Rows.map Grid.ofRows
private theorem box12112_19_gram325_run0_eq : (box12112_19_gram323_right.bind (run row12112Orientation.signs 9 0x956292835382936251626532613292712130)) = box12112_19_gram325_run0 := by decide +kernel

private theorem box12112_19_gram325_run : box12112_19_gram323_right.bind (run row12112Orientation.signs 9 0x956292835382936251626532613292712130) = box12112_19_gram325_run0 :=
  box12112_19_gram325_run0_eq

private def box12112_19_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram325_run0 0 0 3 6 (-66090248758840) false).map Grid.toRows)
private def box12112_19_gram325_left : Option (Grid 12) := box12112_19_gram325_leftRows.map Grid.ofRows
private theorem box12112_19_gram325_left_eq : splitChild? row12112Orientation.signs box12112_19_gram325_run0 0 0 3 6 (-66090248758840) false = box12112_19_gram325_left := by decide +kernel

private def box12112_19_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram325_run0 0 0 3 6 (-66090248758840) true).map Grid.toRows)
private def box12112_19_gram325_right : Option (Grid 12) := box12112_19_gram325_rightRows.map Grid.ofRows
private theorem box12112_19_gram325_right_eq : splitChild? row12112Orientation.signs box12112_19_gram325_run0 0 0 3 6 (-66090248758840) true = box12112_19_gram325_right := by decide +kernel

private def box12112_19_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram325_left.bind (run row12112Orientation.signs 9 0x986286526598829692869285956386326532))).map Grid.toRows)
private def box12112_19_gram326_run0 : Option (Grid 12) := box12112_19_gram326_run0Rows.map Grid.ofRows
private theorem box12112_19_gram326_run0_eq : (box12112_19_gram325_left.bind (run row12112Orientation.signs 9 0x986286526598829692869285956386326532)) = box12112_19_gram326_run0 := by decide +kernel

private theorem box12112_19_gram326_run : box12112_19_gram325_left.bind (run row12112Orientation.signs 9 0x986286526598829692869285956386326532) = box12112_19_gram326_run0 :=
  box12112_19_gram326_run0_eq

def box12112_19_gram326 : Tree 12 := .close 9 0x986286526598829692869285956386326532
private theorem box12112_19_gram326_checked : box12112_19_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram325_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram326_run (by decide +kernel)

private theorem box12112_19_gram327_run : box12112_19_gram325_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram325_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram325_right

private def box12112_19_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram325_right 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram327_left : Option (Grid 12) := box12112_19_gram327_leftRows.map Grid.ofRows
private theorem box12112_19_gram327_left_eq : splitChild? row12112Orientation.signs box12112_19_gram325_right 0 0 2 8 (-104195473702613) false = box12112_19_gram327_left := by decide +kernel

private def box12112_19_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram325_right 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram327_right : Option (Grid 12) := box12112_19_gram327_rightRows.map Grid.ofRows
private theorem box12112_19_gram327_right_eq : splitChild? row12112Orientation.signs box12112_19_gram325_right 0 0 2 8 (-104195473702613) true = box12112_19_gram327_right := by decide +kernel

private def box12112_19_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram327_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632))).map Grid.toRows)
private def box12112_19_gram328_run0 : Option (Grid 12) := box12112_19_gram328_run0Rows.map Grid.ofRows
private theorem box12112_19_gram328_run0_eq : (box12112_19_gram327_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632)) = box12112_19_gram328_run0 := by decide +kernel

private theorem box12112_19_gram328_run : box12112_19_gram327_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632) = box12112_19_gram328_run0 :=
  box12112_19_gram328_run0_eq

def box12112_19_gram328 : Tree 12 := .close 7 0x8296928692859563958265828632
private theorem box12112_19_gram328_checked : box12112_19_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram328_run (by decide +kernel)

private def box12112_19_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram327_right.bind (run row12112Orientation.signs 15 0x619464828452423143814251549642859563658253829182518286328132))).map Grid.toRows)
private def box12112_19_gram329_run0 : Option (Grid 12) := box12112_19_gram329_run0Rows.map Grid.ofRows
private theorem box12112_19_gram329_run0_eq : (box12112_19_gram327_right.bind (run row12112Orientation.signs 15 0x619464828452423143814251549642859563658253829182518286328132)) = box12112_19_gram329_run0 := by decide +kernel

private theorem box12112_19_gram329_run : box12112_19_gram327_right.bind (run row12112Orientation.signs 15 0x619464828452423143814251549642859563658253829182518286328132) = box12112_19_gram329_run0 :=
  box12112_19_gram329_run0_eq

def box12112_19_gram329 : Tree 12 := .close 15 0x619464828452423143814251549642859563658253829182518286328132
private theorem box12112_19_gram329_checked : box12112_19_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram329_run (by decide +kernel)

def box12112_19_gram327 : Tree 12 := .split 0 0x0 2 8 (-104195473702613) box12112_19_gram328 box12112_19_gram329
private theorem box12112_19_gram327_checked : box12112_19_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram325_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram327_run box12112_19_gram327_left_eq box12112_19_gram327_right_eq box12112_19_gram328_checked box12112_19_gram329_checked

def box12112_19_gram325 : Tree 12 := .split 9 0x956292835382936251626532613292712130 3 6 (-66090248758840) box12112_19_gram326 box12112_19_gram327
private theorem box12112_19_gram325_checked : box12112_19_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram325_run box12112_19_gram325_left_eq box12112_19_gram325_right_eq box12112_19_gram326_checked box12112_19_gram327_checked

def box12112_19_gram323 : Tree 12 := .split 1 0x7283 2 3 (39979169825334) box12112_19_gram324 box12112_19_gram325
private theorem box12112_19_gram323_checked : box12112_19_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram323_run box12112_19_gram323_left_eq box12112_19_gram323_right_eq box12112_19_gram324_checked box12112_19_gram325_checked

private def box12112_19_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram322_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_19_gram330_run0 : Option (Grid 12) := box12112_19_gram330_run0Rows.map Grid.ofRows
private theorem box12112_19_gram330_run0_eq : (box12112_19_gram322_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_19_gram330_run0 := by decide +kernel

private theorem box12112_19_gram330_run : box12112_19_gram322_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_19_gram330_run0 :=
  box12112_19_gram330_run0_eq

private def box12112_19_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram330_run0 0 0 2 3 (39979169825334) false).map Grid.toRows)
private def box12112_19_gram330_left : Option (Grid 12) := box12112_19_gram330_leftRows.map Grid.ofRows
private theorem box12112_19_gram330_left_eq : splitChild? row12112Orientation.signs box12112_19_gram330_run0 0 0 2 3 (39979169825334) false = box12112_19_gram330_left := by decide +kernel

private def box12112_19_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram330_run0 0 0 2 3 (39979169825334) true).map Grid.toRows)
private def box12112_19_gram330_right : Option (Grid 12) := box12112_19_gram330_rightRows.map Grid.ofRows
private theorem box12112_19_gram330_right_eq : splitChild? row12112Orientation.signs box12112_19_gram330_run0 0 0 2 3 (39979169825334) true = box12112_19_gram330_right := by decide +kernel

private def box12112_19_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram330_left.bind (run row12112Orientation.signs 20 0xb273b263b36263b7b3877683b873b27363b7b3877683b873b832863263b7b376b276768372838632))).map Grid.toRows)
private def box12112_19_gram331_run0 : Option (Grid 12) := box12112_19_gram331_run0Rows.map Grid.ofRows
private theorem box12112_19_gram331_run0_eq : (box12112_19_gram330_left.bind (run row12112Orientation.signs 20 0xb273b263b36263b7b3877683b873b27363b7b3877683b873b832863263b7b376b276768372838632)) = box12112_19_gram331_run0 := by decide +kernel

private theorem box12112_19_gram331_run : box12112_19_gram330_left.bind (run row12112Orientation.signs 20 0xb273b263b36263b7b3877683b873b27363b7b3877683b873b832863263b7b376b276768372838632) = box12112_19_gram331_run0 :=
  box12112_19_gram331_run0_eq

def box12112_19_gram331 : Tree 12 := .close 20 0xb273b263b36263b7b3877683b873b27363b7b3877683b873b832863263b7b376b276768372838632
private theorem box12112_19_gram331_checked : box12112_19_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram330_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram331_run (by decide +kernel)

private def box12112_19_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram330_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_19_gram332_run0 : Option (Grid 12) := box12112_19_gram332_run0Rows.map Grid.ofRows
private theorem box12112_19_gram332_run0_eq : (box12112_19_gram330_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_19_gram332_run0 := by decide +kernel

private theorem box12112_19_gram332_run : box12112_19_gram330_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_19_gram332_run0 :=
  box12112_19_gram332_run0_eq

def box12112_19_gram332 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_19_gram332_checked : box12112_19_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram330_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram332_run (by decide +kernel)

def box12112_19_gram330 : Tree 12 := .split 3 0x863242858652 2 3 (39979169825334) box12112_19_gram331 box12112_19_gram332
private theorem box12112_19_gram330_checked : box12112_19_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram322_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram330_run box12112_19_gram330_left_eq box12112_19_gram330_right_eq box12112_19_gram331_checked box12112_19_gram332_checked

def box12112_19_gram322 : Tree 12 := .split 2 0x61306032 2 8 (-92719166090921) box12112_19_gram323 box12112_19_gram330
private theorem box12112_19_gram322_checked : box12112_19_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram322_run box12112_19_gram322_left_eq box12112_19_gram322_right_eq box12112_19_gram323_checked box12112_19_gram330_checked

private def box12112_19_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram321_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_19_gram333_run0 : Option (Grid 12) := box12112_19_gram333_run0Rows.map Grid.ofRows
private theorem box12112_19_gram333_run0_eq : (box12112_19_gram321_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_19_gram333_run0 := by decide +kernel

private theorem box12112_19_gram333_run : box12112_19_gram321_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_19_gram333_run0 :=
  box12112_19_gram333_run0_eq

private def box12112_19_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram333_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram333_left : Option (Grid 12) := box12112_19_gram333_leftRows.map Grid.ofRows
private theorem box12112_19_gram333_left_eq : splitChild? row12112Orientation.signs box12112_19_gram333_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram333_left := by decide +kernel

private def box12112_19_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram333_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram333_right : Option (Grid 12) := box12112_19_gram333_rightRows.map Grid.ofRows
private theorem box12112_19_gram333_right_eq : splitChild? row12112Orientation.signs box12112_19_gram333_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram333_right := by decide +kernel

private def box12112_19_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram333_left.bind (run row12112Orientation.signs 3 0x768372838632))).map Grid.toRows)
private def box12112_19_gram334_run0 : Option (Grid 12) := box12112_19_gram334_run0Rows.map Grid.ofRows
private theorem box12112_19_gram334_run0_eq : (box12112_19_gram333_left.bind (run row12112Orientation.signs 3 0x768372838632)) = box12112_19_gram334_run0 := by decide +kernel

private theorem box12112_19_gram334_run : box12112_19_gram333_left.bind (run row12112Orientation.signs 3 0x768372838632) = box12112_19_gram334_run0 :=
  box12112_19_gram334_run0_eq

private def box12112_19_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram334_run0 0 0 2 3 (39979169825334) false).map Grid.toRows)
private def box12112_19_gram334_left : Option (Grid 12) := box12112_19_gram334_leftRows.map Grid.ofRows
private theorem box12112_19_gram334_left_eq : splitChild? row12112Orientation.signs box12112_19_gram334_run0 0 0 2 3 (39979169825334) false = box12112_19_gram334_left := by decide +kernel

private def box12112_19_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram334_run0 0 0 2 3 (39979169825334) true).map Grid.toRows)
private def box12112_19_gram334_right : Option (Grid 12) := box12112_19_gram334_rightRows.map Grid.ofRows
private theorem box12112_19_gram334_right_eq : splitChild? row12112Orientation.signs box12112_19_gram334_run0 0 0 2 3 (39979169825334) true = box12112_19_gram334_right := by decide +kernel

private def box12112_19_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram334_left.bind (run row12112Orientation.signs 32 0x41baa1b8a8b5b1a4b873b463a182b832b532b432b13281326481843164804310b387429653869286a8b586b3a2b382b3b873b273b263b832b5328431403164804310a3b8a3b7b387b873b273b263b8324031b387b873b263b8324381b387b873b173b863b263b37265328132b2767683728381635382863261322130))).map Grid.toRows)
private def box12112_19_gram335_run0 : Option (Grid 12) := box12112_19_gram335_run0Rows.map Grid.ofRows
private theorem box12112_19_gram335_run0_eq : (box12112_19_gram334_left.bind (run row12112Orientation.signs 32 0x41baa1b8a8b5b1a4b873b463a182b832b532b432b13281326481843164804310b387429653869286a8b586b3a2b382b3b873b273b263b832b5328431403164804310a3b8a3b7b387b873b273b263b8324031b387b873b263b8324381b387b873b173b863b263b37265328132b2767683728381635382863261322130)) = box12112_19_gram335_run0 := by decide +kernel

private def box12112_19_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram335_run0.bind (run row12112Orientation.signs 30 0x41baa1b8a8b5b1a4b873b463a182b832b532b432b13281326481843164804310b387429653869286a8b586b3a2b382b3b873b273b263b832b5328431))).map Grid.toRows)
private def box12112_19_gram335_run32 : Option (Grid 12) := box12112_19_gram335_run32Rows.map Grid.ofRows
private theorem box12112_19_gram335_run32_eq : (box12112_19_gram335_run0.bind (run row12112Orientation.signs 30 0x41baa1b8a8b5b1a4b873b463a182b832b532b432b13281326481843164804310b387429653869286a8b586b3a2b382b3b873b273b263b832b5328431)) = box12112_19_gram335_run32 := by decide +kernel

private theorem box12112_19_gram335_run : box12112_19_gram334_left.bind (run row12112Orientation.signs 62 0x41baa1b8a8b5b1a4b873b463a182b832b532b432b13281326481843164804310b387429653869286a8b586b3a2b382b3b873b273b263b832b5328431403164804310a3b8a3b7b387b873b273b263b8324031b387b873b263b8324381b387b873b173b863b263b37265328132b2767683728381635382863261322130) = box12112_19_gram335_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x41baa1b8a8b5b1a4b873b463a182b832b532b432b13281326481843164804310b387429653869286a8b586b3a2b382b3b873b273b263b832b5328431403164804310a3b8a3b7b387b873b273b263b8324031b387b873b263b8324381b387b873b173b863b263b37265328132b2767683728381635382863261322130 box12112_19_gram335_run0_eq (box12112_19_gram335_run32_eq)

def box12112_19_gram335 : Tree 12 := .close 62 0x41baa1b8a8b5b1a4b873b463a182b832b532b432b13281326481843164804310b387429653869286a8b586b3a2b382b3b873b273b263b832b5328431403164804310a3b8a3b7b387b873b273b263b8324031b387b873b263b8324381b387b873b173b863b263b37265328132b2767683728381635382863261322130
private theorem box12112_19_gram335_checked : box12112_19_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram334_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram335_run (by decide +kernel)

private def box12112_19_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram334_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37281525132b276928372839362b1625162613292712130))).map Grid.toRows)
private def box12112_19_gram336_run0 : Option (Grid 12) := box12112_19_gram336_run0Rows.map Grid.ofRows
private theorem box12112_19_gram336_run0_eq : (box12112_19_gram334_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37281525132b276928372839362b1625162613292712130)) = box12112_19_gram336_run0 := by decide +kernel

private theorem box12112_19_gram336_run : box12112_19_gram334_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37281525132b276928372839362b1625162613292712130) = box12112_19_gram336_run0 :=
  box12112_19_gram336_run0_eq

private def box12112_19_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram336_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram336_left : Option (Grid 12) := box12112_19_gram336_leftRows.map Grid.ofRows
private theorem box12112_19_gram336_left_eq : splitChild? row12112Orientation.signs box12112_19_gram336_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram336_left := by decide +kernel

private def box12112_19_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram336_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram336_right : Option (Grid 12) := box12112_19_gram336_rightRows.map Grid.ofRows
private theorem box12112_19_gram336_right_eq : splitChild? row12112Orientation.signs box12112_19_gram336_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram336_right := by decide +kernel

private def box12112_19_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram336_left.bind (run row12112Orientation.signs 3 0x936265326132))).map Grid.toRows)
private def box12112_19_gram337_run0 : Option (Grid 12) := box12112_19_gram337_run0Rows.map Grid.ofRows
private theorem box12112_19_gram337_run0_eq : (box12112_19_gram336_left.bind (run row12112Orientation.signs 3 0x936265326132)) = box12112_19_gram337_run0 := by decide +kernel

private theorem box12112_19_gram337_run : box12112_19_gram336_left.bind (run row12112Orientation.signs 3 0x936265326132) = box12112_19_gram337_run0 :=
  box12112_19_gram337_run0_eq

private def box12112_19_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram337_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram337_left : Option (Grid 12) := box12112_19_gram337_leftRows.map Grid.ofRows
private theorem box12112_19_gram337_left_eq : splitChild? row12112Orientation.signs box12112_19_gram337_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram337_left := by decide +kernel

private def box12112_19_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram337_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram337_right : Option (Grid 12) := box12112_19_gram337_rightRows.map Grid.ofRows
private theorem box12112_19_gram337_right_eq : splitChild? row12112Orientation.signs box12112_19_gram337_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram337_right := by decide +kernel

private def box12112_19_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram337_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a132a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821a285b263b372a821b263b372a251a194b2639182b3729286728365825382518286328132))).map Grid.toRows)
private def box12112_19_gram338_run0 : Option (Grid 12) := box12112_19_gram338_run0Rows.map Grid.ofRows
private theorem box12112_19_gram338_run0_eq : (box12112_19_gram337_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a132a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821a285b263b372a821b263b372a251a194b2639182b3729286728365825382518286328132)) = box12112_19_gram338_run0 := by decide +kernel

private def box12112_19_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram338_run0.bind (run row12112Orientation.signs 4 0x61a4a6b3a653a132))).map Grid.toRows)
private def box12112_19_gram338_run32 : Option (Grid 12) := box12112_19_gram338_run32Rows.map Grid.ofRows
private theorem box12112_19_gram338_run32_eq : (box12112_19_gram338_run0.bind (run row12112Orientation.signs 4 0x61a4a6b3a653a132)) = box12112_19_gram338_run32 := by decide +kernel

private theorem box12112_19_gram338_run : box12112_19_gram337_left.bind (run row12112Orientation.signs 36 0x61a4a6b3a653a132a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821a285b263b372a821b263b372a251a194b2639182b3729286728365825382518286328132) = box12112_19_gram338_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x61a4a6b3a653a132a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821a285b263b372a821b263b372a251a194b2639182b3729286728365825382518286328132 box12112_19_gram338_run0_eq (box12112_19_gram338_run32_eq)

def box12112_19_gram338 : Tree 12 := .close 36 0x61a4a6b3a653a132a321a3b6a685a285a182a352a821a8b5a285b873b563b372b832a821a285b263b372a821b263b372a251a194b2639182b3729286728365825382518286328132
private theorem box12112_19_gram338_checked : box12112_19_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram338_run (by decide +kernel)

private def box12112_19_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram337_right.bind (run row12112Orientation.signs 19 0x6194648284524231431043814251405154964285956395826582538291825182508286328132))).map Grid.toRows)
private def box12112_19_gram339_run0 : Option (Grid 12) := box12112_19_gram339_run0Rows.map Grid.ofRows
private theorem box12112_19_gram339_run0_eq : (box12112_19_gram337_right.bind (run row12112Orientation.signs 19 0x6194648284524231431043814251405154964285956395826582538291825182508286328132)) = box12112_19_gram339_run0 := by decide +kernel

private theorem box12112_19_gram339_run : box12112_19_gram337_right.bind (run row12112Orientation.signs 19 0x6194648284524231431043814251405154964285956395826582538291825182508286328132) = box12112_19_gram339_run0 :=
  box12112_19_gram339_run0_eq

def box12112_19_gram339 : Tree 12 := .close 19 0x6194648284524231431043814251405154964285956395826582538291825182508286328132
private theorem box12112_19_gram339_checked : box12112_19_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram337_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram339_run (by decide +kernel)

def box12112_19_gram337 : Tree 12 := .split 3 0x936265326132 2 8 (-104195473702613) box12112_19_gram338 box12112_19_gram339
private theorem box12112_19_gram337_checked : box12112_19_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram337_run box12112_19_gram337_left_eq box12112_19_gram337_right_eq box12112_19_gram338_checked box12112_19_gram339_checked

private def box12112_19_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram336_right.bind (run row12112Orientation.signs 32 0xb38753869286a2858673b832a8b576b3b873b2638163b5326532b3875386b8738673b263b8326532b387538676b3b8738673b263b832b38776b3b873b263b8326532b3875386b873b263b8326532b387b8738673b263b832b38776b3b873b263b387b873b863b387b873b863b387b873b863b387b873b863b37286326132))).map Grid.toRows)
private def box12112_19_gram340_run0 : Option (Grid 12) := box12112_19_gram340_run0Rows.map Grid.ofRows
private theorem box12112_19_gram340_run0_eq : (box12112_19_gram336_right.bind (run row12112Orientation.signs 32 0xb38753869286a2858673b832a8b576b3b873b2638163b5326532b3875386b8738673b263b8326532b387538676b3b8738673b263b832b38776b3b873b263b8326532b3875386b873b263b8326532b387b8738673b263b832b38776b3b873b263b387b873b863b387b873b863b387b873b863b387b873b863b37286326132)) = box12112_19_gram340_run0 := by decide +kernel

private def box12112_19_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram340_run0.bind (run row12112Orientation.signs 31 0xb38753869286a2858673b832a8b576b3b873b2638163b5326532b3875386b8738673b263b8326532b387538676b3b8738673b263b832b38776b3b873b263))).map Grid.toRows)
private def box12112_19_gram340_run32 : Option (Grid 12) := box12112_19_gram340_run32Rows.map Grid.ofRows
private theorem box12112_19_gram340_run32_eq : (box12112_19_gram340_run0.bind (run row12112Orientation.signs 31 0xb38753869286a2858673b832a8b576b3b873b2638163b5326532b3875386b8738673b263b8326532b387538676b3b8738673b263b832b38776b3b873b263)) = box12112_19_gram340_run32 := by decide +kernel

private theorem box12112_19_gram340_run : box12112_19_gram336_right.bind (run row12112Orientation.signs 63 0xb38753869286a2858673b832a8b576b3b873b2638163b5326532b3875386b8738673b263b8326532b387538676b3b8738673b263b832b38776b3b873b263b8326532b3875386b873b263b8326532b387b8738673b263b832b38776b3b873b263b387b873b863b387b873b863b387b873b863b387b873b863b37286326132) = box12112_19_gram340_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xb38753869286a2858673b832a8b576b3b873b2638163b5326532b3875386b8738673b263b8326532b387538676b3b8738673b263b832b38776b3b873b263b8326532b3875386b873b263b8326532b387b8738673b263b832b38776b3b873b263b387b873b863b387b873b863b387b873b863b387b873b863b37286326132 box12112_19_gram340_run0_eq (box12112_19_gram340_run32_eq)

private def box12112_19_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram340_run32 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram340_left : Option (Grid 12) := box12112_19_gram340_leftRows.map Grid.ofRows
private theorem box12112_19_gram340_left_eq : splitChild? row12112Orientation.signs box12112_19_gram340_run32 0 0 2 8 (-104195473702613) false = box12112_19_gram340_left := by decide +kernel

private def box12112_19_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram340_run32 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram340_right : Option (Grid 12) := box12112_19_gram340_rightRows.map Grid.ofRows
private theorem box12112_19_gram340_right_eq : splitChild? row12112Orientation.signs box12112_19_gram340_run32 0 0 2 8 (-104195473702613) true = box12112_19_gram340_right := by decide +kernel

private def box12112_19_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram340_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182a152b13281325132))).map Grid.toRows)
private def box12112_19_gram341_run0 : Option (Grid 12) := box12112_19_gram341_run0Rows.map Grid.ofRows
private theorem box12112_19_gram341_run0_eq : (box12112_19_gram340_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182a152b13281325132)) = box12112_19_gram341_run0 := by decide +kernel

private theorem box12112_19_gram341_run : box12112_19_gram340_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182a152b13281325132) = box12112_19_gram341_run0 :=
  box12112_19_gram341_run0_eq

def box12112_19_gram341 : Tree 12 := .close 11 0xb1a5a194b5636582538291825182a152b13281325132
private theorem box12112_19_gram341_checked : box12112_19_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram341_run (by decide +kernel)

private def box12112_19_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram340_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182a1528632b13281325132))).map Grid.toRows)
private def box12112_19_gram342_run0 : Option (Grid 12) := box12112_19_gram342_run0Rows.map Grid.ofRows
private theorem box12112_19_gram342_run0_eq : (box12112_19_gram340_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182a1528632b13281325132)) = box12112_19_gram342_run0 := by decide +kernel

private theorem box12112_19_gram342_run : box12112_19_gram340_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182a1528632b13281325132) = box12112_19_gram342_run0 :=
  box12112_19_gram342_run0_eq

def box12112_19_gram342 : Tree 12 := .close 12 0xb1a5a194b5636582538291825182a1528632b13281325132
private theorem box12112_19_gram342_checked : box12112_19_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram342_run (by decide +kernel)

def box12112_19_gram340 : Tree 12 := .split 63 0xb38753869286a2858673b832a8b576b3b873b2638163b5326532b3875386b8738673b263b8326532b387538676b3b8738673b263b832b38776b3b873b263b8326532b3875386b873b263b8326532b387b8738673b263b832b38776b3b873b263b387b873b863b387b873b863b387b873b863b387b873b863b37286326132 2 8 (-104195473702613) box12112_19_gram341 box12112_19_gram342
private theorem box12112_19_gram340_checked : box12112_19_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram340_run box12112_19_gram340_left_eq box12112_19_gram340_right_eq box12112_19_gram341_checked box12112_19_gram342_checked

def box12112_19_gram336 : Tree 12 := .split 17 0xb263b372b263b372b263b37281525132b276928372839362b1625162613292712130 3 6 (-42301336500868) box12112_19_gram337 box12112_19_gram340
private theorem box12112_19_gram336_checked : box12112_19_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram336_run box12112_19_gram336_left_eq box12112_19_gram336_right_eq box12112_19_gram337_checked box12112_19_gram340_checked

def box12112_19_gram334 : Tree 12 := .split 3 0x768372838632 2 3 (39979169825334) box12112_19_gram335 box12112_19_gram336
private theorem box12112_19_gram334_checked : box12112_19_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram334_run box12112_19_gram334_left_eq box12112_19_gram334_right_eq box12112_19_gram335_checked box12112_19_gram336_checked

private def box12112_19_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram333_right.bind (run row12112Orientation.signs 32 0xb194b9839182b9629362b1328132213032b8b387928686b3b283b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b832b3879283b8739362b8329286b376b276768372838632))).map Grid.toRows)
private def box12112_19_gram343_run0 : Option (Grid 12) := box12112_19_gram343_run0Rows.map Grid.ofRows
private theorem box12112_19_gram343_run0_eq : (box12112_19_gram333_right.bind (run row12112Orientation.signs 32 0xb194b9839182b9629362b1328132213032b8b387928686b3b283b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b832b3879283b8739362b8329286b376b276768372838632)) = box12112_19_gram343_run0 := by decide +kernel

private def box12112_19_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram343_run0.bind (run row12112Orientation.signs 9 0xb194b9839182b9629362b1328132213032b8))).map Grid.toRows)
private def box12112_19_gram343_run32 : Option (Grid 12) := box12112_19_gram343_run32Rows.map Grid.ofRows
private theorem box12112_19_gram343_run32_eq : (box12112_19_gram343_run0.bind (run row12112Orientation.signs 9 0xb194b9839182b9629362b1328132213032b8)) = box12112_19_gram343_run32 := by decide +kernel

private theorem box12112_19_gram343_run : box12112_19_gram333_right.bind (run row12112Orientation.signs 41 0xb194b9839182b9629362b1328132213032b8b387928686b3b283b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b832b3879283b8739362b8329286b376b276768372838632) = box12112_19_gram343_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb194b9839182b9629362b1328132213032b8b387928686b3b283b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b832b3879283b8739362b8329286b376b276768372838632 box12112_19_gram343_run0_eq (box12112_19_gram343_run32_eq)

def box12112_19_gram343 : Tree 12 := .close 41 0xb194b9839182b9629362b1328132213032b8b387928686b3b283b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b173b832b3879283b8739362b8329286b376b276768372838632
private theorem box12112_19_gram343_checked : box12112_19_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram333_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram343_run (by decide +kernel)

def box12112_19_gram333 : Tree 12 := .split 3 0x865265326130 2 8 (-92719166090921) box12112_19_gram334 box12112_19_gram343
private theorem box12112_19_gram333_checked : box12112_19_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram333_run box12112_19_gram333_left_eq box12112_19_gram333_right_eq box12112_19_gram334_checked box12112_19_gram343_checked

def box12112_19_gram321 : Tree 12 := .split 3 0x865265326032 3 6 (-54195792629854) box12112_19_gram322 box12112_19_gram333
theorem box12112_19_gram321_checked : box12112_19_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram320_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram321_run box12112_19_gram321_left_eq box12112_19_gram321_right_eq box12112_19_gram322_checked box12112_19_gram333_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
