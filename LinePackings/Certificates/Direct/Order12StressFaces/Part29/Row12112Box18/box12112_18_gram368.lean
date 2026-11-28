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
private def box12112_18_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram367_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_18_gram368_run0 : Option (Grid 12) := box12112_18_gram368_run0Rows.map Grid.ofRows
private theorem box12112_18_gram368_run0_eq : (box12112_18_gram367_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_18_gram368_run0 := by decide +kernel

private theorem box12112_18_gram368_run : box12112_18_gram367_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_18_gram368_run0 :=
  box12112_18_gram368_run0_eq

private def box12112_18_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram368_run0 0 0 3 6 (-7061931244108) false).map Grid.toRows)
private def box12112_18_gram368_left : Option (Grid 12) := box12112_18_gram368_leftRows.map Grid.ofRows
private theorem box12112_18_gram368_left_eq : splitChild? row12112Orientation.signs box12112_18_gram368_run0 0 0 3 6 (-7061931244108) false = box12112_18_gram368_left := by decide +kernel

private def box12112_18_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram368_run0 0 0 3 6 (-7061931244108) true).map Grid.toRows)
private def box12112_18_gram368_right : Option (Grid 12) := box12112_18_gram368_rightRows.map Grid.ofRows
private theorem box12112_18_gram368_right_eq : splitChild? row12112Orientation.signs box12112_18_gram368_run0 0 0 3 6 (-7061931244108) true = box12112_18_gram368_right := by decide +kernel

private def box12112_18_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram368_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_18_gram369_run0 : Option (Grid 12) := box12112_18_gram369_run0Rows.map Grid.ofRows
private theorem box12112_18_gram369_run0_eq : (box12112_18_gram368_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_18_gram369_run0 := by decide +kernel

private theorem box12112_18_gram369_run : box12112_18_gram368_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_18_gram369_run0 :=
  box12112_18_gram369_run0_eq

private def box12112_18_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram369_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram369_left : Option (Grid 12) := box12112_18_gram369_leftRows.map Grid.ofRows
private theorem box12112_18_gram369_left_eq : splitChild? row12112Orientation.signs box12112_18_gram369_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram369_left := by decide +kernel

private def box12112_18_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram369_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram369_right : Option (Grid 12) := box12112_18_gram369_rightRows.map Grid.ofRows
private theorem box12112_18_gram369_right_eq : splitChild? row12112Orientation.signs box12112_18_gram369_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram369_right := by decide +kernel

private def box12112_18_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram369_left.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b586b3b873b563b263b8326532b387538686b3b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3725183b173b263b3728132b2767683728381638632))).map Grid.toRows)
private def box12112_18_gram370_run0 : Option (Grid 12) := box12112_18_gram370_run0Rows.map Grid.ofRows
private theorem box12112_18_gram370_run0_eq : (box12112_18_gram369_left.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b586b3b873b563b263b8326532b387538686b3b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3725183b173b263b3728132b2767683728381638632)) = box12112_18_gram370_run0 := by decide +kernel

private def box12112_18_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram370_run0.bind (run row12112Orientation.signs 28 0xa2b8b3875386a8b586b3b873b563b263b8326532b387538686b3b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832))).map Grid.toRows)
private def box12112_18_gram370_run32 : Option (Grid 12) := box12112_18_gram370_run32Rows.map Grid.ofRows
private theorem box12112_18_gram370_run32_eq : (box12112_18_gram370_run0.bind (run row12112Orientation.signs 28 0xa2b8b3875386a8b586b3b873b563b263b8326532b387538686b3b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832)) = box12112_18_gram370_run32 := by decide +kernel

private theorem box12112_18_gram370_run : box12112_18_gram369_left.bind (run row12112Orientation.signs 60 0xa2b8b3875386a8b586b3b873b563b263b8326532b387538686b3b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3725183b173b263b3728132b2767683728381638632) = box12112_18_gram370_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xa2b8b3875386a8b586b3b873b563b263b8326532b387538686b3b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3725183b173b263b3728132b2767683728381638632 box12112_18_gram370_run0_eq (box12112_18_gram370_run32_eq)

private def box12112_18_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram370_run32 0 0 2 3 (39469235746160) false).map Grid.toRows)
private def box12112_18_gram370_left : Option (Grid 12) := box12112_18_gram370_leftRows.map Grid.ofRows
private theorem box12112_18_gram370_left_eq : splitChild? row12112Orientation.signs box12112_18_gram370_run32 0 0 2 3 (39469235746160) false = box12112_18_gram370_left := by decide +kernel

private def box12112_18_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram370_run32 0 0 2 3 (39469235746160) true).map Grid.toRows)
private def box12112_18_gram370_right : Option (Grid 12) := box12112_18_gram370_rightRows.map Grid.ofRows
private theorem box12112_18_gram370_right_eq : splitChild? row12112Orientation.signs box12112_18_gram370_run32 0 0 2 3 (39469235746160) true = box12112_18_gram370_right := by decide +kernel

private def box12112_18_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram370_left.bind (run row12112Orientation.signs 4 0xb283b873b263b382))).map Grid.toRows)
private def box12112_18_gram371_run0 : Option (Grid 12) := box12112_18_gram371_run0Rows.map Grid.ofRows
private theorem box12112_18_gram371_run0_eq : (box12112_18_gram370_left.bind (run row12112Orientation.signs 4 0xb283b873b263b382)) = box12112_18_gram371_run0 := by decide +kernel

private theorem box12112_18_gram371_run : box12112_18_gram370_left.bind (run row12112Orientation.signs 4 0xb283b873b263b382) = box12112_18_gram371_run0 :=
  box12112_18_gram371_run0_eq

def box12112_18_gram371 : Tree 12 := .close 4 0xb283b873b263b382
private theorem box12112_18_gram371_checked : box12112_18_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram371_run (by decide +kernel)

private def box12112_18_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram370_right.bind (run row12112Orientation.signs 16 0x523151baa1b85386a8b5b1a586b3b873b563a152b8326532b132813251322130))).map Grid.toRows)
private def box12112_18_gram372_run0 : Option (Grid 12) := box12112_18_gram372_run0Rows.map Grid.ofRows
private theorem box12112_18_gram372_run0_eq : (box12112_18_gram370_right.bind (run row12112Orientation.signs 16 0x523151baa1b85386a8b5b1a586b3b873b563a152b8326532b132813251322130)) = box12112_18_gram372_run0 := by decide +kernel

private theorem box12112_18_gram372_run : box12112_18_gram370_right.bind (run row12112Orientation.signs 16 0x523151baa1b85386a8b5b1a586b3b873b563a152b8326532b132813251322130) = box12112_18_gram372_run0 :=
  box12112_18_gram372_run0_eq

def box12112_18_gram372 : Tree 12 := .close 16 0x523151baa1b85386a8b5b1a586b3b873b563a152b8326532b132813251322130
private theorem box12112_18_gram372_checked : box12112_18_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram372_run (by decide +kernel)

def box12112_18_gram370 : Tree 12 := .split 60 0xa2b8b3875386a8b586b3b873b563b263b8326532b387538686b3b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3725183b173b263b3728132b2767683728381638632 2 3 (39469235746160) box12112_18_gram371 box12112_18_gram372
private theorem box12112_18_gram370_checked : box12112_18_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram369_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram370_run box12112_18_gram370_left_eq box12112_18_gram370_right_eq box12112_18_gram371_checked box12112_18_gram372_checked

private def box12112_18_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram369_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632))).map Grid.toRows)
private def box12112_18_gram373_run0 : Option (Grid 12) := box12112_18_gram373_run0Rows.map Grid.ofRows
private theorem box12112_18_gram373_run0_eq : (box12112_18_gram369_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632)) = box12112_18_gram373_run0 := by decide +kernel

private theorem box12112_18_gram373_run : box12112_18_gram369_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632) = box12112_18_gram373_run0 :=
  box12112_18_gram373_run0_eq

def box12112_18_gram373 : Tree 12 := .close 5 0x63b7768363b776838632
private theorem box12112_18_gram373_checked : box12112_18_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram373_run (by decide +kernel)

def box12112_18_gram369 : Tree 12 := .split 2 0x72636132 2 8 (-92309950884087) box12112_18_gram370 box12112_18_gram373
private theorem box12112_18_gram369_checked : box12112_18_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram368_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram369_run box12112_18_gram369_left_eq box12112_18_gram369_right_eq box12112_18_gram370_checked box12112_18_gram373_checked

private def box12112_18_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram368_right.bind (run row12112Orientation.signs 32 0xb194b983b87391829362b432b1328132213032b84298b387928642a582b3b873b263b832a2b8b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b173b863b376768381638632865265326132))).map Grid.toRows)
private def box12112_18_gram374_run0 : Option (Grid 12) := box12112_18_gram374_run0Rows.map Grid.ofRows
private theorem box12112_18_gram374_run0_eq : (box12112_18_gram368_right.bind (run row12112Orientation.signs 32 0xb194b983b87391829362b432b1328132213032b84298b387928642a582b3b873b263b832a2b8b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b173b863b376768381638632865265326132)) = box12112_18_gram374_run0 := by decide +kernel

private def box12112_18_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram374_run0.bind (run row12112Orientation.signs 11 0xb194b983b87391829362b432b1328132213032b84298))).map Grid.toRows)
private def box12112_18_gram374_run32 : Option (Grid 12) := box12112_18_gram374_run32Rows.map Grid.ofRows
private theorem box12112_18_gram374_run32_eq : (box12112_18_gram374_run0.bind (run row12112Orientation.signs 11 0xb194b983b87391829362b432b1328132213032b84298)) = box12112_18_gram374_run32 := by decide +kernel

private theorem box12112_18_gram374_run : box12112_18_gram368_right.bind (run row12112Orientation.signs 43 0xb194b983b87391829362b432b1328132213032b84298b387928642a582b3b873b263b832a2b8b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b173b863b376768381638632865265326132) = box12112_18_gram374_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb194b983b87391829362b432b1328132213032b84298b387928642a582b3b873b263b832a2b8b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b173b863b376768381638632865265326132 box12112_18_gram374_run0_eq (box12112_18_gram374_run32_eq)

def box12112_18_gram374 : Tree 12 := .close 43 0xb194b983b87391829362b432b1328132213032b84298b387928642a582b3b873b263b832a2b8b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b173b863b376768381638632865265326132
private theorem box12112_18_gram374_checked : box12112_18_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram374_run (by decide +kernel)

def box12112_18_gram368 : Tree 12 := .split 3 0x865265322130 3 6 (-7061931244108) box12112_18_gram369 box12112_18_gram374
theorem box12112_18_gram368_checked : box12112_18_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram368_run box12112_18_gram368_left_eq box12112_18_gram368_right_eq box12112_18_gram369_checked box12112_18_gram374_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
