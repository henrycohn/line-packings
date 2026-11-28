module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_1_gram335_run : box12112_1_gram245_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram245_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram245_right

private def box12112_1_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram245_right 0 0 2 3 (81209395265973) false).map Grid.toRows)
private def box12112_1_gram335_left : Option (Grid 12) := box12112_1_gram335_leftRows.map Grid.ofRows
private theorem box12112_1_gram335_left_eq : splitChild? row12112Orientation.signs box12112_1_gram245_right 0 0 2 3 (81209395265973) false = box12112_1_gram335_left := by decide +kernel

private def box12112_1_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram245_right 0 0 2 3 (81209395265973) true).map Grid.toRows)
private def box12112_1_gram335_right : Option (Grid 12) := box12112_1_gram335_rightRows.map Grid.ofRows
private theorem box12112_1_gram335_right_eq : splitChild? row12112Orientation.signs box12112_1_gram245_right 0 0 2 3 (81209395265973) true = box12112_1_gram335_right := by decide +kernel

private theorem box12112_1_gram336_run : box12112_1_gram335_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram335_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram335_left

private def box12112_1_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram335_left 0 0 3 6 (58435065940824) false).map Grid.toRows)
private def box12112_1_gram336_left : Option (Grid 12) := box12112_1_gram336_leftRows.map Grid.ofRows
private theorem box12112_1_gram336_left_eq : splitChild? row12112Orientation.signs box12112_1_gram335_left 0 0 3 6 (58435065940824) false = box12112_1_gram336_left := by decide +kernel

private def box12112_1_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram335_left 0 0 3 6 (58435065940824) true).map Grid.toRows)
private def box12112_1_gram336_right : Option (Grid 12) := box12112_1_gram336_rightRows.map Grid.ofRows
private theorem box12112_1_gram336_right_eq : splitChild? row12112Orientation.signs box12112_1_gram335_left 0 0 3 6 (58435065940824) true = box12112_1_gram336_right := by decide +kernel

private def box12112_1_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram336_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_1_gram337_run0 : Option (Grid 12) := box12112_1_gram337_run0Rows.map Grid.ofRows
private theorem box12112_1_gram337_run0_eq : (box12112_1_gram336_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_1_gram337_run0 := by decide +kernel

private theorem box12112_1_gram337_run : box12112_1_gram336_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_1_gram337_run0 :=
  box12112_1_gram337_run0_eq

private def box12112_1_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram337_run0 0 0 2 8 (-64793741557637) false).map Grid.toRows)
private def box12112_1_gram337_left : Option (Grid 12) := box12112_1_gram337_leftRows.map Grid.ofRows
private theorem box12112_1_gram337_left_eq : splitChild? row12112Orientation.signs box12112_1_gram337_run0 0 0 2 8 (-64793741557637) false = box12112_1_gram337_left := by decide +kernel

private def box12112_1_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram337_run0 0 0 2 8 (-64793741557637) true).map Grid.toRows)
private def box12112_1_gram337_right : Option (Grid 12) := box12112_1_gram337_rightRows.map Grid.ofRows
private theorem box12112_1_gram337_right_eq : splitChild? row12112Orientation.signs box12112_1_gram337_run0 0 0 2 8 (-64793741557637) true = box12112_1_gram337_right := by decide +kernel

private theorem box12112_1_gram338_run : box12112_1_gram337_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram337_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram337_left

private def box12112_1_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram337_left 0 0 2 3 (47677229487717) false).map Grid.toRows)
private def box12112_1_gram338_left : Option (Grid 12) := box12112_1_gram338_leftRows.map Grid.ofRows
private theorem box12112_1_gram338_left_eq : splitChild? row12112Orientation.signs box12112_1_gram337_left 0 0 2 3 (47677229487717) false = box12112_1_gram338_left := by decide +kernel

private def box12112_1_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram337_left 0 0 2 3 (47677229487717) true).map Grid.toRows)
private def box12112_1_gram338_right : Option (Grid 12) := box12112_1_gram338_rightRows.map Grid.ofRows
private theorem box12112_1_gram338_right_eq : splitChild? row12112Orientation.signs box12112_1_gram337_left 0 0 2 3 (47677229487717) true = box12112_1_gram338_right := by decide +kernel

private def box12112_1_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram338_left.bind (run row12112Orientation.signs 4 0x8632638286526532))).map Grid.toRows)
private def box12112_1_gram339_run0 : Option (Grid 12) := box12112_1_gram339_run0Rows.map Grid.ofRows
private theorem box12112_1_gram339_run0_eq : (box12112_1_gram338_left.bind (run row12112Orientation.signs 4 0x8632638286526532)) = box12112_1_gram339_run0 := by decide +kernel

private theorem box12112_1_gram339_run : box12112_1_gram338_left.bind (run row12112Orientation.signs 4 0x8632638286526532) = box12112_1_gram339_run0 :=
  box12112_1_gram339_run0_eq

def box12112_1_gram339 : Tree 12 := .close 4 0x8632638286526532
private theorem box12112_1_gram339_checked : box12112_1_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram339_run (by decide +kernel)

private def box12112_1_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram338_right.bind (run row12112Orientation.signs 4 0x5162865261322130))).map Grid.toRows)
private def box12112_1_gram340_run0 : Option (Grid 12) := box12112_1_gram340_run0Rows.map Grid.ofRows
private theorem box12112_1_gram340_run0_eq : (box12112_1_gram338_right.bind (run row12112Orientation.signs 4 0x5162865261322130)) = box12112_1_gram340_run0 := by decide +kernel

private theorem box12112_1_gram340_run : box12112_1_gram338_right.bind (run row12112Orientation.signs 4 0x5162865261322130) = box12112_1_gram340_run0 :=
  box12112_1_gram340_run0_eq

private def box12112_1_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram340_run0 0 0 3 6 (34148023756720) false).map Grid.toRows)
private def box12112_1_gram340_left : Option (Grid 12) := box12112_1_gram340_leftRows.map Grid.ofRows
private theorem box12112_1_gram340_left_eq : splitChild? row12112Orientation.signs box12112_1_gram340_run0 0 0 3 6 (34148023756720) false = box12112_1_gram340_left := by decide +kernel

private def box12112_1_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram340_run0 0 0 3 6 (34148023756720) true).map Grid.toRows)
private def box12112_1_gram340_right : Option (Grid 12) := box12112_1_gram340_rightRows.map Grid.ofRows
private theorem box12112_1_gram340_right_eq : splitChild? row12112Orientation.signs box12112_1_gram340_run0 0 0 3 6 (34148023756720) true = box12112_1_gram340_right := by decide +kernel

private def box12112_1_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram340_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_1_gram341_run0 : Option (Grid 12) := box12112_1_gram341_run0Rows.map Grid.ofRows
private theorem box12112_1_gram341_run0_eq : (box12112_1_gram340_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_1_gram341_run0 := by decide +kernel

private theorem box12112_1_gram341_run : box12112_1_gram340_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_1_gram341_run0 :=
  box12112_1_gram341_run0_eq

private def box12112_1_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram341_run0 0 0 2 8 (-86972466467546) false).map Grid.toRows)
private def box12112_1_gram341_left : Option (Grid 12) := box12112_1_gram341_leftRows.map Grid.ofRows
private theorem box12112_1_gram341_left_eq : splitChild? row12112Orientation.signs box12112_1_gram341_run0 0 0 2 8 (-86972466467546) false = box12112_1_gram341_left := by decide +kernel

private def box12112_1_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram341_run0 0 0 2 8 (-86972466467546) true).map Grid.toRows)
private def box12112_1_gram341_right : Option (Grid 12) := box12112_1_gram341_rightRows.map Grid.ofRows
private theorem box12112_1_gram341_right_eq : splitChild? row12112Orientation.signs box12112_1_gram341_run0 0 0 2 8 (-86972466467546) true = box12112_1_gram341_right := by decide +kernel

private theorem box12112_1_gram342_run : box12112_1_gram341_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram341_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram341_left

private def box12112_1_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram341_left 0 0 2 3 (64443312376845) false).map Grid.toRows)
private def box12112_1_gram342_left : Option (Grid 12) := box12112_1_gram342_leftRows.map Grid.ofRows
private theorem box12112_1_gram342_left_eq : splitChild? row12112Orientation.signs box12112_1_gram341_left 0 0 2 3 (64443312376845) false = box12112_1_gram342_left := by decide +kernel

private def box12112_1_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram341_left 0 0 2 3 (64443312376845) true).map Grid.toRows)
private def box12112_1_gram342_right : Option (Grid 12) := box12112_1_gram342_rightRows.map Grid.ofRows
private theorem box12112_1_gram342_right_eq : splitChild? row12112Orientation.signs box12112_1_gram341_left 0 0 2 3 (64443312376845) true = box12112_1_gram342_right := by decide +kernel

private def box12112_1_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram342_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132))).map Grid.toRows)
private def box12112_1_gram343_run0 : Option (Grid 12) := box12112_1_gram343_run0Rows.map Grid.ofRows
private theorem box12112_1_gram343_run0_eq : (box12112_1_gram342_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132)) = box12112_1_gram343_run0 := by decide +kernel

private theorem box12112_1_gram343_run : box12112_1_gram342_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132) = box12112_1_gram343_run0 :=
  box12112_1_gram343_run0_eq

def box12112_1_gram343 : Tree 12 := .close 6 0x819491828461863281326132
private theorem box12112_1_gram343_checked : box12112_1_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram343_run (by decide +kernel)

private def box12112_1_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram342_right.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b172b1b271b1a5b563b263b372b1726532a2515386b276a194768372837183726391825182b162863265328132613251322130))).map Grid.toRows)
private def box12112_1_gram344_run0 : Option (Grid 12) := box12112_1_gram344_run0Rows.map Grid.ofRows
private theorem box12112_1_gram344_run0_eq : (box12112_1_gram342_right.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b172b1b271b1a5b563b263b372b1726532a2515386b276a194768372837183726391825182b162863265328132613251322130)) = box12112_1_gram344_run0 := by decide +kernel

private theorem box12112_1_gram344_run : box12112_1_gram342_right.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b172b1b271b1a5b563b263b372b1726532a2515386b276a194768372837183726391825182b162863265328132613251322130) = box12112_1_gram344_run0 :=
  box12112_1_gram344_run0_eq

def box12112_1_gram344 : Tree 12 := .close 30 0xb1a2b172a1527132a2b172b1b271b1a5b563b263b372b1726532a2515386b276a194768372837183726391825182b162863265328132613251322130
private theorem box12112_1_gram344_checked : box12112_1_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram344_run (by decide +kernel)

def box12112_1_gram342 : Tree 12 := .split 0 0x0 2 3 (64443312376845) box12112_1_gram343 box12112_1_gram344
private theorem box12112_1_gram342_checked : box12112_1_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram341_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram342_run box12112_1_gram342_left_eq box12112_1_gram342_right_eq box12112_1_gram343_checked box12112_1_gram344_checked

private def box12112_1_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram341_right.bind (run row12112Orientation.signs 9 0x76b37683863263b7b3767683863263828652))).map Grid.toRows)
private def box12112_1_gram345_run0 : Option (Grid 12) := box12112_1_gram345_run0Rows.map Grid.ofRows
private theorem box12112_1_gram345_run0_eq : (box12112_1_gram341_right.bind (run row12112Orientation.signs 9 0x76b37683863263b7b3767683863263828652)) = box12112_1_gram345_run0 := by decide +kernel

private theorem box12112_1_gram345_run : box12112_1_gram341_right.bind (run row12112Orientation.signs 9 0x76b37683863263b7b3767683863263828652) = box12112_1_gram345_run0 :=
  box12112_1_gram345_run0_eq

def box12112_1_gram345 : Tree 12 := .close 9 0x76b37683863263b7b3767683863263828652
private theorem box12112_1_gram345_checked : box12112_1_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram341_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram345_run (by decide +kernel)

def box12112_1_gram341 : Tree 12 := .split 1 0x7683 2 8 (-86972466467546) box12112_1_gram342 box12112_1_gram345
private theorem box12112_1_gram341_checked : box12112_1_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram340_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram341_run box12112_1_gram341_left_eq box12112_1_gram341_right_eq box12112_1_gram342_checked box12112_1_gram345_checked

private def box12112_1_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram340_right.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_1_gram346_run0 : Option (Grid 12) := box12112_1_gram346_run0Rows.map Grid.ofRows
private theorem box12112_1_gram346_run0_eq : (box12112_1_gram340_right.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_1_gram346_run0 := by decide +kernel

private theorem box12112_1_gram346_run : box12112_1_gram340_right.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_1_gram346_run0 :=
  box12112_1_gram346_run0_eq

private def box12112_1_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram346_run0 0 0 2 8 (-86972466467546) false).map Grid.toRows)
private def box12112_1_gram346_left : Option (Grid 12) := box12112_1_gram346_leftRows.map Grid.ofRows
private theorem box12112_1_gram346_left_eq : splitChild? row12112Orientation.signs box12112_1_gram346_run0 0 0 2 8 (-86972466467546) false = box12112_1_gram346_left := by decide +kernel

private def box12112_1_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram346_run0 0 0 2 8 (-86972466467546) true).map Grid.toRows)
private def box12112_1_gram346_right : Option (Grid 12) := box12112_1_gram346_rightRows.map Grid.ofRows
private theorem box12112_1_gram346_right_eq : splitChild? row12112Orientation.signs box12112_1_gram346_run0 0 0 2 8 (-86972466467546) true = box12112_1_gram346_right := by decide +kernel

private theorem box12112_1_gram347_run : box12112_1_gram346_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram346_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram346_left

private def box12112_1_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram346_left 0 0 2 3 (64443312376845) false).map Grid.toRows)
private def box12112_1_gram347_left : Option (Grid 12) := box12112_1_gram347_leftRows.map Grid.ofRows
private theorem box12112_1_gram347_left_eq : splitChild? row12112Orientation.signs box12112_1_gram346_left 0 0 2 3 (64443312376845) false = box12112_1_gram347_left := by decide +kernel

private def box12112_1_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram346_left 0 0 2 3 (64443312376845) true).map Grid.toRows)
private def box12112_1_gram347_right : Option (Grid 12) := box12112_1_gram347_rightRows.map Grid.ofRows
private theorem box12112_1_gram347_right_eq : splitChild? row12112Orientation.signs box12112_1_gram346_left 0 0 2 3 (64443312376845) true = box12112_1_gram347_right := by decide +kernel

private def box12112_1_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram347_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_1_gram348_run0 : Option (Grid 12) := box12112_1_gram348_run0Rows.map Grid.ofRows
private theorem box12112_1_gram348_run0_eq : (box12112_1_gram347_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_1_gram348_run0 := by decide +kernel

private theorem box12112_1_gram348_run : box12112_1_gram347_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_1_gram348_run0 :=
  box12112_1_gram348_run0_eq

def box12112_1_gram348 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_1_gram348_checked : box12112_1_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram347_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram348_run (by decide +kernel)

private def box12112_1_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram347_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b3727132513253867283b26372639182b162863281322130))).map Grid.toRows)
private def box12112_1_gram349_run0 : Option (Grid 12) := box12112_1_gram349_run0Rows.map Grid.ofRows
private theorem box12112_1_gram349_run0_eq : (box12112_1_gram347_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b3727132513253867283b26372639182b162863281322130)) = box12112_1_gram349_run0 := by decide +kernel

private theorem box12112_1_gram349_run : box12112_1_gram347_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b263b3727132513253867283b26372639182b162863281322130) = box12112_1_gram349_run0 :=
  box12112_1_gram349_run0_eq

def box12112_1_gram349 : Tree 12 := .close 17 0x21b7b1a5a194b563b263b3727132513253867283b26372639182b162863281322130
private theorem box12112_1_gram349_checked : box12112_1_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram347_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram349_run (by decide +kernel)

def box12112_1_gram347 : Tree 12 := .split 0 0x0 2 3 (64443312376845) box12112_1_gram348 box12112_1_gram349
private theorem box12112_1_gram347_checked : box12112_1_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram347_run box12112_1_gram347_left_eq box12112_1_gram347_right_eq box12112_1_gram348_checked box12112_1_gram349_checked

private def box12112_1_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram346_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_1_gram350_run0 : Option (Grid 12) := box12112_1_gram350_run0Rows.map Grid.ofRows
private theorem box12112_1_gram350_run0_eq : (box12112_1_gram346_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_1_gram350_run0 := by decide +kernel

private theorem box12112_1_gram350_run : box12112_1_gram346_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_1_gram350_run0 :=
  box12112_1_gram350_run0_eq

def box12112_1_gram350 : Tree 12 := .close 1 0x8632
private theorem box12112_1_gram350_checked : box12112_1_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram350_run (by decide +kernel)

def box12112_1_gram346 : Tree 12 := .split 3 0x768386526532 2 8 (-86972466467546) box12112_1_gram347 box12112_1_gram350
private theorem box12112_1_gram346_checked : box12112_1_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram340_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram346_run box12112_1_gram346_left_eq box12112_1_gram346_right_eq box12112_1_gram347_checked box12112_1_gram350_checked

def box12112_1_gram340 : Tree 12 := .split 4 0x5162865261322130 3 6 (34148023756720) box12112_1_gram341 box12112_1_gram346
private theorem box12112_1_gram340_checked : box12112_1_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram340_run box12112_1_gram340_left_eq box12112_1_gram340_right_eq box12112_1_gram341_checked box12112_1_gram346_checked

def box12112_1_gram338 : Tree 12 := .split 0 0x0 2 3 (47677229487717) box12112_1_gram339 box12112_1_gram340
private theorem box12112_1_gram338_checked : box12112_1_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram337_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram338_run box12112_1_gram338_left_eq box12112_1_gram338_right_eq box12112_1_gram339_checked box12112_1_gram340_checked

private def box12112_1_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram337_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_1_gram351_run0 : Option (Grid 12) := box12112_1_gram351_run0Rows.map Grid.ofRows
private theorem box12112_1_gram351_run0_eq : (box12112_1_gram337_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_1_gram351_run0 := by decide +kernel

private theorem box12112_1_gram351_run : box12112_1_gram337_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_1_gram351_run0 :=
  box12112_1_gram351_run0_eq

def box12112_1_gram351 : Tree 12 := .close 2 0x86528632
private theorem box12112_1_gram351_checked : box12112_1_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram337_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram351_run (by decide +kernel)

def box12112_1_gram337 : Tree 12 := .split 3 0x613065326032 2 8 (-64793741557637) box12112_1_gram338 box12112_1_gram351
private theorem box12112_1_gram337_checked : box12112_1_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram337_run box12112_1_gram337_left_eq box12112_1_gram337_right_eq box12112_1_gram338_checked box12112_1_gram351_checked

private def box12112_1_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram336_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_1_gram352_run0 : Option (Grid 12) := box12112_1_gram352_run0Rows.map Grid.ofRows
private theorem box12112_1_gram352_run0_eq : (box12112_1_gram336_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_1_gram352_run0 := by decide +kernel

private theorem box12112_1_gram352_run : box12112_1_gram336_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_1_gram352_run0 :=
  box12112_1_gram352_run0_eq

private def box12112_1_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram352_run0 0 0 2 8 (-61648127543458) false).map Grid.toRows)
private def box12112_1_gram352_left : Option (Grid 12) := box12112_1_gram352_leftRows.map Grid.ofRows
private theorem box12112_1_gram352_left_eq : splitChild? row12112Orientation.signs box12112_1_gram352_run0 0 0 2 8 (-61648127543458) false = box12112_1_gram352_left := by decide +kernel

private def box12112_1_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram352_run0 0 0 2 8 (-61648127543458) true).map Grid.toRows)
private def box12112_1_gram352_right : Option (Grid 12) := box12112_1_gram352_rightRows.map Grid.ofRows
private theorem box12112_1_gram352_right_eq : splitChild? row12112Orientation.signs box12112_1_gram352_run0 0 0 2 8 (-61648127543458) true = box12112_1_gram352_right := by decide +kernel

private def box12112_1_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram352_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_1_gram353_run0 : Option (Grid 12) := box12112_1_gram353_run0Rows.map Grid.ofRows
private theorem box12112_1_gram353_run0_eq : (box12112_1_gram352_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_1_gram353_run0 := by decide +kernel

private theorem box12112_1_gram353_run : box12112_1_gram352_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_1_gram353_run0 :=
  box12112_1_gram353_run0_eq

private def box12112_1_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram353_run0 0 0 2 3 (47677229487717) false).map Grid.toRows)
private def box12112_1_gram353_left : Option (Grid 12) := box12112_1_gram353_leftRows.map Grid.ofRows
private theorem box12112_1_gram353_left_eq : splitChild? row12112Orientation.signs box12112_1_gram353_run0 0 0 2 3 (47677229487717) false = box12112_1_gram353_left := by decide +kernel

private def box12112_1_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram353_run0 0 0 2 3 (47677229487717) true).map Grid.toRows)
private def box12112_1_gram353_right : Option (Grid 12) := box12112_1_gram353_rightRows.map Grid.ofRows
private theorem box12112_1_gram353_right_eq : splitChild? row12112Orientation.signs box12112_1_gram353_run0 0 0 2 3 (47677229487717) true = box12112_1_gram353_right := by decide +kernel

private def box12112_1_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram353_left.bind (run row12112Orientation.signs 5 0x80628652863265326032))).map Grid.toRows)
private def box12112_1_gram354_run0 : Option (Grid 12) := box12112_1_gram354_run0Rows.map Grid.ofRows
private theorem box12112_1_gram354_run0_eq : (box12112_1_gram353_left.bind (run row12112Orientation.signs 5 0x80628652863265326032)) = box12112_1_gram354_run0 := by decide +kernel

private theorem box12112_1_gram354_run : box12112_1_gram353_left.bind (run row12112Orientation.signs 5 0x80628652863265326032) = box12112_1_gram354_run0 :=
  box12112_1_gram354_run0_eq

def box12112_1_gram354 : Tree 12 := .close 5 0x80628652863265326032
private theorem box12112_1_gram354_checked : box12112_1_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram354_run (by decide +kernel)

private def box12112_1_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram353_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130))).map Grid.toRows)
private def box12112_1_gram355_run0 : Option (Grid 12) := box12112_1_gram355_run0Rows.map Grid.ofRows
private theorem box12112_1_gram355_run0_eq : (box12112_1_gram353_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130)) = box12112_1_gram355_run0 := by decide +kernel

private theorem box12112_1_gram355_run : box12112_1_gram353_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130) = box12112_1_gram355_run0 :=
  box12112_1_gram355_run0_eq

private def box12112_1_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram355_run0 0 0 3 6 (82722108124927) false).map Grid.toRows)
private def box12112_1_gram355_left : Option (Grid 12) := box12112_1_gram355_leftRows.map Grid.ofRows
private theorem box12112_1_gram355_left_eq : splitChild? row12112Orientation.signs box12112_1_gram355_run0 0 0 3 6 (82722108124927) false = box12112_1_gram355_left := by decide +kernel

private def box12112_1_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram355_run0 0 0 3 6 (82722108124927) true).map Grid.toRows)
private def box12112_1_gram355_right : Option (Grid 12) := box12112_1_gram355_rightRows.map Grid.ofRows
private theorem box12112_1_gram355_right_eq : splitChild? row12112Orientation.signs box12112_1_gram355_run0 0 0 3 6 (82722108124927) true = box12112_1_gram355_right := by decide +kernel

private def box12112_1_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram355_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532))).map Grid.toRows)
private def box12112_1_gram356_run0 : Option (Grid 12) := box12112_1_gram356_run0Rows.map Grid.ofRows
private theorem box12112_1_gram356_run0_eq : (box12112_1_gram355_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532)) = box12112_1_gram356_run0 := by decide +kernel

private theorem box12112_1_gram356_run : box12112_1_gram355_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532) = box12112_1_gram356_run0 :=
  box12112_1_gram356_run0_eq

private def box12112_1_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram356_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram356_left : Option (Grid 12) := box12112_1_gram356_leftRows.map Grid.ofRows
private theorem box12112_1_gram356_left_eq : splitChild? row12112Orientation.signs box12112_1_gram356_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram356_left := by decide +kernel

private def box12112_1_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram356_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram356_right : Option (Grid 12) := box12112_1_gram356_rightRows.map Grid.ofRows
private theorem box12112_1_gram356_right_eq : splitChild? row12112Orientation.signs box12112_1_gram356_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram356_right := by decide +kernel

private def box12112_1_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram356_left.bind (run row12112Orientation.signs 32 0xb43242514321213051bab3875496429695869286328642a5b873b863b563b26382636382a1528632b132a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063))).map Grid.toRows)
private def box12112_1_gram357_run0 : Option (Grid 12) := box12112_1_gram357_run0Rows.map Grid.ofRows
private theorem box12112_1_gram357_run0_eq : (box12112_1_gram356_left.bind (run row12112Orientation.signs 32 0xb43242514321213051bab3875496429695869286328642a5b873b863b563b26382636382a1528632b132a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063)) = box12112_1_gram357_run0 := by decide +kernel

private def box12112_1_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram357_run0.bind (run row12112Orientation.signs 15 0xb43242514321213051bab3875496429695869286328642a5b873b863b563))).map Grid.toRows)
private def box12112_1_gram357_run32 : Option (Grid 12) := box12112_1_gram357_run32Rows.map Grid.ofRows
private theorem box12112_1_gram357_run32_eq : (box12112_1_gram357_run0.bind (run row12112Orientation.signs 15 0xb43242514321213051bab3875496429695869286328642a5b873b863b563)) = box12112_1_gram357_run32 := by decide +kernel

private theorem box12112_1_gram357_run : box12112_1_gram356_left.bind (run row12112Orientation.signs 47 0xb43242514321213051bab3875496429695869286328642a5b873b863b563b26382636382a1528632b132a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063) = box12112_1_gram357_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb43242514321213051bab3875496429695869286328642a5b873b863b563b26382636382a1528632b132a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063 box12112_1_gram357_run0_eq (box12112_1_gram357_run32_eq)

def box12112_1_gram357 : Tree 12 := .close 47 0xb43242514321213051bab3875496429695869286328642a5b873b863b563b26382636382a1528632b132a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063
private theorem box12112_1_gram357_checked : box12112_1_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram356_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram357_run (by decide +kernel)

private def box12112_1_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram356_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_1_gram358_run0 : Option (Grid 12) := box12112_1_gram358_run0Rows.map Grid.ofRows
private theorem box12112_1_gram358_run0_eq : (box12112_1_gram356_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_1_gram358_run0 := by decide +kernel

private theorem box12112_1_gram358_run : box12112_1_gram356_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_1_gram358_run0 :=
  box12112_1_gram358_run0_eq

def box12112_1_gram358 : Tree 12 := .close 2 0x86328620
private theorem box12112_1_gram358_checked : box12112_1_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram358_run (by decide +kernel)

def box12112_1_gram356 : Tree 12 := .split 7 0x7285756372637683b26386526532 2 8 (-85399659460456) box12112_1_gram357 box12112_1_gram358
private theorem box12112_1_gram356_checked : box12112_1_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram355_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram356_run box12112_1_gram356_left_eq box12112_1_gram356_right_eq box12112_1_gram357_checked box12112_1_gram358_checked

private def box12112_1_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram355_right.bind (run row12112Orientation.signs 10 0x3182813282318130816280628652863261326032))).map Grid.toRows)
private def box12112_1_gram359_run0 : Option (Grid 12) := box12112_1_gram359_run0Rows.map Grid.ofRows
private theorem box12112_1_gram359_run0_eq : (box12112_1_gram355_right.bind (run row12112Orientation.signs 10 0x3182813282318130816280628652863261326032)) = box12112_1_gram359_run0 := by decide +kernel

private theorem box12112_1_gram359_run : box12112_1_gram355_right.bind (run row12112Orientation.signs 10 0x3182813282318130816280628652863261326032) = box12112_1_gram359_run0 :=
  box12112_1_gram359_run0_eq

def box12112_1_gram359 : Tree 12 := .close 10 0x3182813282318130816280628652863261326032
private theorem box12112_1_gram359_checked : box12112_1_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram359_run (by decide +kernel)

def box12112_1_gram355 : Tree 12 := .split 6 0x513251205063653260322130 3 6 (82722108124927) box12112_1_gram356 box12112_1_gram359
private theorem box12112_1_gram355_checked : box12112_1_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram355_run box12112_1_gram355_left_eq box12112_1_gram355_right_eq box12112_1_gram356_checked box12112_1_gram359_checked

def box12112_1_gram353 : Tree 12 := .split 1 0x6582 2 3 (47677229487717) box12112_1_gram354 box12112_1_gram355
private theorem box12112_1_gram353_checked : box12112_1_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram353_run box12112_1_gram353_left_eq box12112_1_gram353_right_eq box12112_1_gram354_checked box12112_1_gram355_checked

private def box12112_1_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram352_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_1_gram360_run0 : Option (Grid 12) := box12112_1_gram360_run0Rows.map Grid.ofRows
private theorem box12112_1_gram360_run0_eq : (box12112_1_gram352_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_1_gram360_run0 := by decide +kernel

private theorem box12112_1_gram360_run : box12112_1_gram352_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_1_gram360_run0 :=
  box12112_1_gram360_run0_eq

private def box12112_1_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram360_run0 0 0 2 3 (47677229487717) false).map Grid.toRows)
private def box12112_1_gram360_left : Option (Grid 12) := box12112_1_gram360_leftRows.map Grid.ofRows
private theorem box12112_1_gram360_left_eq : splitChild? row12112Orientation.signs box12112_1_gram360_run0 0 0 2 3 (47677229487717) false = box12112_1_gram360_left := by decide +kernel

private def box12112_1_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram360_run0 0 0 2 3 (47677229487717) true).map Grid.toRows)
private def box12112_1_gram360_right : Option (Grid 12) := box12112_1_gram360_rightRows.map Grid.ofRows
private theorem box12112_1_gram360_right_eq : splitChild? row12112Orientation.signs box12112_1_gram360_run0 0 0 2 3 (47677229487717) true = box12112_1_gram360_right := by decide +kernel

private def box12112_1_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram360_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_1_gram361_run0 : Option (Grid 12) := box12112_1_gram361_run0Rows.map Grid.ofRows
private theorem box12112_1_gram361_run0_eq : (box12112_1_gram360_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_1_gram361_run0 := by decide +kernel

private theorem box12112_1_gram361_run : box12112_1_gram360_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_1_gram361_run0 :=
  box12112_1_gram361_run0_eq

def box12112_1_gram361 : Tree 12 := .close 2 0x63526532
private theorem box12112_1_gram361_checked : box12112_1_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram360_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram361_run (by decide +kernel)

private def box12112_1_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram360_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_1_gram362_run0 : Option (Grid 12) := box12112_1_gram362_run0Rows.map Grid.ofRows
private theorem box12112_1_gram362_run0_eq : (box12112_1_gram360_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_1_gram362_run0 := by decide +kernel

private theorem box12112_1_gram362_run : box12112_1_gram360_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_1_gram362_run0 :=
  box12112_1_gram362_run0_eq

def box12112_1_gram362 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_1_gram362_checked : box12112_1_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram360_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram362_run (by decide +kernel)

def box12112_1_gram360 : Tree 12 := .split 1 0x6582 2 3 (47677229487717) box12112_1_gram361 box12112_1_gram362
private theorem box12112_1_gram360_checked : box12112_1_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram360_run box12112_1_gram360_left_eq box12112_1_gram360_right_eq box12112_1_gram361_checked box12112_1_gram362_checked

def box12112_1_gram352 : Tree 12 := .split 2 0x61308673 2 8 (-61648127543458) box12112_1_gram353 box12112_1_gram360
private theorem box12112_1_gram352_checked : box12112_1_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram352_run box12112_1_gram352_left_eq box12112_1_gram352_right_eq box12112_1_gram353_checked box12112_1_gram360_checked

def box12112_1_gram336 : Tree 12 := .split 0 0x0 3 6 (58435065940824) box12112_1_gram337 box12112_1_gram352
private theorem box12112_1_gram336_checked : box12112_1_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram336_run box12112_1_gram336_left_eq box12112_1_gram336_right_eq box12112_1_gram337_checked box12112_1_gram352_checked

private def box12112_1_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram335_right.bind (run row12112Orientation.signs 19 0x3210865251322130321021303210516265326132213032102130321061302130321060322130))).map Grid.toRows)
private def box12112_1_gram363_run0 : Option (Grid 12) := box12112_1_gram363_run0Rows.map Grid.ofRows
private theorem box12112_1_gram363_run0_eq : (box12112_1_gram335_right.bind (run row12112Orientation.signs 19 0x3210865251322130321021303210516265326132213032102130321061302130321060322130)) = box12112_1_gram363_run0 := by decide +kernel

private theorem box12112_1_gram363_run : box12112_1_gram335_right.bind (run row12112Orientation.signs 19 0x3210865251322130321021303210516265326132213032102130321061302130321060322130) = box12112_1_gram363_run0 :=
  box12112_1_gram363_run0_eq

private def box12112_1_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram363_run0 0 0 3 6 (58435065940824) false).map Grid.toRows)
private def box12112_1_gram363_left : Option (Grid 12) := box12112_1_gram363_leftRows.map Grid.ofRows
private theorem box12112_1_gram363_left_eq : splitChild? row12112Orientation.signs box12112_1_gram363_run0 0 0 3 6 (58435065940824) false = box12112_1_gram363_left := by decide +kernel

private def box12112_1_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram363_run0 0 0 3 6 (58435065940824) true).map Grid.toRows)
private def box12112_1_gram363_right : Option (Grid 12) := box12112_1_gram363_rightRows.map Grid.ofRows
private theorem box12112_1_gram363_right_eq : splitChild? row12112Orientation.signs box12112_1_gram363_run0 0 0 3 6 (58435065940824) true = box12112_1_gram363_right := by decide +kernel

private theorem box12112_1_gram364_run : box12112_1_gram363_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram363_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram363_left

private def box12112_1_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram363_left 0 0 2 8 (-61648127543458) false).map Grid.toRows)
private def box12112_1_gram364_left : Option (Grid 12) := box12112_1_gram364_leftRows.map Grid.ofRows
private theorem box12112_1_gram364_left_eq : splitChild? row12112Orientation.signs box12112_1_gram363_left 0 0 2 8 (-61648127543458) false = box12112_1_gram364_left := by decide +kernel

private def box12112_1_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram363_left 0 0 2 8 (-61648127543458) true).map Grid.toRows)
private def box12112_1_gram364_right : Option (Grid 12) := box12112_1_gram364_rightRows.map Grid.ofRows
private theorem box12112_1_gram364_right_eq : splitChild? row12112Orientation.signs box12112_1_gram363_left 0 0 2 8 (-61648127543458) true = box12112_1_gram364_right := by decide +kernel

private def box12112_1_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram364_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_1_gram365_run0 : Option (Grid 12) := box12112_1_gram365_run0Rows.map Grid.ofRows
private theorem box12112_1_gram365_run0_eq : (box12112_1_gram364_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_1_gram365_run0 := by decide +kernel

private theorem box12112_1_gram365_run : box12112_1_gram364_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_1_gram365_run0 :=
  box12112_1_gram365_run0_eq

private def box12112_1_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram365_run0 0 0 3 6 (34148023756720) false).map Grid.toRows)
private def box12112_1_gram365_left : Option (Grid 12) := box12112_1_gram365_leftRows.map Grid.ofRows
private theorem box12112_1_gram365_left_eq : splitChild? row12112Orientation.signs box12112_1_gram365_run0 0 0 3 6 (34148023756720) false = box12112_1_gram365_left := by decide +kernel

private def box12112_1_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram365_run0 0 0 3 6 (34148023756720) true).map Grid.toRows)
private def box12112_1_gram365_right : Option (Grid 12) := box12112_1_gram365_rightRows.map Grid.ofRows
private theorem box12112_1_gram365_right_eq : splitChild? row12112Orientation.signs box12112_1_gram365_run0 0 0 3 6 (34148023756720) true = box12112_1_gram365_right := by decide +kernel

private def box12112_1_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram365_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032))).map Grid.toRows)
private def box12112_1_gram366_run0 : Option (Grid 12) := box12112_1_gram366_run0Rows.map Grid.ofRows
private theorem box12112_1_gram366_run0_eq : (box12112_1_gram365_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032)) = box12112_1_gram366_run0 := by decide +kernel

private theorem box12112_1_gram366_run : box12112_1_gram365_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032) = box12112_1_gram366_run0 :=
  box12112_1_gram366_run0_eq

private def box12112_1_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram366_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram366_left : Option (Grid 12) := box12112_1_gram366_leftRows.map Grid.ofRows
private theorem box12112_1_gram366_left_eq : splitChild? row12112Orientation.signs box12112_1_gram366_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram366_left := by decide +kernel

private def box12112_1_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram366_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram366_right : Option (Grid 12) := box12112_1_gram366_rightRows.map Grid.ofRows
private theorem box12112_1_gram366_right_eq : splitChild? row12112Orientation.signs box12112_1_gram366_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram366_right := by decide +kernel

private def box12112_1_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram366_left.bind (run row12112Orientation.signs 4 0x9071728391838132))).map Grid.toRows)
private def box12112_1_gram367_run0 : Option (Grid 12) := box12112_1_gram367_run0Rows.map Grid.ofRows
private theorem box12112_1_gram367_run0_eq : (box12112_1_gram366_left.bind (run row12112Orientation.signs 4 0x9071728391838132)) = box12112_1_gram367_run0 := by decide +kernel

private theorem box12112_1_gram367_run : box12112_1_gram366_left.bind (run row12112Orientation.signs 4 0x9071728391838132) = box12112_1_gram367_run0 :=
  box12112_1_gram367_run0_eq

private def box12112_1_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram367_run0 0 0 3 6 (22004502664668) false).map Grid.toRows)
private def box12112_1_gram367_left : Option (Grid 12) := box12112_1_gram367_leftRows.map Grid.ofRows
private theorem box12112_1_gram367_left_eq : splitChild? row12112Orientation.signs box12112_1_gram367_run0 0 0 3 6 (22004502664668) false = box12112_1_gram367_left := by decide +kernel

private def box12112_1_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram367_run0 0 0 3 6 (22004502664668) true).map Grid.toRows)
private def box12112_1_gram367_right : Option (Grid 12) := box12112_1_gram367_rightRows.map Grid.ofRows
private theorem box12112_1_gram367_right_eq : splitChild? row12112Orientation.signs box12112_1_gram367_run0 0 0 3 6 (22004502664668) true = box12112_1_gram367_right := by decide +kernel

private def box12112_1_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram367_left.bind (run row12112Orientation.signs 32 0xb873b863b3218690b387b1a5a194b873b863b563b263806365829082b172916251329071926160318690b387538661949183b873b863b263906380636582b37293629271907186906480b26390638063b37293627132703292719071869072839183b2637263906380639362927190718690b376768390638063706386329071869076839183706393629062653261326032))).map Grid.toRows)
private def box12112_1_gram368_run0 : Option (Grid 12) := box12112_1_gram368_run0Rows.map Grid.ofRows
private theorem box12112_1_gram368_run0_eq : (box12112_1_gram367_left.bind (run row12112Orientation.signs 32 0xb873b863b3218690b387b1a5a194b873b863b563b263806365829082b172916251329071926160318690b387538661949183b873b863b263906380636582b37293629271907186906480b26390638063b37293627132703292719071869072839183b2637263906380639362927190718690b376768390638063706386329071869076839183706393629062653261326032)) = box12112_1_gram368_run0 := by decide +kernel

private def box12112_1_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram368_run0.bind (run row12112Orientation.signs 32 0xb873b863b3218690b387b1a5a194b873b863b563b263806365829082b172916251329071926160318690b387538661949183b873b863b263906380636582b37293629271907186906480b26390638063b372))).map Grid.toRows)
private def box12112_1_gram368_run32 : Option (Grid 12) := box12112_1_gram368_run32Rows.map Grid.ofRows
private theorem box12112_1_gram368_run32_eq : (box12112_1_gram368_run0.bind (run row12112Orientation.signs 32 0xb873b863b3218690b387b1a5a194b873b863b563b263806365829082b172916251329071926160318690b387538661949183b873b863b263906380636582b37293629271907186906480b26390638063b372)) = box12112_1_gram368_run32 := by decide +kernel

private def box12112_1_gram368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram368_run32.bind (run row12112Orientation.signs 9 0xb873b863b3218690b387b1a5a194b873b863))).map Grid.toRows)
private def box12112_1_gram368_run64 : Option (Grid 12) := box12112_1_gram368_run64Rows.map Grid.ofRows
private theorem box12112_1_gram368_run64_eq : (box12112_1_gram368_run32.bind (run row12112Orientation.signs 9 0xb873b863b3218690b387b1a5a194b873b863)) = box12112_1_gram368_run64 := by decide +kernel

private theorem box12112_1_gram368_run : box12112_1_gram367_left.bind (run row12112Orientation.signs 73 0xb873b863b3218690b387b1a5a194b873b863b563b263806365829082b172916251329071926160318690b387538661949183b873b863b263906380636582b37293629271907186906480b26390638063b37293627132703292719071869072839183b2637263906380639362927190718690b376768390638063706386329071869076839183706393629062653261326032) = box12112_1_gram368_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xb873b863b3218690b387b1a5a194b873b863b563b263806365829082b172916251329071926160318690b387538661949183b873b863b263906380636582b37293629271907186906480b26390638063b37293627132703292719071869072839183b2637263906380639362927190718690b376768390638063706386329071869076839183706393629062653261326032 box12112_1_gram368_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xb873b863b3218690b387b1a5a194b873b863b563b263806365829082b172916251329071926160318690b387538661949183b873b863b263906380636582b37293629271907186906480b26390638063b372 box12112_1_gram368_run32_eq (box12112_1_gram368_run64_eq))

def box12112_1_gram368 : Tree 12 := .close 73 0xb873b863b3218690b387b1a5a194b873b863b563b263806365829082b172916251329071926160318690b387538661949183b873b863b263906380636582b37293629271907186906480b26390638063b37293627132703292719071869072839183b2637263906380639362927190718690b376768390638063706386329071869076839183706393629062653261326032
private theorem box12112_1_gram368_checked : box12112_1_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram367_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram368_run (by decide +kernel)

private def box12112_1_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram367_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263916265325132b38753866194b873b863b372653271328690648053867283b263726380638690b376768380639071869080637063907186907683918370639362906265326032))).map Grid.toRows)
private def box12112_1_gram369_run0 : Option (Grid 12) := box12112_1_gram369_run0Rows.map Grid.ofRows
private theorem box12112_1_gram369_run0_eq : (box12112_1_gram367_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263916265325132b38753866194b873b863b372653271328690648053867283b263726380638690b376768380639071869080637063907186907683918370639362906265326032)) = box12112_1_gram369_run0 := by decide +kernel

private def box12112_1_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram369_run0.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b563b263916265325132))).map Grid.toRows)
private def box12112_1_gram369_run32 : Option (Grid 12) := box12112_1_gram369_run32Rows.map Grid.ofRows
private theorem box12112_1_gram369_run32_eq : (box12112_1_gram369_run0.bind (run row12112Orientation.signs 8 0x21b7b1a5a194b563b263916265325132)) = box12112_1_gram369_run32 := by decide +kernel

private theorem box12112_1_gram369_run : box12112_1_gram367_right.bind (run row12112Orientation.signs 40 0x21b7b1a5a194b563b263916265325132b38753866194b873b863b372653271328690648053867283b263726380638690b376768380639071869080637063907186907683918370639362906265326032) = box12112_1_gram369_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x21b7b1a5a194b563b263916265325132b38753866194b873b863b372653271328690648053867283b263726380638690b376768380639071869080637063907186907683918370639362906265326032 box12112_1_gram369_run0_eq (box12112_1_gram369_run32_eq)

def box12112_1_gram369 : Tree 12 := .close 40 0x21b7b1a5a194b563b263916265325132b38753866194b873b863b372653271328690648053867283b263726380638690b376768380639071869080637063907186907683918370639362906265326032
private theorem box12112_1_gram369_checked : box12112_1_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram367_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram369_run (by decide +kernel)

def box12112_1_gram367 : Tree 12 := .split 4 0x9071728391838132 3 6 (22004502664668) box12112_1_gram368 box12112_1_gram369
private theorem box12112_1_gram367_checked : box12112_1_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram367_run box12112_1_gram367_left_eq box12112_1_gram367_right_eq box12112_1_gram368_checked box12112_1_gram369_checked

private def box12112_1_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram366_right.bind (run row12112Orientation.signs 8 0x91849162846161946480806386328132))).map Grid.toRows)
private def box12112_1_gram370_run0 : Option (Grid 12) := box12112_1_gram370_run0Rows.map Grid.ofRows
private theorem box12112_1_gram370_run0_eq : (box12112_1_gram366_right.bind (run row12112Orientation.signs 8 0x91849162846161946480806386328132)) = box12112_1_gram370_run0 := by decide +kernel

private theorem box12112_1_gram370_run : box12112_1_gram366_right.bind (run row12112Orientation.signs 8 0x91849162846161946480806386328132) = box12112_1_gram370_run0 :=
  box12112_1_gram370_run0_eq

def box12112_1_gram370 : Tree 12 := .close 8 0x91849162846161946480806386328132
private theorem box12112_1_gram370_checked : box12112_1_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram370_run (by decide +kernel)

def box12112_1_gram366 : Tree 12 := .split 11 0x8690907190217063768391639362b162906261326032 2 8 (-85399659460456) box12112_1_gram367 box12112_1_gram370
private theorem box12112_1_gram366_checked : box12112_1_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram365_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram366_run box12112_1_gram366_left_eq box12112_1_gram366_right_eq box12112_1_gram367_checked box12112_1_gram370_checked

private def box12112_1_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram365_right.bind (run row12112Orientation.signs 11 0x8690907170639162768391639362b162906261326032))).map Grid.toRows)
private def box12112_1_gram371_run0 : Option (Grid 12) := box12112_1_gram371_run0Rows.map Grid.ofRows
private theorem box12112_1_gram371_run0_eq : (box12112_1_gram365_right.bind (run row12112Orientation.signs 11 0x8690907170639162768391639362b162906261326032)) = box12112_1_gram371_run0 := by decide +kernel

private theorem box12112_1_gram371_run : box12112_1_gram365_right.bind (run row12112Orientation.signs 11 0x8690907170639162768391639362b162906261326032) = box12112_1_gram371_run0 :=
  box12112_1_gram371_run0_eq

private def box12112_1_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram371_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram371_left : Option (Grid 12) := box12112_1_gram371_leftRows.map Grid.ofRows
private theorem box12112_1_gram371_left_eq : splitChild? row12112Orientation.signs box12112_1_gram371_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram371_left := by decide +kernel

private def box12112_1_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram371_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram371_right : Option (Grid 12) := box12112_1_gram371_rightRows.map Grid.ofRows
private theorem box12112_1_gram371_right_eq : splitChild? row12112Orientation.signs box12112_1_gram371_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram371_right := by decide +kernel

private def box12112_1_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram371_left.bind (run row12112Orientation.signs 3 0x421092717283))).map Grid.toRows)
private def box12112_1_gram372_run0 : Option (Grid 12) := box12112_1_gram372_run0Rows.map Grid.ofRows
private theorem box12112_1_gram372_run0_eq : (box12112_1_gram371_left.bind (run row12112Orientation.signs 3 0x421092717283)) = box12112_1_gram372_run0 := by decide +kernel

private theorem box12112_1_gram372_run : box12112_1_gram371_left.bind (run row12112Orientation.signs 3 0x421092717283) = box12112_1_gram372_run0 :=
  box12112_1_gram372_run0_eq

private def box12112_1_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram372_run0 0 0 3 6 (46291544848772) false).map Grid.toRows)
private def box12112_1_gram372_left : Option (Grid 12) := box12112_1_gram372_leftRows.map Grid.ofRows
private theorem box12112_1_gram372_left_eq : splitChild? row12112Orientation.signs box12112_1_gram372_run0 0 0 3 6 (46291544848772) false = box12112_1_gram372_left := by decide +kernel

private def box12112_1_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram372_run0 0 0 3 6 (46291544848772) true).map Grid.toRows)
private def box12112_1_gram372_right : Option (Grid 12) := box12112_1_gram372_rightRows.map Grid.ofRows
private theorem box12112_1_gram372_right_eq : splitChild? row12112Orientation.signs box12112_1_gram372_run0 0 0 3 6 (46291544848772) true = box12112_1_gram372_right := by decide +kernel

private def box12112_1_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram372_left.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a5a194b563b2635182b37291628132a2b15461b1a5a19461948173b563b263b372b172713264807283b2637263806340318690b3767683806386324391907186907063936291629062653261326032))).map Grid.toRows)
private def box12112_1_gram373_run0 : Option (Grid 12) := box12112_1_gram373_run0Rows.map Grid.ofRows
private theorem box12112_1_gram373_run0_eq : (box12112_1_gram372_left.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a5a194b563b2635182b37291628132a2b15461b1a5a19461948173b563b263b372b172713264807283b2637263806340318690b3767683806386324391907186907063936291629062653261326032)) = box12112_1_gram373_run0 := by decide +kernel

private def box12112_1_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram373_run0.bind (run row12112Orientation.signs 12 0xb241b421421042a5b1a5a194b563b2635182b37291628132))).map Grid.toRows)
private def box12112_1_gram373_run32 : Option (Grid 12) := box12112_1_gram373_run32Rows.map Grid.ofRows
private theorem box12112_1_gram373_run32_eq : (box12112_1_gram373_run0.bind (run row12112Orientation.signs 12 0xb241b421421042a5b1a5a194b563b2635182b37291628132)) = box12112_1_gram373_run32 := by decide +kernel

private theorem box12112_1_gram373_run : box12112_1_gram372_left.bind (run row12112Orientation.signs 44 0xb241b421421042a5b1a5a194b563b2635182b37291628132a2b15461b1a5a19461948173b563b263b372b172713264807283b2637263806340318690b3767683806386324391907186907063936291629062653261326032) = box12112_1_gram373_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb241b421421042a5b1a5a194b563b2635182b37291628132a2b15461b1a5a19461948173b563b263b372b172713264807283b2637263806340318690b3767683806386324391907186907063936291629062653261326032 box12112_1_gram373_run0_eq (box12112_1_gram373_run32_eq)

def box12112_1_gram373 : Tree 12 := .close 44 0xb241b421421042a5b1a5a194b563b2635182b37291628132a2b15461b1a5a19461948173b563b263b372b172713264807283b2637263806340318690b3767683806386324391907186907063936291629062653261326032
private theorem box12112_1_gram373_checked : box12112_1_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram373_run (by decide +kernel)

private def box12112_1_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram372_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132))).map Grid.toRows)
private def box12112_1_gram374_run0 : Option (Grid 12) := box12112_1_gram374_run0Rows.map Grid.ofRows
private theorem box12112_1_gram374_run0_eq : (box12112_1_gram372_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132)) = box12112_1_gram374_run0 := by decide +kernel

private theorem box12112_1_gram374_run : box12112_1_gram372_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132) = box12112_1_gram374_run0 :=
  box12112_1_gram374_run0_eq

def box12112_1_gram374 : Tree 12 := .close 11 0x61946430403143214253439154619362916265326132
private theorem box12112_1_gram374_checked : box12112_1_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram374_run (by decide +kernel)

def box12112_1_gram372 : Tree 12 := .split 3 0x421092717283 3 6 (46291544848772) box12112_1_gram373 box12112_1_gram374
private theorem box12112_1_gram372_checked : box12112_1_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram371_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram372_run box12112_1_gram372_left_eq box12112_1_gram372_right_eq box12112_1_gram373_checked box12112_1_gram374_checked

private def box12112_1_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram371_right.bind (run row12112Orientation.signs 17 0x81428491428184614251549695864285618382638163658263826182518286328132))).map Grid.toRows)
private def box12112_1_gram375_run0 : Option (Grid 12) := box12112_1_gram375_run0Rows.map Grid.ofRows
private theorem box12112_1_gram375_run0_eq : (box12112_1_gram371_right.bind (run row12112Orientation.signs 17 0x81428491428184614251549695864285618382638163658263826182518286328132)) = box12112_1_gram375_run0 := by decide +kernel

private theorem box12112_1_gram375_run : box12112_1_gram371_right.bind (run row12112Orientation.signs 17 0x81428491428184614251549695864285618382638163658263826182518286328132) = box12112_1_gram375_run0 :=
  box12112_1_gram375_run0_eq

def box12112_1_gram375 : Tree 12 := .close 17 0x81428491428184614251549695864285618382638163658263826182518286328132
private theorem box12112_1_gram375_checked : box12112_1_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram371_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram375_run (by decide +kernel)

def box12112_1_gram371 : Tree 12 := .split 11 0x8690907170639162768391639362b162906261326032 2 8 (-85399659460456) box12112_1_gram372 box12112_1_gram375
private theorem box12112_1_gram371_checked : box12112_1_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram365_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram371_run box12112_1_gram371_left_eq box12112_1_gram371_right_eq box12112_1_gram372_checked box12112_1_gram375_checked

def box12112_1_gram365 : Tree 12 := .split 2 0x92717283 3 6 (34148023756720) box12112_1_gram366 box12112_1_gram371
private theorem box12112_1_gram365_checked : box12112_1_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram364_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram365_run box12112_1_gram365_left_eq box12112_1_gram365_right_eq box12112_1_gram366_checked box12112_1_gram371_checked

private def box12112_1_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram364_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_1_gram376_run0 : Option (Grid 12) := box12112_1_gram376_run0Rows.map Grid.ofRows
private theorem box12112_1_gram376_run0_eq : (box12112_1_gram364_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_1_gram376_run0 := by decide +kernel

private theorem box12112_1_gram376_run : box12112_1_gram364_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_1_gram376_run0 :=
  box12112_1_gram376_run0_eq

def box12112_1_gram376 : Tree 12 := .close 2 0x86528632
private theorem box12112_1_gram376_checked : box12112_1_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram364_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram376_run (by decide +kernel)

def box12112_1_gram364 : Tree 12 := .split 0 0x0 2 8 (-61648127543458) box12112_1_gram365 box12112_1_gram376
private theorem box12112_1_gram364_checked : box12112_1_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram363_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram364_run box12112_1_gram364_left_eq box12112_1_gram364_right_eq box12112_1_gram365_checked box12112_1_gram376_checked

private def box12112_1_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram363_right.bind (run row12112Orientation.signs 14 0xa251a194916291709021906292718265726370638652653261326032))).map Grid.toRows)
private def box12112_1_gram377_run0 : Option (Grid 12) := box12112_1_gram377_run0Rows.map Grid.ofRows
private theorem box12112_1_gram377_run0_eq : (box12112_1_gram363_right.bind (run row12112Orientation.signs 14 0xa251a194916291709021906292718265726370638652653261326032)) = box12112_1_gram377_run0 := by decide +kernel

private theorem box12112_1_gram377_run : box12112_1_gram363_right.bind (run row12112Orientation.signs 14 0xa251a194916291709021906292718265726370638652653261326032) = box12112_1_gram377_run0 :=
  box12112_1_gram377_run0_eq

private def box12112_1_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram377_run0 0 0 2 8 (-73613498040215) false).map Grid.toRows)
private def box12112_1_gram377_left : Option (Grid 12) := box12112_1_gram377_leftRows.map Grid.ofRows
private theorem box12112_1_gram377_left_eq : splitChild? row12112Orientation.signs box12112_1_gram377_run0 0 0 2 8 (-73613498040215) false = box12112_1_gram377_left := by decide +kernel

private def box12112_1_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram377_run0 0 0 2 8 (-73613498040215) true).map Grid.toRows)
private def box12112_1_gram377_right : Option (Grid 12) := box12112_1_gram377_rightRows.map Grid.ofRows
private theorem box12112_1_gram377_right_eq : splitChild? row12112Orientation.signs box12112_1_gram377_run0 0 0 2 8 (-73613498040215) true = box12112_1_gram377_right := by decide +kernel

private def box12112_1_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram377_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283))).map Grid.toRows)
private def box12112_1_gram378_run0 : Option (Grid 12) := box12112_1_gram378_run0Rows.map Grid.ofRows
private theorem box12112_1_gram378_run0_eq : (box12112_1_gram377_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283)) = box12112_1_gram378_run0 := by decide +kernel

private theorem box12112_1_gram378_run : box12112_1_gram377_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283) = box12112_1_gram378_run0 :=
  box12112_1_gram378_run0_eq

private def box12112_1_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram378_run0 0 0 3 6 (82722108124927) false).map Grid.toRows)
private def box12112_1_gram378_left : Option (Grid 12) := box12112_1_gram378_leftRows.map Grid.ofRows
private theorem box12112_1_gram378_left_eq : splitChild? row12112Orientation.signs box12112_1_gram378_run0 0 0 3 6 (82722108124927) false = box12112_1_gram378_left := by decide +kernel

private def box12112_1_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram378_run0 0 0 3 6 (82722108124927) true).map Grid.toRows)
private def box12112_1_gram378_right : Option (Grid 12) := box12112_1_gram378_rightRows.map Grid.ofRows
private theorem box12112_1_gram378_right_eq : splitChild? row12112Orientation.signs box12112_1_gram378_run0 0 0 3 6 (82722108124927) true = box12112_1_gram378_right := by decide +kernel

private def box12112_1_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram378_left.bind (run row12112Orientation.signs 15 0x603163216194643040314321429643916480936291628652653261326032))).map Grid.toRows)
private def box12112_1_gram379_run0 : Option (Grid 12) := box12112_1_gram379_run0Rows.map Grid.ofRows
private theorem box12112_1_gram379_run0_eq : (box12112_1_gram378_left.bind (run row12112Orientation.signs 15 0x603163216194643040314321429643916480936291628652653261326032)) = box12112_1_gram379_run0 := by decide +kernel

private theorem box12112_1_gram379_run : box12112_1_gram378_left.bind (run row12112Orientation.signs 15 0x603163216194643040314321429643916480936291628652653261326032) = box12112_1_gram379_run0 :=
  box12112_1_gram379_run0_eq

def box12112_1_gram379 : Tree 12 := .close 15 0x603163216194643040314321429643916480936291628652653261326032
private theorem box12112_1_gram379_checked : box12112_1_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram378_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram379_run (by decide +kernel)

private def box12112_1_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram378_right.bind (run row12112Orientation.signs 32 0xb1a4b172b432a13243214230a3b64296b263a653a253b3724031a321432164304210a3b74296b263b372b362a3414031a72164807280b26372637063b372849143917280b120728576837563b2637263b06370639362916281628652653261326032))).map Grid.toRows)
private def box12112_1_gram380_run0 : Option (Grid 12) := box12112_1_gram380_run0Rows.map Grid.ofRows
private theorem box12112_1_gram380_run0_eq : (box12112_1_gram378_right.bind (run row12112Orientation.signs 32 0xb1a4b172b432a13243214230a3b64296b263a653a253b3724031a321432164304210a3b74296b263b372b362a3414031a72164807280b26372637063b372849143917280b120728576837563b2637263b06370639362916281628652653261326032)) = box12112_1_gram380_run0 := by decide +kernel

private def box12112_1_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram380_run0.bind (run row12112Orientation.signs 17 0xb1a4b172b432a13243214230a3b64296b263a653a253b3724031a321432164304210))).map Grid.toRows)
private def box12112_1_gram380_run32 : Option (Grid 12) := box12112_1_gram380_run32Rows.map Grid.ofRows
private theorem box12112_1_gram380_run32_eq : (box12112_1_gram380_run0.bind (run row12112Orientation.signs 17 0xb1a4b172b432a13243214230a3b64296b263a653a253b3724031a321432164304210)) = box12112_1_gram380_run32 := by decide +kernel

private theorem box12112_1_gram380_run : box12112_1_gram378_right.bind (run row12112Orientation.signs 49 0xb1a4b172b432a13243214230a3b64296b263a653a253b3724031a321432164304210a3b74296b263b372b362a3414031a72164807280b26372637063b372849143917280b120728576837563b2637263b06370639362916281628652653261326032) = box12112_1_gram380_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb1a4b172b432a13243214230a3b64296b263a653a253b3724031a321432164304210a3b74296b263b372b362a3414031a72164807280b26372637063b372849143917280b120728576837563b2637263b06370639362916281628652653261326032 box12112_1_gram380_run0_eq (box12112_1_gram380_run32_eq)

def box12112_1_gram380 : Tree 12 := .close 49 0xb1a4b172b432a13243214230a3b64296b263a653a253b3724031a321432164304210a3b74296b263b372b362a3414031a72164807280b26372637063b372849143917280b120728576837563b2637263b06370639362916281628652653261326032
private theorem box12112_1_gram380_checked : box12112_1_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram378_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram380_run (by decide +kernel)

def box12112_1_gram378 : Tree 12 := .split 6 0x421040314391936292717283 3 6 (82722108124927) box12112_1_gram379 box12112_1_gram380
private theorem box12112_1_gram378_checked : box12112_1_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram378_run box12112_1_gram378_left_eq box12112_1_gram378_right_eq box12112_1_gram379_checked box12112_1_gram380_checked

private def box12112_1_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram377_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_1_gram381_run0 : Option (Grid 12) := box12112_1_gram381_run0Rows.map Grid.ofRows
private theorem box12112_1_gram381_run0_eq : (box12112_1_gram377_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_1_gram381_run0 := by decide +kernel

private theorem box12112_1_gram381_run : box12112_1_gram377_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_1_gram381_run0 :=
  box12112_1_gram381_run0_eq

def box12112_1_gram381 : Tree 12 := .close 2 0x86328620
private theorem box12112_1_gram381_checked : box12112_1_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram381_run (by decide +kernel)

def box12112_1_gram377 : Tree 12 := .split 14 0xa251a194916291709021906292718265726370638652653261326032 2 8 (-73613498040215) box12112_1_gram378 box12112_1_gram381
private theorem box12112_1_gram377_checked : box12112_1_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram363_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram377_run box12112_1_gram377_left_eq box12112_1_gram377_right_eq box12112_1_gram378_checked box12112_1_gram381_checked

def box12112_1_gram363 : Tree 12 := .split 19 0x3210865251322130321021303210516265326132213032102130321061302130321060322130 3 6 (58435065940824) box12112_1_gram364 box12112_1_gram377
private theorem box12112_1_gram363_checked : box12112_1_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram363_run box12112_1_gram363_left_eq box12112_1_gram363_right_eq box12112_1_gram364_checked box12112_1_gram377_checked

def box12112_1_gram335 : Tree 12 := .split 0 0x0 2 3 (81209395265973) box12112_1_gram336 box12112_1_gram363
theorem box12112_1_gram335_checked : box12112_1_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram335_run box12112_1_gram335_left_eq box12112_1_gram335_right_eq box12112_1_gram336_checked box12112_1_gram363_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
