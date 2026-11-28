module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram238_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_12_gram239_run0 : Option (Grid 12) := box12112_12_gram239_run0Rows.map Grid.ofRows
private theorem box12112_12_gram239_run0_eq : (box12112_12_gram238_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_12_gram239_run0 := by decide +kernel

private theorem box12112_12_gram239_run : box12112_12_gram238_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_12_gram239_run0 :=
  box12112_12_gram239_run0_eq

private def box12112_12_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram239_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram239_left : Option (Grid 12) := box12112_12_gram239_leftRows.map Grid.ofRows
private theorem box12112_12_gram239_left_eq : splitChild? row12112Orientation.signs box12112_12_gram239_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram239_left := by decide +kernel

private def box12112_12_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram239_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram239_right : Option (Grid 12) := box12112_12_gram239_rightRows.map Grid.ofRows
private theorem box12112_12_gram239_right_eq : splitChild? row12112Orientation.signs box12112_12_gram239_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram239_right := by decide +kernel

private theorem box12112_12_gram240_run : box12112_12_gram239_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram239_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram239_left

private def box12112_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram239_left 0 0 2 3 (52774246781114) false).map Grid.toRows)
private def box12112_12_gram240_left : Option (Grid 12) := box12112_12_gram240_leftRows.map Grid.ofRows
private theorem box12112_12_gram240_left_eq : splitChild? row12112Orientation.signs box12112_12_gram239_left 0 0 2 3 (52774246781114) false = box12112_12_gram240_left := by decide +kernel

private def box12112_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram239_left 0 0 2 3 (52774246781114) true).map Grid.toRows)
private def box12112_12_gram240_right : Option (Grid 12) := box12112_12_gram240_rightRows.map Grid.ofRows
private theorem box12112_12_gram240_right_eq : splitChild? row12112Orientation.signs box12112_12_gram239_left 0 0 2 3 (52774246781114) true = box12112_12_gram240_right := by decide +kernel

private def box12112_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram240_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_12_gram241_run0 : Option (Grid 12) := box12112_12_gram241_run0Rows.map Grid.ofRows
private theorem box12112_12_gram241_run0_eq : (box12112_12_gram240_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_12_gram241_run0 := by decide +kernel

private theorem box12112_12_gram241_run : box12112_12_gram240_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_12_gram241_run0 :=
  box12112_12_gram241_run0_eq

private def box12112_12_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram241_run0 0 0 3 6 (-57675963514456) false).map Grid.toRows)
private def box12112_12_gram241_left : Option (Grid 12) := box12112_12_gram241_leftRows.map Grid.ofRows
private theorem box12112_12_gram241_left_eq : splitChild? row12112Orientation.signs box12112_12_gram241_run0 0 0 3 6 (-57675963514456) false = box12112_12_gram241_left := by decide +kernel

private def box12112_12_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram241_run0 0 0 3 6 (-57675963514456) true).map Grid.toRows)
private def box12112_12_gram241_right : Option (Grid 12) := box12112_12_gram241_rightRows.map Grid.ofRows
private theorem box12112_12_gram241_right_eq : splitChild? row12112Orientation.signs box12112_12_gram241_run0 0 0 3 6 (-57675963514456) true = box12112_12_gram241_right := by decide +kernel

private def box12112_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram241_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_12_gram242_run0 : Option (Grid 12) := box12112_12_gram242_run0Rows.map Grid.ofRows
private theorem box12112_12_gram242_run0_eq : (box12112_12_gram241_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_12_gram242_run0 := by decide +kernel

private theorem box12112_12_gram242_run : box12112_12_gram241_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_12_gram242_run0 :=
  box12112_12_gram242_run0_eq

private def box12112_12_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram242_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram242_left : Option (Grid 12) := box12112_12_gram242_leftRows.map Grid.ofRows
private theorem box12112_12_gram242_left_eq : splitChild? row12112Orientation.signs box12112_12_gram242_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram242_left := by decide +kernel

private def box12112_12_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram242_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram242_right : Option (Grid 12) := box12112_12_gram242_rightRows.map Grid.ofRows
private theorem box12112_12_gram242_right_eq : splitChild? row12112Orientation.signs box12112_12_gram242_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram242_right := by decide +kernel

private theorem box12112_12_gram243_run : box12112_12_gram242_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram242_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram242_left

private def box12112_12_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram242_left 0 0 2 3 (36419177433546) false).map Grid.toRows)
private def box12112_12_gram243_left : Option (Grid 12) := box12112_12_gram243_leftRows.map Grid.ofRows
private theorem box12112_12_gram243_left_eq : splitChild? row12112Orientation.signs box12112_12_gram242_left 0 0 2 3 (36419177433546) false = box12112_12_gram243_left := by decide +kernel

private def box12112_12_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram242_left 0 0 2 3 (36419177433546) true).map Grid.toRows)
private def box12112_12_gram243_right : Option (Grid 12) := box12112_12_gram243_rightRows.map Grid.ofRows
private theorem box12112_12_gram243_right_eq : splitChild? row12112Orientation.signs box12112_12_gram242_left 0 0 2 3 (36419177433546) true = box12112_12_gram243_right := by decide +kernel

private def box12112_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram243_left.bind (run row12112Orientation.signs 24 0x864184314396648343824281843142314310429640316480431040319362438192839362813292868163863261322130))).map Grid.toRows)
private def box12112_12_gram244_run0 : Option (Grid 12) := box12112_12_gram244_run0Rows.map Grid.ofRows
private theorem box12112_12_gram244_run0_eq : (box12112_12_gram243_left.bind (run row12112Orientation.signs 24 0x864184314396648343824281843142314310429640316480431040319362438192839362813292868163863261322130)) = box12112_12_gram244_run0 := by decide +kernel

private theorem box12112_12_gram244_run : box12112_12_gram243_left.bind (run row12112Orientation.signs 24 0x864184314396648343824281843142314310429640316480431040319362438192839362813292868163863261322130) = box12112_12_gram244_run0 :=
  box12112_12_gram244_run0_eq

def box12112_12_gram244 : Tree 12 := .close 24 0x864184314396648343824281843142314310429640316480431040319362438192839362813292868163863261322130
private theorem box12112_12_gram244_checked : box12112_12_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram243_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram244_run (by decide +kernel)

private def box12112_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram243_right.bind (run row12112Orientation.signs 15 0x619464838453436143106194648040314381918286328132613260322130))).map Grid.toRows)
private def box12112_12_gram245_run0 : Option (Grid 12) := box12112_12_gram245_run0Rows.map Grid.ofRows
private theorem box12112_12_gram245_run0_eq : (box12112_12_gram243_right.bind (run row12112Orientation.signs 15 0x619464838453436143106194648040314381918286328132613260322130)) = box12112_12_gram245_run0 := by decide +kernel

private theorem box12112_12_gram245_run : box12112_12_gram243_right.bind (run row12112Orientation.signs 15 0x619464838453436143106194648040314381918286328132613260322130) = box12112_12_gram245_run0 :=
  box12112_12_gram245_run0_eq

def box12112_12_gram245 : Tree 12 := .close 15 0x619464838453436143106194648040314381918286328132613260322130
private theorem box12112_12_gram245_checked : box12112_12_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram243_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram245_run (by decide +kernel)

def box12112_12_gram243 : Tree 12 := .split 0 0x0 2 3 (36419177433546) box12112_12_gram244 box12112_12_gram245
private theorem box12112_12_gram243_checked : box12112_12_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram242_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram243_run box12112_12_gram243_left_eq box12112_12_gram243_right_eq box12112_12_gram244_checked box12112_12_gram245_checked

private def box12112_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram242_right.bind (run row12112Orientation.signs 2 0x42858632))).map Grid.toRows)
private def box12112_12_gram246_run0 : Option (Grid 12) := box12112_12_gram246_run0Rows.map Grid.ofRows
private theorem box12112_12_gram246_run0_eq : (box12112_12_gram242_right.bind (run row12112Orientation.signs 2 0x42858632)) = box12112_12_gram246_run0 := by decide +kernel

private theorem box12112_12_gram246_run : box12112_12_gram242_right.bind (run row12112Orientation.signs 2 0x42858632) = box12112_12_gram246_run0 :=
  box12112_12_gram246_run0_eq

private def box12112_12_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram246_run0 0 0 2 3 (36419177433546) false).map Grid.toRows)
private def box12112_12_gram246_left : Option (Grid 12) := box12112_12_gram246_leftRows.map Grid.ofRows
private theorem box12112_12_gram246_left_eq : splitChild? row12112Orientation.signs box12112_12_gram246_run0 0 0 2 3 (36419177433546) false = box12112_12_gram246_left := by decide +kernel

private def box12112_12_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram246_run0 0 0 2 3 (36419177433546) true).map Grid.toRows)
private def box12112_12_gram246_right : Option (Grid 12) := box12112_12_gram246_rightRows.map Grid.ofRows
private theorem box12112_12_gram246_right_eq : splitChild? row12112Orientation.signs box12112_12_gram246_run0 0 0 2 3 (36419177433546) true = box12112_12_gram246_right := by decide +kernel

private def box12112_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram246_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_12_gram247_run0 : Option (Grid 12) := box12112_12_gram247_run0Rows.map Grid.ofRows
private theorem box12112_12_gram247_run0_eq : (box12112_12_gram246_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_12_gram247_run0 := by decide +kernel

private theorem box12112_12_gram247_run : box12112_12_gram246_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_12_gram247_run0 :=
  box12112_12_gram247_run0_eq

def box12112_12_gram247 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_12_gram247_checked : box12112_12_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram246_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram247_run (by decide +kernel)

private def box12112_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram246_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130))).map Grid.toRows)
private def box12112_12_gram248_run0 : Option (Grid 12) := box12112_12_gram248_run0Rows.map Grid.ofRows
private theorem box12112_12_gram248_run0_eq : (box12112_12_gram246_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130)) = box12112_12_gram248_run0 := by decide +kernel

private theorem box12112_12_gram248_run : box12112_12_gram246_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130) = box12112_12_gram248_run0 :=
  box12112_12_gram248_run0_eq

def box12112_12_gram248 : Tree 12 := .close 10 0x8431432184604310421040314381813260322130
private theorem box12112_12_gram248_checked : box12112_12_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram248_run (by decide +kernel)

def box12112_12_gram246 : Tree 12 := .split 2 0x42858632 2 3 (36419177433546) box12112_12_gram247 box12112_12_gram248
private theorem box12112_12_gram246_checked : box12112_12_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram242_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram246_run box12112_12_gram246_left_eq box12112_12_gram246_right_eq box12112_12_gram247_checked box12112_12_gram248_checked

def box12112_12_gram242 : Tree 12 := .split 2 0x61306032 2 8 (-89861023753828) box12112_12_gram243 box12112_12_gram246
private theorem box12112_12_gram242_checked : box12112_12_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram241_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram242_run box12112_12_gram242_left_eq box12112_12_gram242_right_eq box12112_12_gram243_checked box12112_12_gram246_checked

private def box12112_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram241_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_12_gram249_run0 : Option (Grid 12) := box12112_12_gram249_run0Rows.map Grid.ofRows
private theorem box12112_12_gram249_run0_eq : (box12112_12_gram241_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_12_gram249_run0 := by decide +kernel

private theorem box12112_12_gram249_run : box12112_12_gram241_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_12_gram249_run0 :=
  box12112_12_gram249_run0_eq

private def box12112_12_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram249_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram249_left : Option (Grid 12) := box12112_12_gram249_leftRows.map Grid.ofRows
private theorem box12112_12_gram249_left_eq : splitChild? row12112Orientation.signs box12112_12_gram249_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram249_left := by decide +kernel

private def box12112_12_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram249_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram249_right : Option (Grid 12) := box12112_12_gram249_rightRows.map Grid.ofRows
private theorem box12112_12_gram249_right_eq : splitChild? row12112Orientation.signs box12112_12_gram249_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram249_right := by decide +kernel

private theorem box12112_12_gram250_run : box12112_12_gram249_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram249_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram249_left

private def box12112_12_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram249_left 0 0 2 3 (36419177433546) false).map Grid.toRows)
private def box12112_12_gram250_left : Option (Grid 12) := box12112_12_gram250_leftRows.map Grid.ofRows
private theorem box12112_12_gram250_left_eq : splitChild? row12112Orientation.signs box12112_12_gram249_left 0 0 2 3 (36419177433546) false = box12112_12_gram250_left := by decide +kernel

private def box12112_12_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram249_left 0 0 2 3 (36419177433546) true).map Grid.toRows)
private def box12112_12_gram250_right : Option (Grid 12) := box12112_12_gram250_rightRows.map Grid.ofRows
private theorem box12112_12_gram250_right_eq : splitChild? row12112Orientation.signs box12112_12_gram249_left 0 0 2 3 (36419177433546) true = box12112_12_gram250_right := by decide +kernel

private def box12112_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram250_left.bind (run row12112Orientation.signs 21 0xb273b263b36263b7b3877683b273b863863263b7b3877683b873b863b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_12_gram251_run0 : Option (Grid 12) := box12112_12_gram251_run0Rows.map Grid.ofRows
private theorem box12112_12_gram251_run0_eq : (box12112_12_gram250_left.bind (run row12112Orientation.signs 21 0xb273b263b36263b7b3877683b273b863863263b7b3877683b873b863b372863263b7b276768372838632)) = box12112_12_gram251_run0 := by decide +kernel

private theorem box12112_12_gram251_run : box12112_12_gram250_left.bind (run row12112Orientation.signs 21 0xb273b263b36263b7b3877683b273b863863263b7b3877683b873b863b372863263b7b276768372838632) = box12112_12_gram251_run0 :=
  box12112_12_gram251_run0_eq

def box12112_12_gram251 : Tree 12 := .close 21 0xb273b263b36263b7b3877683b273b863863263b7b3877683b873b863b372863263b7b276768372838632
private theorem box12112_12_gram251_checked : box12112_12_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram251_run (by decide +kernel)

private def box12112_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram250_right.bind (run row12112Orientation.signs 15 0x619491848461619464804031807370324381728391828132613260322130))).map Grid.toRows)
private def box12112_12_gram252_run0 : Option (Grid 12) := box12112_12_gram252_run0Rows.map Grid.ofRows
private theorem box12112_12_gram252_run0_eq : (box12112_12_gram250_right.bind (run row12112Orientation.signs 15 0x619491848461619464804031807370324381728391828132613260322130)) = box12112_12_gram252_run0 := by decide +kernel

private theorem box12112_12_gram252_run : box12112_12_gram250_right.bind (run row12112Orientation.signs 15 0x619491848461619464804031807370324381728391828132613260322130) = box12112_12_gram252_run0 :=
  box12112_12_gram252_run0_eq

def box12112_12_gram252 : Tree 12 := .close 15 0x619491848461619464804031807370324381728391828132613260322130
private theorem box12112_12_gram252_checked : box12112_12_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram252_run (by decide +kernel)

def box12112_12_gram250 : Tree 12 := .split 0 0x0 2 3 (36419177433546) box12112_12_gram251 box12112_12_gram252
private theorem box12112_12_gram250_checked : box12112_12_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram249_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram250_run box12112_12_gram250_left_eq box12112_12_gram250_right_eq box12112_12_gram251_checked box12112_12_gram252_checked

private def box12112_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram249_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_12_gram253_run0 : Option (Grid 12) := box12112_12_gram253_run0Rows.map Grid.ofRows
private theorem box12112_12_gram253_run0_eq : (box12112_12_gram249_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_12_gram253_run0 := by decide +kernel

private theorem box12112_12_gram253_run : box12112_12_gram249_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_12_gram253_run0 :=
  box12112_12_gram253_run0_eq

def box12112_12_gram253 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_12_gram253_checked : box12112_12_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram253_run (by decide +kernel)

def box12112_12_gram249 : Tree 12 := .split 4 0x8632865265326130 2 8 (-89861023753828) box12112_12_gram250 box12112_12_gram253
private theorem box12112_12_gram249_checked : box12112_12_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram241_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram249_run box12112_12_gram249_left_eq box12112_12_gram249_right_eq box12112_12_gram250_checked box12112_12_gram253_checked

def box12112_12_gram241 : Tree 12 := .split 3 0x865265326032 3 6 (-57675963514456) box12112_12_gram242 box12112_12_gram249
private theorem box12112_12_gram241_checked : box12112_12_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram240_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram241_run box12112_12_gram241_left_eq box12112_12_gram241_right_eq box12112_12_gram242_checked box12112_12_gram249_checked

private theorem box12112_12_gram254_run : box12112_12_gram240_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram240_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram240_right

private def box12112_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram240_right 0 0 3 6 (-57675963514456) false).map Grid.toRows)
private def box12112_12_gram254_left : Option (Grid 12) := box12112_12_gram254_leftRows.map Grid.ofRows
private theorem box12112_12_gram254_left_eq : splitChild? row12112Orientation.signs box12112_12_gram240_right 0 0 3 6 (-57675963514456) false = box12112_12_gram254_left := by decide +kernel

private def box12112_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram240_right 0 0 3 6 (-57675963514456) true).map Grid.toRows)
private def box12112_12_gram254_right : Option (Grid 12) := box12112_12_gram254_rightRows.map Grid.ofRows
private theorem box12112_12_gram254_right_eq : splitChild? row12112Orientation.signs box12112_12_gram240_right 0 0 3 6 (-57675963514456) true = box12112_12_gram254_right := by decide +kernel

private def box12112_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram254_left.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_12_gram255_run0 : Option (Grid 12) := box12112_12_gram255_run0Rows.map Grid.ofRows
private theorem box12112_12_gram255_run0_eq : (box12112_12_gram254_left.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_12_gram255_run0 := by decide +kernel

private theorem box12112_12_gram255_run : box12112_12_gram254_left.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_12_gram255_run0 :=
  box12112_12_gram255_run0_eq

private def box12112_12_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram255_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram255_left : Option (Grid 12) := box12112_12_gram255_leftRows.map Grid.ofRows
private theorem box12112_12_gram255_left_eq : splitChild? row12112Orientation.signs box12112_12_gram255_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram255_left := by decide +kernel

private def box12112_12_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram255_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram255_right : Option (Grid 12) := box12112_12_gram255_rightRows.map Grid.ofRows
private theorem box12112_12_gram255_right_eq : splitChild? row12112Orientation.signs box12112_12_gram255_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram255_right := by decide +kernel

private def box12112_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram255_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_12_gram256_run0 : Option (Grid 12) := box12112_12_gram256_run0Rows.map Grid.ofRows
private theorem box12112_12_gram256_run0_eq : (box12112_12_gram255_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_12_gram256_run0 := by decide +kernel

private theorem box12112_12_gram256_run : box12112_12_gram255_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_12_gram256_run0 :=
  box12112_12_gram256_run0_eq

private def box12112_12_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram256_run0 0 0 2 3 (69129316128682) false).map Grid.toRows)
private def box12112_12_gram256_left : Option (Grid 12) := box12112_12_gram256_leftRows.map Grid.ofRows
private theorem box12112_12_gram256_left_eq : splitChild? row12112Orientation.signs box12112_12_gram256_run0 0 0 2 3 (69129316128682) false = box12112_12_gram256_left := by decide +kernel

private def box12112_12_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram256_run0 0 0 2 3 (69129316128682) true).map Grid.toRows)
private def box12112_12_gram256_right : Option (Grid 12) := box12112_12_gram256_rightRows.map Grid.ofRows
private theorem box12112_12_gram256_right_eq : splitChild? row12112Orientation.signs box12112_12_gram256_run0 0 0 2 3 (69129316128682) true = box12112_12_gram256_right := by decide +kernel

private def box12112_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram256_left.bind (run row12112Orientation.signs 19 0x8296928595628652659892859563956293626532927172839183538293628632813292712130))).map Grid.toRows)
private def box12112_12_gram257_run0 : Option (Grid 12) := box12112_12_gram257_run0Rows.map Grid.ofRows
private theorem box12112_12_gram257_run0_eq : (box12112_12_gram256_left.bind (run row12112Orientation.signs 19 0x8296928595628652659892859563956293626532927172839183538293628632813292712130)) = box12112_12_gram257_run0 := by decide +kernel

private theorem box12112_12_gram257_run : box12112_12_gram256_left.bind (run row12112Orientation.signs 19 0x8296928595628652659892859563956293626532927172839183538293628632813292712130) = box12112_12_gram257_run0 :=
  box12112_12_gram257_run0_eq

def box12112_12_gram257 : Tree 12 := .close 19 0x8296928595628652659892859563956293626532927172839183538293628632813292712130
private theorem box12112_12_gram257_checked : box12112_12_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram256_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram257_run (by decide +kernel)

private def box12112_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram256_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_12_gram258_run0 : Option (Grid 12) := box12112_12_gram258_run0Rows.map Grid.ofRows
private theorem box12112_12_gram258_run0_eq : (box12112_12_gram256_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_12_gram258_run0 := by decide +kernel

private theorem box12112_12_gram258_run : box12112_12_gram256_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_12_gram258_run0 :=
  box12112_12_gram258_run0_eq

def box12112_12_gram258 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_12_gram258_checked : box12112_12_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram258_run (by decide +kernel)

def box12112_12_gram256 : Tree 12 := .split 1 0x7283 2 3 (69129316128682) box12112_12_gram257 box12112_12_gram258
private theorem box12112_12_gram256_checked : box12112_12_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram256_run box12112_12_gram256_left_eq box12112_12_gram256_right_eq box12112_12_gram257_checked box12112_12_gram258_checked

private theorem box12112_12_gram259_run : box12112_12_gram255_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram255_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram255_right

private def box12112_12_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram255_right 0 0 2 3 (69129316128682) false).map Grid.toRows)
private def box12112_12_gram259_left : Option (Grid 12) := box12112_12_gram259_leftRows.map Grid.ofRows
private theorem box12112_12_gram259_left_eq : splitChild? row12112Orientation.signs box12112_12_gram255_right 0 0 2 3 (69129316128682) false = box12112_12_gram259_left := by decide +kernel

private def box12112_12_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram255_right 0 0 2 3 (69129316128682) true).map Grid.toRows)
private def box12112_12_gram259_right : Option (Grid 12) := box12112_12_gram259_rightRows.map Grid.ofRows
private theorem box12112_12_gram259_right_eq : splitChild? row12112Orientation.signs box12112_12_gram255_right 0 0 2 3 (69129316128682) true = box12112_12_gram259_right := by decide +kernel

private def box12112_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram259_left.bind (run row12112Orientation.signs 13 0x6194648091824031928686324381865265328132613260322130))).map Grid.toRows)
private def box12112_12_gram260_run0 : Option (Grid 12) := box12112_12_gram260_run0Rows.map Grid.ofRows
private theorem box12112_12_gram260_run0_eq : (box12112_12_gram259_left.bind (run row12112Orientation.signs 13 0x6194648091824031928686324381865265328132613260322130)) = box12112_12_gram260_run0 := by decide +kernel

private theorem box12112_12_gram260_run : box12112_12_gram259_left.bind (run row12112Orientation.signs 13 0x6194648091824031928686324381865265328132613260322130) = box12112_12_gram260_run0 :=
  box12112_12_gram260_run0_eq

def box12112_12_gram260 : Tree 12 := .close 13 0x6194648091824031928686324381865265328132613260322130
private theorem box12112_12_gram260_checked : box12112_12_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram259_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram260_run (by decide +kernel)

private def box12112_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram259_right.bind (run row12112Orientation.signs 11 0x92719182928686526532728371835382863281322130))).map Grid.toRows)
private def box12112_12_gram261_run0 : Option (Grid 12) := box12112_12_gram261_run0Rows.map Grid.ofRows
private theorem box12112_12_gram261_run0_eq : (box12112_12_gram259_right.bind (run row12112Orientation.signs 11 0x92719182928686526532728371835382863281322130)) = box12112_12_gram261_run0 := by decide +kernel

private theorem box12112_12_gram261_run : box12112_12_gram259_right.bind (run row12112Orientation.signs 11 0x92719182928686526532728371835382863281322130) = box12112_12_gram261_run0 :=
  box12112_12_gram261_run0_eq

private def box12112_12_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram261_run0 0 0 3 6 (-69669835334821) false).map Grid.toRows)
private def box12112_12_gram261_left : Option (Grid 12) := box12112_12_gram261_leftRows.map Grid.ofRows
private theorem box12112_12_gram261_left_eq : splitChild? row12112Orientation.signs box12112_12_gram261_run0 0 0 3 6 (-69669835334821) false = box12112_12_gram261_left := by decide +kernel

private def box12112_12_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram261_run0 0 0 3 6 (-69669835334821) true).map Grid.toRows)
private def box12112_12_gram261_right : Option (Grid 12) := box12112_12_gram261_rightRows.map Grid.ofRows
private theorem box12112_12_gram261_right_eq : splitChild? row12112Orientation.signs box12112_12_gram261_run0 0 0 3 6 (-69669835334821) true = box12112_12_gram261_right := by decide +kernel

private def box12112_12_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram261_left.bind (run row12112Orientation.signs 6 0x829692859563956293628632))).map Grid.toRows)
private def box12112_12_gram262_run0 : Option (Grid 12) := box12112_12_gram262_run0Rows.map Grid.ofRows
private theorem box12112_12_gram262_run0_eq : (box12112_12_gram261_left.bind (run row12112Orientation.signs 6 0x829692859563956293628632)) = box12112_12_gram262_run0 := by decide +kernel

private theorem box12112_12_gram262_run : box12112_12_gram261_left.bind (run row12112Orientation.signs 6 0x829692859563956293628632) = box12112_12_gram262_run0 :=
  box12112_12_gram262_run0_eq

def box12112_12_gram262 : Tree 12 := .close 6 0x829692859563956293628632
private theorem box12112_12_gram262_checked : box12112_12_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram262_run (by decide +kernel)

private def box12112_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram261_right.bind (run row12112Orientation.signs 20 0x92869276928576837283956386929582658293628632829692868632829692869263936286526532))).map Grid.toRows)
private def box12112_12_gram263_run0 : Option (Grid 12) := box12112_12_gram263_run0Rows.map Grid.ofRows
private theorem box12112_12_gram263_run0_eq : (box12112_12_gram261_right.bind (run row12112Orientation.signs 20 0x92869276928576837283956386929582658293628632829692868632829692869263936286526532)) = box12112_12_gram263_run0 := by decide +kernel

private theorem box12112_12_gram263_run : box12112_12_gram261_right.bind (run row12112Orientation.signs 20 0x92869276928576837283956386929582658293628632829692868632829692869263936286526532) = box12112_12_gram263_run0 :=
  box12112_12_gram263_run0_eq

def box12112_12_gram263 : Tree 12 := .close 20 0x92869276928576837283956386929582658293628632829692868632829692869263936286526532
private theorem box12112_12_gram263_checked : box12112_12_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram263_run (by decide +kernel)

def box12112_12_gram261 : Tree 12 := .split 11 0x92719182928686526532728371835382863281322130 3 6 (-69669835334821) box12112_12_gram262 box12112_12_gram263
private theorem box12112_12_gram261_checked : box12112_12_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram259_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram261_run box12112_12_gram261_left_eq box12112_12_gram261_right_eq box12112_12_gram262_checked box12112_12_gram263_checked

def box12112_12_gram259 : Tree 12 := .split 0 0x0 2 3 (69129316128682) box12112_12_gram260 box12112_12_gram261
private theorem box12112_12_gram259_checked : box12112_12_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram259_run box12112_12_gram259_left_eq box12112_12_gram259_right_eq box12112_12_gram260_checked box12112_12_gram261_checked

def box12112_12_gram255 : Tree 12 := .split 3 0x613072636032 2 8 (-89861023753828) box12112_12_gram256 box12112_12_gram259
private theorem box12112_12_gram255_checked : box12112_12_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram255_run box12112_12_gram255_left_eq box12112_12_gram255_right_eq box12112_12_gram256_checked box12112_12_gram259_checked

private def box12112_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram254_right.bind (run row12112Orientation.signs 4 0x6130506365326032))).map Grid.toRows)
private def box12112_12_gram264_run0 : Option (Grid 12) := box12112_12_gram264_run0Rows.map Grid.ofRows
private theorem box12112_12_gram264_run0_eq : (box12112_12_gram254_right.bind (run row12112Orientation.signs 4 0x6130506365326032)) = box12112_12_gram264_run0 := by decide +kernel

private theorem box12112_12_gram264_run : box12112_12_gram254_right.bind (run row12112Orientation.signs 4 0x6130506365326032) = box12112_12_gram264_run0 :=
  box12112_12_gram264_run0_eq

private def box12112_12_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram264_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram264_left : Option (Grid 12) := box12112_12_gram264_leftRows.map Grid.ofRows
private theorem box12112_12_gram264_left_eq : splitChild? row12112Orientation.signs box12112_12_gram264_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram264_left := by decide +kernel

private def box12112_12_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram264_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram264_right : Option (Grid 12) := box12112_12_gram264_rightRows.map Grid.ofRows
private theorem box12112_12_gram264_right_eq : splitChild? row12112Orientation.signs box12112_12_gram264_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram264_right := by decide +kernel

private def box12112_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram264_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_12_gram265_run0 : Option (Grid 12) := box12112_12_gram265_run0Rows.map Grid.ofRows
private theorem box12112_12_gram265_run0_eq : (box12112_12_gram264_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_12_gram265_run0 := by decide +kernel

private theorem box12112_12_gram265_run : box12112_12_gram264_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_12_gram265_run0 :=
  box12112_12_gram265_run0_eq

private def box12112_12_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram265_run0 0 0 2 3 (69129316128682) false).map Grid.toRows)
private def box12112_12_gram265_left : Option (Grid 12) := box12112_12_gram265_leftRows.map Grid.ofRows
private theorem box12112_12_gram265_left_eq : splitChild? row12112Orientation.signs box12112_12_gram265_run0 0 0 2 3 (69129316128682) false = box12112_12_gram265_left := by decide +kernel

private def box12112_12_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram265_run0 0 0 2 3 (69129316128682) true).map Grid.toRows)
private def box12112_12_gram265_right : Option (Grid 12) := box12112_12_gram265_rightRows.map Grid.ofRows
private theorem box12112_12_gram265_right_eq : splitChild? row12112Orientation.signs box12112_12_gram265_run0 0 0 2 3 (69129316128682) true = box12112_12_gram265_right := by decide +kernel

private def box12112_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram265_left.bind (run row12112Orientation.signs 7 0x9271728386528152653251322130))).map Grid.toRows)
private def box12112_12_gram266_run0 : Option (Grid 12) := box12112_12_gram266_run0Rows.map Grid.ofRows
private theorem box12112_12_gram266_run0_eq : (box12112_12_gram265_left.bind (run row12112Orientation.signs 7 0x9271728386528152653251322130)) = box12112_12_gram266_run0 := by decide +kernel

private theorem box12112_12_gram266_run : box12112_12_gram265_left.bind (run row12112Orientation.signs 7 0x9271728386528152653251322130) = box12112_12_gram266_run0 :=
  box12112_12_gram266_run0_eq

private def box12112_12_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram266_run0 0 0 3 6 (-45682091694091) false).map Grid.toRows)
private def box12112_12_gram266_left : Option (Grid 12) := box12112_12_gram266_leftRows.map Grid.ofRows
private theorem box12112_12_gram266_left_eq : splitChild? row12112Orientation.signs box12112_12_gram266_run0 0 0 3 6 (-45682091694091) false = box12112_12_gram266_left := by decide +kernel

private def box12112_12_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram266_run0 0 0 3 6 (-45682091694091) true).map Grid.toRows)
private def box12112_12_gram266_right : Option (Grid 12) := box12112_12_gram266_rightRows.map Grid.ofRows
private theorem box12112_12_gram266_right_eq : splitChild? row12112Orientation.signs box12112_12_gram266_run0 0 0 3 6 (-45682091694091) true = box12112_12_gram266_right := by decide +kernel

private def box12112_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram266_left.bind (run row12112Orientation.signs 6 0xb165b2639263936265326032))).map Grid.toRows)
private def box12112_12_gram267_run0 : Option (Grid 12) := box12112_12_gram267_run0Rows.map Grid.ofRows
private theorem box12112_12_gram267_run0_eq : (box12112_12_gram266_left.bind (run row12112Orientation.signs 6 0xb165b2639263936265326032)) = box12112_12_gram267_run0 := by decide +kernel

private theorem box12112_12_gram267_run : box12112_12_gram266_left.bind (run row12112Orientation.signs 6 0xb165b2639263936265326032) = box12112_12_gram267_run0 :=
  box12112_12_gram267_run0_eq

private def box12112_12_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram267_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram267_left : Option (Grid 12) := box12112_12_gram267_leftRows.map Grid.ofRows
private theorem box12112_12_gram267_left_eq : splitChild? row12112Orientation.signs box12112_12_gram267_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram267_left := by decide +kernel

private def box12112_12_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram267_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram267_right : Option (Grid 12) := box12112_12_gram267_rightRows.map Grid.ofRows
private theorem box12112_12_gram267_right_eq : splitChild? row12112Orientation.signs box12112_12_gram267_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram267_right := by decide +kernel

private def box12112_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram267_left.bind (run row12112Orientation.signs 10 0x7296928692857683728395639582658253828632))).map Grid.toRows)
private def box12112_12_gram268_run0 : Option (Grid 12) := box12112_12_gram268_run0Rows.map Grid.ofRows
private theorem box12112_12_gram268_run0_eq : (box12112_12_gram267_left.bind (run row12112Orientation.signs 10 0x7296928692857683728395639582658253828632)) = box12112_12_gram268_run0 := by decide +kernel

private theorem box12112_12_gram268_run : box12112_12_gram267_left.bind (run row12112Orientation.signs 10 0x7296928692857683728395639582658253828632) = box12112_12_gram268_run0 :=
  box12112_12_gram268_run0_eq

def box12112_12_gram268 : Tree 12 := .close 10 0x7296928692857683728395639582658253828632
private theorem box12112_12_gram268_checked : box12112_12_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram268_run (by decide +kernel)

private def box12112_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram267_right.bind (run row12112Orientation.signs 32 0xb873b372b862b271b32186909086b276b1a5a1947683b5639063869291829082b372b172936290529286b276a9859285768372837183956395826582538251825082863281328032))).map Grid.toRows)
private def box12112_12_gram269_run0 : Option (Grid 12) := box12112_12_gram269_run0Rows.map Grid.ofRows
private theorem box12112_12_gram269_run0_eq : (box12112_12_gram267_right.bind (run row12112Orientation.signs 32 0xb873b372b862b271b32186909086b276b1a5a1947683b5639063869291829082b372b172936290529286b276a9859285768372837183956395826582538251825082863281328032)) = box12112_12_gram269_run0 := by decide +kernel

private def box12112_12_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram269_run0.bind (run row12112Orientation.signs 4 0xb873b372b862b271))).map Grid.toRows)
private def box12112_12_gram269_run32 : Option (Grid 12) := box12112_12_gram269_run32Rows.map Grid.ofRows
private theorem box12112_12_gram269_run32_eq : (box12112_12_gram269_run0.bind (run row12112Orientation.signs 4 0xb873b372b862b271)) = box12112_12_gram269_run32 := by decide +kernel

private theorem box12112_12_gram269_run : box12112_12_gram267_right.bind (run row12112Orientation.signs 36 0xb873b372b862b271b32186909086b276b1a5a1947683b5639063869291829082b372b172936290529286b276a9859285768372837183956395826582538251825082863281328032) = box12112_12_gram269_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb873b372b862b271b32186909086b276b1a5a1947683b5639063869291829082b372b172936290529286b276a9859285768372837183956395826582538251825082863281328032 box12112_12_gram269_run0_eq (box12112_12_gram269_run32_eq)

def box12112_12_gram269 : Tree 12 := .close 36 0xb873b372b862b271b32186909086b276b1a5a1947683b5639063869291829082b372b172936290529286b276a9859285768372837183956395826582538251825082863281328032
private theorem box12112_12_gram269_checked : box12112_12_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram269_run (by decide +kernel)

def box12112_12_gram267 : Tree 12 := .split 6 0xb165b2639263936265326032 2 8 (-101493843031803) box12112_12_gram268 box12112_12_gram269
private theorem box12112_12_gram267_checked : box12112_12_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram267_run box12112_12_gram267_left_eq box12112_12_gram267_right_eq box12112_12_gram268_checked box12112_12_gram269_checked

private def box12112_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram266_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276b16576838632))).map Grid.toRows)
private def box12112_12_gram270_run0 : Option (Grid 12) := box12112_12_gram270_run0Rows.map Grid.ofRows
private theorem box12112_12_gram270_run0_eq : (box12112_12_gram266_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276b16576838632)) = box12112_12_gram270_run0 := by decide +kernel

private theorem box12112_12_gram270_run : box12112_12_gram266_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b276b16576838632) = box12112_12_gram270_run0 :=
  box12112_12_gram270_run0_eq

private def box12112_12_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram270_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram270_left : Option (Grid 12) := box12112_12_gram270_leftRows.map Grid.ofRows
private theorem box12112_12_gram270_left_eq : splitChild? row12112Orientation.signs box12112_12_gram270_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram270_left := by decide +kernel

private def box12112_12_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram270_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram270_right : Option (Grid 12) := box12112_12_gram270_rightRows.map Grid.ofRows
private theorem box12112_12_gram270_right_eq : splitChild? row12112Orientation.signs box12112_12_gram270_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram270_right := by decide +kernel

private def box12112_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram270_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132))).map Grid.toRows)
private def box12112_12_gram271_run0 : Option (Grid 12) := box12112_12_gram271_run0Rows.map Grid.ofRows
private theorem box12112_12_gram271_run0_eq : (box12112_12_gram270_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132)) = box12112_12_gram271_run0 := by decide +kernel

private theorem box12112_12_gram271_run : box12112_12_gram270_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132) = box12112_12_gram271_run0 :=
  box12112_12_gram271_run0_eq

def box12112_12_gram271 : Tree 12 := .close 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132
private theorem box12112_12_gram271_checked : box12112_12_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram271_run (by decide +kernel)

private def box12112_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram270_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b26391827132b38792867283b873b863658253825182b37286328132))).map Grid.toRows)
private def box12112_12_gram272_run0 : Option (Grid 12) := box12112_12_gram272_run0Rows.map Grid.ofRows
private theorem box12112_12_gram272_run0_eq : (box12112_12_gram270_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b26391827132b38792867283b873b863658253825182b37286328132)) = box12112_12_gram272_run0 := by decide +kernel

private theorem box12112_12_gram272_run : box12112_12_gram270_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b26391827132b38792867283b873b863658253825182b37286328132) = box12112_12_gram272_run0 :=
  box12112_12_gram272_run0_eq

def box12112_12_gram272 : Tree 12 := .close 18 0x21b7b1a5a194b563b26391827132b38792867283b873b863658253825182b37286328132
private theorem box12112_12_gram272_checked : box12112_12_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram272_run (by decide +kernel)

def box12112_12_gram270 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b276b16576838632 2 8 (-101493843031803) box12112_12_gram271 box12112_12_gram272
private theorem box12112_12_gram270_checked : box12112_12_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram270_run box12112_12_gram270_left_eq box12112_12_gram270_right_eq box12112_12_gram271_checked box12112_12_gram272_checked

def box12112_12_gram266 : Tree 12 := .split 7 0x9271728386528152653251322130 3 6 (-45682091694091) box12112_12_gram267 box12112_12_gram270
private theorem box12112_12_gram266_checked : box12112_12_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram266_run box12112_12_gram266_left_eq box12112_12_gram266_right_eq box12112_12_gram267_checked box12112_12_gram270_checked

private def box12112_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram265_right.bind (run row12112Orientation.signs 10 0x9582927191839362713292717283726381322130))).map Grid.toRows)
private def box12112_12_gram273_run0 : Option (Grid 12) := box12112_12_gram273_run0Rows.map Grid.ofRows
private theorem box12112_12_gram273_run0_eq : (box12112_12_gram265_right.bind (run row12112Orientation.signs 10 0x9582927191839362713292717283726381322130)) = box12112_12_gram273_run0 := by decide +kernel

private theorem box12112_12_gram273_run : box12112_12_gram265_right.bind (run row12112Orientation.signs 10 0x9582927191839362713292717283726381322130) = box12112_12_gram273_run0 :=
  box12112_12_gram273_run0_eq

private def box12112_12_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram273_run0 0 0 3 6 (-45682091694091) false).map Grid.toRows)
private def box12112_12_gram273_left : Option (Grid 12) := box12112_12_gram273_leftRows.map Grid.ofRows
private theorem box12112_12_gram273_left_eq : splitChild? row12112Orientation.signs box12112_12_gram273_run0 0 0 3 6 (-45682091694091) false = box12112_12_gram273_left := by decide +kernel

private def box12112_12_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram273_run0 0 0 3 6 (-45682091694091) true).map Grid.toRows)
private def box12112_12_gram273_right : Option (Grid 12) := box12112_12_gram273_rightRows.map Grid.ofRows
private theorem box12112_12_gram273_right_eq : splitChild? row12112Orientation.signs box12112_12_gram273_run0 0 0 3 6 (-45682091694091) true = box12112_12_gram273_right := by decide +kernel

private def box12112_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram273_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532))).map Grid.toRows)
private def box12112_12_gram274_run0 : Option (Grid 12) := box12112_12_gram274_run0Rows.map Grid.ofRows
private theorem box12112_12_gram274_run0_eq : (box12112_12_gram273_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532)) = box12112_12_gram274_run0 := by decide +kernel

private theorem box12112_12_gram274_run : box12112_12_gram273_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532) = box12112_12_gram274_run0 :=
  box12112_12_gram274_run0_eq

def box12112_12_gram274 : Tree 12 := .close 9 0x829692869285867395639562936286326532
private theorem box12112_12_gram274_checked : box12112_12_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram274_run (by decide +kernel)

private def box12112_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram273_right.bind (run row12112Orientation.signs 4 0x6130867376326032))).map Grid.toRows)
private def box12112_12_gram275_run0 : Option (Grid 12) := box12112_12_gram275_run0Rows.map Grid.ofRows
private theorem box12112_12_gram275_run0_eq : (box12112_12_gram273_right.bind (run row12112Orientation.signs 4 0x6130867376326032)) = box12112_12_gram275_run0 := by decide +kernel

private theorem box12112_12_gram275_run : box12112_12_gram273_right.bind (run row12112Orientation.signs 4 0x6130867376326032) = box12112_12_gram275_run0 :=
  box12112_12_gram275_run0_eq

private def box12112_12_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram275_run0 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram275_left : Option (Grid 12) := box12112_12_gram275_leftRows.map Grid.ofRows
private theorem box12112_12_gram275_left_eq : splitChild? row12112Orientation.signs box12112_12_gram275_run0 0 0 2 8 (-101493843031803) false = box12112_12_gram275_left := by decide +kernel

private def box12112_12_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram275_run0 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram275_right : Option (Grid 12) := box12112_12_gram275_rightRows.map Grid.ofRows
private theorem box12112_12_gram275_right_eq : splitChild? row12112Orientation.signs box12112_12_gram275_run0 0 0 2 8 (-101493843031803) true = box12112_12_gram275_right := by decide +kernel

private def box12112_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram275_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_12_gram276_run0 : Option (Grid 12) := box12112_12_gram276_run0Rows.map Grid.ofRows
private theorem box12112_12_gram276_run0_eq : (box12112_12_gram275_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_12_gram276_run0 := by decide +kernel

private theorem box12112_12_gram276_run : box12112_12_gram275_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_12_gram276_run0 :=
  box12112_12_gram276_run0_eq

def box12112_12_gram276 : Tree 12 := .close 2 0x82968632
private theorem box12112_12_gram276_checked : box12112_12_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram276_run (by decide +kernel)

private def box12112_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram275_right.bind (run row12112Orientation.signs 13 0x6310619881969186816386929271619892867183918286328132))).map Grid.toRows)
private def box12112_12_gram277_run0 : Option (Grid 12) := box12112_12_gram277_run0Rows.map Grid.ofRows
private theorem box12112_12_gram277_run0_eq : (box12112_12_gram275_right.bind (run row12112Orientation.signs 13 0x6310619881969186816386929271619892867183918286328132)) = box12112_12_gram277_run0 := by decide +kernel

private theorem box12112_12_gram277_run : box12112_12_gram275_right.bind (run row12112Orientation.signs 13 0x6310619881969186816386929271619892867183918286328132) = box12112_12_gram277_run0 :=
  box12112_12_gram277_run0_eq

def box12112_12_gram277 : Tree 12 := .close 13 0x6310619881969186816386929271619892867183918286328132
private theorem box12112_12_gram277_checked : box12112_12_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram277_run (by decide +kernel)

def box12112_12_gram275 : Tree 12 := .split 4 0x6130867376326032 2 8 (-101493843031803) box12112_12_gram276 box12112_12_gram277
private theorem box12112_12_gram275_checked : box12112_12_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram275_run box12112_12_gram275_left_eq box12112_12_gram275_right_eq box12112_12_gram276_checked box12112_12_gram277_checked

def box12112_12_gram273 : Tree 12 := .split 10 0x9582927191839362713292717283726381322130 3 6 (-45682091694091) box12112_12_gram274 box12112_12_gram275
private theorem box12112_12_gram273_checked : box12112_12_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram273_run box12112_12_gram273_left_eq box12112_12_gram273_right_eq box12112_12_gram274_checked box12112_12_gram275_checked

def box12112_12_gram265 : Tree 12 := .split 1 0x5120 2 3 (69129316128682) box12112_12_gram266 box12112_12_gram273
private theorem box12112_12_gram265_checked : box12112_12_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram265_run box12112_12_gram265_left_eq box12112_12_gram265_right_eq box12112_12_gram266_checked box12112_12_gram273_checked

private def box12112_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram264_right.bind (run row12112Orientation.signs 2 0x51208652))).map Grid.toRows)
private def box12112_12_gram278_run0 : Option (Grid 12) := box12112_12_gram278_run0Rows.map Grid.ofRows
private theorem box12112_12_gram278_run0_eq : (box12112_12_gram264_right.bind (run row12112Orientation.signs 2 0x51208652)) = box12112_12_gram278_run0 := by decide +kernel

private theorem box12112_12_gram278_run : box12112_12_gram264_right.bind (run row12112Orientation.signs 2 0x51208652) = box12112_12_gram278_run0 :=
  box12112_12_gram278_run0_eq

private def box12112_12_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram278_run0 0 0 2 3 (69129316128682) false).map Grid.toRows)
private def box12112_12_gram278_left : Option (Grid 12) := box12112_12_gram278_leftRows.map Grid.ofRows
private theorem box12112_12_gram278_left_eq : splitChild? row12112Orientation.signs box12112_12_gram278_run0 0 0 2 3 (69129316128682) false = box12112_12_gram278_left := by decide +kernel

private def box12112_12_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram278_run0 0 0 2 3 (69129316128682) true).map Grid.toRows)
private def box12112_12_gram278_right : Option (Grid 12) := box12112_12_gram278_rightRows.map Grid.ofRows
private theorem box12112_12_gram278_right_eq : splitChild? row12112Orientation.signs box12112_12_gram278_run0 0 0 2 3 (69129316128682) true = box12112_12_gram278_right := by decide +kernel

private def box12112_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram278_left.bind (run row12112Orientation.signs 11 0x61946480403143819182863281326132803260322130))).map Grid.toRows)
private def box12112_12_gram279_run0 : Option (Grid 12) := box12112_12_gram279_run0Rows.map Grid.ofRows
private theorem box12112_12_gram279_run0_eq : (box12112_12_gram278_left.bind (run row12112Orientation.signs 11 0x61946480403143819182863281326132803260322130)) = box12112_12_gram279_run0 := by decide +kernel

private theorem box12112_12_gram279_run : box12112_12_gram278_left.bind (run row12112Orientation.signs 11 0x61946480403143819182863281326132803260322130) = box12112_12_gram279_run0 :=
  box12112_12_gram279_run0_eq

def box12112_12_gram279 : Tree 12 := .close 11 0x61946480403143819182863281326132803260322130
private theorem box12112_12_gram279_checked : box12112_12_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram279_run (by decide +kernel)

private def box12112_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram278_right.bind (run row12112Orientation.signs 4 0x9271421072832130))).map Grid.toRows)
private def box12112_12_gram280_run0 : Option (Grid 12) := box12112_12_gram280_run0Rows.map Grid.ofRows
private theorem box12112_12_gram280_run0_eq : (box12112_12_gram278_right.bind (run row12112Orientation.signs 4 0x9271421072832130)) = box12112_12_gram280_run0 := by decide +kernel

private theorem box12112_12_gram280_run : box12112_12_gram278_right.bind (run row12112Orientation.signs 4 0x9271421072832130) = box12112_12_gram280_run0 :=
  box12112_12_gram280_run0_eq

private def box12112_12_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram280_run0 0 0 3 6 (-45682091694091) false).map Grid.toRows)
private def box12112_12_gram280_left : Option (Grid 12) := box12112_12_gram280_leftRows.map Grid.ofRows
private theorem box12112_12_gram280_left_eq : splitChild? row12112Orientation.signs box12112_12_gram280_run0 0 0 3 6 (-45682091694091) false = box12112_12_gram280_left := by decide +kernel

private def box12112_12_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram280_run0 0 0 3 6 (-45682091694091) true).map Grid.toRows)
private def box12112_12_gram280_right : Option (Grid 12) := box12112_12_gram280_rightRows.map Grid.ofRows
private theorem box12112_12_gram280_right_eq : splitChild? row12112Orientation.signs box12112_12_gram280_run0 0 0 3 6 (-45682091694091) true = box12112_12_gram280_right := by decide +kernel

private def box12112_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram280_left.bind (run row12112Orientation.signs 4 0x9362928686326532))).map Grid.toRows)
private def box12112_12_gram281_run0 : Option (Grid 12) := box12112_12_gram281_run0Rows.map Grid.ofRows
private theorem box12112_12_gram281_run0_eq : (box12112_12_gram280_left.bind (run row12112Orientation.signs 4 0x9362928686326532)) = box12112_12_gram281_run0 := by decide +kernel

private theorem box12112_12_gram281_run : box12112_12_gram280_left.bind (run row12112Orientation.signs 4 0x9362928686326532) = box12112_12_gram281_run0 :=
  box12112_12_gram281_run0_eq

private def box12112_12_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram281_run0 0 0 2 8 (-78228204475853) false).map Grid.toRows)
private def box12112_12_gram281_left : Option (Grid 12) := box12112_12_gram281_leftRows.map Grid.ofRows
private theorem box12112_12_gram281_left_eq : splitChild? row12112Orientation.signs box12112_12_gram281_run0 0 0 2 8 (-78228204475853) false = box12112_12_gram281_left := by decide +kernel

private def box12112_12_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram281_run0 0 0 2 8 (-78228204475853) true).map Grid.toRows)
private def box12112_12_gram281_right : Option (Grid 12) := box12112_12_gram281_rightRows.map Grid.ofRows
private theorem box12112_12_gram281_right_eq : splitChild? row12112Orientation.signs box12112_12_gram281_run0 0 0 2 8 (-78228204475853) true = box12112_12_gram281_right := by decide +kernel

private def box12112_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram281_left.bind (run row12112Orientation.signs 17 0x92769285768372839563869293628652659895869286928595639582658253828632))).map Grid.toRows)
private def box12112_12_gram282_run0 : Option (Grid 12) := box12112_12_gram282_run0Rows.map Grid.ofRows
private theorem box12112_12_gram282_run0_eq : (box12112_12_gram281_left.bind (run row12112Orientation.signs 17 0x92769285768372839563869293628652659895869286928595639582658253828632)) = box12112_12_gram282_run0 := by decide +kernel

private theorem box12112_12_gram282_run : box12112_12_gram281_left.bind (run row12112Orientation.signs 17 0x92769285768372839563869293628652659895869286928595639582658253828632) = box12112_12_gram282_run0 :=
  box12112_12_gram282_run0_eq

def box12112_12_gram282 : Tree 12 := .close 17 0x92769285768372839563869293628652659895869286928595639582658253828632
private theorem box12112_12_gram282_checked : box12112_12_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram281_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram282_run (by decide +kernel)

private def box12112_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram281_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_12_gram283_run0 : Option (Grid 12) := box12112_12_gram283_run0Rows.map Grid.ofRows
private theorem box12112_12_gram283_run0_eq : (box12112_12_gram281_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_12_gram283_run0 := by decide +kernel

private theorem box12112_12_gram283_run : box12112_12_gram281_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_12_gram283_run0 :=
  box12112_12_gram283_run0_eq

def box12112_12_gram283 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_12_gram283_checked : box12112_12_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram283_run (by decide +kernel)

def box12112_12_gram281 : Tree 12 := .split 4 0x9362928686326532 2 8 (-78228204475853) box12112_12_gram282 box12112_12_gram283
private theorem box12112_12_gram281_checked : box12112_12_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram281_run box12112_12_gram281_left_eq box12112_12_gram281_right_eq box12112_12_gram282_checked box12112_12_gram283_checked

private def box12112_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram280_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_12_gram284_run0 : Option (Grid 12) := box12112_12_gram284_run0Rows.map Grid.ofRows
private theorem box12112_12_gram284_run0_eq : (box12112_12_gram280_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_12_gram284_run0 := by decide +kernel

private theorem box12112_12_gram284_run : box12112_12_gram280_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_12_gram284_run0 :=
  box12112_12_gram284_run0_eq

private def box12112_12_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram284_run0 0 0 2 8 (-78228204475853) false).map Grid.toRows)
private def box12112_12_gram284_left : Option (Grid 12) := box12112_12_gram284_leftRows.map Grid.ofRows
private theorem box12112_12_gram284_left_eq : splitChild? row12112Orientation.signs box12112_12_gram284_run0 0 0 2 8 (-78228204475853) false = box12112_12_gram284_left := by decide +kernel

private def box12112_12_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram284_run0 0 0 2 8 (-78228204475853) true).map Grid.toRows)
private def box12112_12_gram284_right : Option (Grid 12) := box12112_12_gram284_rightRows.map Grid.ofRows
private theorem box12112_12_gram284_right_eq : splitChild? row12112Orientation.signs box12112_12_gram284_run0 0 0 2 8 (-78228204475853) true = box12112_12_gram284_right := by decide +kernel

private def box12112_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram284_left.bind (run row12112Orientation.signs 18 0x619464828491425154964296956395829182936264809286806365825382518286328132))).map Grid.toRows)
private def box12112_12_gram285_run0 : Option (Grid 12) := box12112_12_gram285_run0Rows.map Grid.ofRows
private theorem box12112_12_gram285_run0_eq : (box12112_12_gram284_left.bind (run row12112Orientation.signs 18 0x619464828491425154964296956395829182936264809286806365825382518286328132)) = box12112_12_gram285_run0 := by decide +kernel

private theorem box12112_12_gram285_run : box12112_12_gram284_left.bind (run row12112Orientation.signs 18 0x619464828491425154964296956395829182936264809286806365825382518286328132) = box12112_12_gram285_run0 :=
  box12112_12_gram285_run0_eq

def box12112_12_gram285 : Tree 12 := .close 18 0x619464828491425154964296956395829182936264809286806365825382518286328132
private theorem box12112_12_gram285_checked : box12112_12_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram284_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram285_run (by decide +kernel)

private def box12112_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram284_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032))).map Grid.toRows)
private def box12112_12_gram286_run0 : Option (Grid 12) := box12112_12_gram286_run0Rows.map Grid.ofRows
private theorem box12112_12_gram286_run0_eq : (box12112_12_gram284_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032)) = box12112_12_gram286_run0 := by decide +kernel

private theorem box12112_12_gram286_run : box12112_12_gram284_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032) = box12112_12_gram286_run0 :=
  box12112_12_gram286_run0_eq

def box12112_12_gram286 : Tree 12 := .close 9 0x619491848421648042859182863281328032
private theorem box12112_12_gram286_checked : box12112_12_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram284_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram286_run (by decide +kernel)

def box12112_12_gram284 : Tree 12 := .split 2 0x61306032 2 8 (-78228204475853) box12112_12_gram285 box12112_12_gram286
private theorem box12112_12_gram284_checked : box12112_12_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram284_run box12112_12_gram284_left_eq box12112_12_gram284_right_eq box12112_12_gram285_checked box12112_12_gram286_checked

def box12112_12_gram280 : Tree 12 := .split 4 0x9271421072832130 3 6 (-45682091694091) box12112_12_gram281 box12112_12_gram284
private theorem box12112_12_gram280_checked : box12112_12_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram280_run box12112_12_gram280_left_eq box12112_12_gram280_right_eq box12112_12_gram281_checked box12112_12_gram284_checked

def box12112_12_gram278 : Tree 12 := .split 2 0x51208652 2 3 (69129316128682) box12112_12_gram279 box12112_12_gram280
private theorem box12112_12_gram278_checked : box12112_12_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram278_run box12112_12_gram278_left_eq box12112_12_gram278_right_eq box12112_12_gram279_checked box12112_12_gram280_checked

def box12112_12_gram264 : Tree 12 := .split 4 0x6130506365326032 2 8 (-89861023753828) box12112_12_gram265 box12112_12_gram278
private theorem box12112_12_gram264_checked : box12112_12_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram264_run box12112_12_gram264_left_eq box12112_12_gram264_right_eq box12112_12_gram265_checked box12112_12_gram278_checked

def box12112_12_gram254 : Tree 12 := .split 0 0x0 3 6 (-57675963514456) box12112_12_gram255 box12112_12_gram264
private theorem box12112_12_gram254_checked : box12112_12_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram240_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram254_run box12112_12_gram254_left_eq box12112_12_gram254_right_eq box12112_12_gram255_checked box12112_12_gram264_checked

def box12112_12_gram240 : Tree 12 := .split 0 0x0 2 3 (52774246781114) box12112_12_gram241 box12112_12_gram254
private theorem box12112_12_gram240_checked : box12112_12_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram239_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram240_run box12112_12_gram240_left_eq box12112_12_gram240_right_eq box12112_12_gram241_checked box12112_12_gram254_checked

private def box12112_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram239_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_12_gram287_run0 : Option (Grid 12) := box12112_12_gram287_run0Rows.map Grid.ofRows
private theorem box12112_12_gram287_run0_eq : (box12112_12_gram239_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_12_gram287_run0 := by decide +kernel

private theorem box12112_12_gram287_run : box12112_12_gram239_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_12_gram287_run0 :=
  box12112_12_gram287_run0_eq

private def box12112_12_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram287_run0 0 0 2 3 (52774246781114) false).map Grid.toRows)
private def box12112_12_gram287_left : Option (Grid 12) := box12112_12_gram287_leftRows.map Grid.ofRows
private theorem box12112_12_gram287_left_eq : splitChild? row12112Orientation.signs box12112_12_gram287_run0 0 0 2 3 (52774246781114) false = box12112_12_gram287_left := by decide +kernel

private def box12112_12_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram287_run0 0 0 2 3 (52774246781114) true).map Grid.toRows)
private def box12112_12_gram287_right : Option (Grid 12) := box12112_12_gram287_rightRows.map Grid.ofRows
private theorem box12112_12_gram287_right_eq : splitChild? row12112Orientation.signs box12112_12_gram287_run0 0 0 2 3 (52774246781114) true = box12112_12_gram287_right := by decide +kernel

private def box12112_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram287_left.bind (run row12112Orientation.signs 19 0x32b7b276768372838263863263b732867683863263b77683863263b776836382863286526532))).map Grid.toRows)
private def box12112_12_gram288_run0 : Option (Grid 12) := box12112_12_gram288_run0Rows.map Grid.ofRows
private theorem box12112_12_gram288_run0_eq : (box12112_12_gram287_left.bind (run row12112Orientation.signs 19 0x32b7b276768372838263863263b732867683863263b77683863263b776836382863286526532)) = box12112_12_gram288_run0 := by decide +kernel

private theorem box12112_12_gram288_run : box12112_12_gram287_left.bind (run row12112Orientation.signs 19 0x32b7b276768372838263863263b732867683863263b77683863263b776836382863286526532) = box12112_12_gram288_run0 :=
  box12112_12_gram288_run0_eq

def box12112_12_gram288 : Tree 12 := .close 19 0x32b7b276768372838263863263b732867683863263b77683863263b776836382863286526532
private theorem box12112_12_gram288_checked : box12112_12_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram287_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram288_run (by decide +kernel)

private def box12112_12_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram287_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_12_gram289_run0 : Option (Grid 12) := box12112_12_gram289_run0Rows.map Grid.ofRows
private theorem box12112_12_gram289_run0_eq : (box12112_12_gram287_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_12_gram289_run0 := by decide +kernel

private theorem box12112_12_gram289_run : box12112_12_gram287_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_12_gram289_run0 :=
  box12112_12_gram289_run0_eq

def box12112_12_gram289 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_12_gram289_checked : box12112_12_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram289_run (by decide +kernel)

def box12112_12_gram287 : Tree 12 := .split 1 0x4285 2 3 (52774246781114) box12112_12_gram288 box12112_12_gram289
private theorem box12112_12_gram287_checked : box12112_12_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram287_run box12112_12_gram287_left_eq box12112_12_gram287_right_eq box12112_12_gram288_checked box12112_12_gram289_checked

def box12112_12_gram239 : Tree 12 := .split 1 0x7263 2 8 (-66595385197878) box12112_12_gram240 box12112_12_gram287
theorem box12112_12_gram239_checked : box12112_12_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram238_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram239_run box12112_12_gram239_left_eq box12112_12_gram239_right_eq box12112_12_gram240_checked box12112_12_gram287_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
