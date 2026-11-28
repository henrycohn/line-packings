module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram249_run : box12112_29_gram209_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram209_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram209_right

private def box12112_29_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram209_right 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram249_left : Option (Grid 12) := box12112_29_gram249_leftRows.map Grid.ofRows
private theorem box12112_29_gram249_left_eq : splitChild? row12112Orientation.signs box12112_29_gram209_right 0 0 2 3 (41425312911852) false = box12112_29_gram249_left := by decide +kernel

private def box12112_29_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram209_right 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram249_right : Option (Grid 12) := box12112_29_gram249_rightRows.map Grid.ofRows
private theorem box12112_29_gram249_right_eq : splitChild? row12112Orientation.signs box12112_29_gram209_right 0 0 2 3 (41425312911852) true = box12112_29_gram249_right := by decide +kernel

private def box12112_29_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram249_left.bind (run row12112Orientation.signs 10 0xb276b16581638632763242107283865265322130))).map Grid.toRows)
private def box12112_29_gram250_run0 : Option (Grid 12) := box12112_29_gram250_run0Rows.map Grid.ofRows
private theorem box12112_29_gram250_run0_eq : (box12112_29_gram249_left.bind (run row12112Orientation.signs 10 0xb276b16581638632763242107283865265322130)) = box12112_29_gram250_run0 := by decide +kernel

private theorem box12112_29_gram250_run : box12112_29_gram249_left.bind (run row12112Orientation.signs 10 0xb276b16581638632763242107283865265322130) = box12112_29_gram250_run0 :=
  box12112_29_gram250_run0_eq

private def box12112_29_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram250_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram250_left : Option (Grid 12) := box12112_29_gram250_leftRows.map Grid.ofRows
private theorem box12112_29_gram250_left_eq : splitChild? row12112Orientation.signs box12112_29_gram250_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram250_left := by decide +kernel

private def box12112_29_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram250_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram250_right : Option (Grid 12) := box12112_29_gram250_rightRows.map Grid.ofRows
private theorem box12112_29_gram250_right_eq : splitChild? row12112Orientation.signs box12112_29_gram250_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram250_right := by decide +kernel

private def box12112_29_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram250_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_29_gram251_run0 : Option (Grid 12) := box12112_29_gram251_run0Rows.map Grid.ofRows
private theorem box12112_29_gram251_run0_eq : (box12112_29_gram250_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372)) = box12112_29_gram251_run0 := by decide +kernel

private theorem box12112_29_gram251_run : box12112_29_gram250_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372) = box12112_29_gram251_run0 :=
  box12112_29_gram251_run0_eq

private def box12112_29_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram251_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram251_left : Option (Grid 12) := box12112_29_gram251_leftRows.map Grid.ofRows
private theorem box12112_29_gram251_left_eq : splitChild? row12112Orientation.signs box12112_29_gram251_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram251_left := by decide +kernel

private def box12112_29_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram251_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram251_right : Option (Grid 12) := box12112_29_gram251_rightRows.map Grid.ofRows
private theorem box12112_29_gram251_right_eq : splitChild? row12112Orientation.signs box12112_29_gram251_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram251_right := by decide +kernel

private def box12112_29_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram251_left.bind (run row12112Orientation.signs 18 0xa253a3b5b532a385b563b263b372a8b5b873b563b263b372b832b263b372653272835382))).map Grid.toRows)
private def box12112_29_gram252_run0 : Option (Grid 12) := box12112_29_gram252_run0Rows.map Grid.ofRows
private theorem box12112_29_gram252_run0_eq : (box12112_29_gram251_left.bind (run row12112Orientation.signs 18 0xa253a3b5b532a385b563b263b372a8b5b873b563b263b372b832b263b372653272835382)) = box12112_29_gram252_run0 := by decide +kernel

private theorem box12112_29_gram252_run : box12112_29_gram251_left.bind (run row12112Orientation.signs 18 0xa253a3b5b532a385b563b263b372a8b5b873b563b263b372b832b263b372653272835382) = box12112_29_gram252_run0 :=
  box12112_29_gram252_run0_eq

private def box12112_29_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram252_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram252_left : Option (Grid 12) := box12112_29_gram252_leftRows.map Grid.ofRows
private theorem box12112_29_gram252_left_eq : splitChild? row12112Orientation.signs box12112_29_gram252_run0 0 0 2 3 (35376218787846) false = box12112_29_gram252_left := by decide +kernel

private def box12112_29_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram252_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram252_right : Option (Grid 12) := box12112_29_gram252_rightRows.map Grid.ofRows
private theorem box12112_29_gram252_right_eq : splitChild? row12112Orientation.signs box12112_29_gram252_run0 0 0 2 3 (35376218787846) true = box12112_29_gram252_right := by decide +kernel

private def box12112_29_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram252_left.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b5635163a152b8326532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram253_run0 : Option (Grid 12) := box12112_29_gram253_run0Rows.map Grid.ofRows
private theorem box12112_29_gram253_run0_eq : (box12112_29_gram252_left.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b5635163a152b8326532b1328132613251322130)) = box12112_29_gram253_run0 := by decide +kernel

private theorem box12112_29_gram253_run : box12112_29_gram252_left.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b5635163a152b8326532b1328132613251322130) = box12112_29_gram253_run0 :=
  box12112_29_gram253_run0_eq

def box12112_29_gram253 : Tree 12 := .close 13 0x51baa1b8a8b5b5635163a152b8326532b1328132613251322130
private theorem box12112_29_gram253_checked : box12112_29_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram252_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram253_run (by decide +kernel)

private def box12112_29_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram252_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_29_gram254_run0 : Option (Grid 12) := box12112_29_gram254_run0Rows.map Grid.ofRows
private theorem box12112_29_gram254_run0_eq : (box12112_29_gram252_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_29_gram254_run0 := by decide +kernel

private theorem box12112_29_gram254_run : box12112_29_gram252_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_29_gram254_run0 :=
  box12112_29_gram254_run0_eq

def box12112_29_gram254 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_29_gram254_checked : box12112_29_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram254_run (by decide +kernel)

def box12112_29_gram252 : Tree 12 := .split 18 0xa253a3b5b532a385b563b263b372a8b5b873b563b263b372b832b263b372653272835382 2 3 (35376218787846) box12112_29_gram253 box12112_29_gram254
private theorem box12112_29_gram252_checked : box12112_29_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram251_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram252_run box12112_29_gram252_left_eq box12112_29_gram252_right_eq box12112_29_gram253_checked box12112_29_gram254_checked

private def box12112_29_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram251_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b5635163a182b372b8326532b432b13242514310549695865386a8b5a2658673b563b263b3724031a2b8a8b576b3b873b563b263b37265325132438172835382b83286328132))).map Grid.toRows)
private def box12112_29_gram255_run0 : Option (Grid 12) := box12112_29_gram255_run0Rows.map Grid.ofRows
private theorem box12112_29_gram255_run0_eq : (box12112_29_gram251_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b5635163a182b372b8326532b432b13242514310549695865386a8b5a2658673b563b263b3724031a2b8a8b576b3b873b563b263b37265325132438172835382b83286328132)) = box12112_29_gram255_run0 := by decide +kernel

private def box12112_29_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram255_run0.bind (run row12112Orientation.signs 8 0x51baa1b8a8b5b1a4b873b5635163a182))).map Grid.toRows)
private def box12112_29_gram255_run32 : Option (Grid 12) := box12112_29_gram255_run32Rows.map Grid.ofRows
private theorem box12112_29_gram255_run32_eq : (box12112_29_gram255_run0.bind (run row12112Orientation.signs 8 0x51baa1b8a8b5b1a4b873b5635163a182)) = box12112_29_gram255_run32 := by decide +kernel

private theorem box12112_29_gram255_run : box12112_29_gram251_right.bind (run row12112Orientation.signs 40 0x51baa1b8a8b5b1a4b873b5635163a182b372b8326532b432b13242514310549695865386a8b5a2658673b563b263b3724031a2b8a8b576b3b873b563b263b37265325132438172835382b83286328132) = box12112_29_gram255_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51baa1b8a8b5b1a4b873b5635163a182b372b8326532b432b13242514310549695865386a8b5a2658673b563b263b3724031a2b8a8b576b3b873b563b263b37265325132438172835382b83286328132 box12112_29_gram255_run0_eq (box12112_29_gram255_run32_eq)

def box12112_29_gram255 : Tree 12 := .close 40 0x51baa1b8a8b5b1a4b873b5635163a182b372b8326532b432b13242514310549695865386a8b5a2658673b563b263b3724031a2b8a8b576b3b873b563b263b37265325132438172835382b83286328132
private theorem box12112_29_gram255_checked : box12112_29_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram251_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram255_run (by decide +kernel)

def box12112_29_gram251 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b372b263b372 2 8 (-130578416770590) box12112_29_gram252 box12112_29_gram255
private theorem box12112_29_gram251_checked : box12112_29_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram250_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram251_run box12112_29_gram251_left_eq box12112_29_gram251_right_eq box12112_29_gram252_checked box12112_29_gram255_checked

private def box12112_29_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram250_right.bind (run row12112Orientation.signs 16 0xa385a8b5b873b563b372b83265325386b263b372b263b3726532b263b3728632))).map Grid.toRows)
private def box12112_29_gram256_run0 : Option (Grid 12) := box12112_29_gram256_run0Rows.map Grid.ofRows
private theorem box12112_29_gram256_run0_eq : (box12112_29_gram250_right.bind (run row12112Orientation.signs 16 0xa385a8b5b873b563b372b83265325386b263b372b263b3726532b263b3728632)) = box12112_29_gram256_run0 := by decide +kernel

private theorem box12112_29_gram256_run : box12112_29_gram250_right.bind (run row12112Orientation.signs 16 0xa385a8b5b873b563b372b83265325386b263b372b263b3726532b263b3728632) = box12112_29_gram256_run0 :=
  box12112_29_gram256_run0_eq

private def box12112_29_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram256_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram256_left : Option (Grid 12) := box12112_29_gram256_leftRows.map Grid.ofRows
private theorem box12112_29_gram256_left_eq : splitChild? row12112Orientation.signs box12112_29_gram256_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram256_left := by decide +kernel

private def box12112_29_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram256_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram256_right : Option (Grid 12) := box12112_29_gram256_rightRows.map Grid.ofRows
private theorem box12112_29_gram256_right_eq : splitChild? row12112Orientation.signs box12112_29_gram256_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram256_right := by decide +kernel

private def box12112_29_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram256_left.bind (run row12112Orientation.signs 9 0xa253b372a3b5b563b263b372653272835382))).map Grid.toRows)
private def box12112_29_gram257_run0 : Option (Grid 12) := box12112_29_gram257_run0Rows.map Grid.ofRows
private theorem box12112_29_gram257_run0_eq : (box12112_29_gram256_left.bind (run row12112Orientation.signs 9 0xa253b372a3b5b563b263b372653272835382)) = box12112_29_gram257_run0 := by decide +kernel

private theorem box12112_29_gram257_run : box12112_29_gram256_left.bind (run row12112Orientation.signs 9 0xa253b372a3b5b563b263b372653272835382) = box12112_29_gram257_run0 :=
  box12112_29_gram257_run0_eq

private def box12112_29_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram257_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram257_left : Option (Grid 12) := box12112_29_gram257_leftRows.map Grid.ofRows
private theorem box12112_29_gram257_left_eq : splitChild? row12112Orientation.signs box12112_29_gram257_run0 0 0 2 3 (35376218787846) false = box12112_29_gram257_left := by decide +kernel

private def box12112_29_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram257_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram257_right : Option (Grid 12) := box12112_29_gram257_rightRows.map Grid.ofRows
private theorem box12112_29_gram257_right_eq : splitChild? row12112Orientation.signs box12112_29_gram257_run0 0 0 2 3 (35376218787846) true = box12112_29_gram257_right := by decide +kernel

private def box12112_29_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram257_left.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5a152b832b132813251322130))).map Grid.toRows)
private def box12112_29_gram258_run0 : Option (Grid 12) := box12112_29_gram258_run0Rows.map Grid.ofRows
private theorem box12112_29_gram258_run0_eq : (box12112_29_gram257_left.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5a152b832b132813251322130)) = box12112_29_gram258_run0 := by decide +kernel

private theorem box12112_29_gram258_run : box12112_29_gram257_left.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5a152b832b132813251322130) = box12112_29_gram258_run0 :=
  box12112_29_gram258_run0_eq

def box12112_29_gram258 : Tree 12 := .close 9 0x51baa1b8a8b5a152b832b132813251322130
private theorem box12112_29_gram258_checked : box12112_29_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram258_run (by decide +kernel)

private def box12112_29_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram257_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130))).map Grid.toRows)
private def box12112_29_gram259_run0 : Option (Grid 12) := box12112_29_gram259_run0Rows.map Grid.ofRows
private theorem box12112_29_gram259_run0_eq : (box12112_29_gram257_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130)) = box12112_29_gram259_run0 := by decide +kernel

private theorem box12112_29_gram259_run : box12112_29_gram257_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130) = box12112_29_gram259_run0 :=
  box12112_29_gram259_run0_eq

def box12112_29_gram259 : Tree 12 := .close 8 0xb1a5b5635382a1526532b13251322130
private theorem box12112_29_gram259_checked : box12112_29_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram259_run (by decide +kernel)

def box12112_29_gram257 : Tree 12 := .split 9 0xa253b372a3b5b563b263b372653272835382 2 3 (35376218787846) box12112_29_gram258 box12112_29_gram259
private theorem box12112_29_gram257_checked : box12112_29_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram257_run box12112_29_gram257_left_eq box12112_29_gram257_right_eq box12112_29_gram258_checked box12112_29_gram259_checked

private def box12112_29_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram256_right.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13251325386728386328132))).map Grid.toRows)
private def box12112_29_gram260_run0 : Option (Grid 12) := box12112_29_gram260_run0Rows.map Grid.ofRows
private theorem box12112_29_gram260_run0_eq : (box12112_29_gram256_right.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13251325386728386328132)) = box12112_29_gram260_run0 := by decide +kernel

private theorem box12112_29_gram260_run : box12112_29_gram256_right.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13251325386728386328132) = box12112_29_gram260_run0 :=
  box12112_29_gram260_run0_eq

def box12112_29_gram260 : Tree 12 := .close 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13251325386728386328132
private theorem box12112_29_gram260_checked : box12112_29_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram260_run (by decide +kernel)

def box12112_29_gram256 : Tree 12 := .split 16 0xa385a8b5b873b563b372b83265325386b263b372b263b3726532b263b3728632 2 8 (-130578416770590) box12112_29_gram257 box12112_29_gram260
private theorem box12112_29_gram256_checked : box12112_29_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram250_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram256_run box12112_29_gram256_left_eq box12112_29_gram256_right_eq box12112_29_gram257_checked box12112_29_gram260_checked

def box12112_29_gram250 : Tree 12 := .split 10 0xb276b16581638632763242107283865265322130 3 6 (-13858654528021) box12112_29_gram251 box12112_29_gram256
private theorem box12112_29_gram250_checked : box12112_29_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram249_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram250_run box12112_29_gram250_left_eq box12112_29_gram250_right_eq box12112_29_gram251_checked box12112_29_gram256_checked

private def box12112_29_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram249_right.bind (run row12112Orientation.signs 3 0x865251322130))).map Grid.toRows)
private def box12112_29_gram261_run0 : Option (Grid 12) := box12112_29_gram261_run0Rows.map Grid.ofRows
private theorem box12112_29_gram261_run0_eq : (box12112_29_gram249_right.bind (run row12112Orientation.signs 3 0x865251322130)) = box12112_29_gram261_run0 := by decide +kernel

private theorem box12112_29_gram261_run : box12112_29_gram249_right.bind (run row12112Orientation.signs 3 0x865251322130) = box12112_29_gram261_run0 :=
  box12112_29_gram261_run0_eq

private def box12112_29_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram261_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram261_left : Option (Grid 12) := box12112_29_gram261_leftRows.map Grid.ofRows
private theorem box12112_29_gram261_left_eq : splitChild? row12112Orientation.signs box12112_29_gram261_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram261_left := by decide +kernel

private def box12112_29_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram261_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram261_right : Option (Grid 12) := box12112_29_gram261_rightRows.map Grid.ofRows
private theorem box12112_29_gram261_right_eq : splitChild? row12112Orientation.signs box12112_29_gram261_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram261_right := by decide +kernel

private def box12112_29_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram261_left.bind (run row12112Orientation.signs 4 0x7263816386326132))).map Grid.toRows)
private def box12112_29_gram262_run0 : Option (Grid 12) := box12112_29_gram262_run0Rows.map Grid.ofRows
private theorem box12112_29_gram262_run0_eq : (box12112_29_gram261_left.bind (run row12112Orientation.signs 4 0x7263816386326132)) = box12112_29_gram262_run0 := by decide +kernel

private theorem box12112_29_gram262_run : box12112_29_gram261_left.bind (run row12112Orientation.signs 4 0x7263816386326132) = box12112_29_gram262_run0 :=
  box12112_29_gram262_run0_eq

private def box12112_29_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram262_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram262_left : Option (Grid 12) := box12112_29_gram262_leftRows.map Grid.ofRows
private theorem box12112_29_gram262_left_eq : splitChild? row12112Orientation.signs box12112_29_gram262_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram262_left := by decide +kernel

private def box12112_29_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram262_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram262_right : Option (Grid 12) := box12112_29_gram262_rightRows.map Grid.ofRows
private theorem box12112_29_gram262_right_eq : splitChild? row12112Orientation.signs box12112_29_gram262_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram262_right := by decide +kernel

private def box12112_29_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram262_left.bind (run row12112Orientation.signs 3 0x867376327283))).map Grid.toRows)
private def box12112_29_gram263_run0 : Option (Grid 12) := box12112_29_gram263_run0Rows.map Grid.ofRows
private theorem box12112_29_gram263_run0_eq : (box12112_29_gram262_left.bind (run row12112Orientation.signs 3 0x867376327283)) = box12112_29_gram263_run0 := by decide +kernel

private theorem box12112_29_gram263_run : box12112_29_gram262_left.bind (run row12112Orientation.signs 3 0x867376327283) = box12112_29_gram263_run0 :=
  box12112_29_gram263_run0_eq

private def box12112_29_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram263_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram263_left : Option (Grid 12) := box12112_29_gram263_leftRows.map Grid.ofRows
private theorem box12112_29_gram263_left_eq : splitChild? row12112Orientation.signs box12112_29_gram263_run0 0 0 2 3 (47474407035858) false = box12112_29_gram263_left := by decide +kernel

private def box12112_29_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram263_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram263_right : Option (Grid 12) := box12112_29_gram263_rightRows.map Grid.ofRows
private theorem box12112_29_gram263_right_eq : splitChild? row12112Orientation.signs box12112_29_gram263_run0 0 0 2 3 (47474407035858) true = box12112_29_gram263_right := by decide +kernel

private def box12112_29_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram263_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b17272b1b321b1a5a194b563b263b163b37291726532713251329286b27676837283538286322130))).map Grid.toRows)
private def box12112_29_gram264_run0 : Option (Grid 12) := box12112_29_gram264_run0Rows.map Grid.ofRows
private theorem box12112_29_gram264_run0_eq : (box12112_29_gram263_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b17272b1b321b1a5a194b563b263b163b37291726532713251329286b27676837283538286322130)) = box12112_29_gram264_run0 := by decide +kernel

private theorem box12112_29_gram264_run : box12112_29_gram263_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b17272b1b321b1a5a194b563b263b163b37291726532713251329286b27676837283538286322130) = box12112_29_gram264_run0 :=
  box12112_29_gram264_run0_eq

def box12112_29_gram264 : Tree 12 := .close 23 0xb1a5b563b372b17272b1b321b1a5a194b563b263b163b37291726532713251329286b27676837283538286322130
private theorem box12112_29_gram264_checked : box12112_29_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram263_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram264_run (by decide +kernel)

private def box12112_29_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram263_right.bind (run row12112Orientation.signs 26 0x84214296819692866194648386928491439192718196928691838692936292719286728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_29_gram265_run0 : Option (Grid 12) := box12112_29_gram265_run0Rows.map Grid.ofRows
private theorem box12112_29_gram265_run0_eq : (box12112_29_gram263_right.bind (run row12112Orientation.signs 26 0x84214296819692866194648386928491439192718196928691838692936292719286728391839362863281327132613292712130)) = box12112_29_gram265_run0 := by decide +kernel

private theorem box12112_29_gram265_run : box12112_29_gram263_right.bind (run row12112Orientation.signs 26 0x84214296819692866194648386928491439192718196928691838692936292719286728391839362863281327132613292712130) = box12112_29_gram265_run0 :=
  box12112_29_gram265_run0_eq

def box12112_29_gram265 : Tree 12 := .close 26 0x84214296819692866194648386928491439192718196928691838692936292719286728391839362863281327132613292712130
private theorem box12112_29_gram265_checked : box12112_29_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram263_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram265_run (by decide +kernel)

def box12112_29_gram263 : Tree 12 := .split 3 0x867376327283 2 3 (47474407035858) box12112_29_gram264 box12112_29_gram265
private theorem box12112_29_gram263_checked : box12112_29_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram262_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram263_run box12112_29_gram263_left_eq box12112_29_gram263_right_eq box12112_29_gram264_checked box12112_29_gram265_checked

private def box12112_29_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram262_right.bind (run row12112Orientation.signs 20 0xa285a8b5b873b563b263b372b263b372b26365329286b376b1657683728371835382918286328132))).map Grid.toRows)
private def box12112_29_gram266_run0 : Option (Grid 12) := box12112_29_gram266_run0Rows.map Grid.ofRows
private theorem box12112_29_gram266_run0_eq : (box12112_29_gram262_right.bind (run row12112Orientation.signs 20 0xa285a8b5b873b563b263b372b263b372b26365329286b376b1657683728371835382918286328132)) = box12112_29_gram266_run0 := by decide +kernel

private theorem box12112_29_gram266_run : box12112_29_gram262_right.bind (run row12112Orientation.signs 20 0xa285a8b5b873b563b263b372b263b372b26365329286b376b1657683728371835382918286328132) = box12112_29_gram266_run0 :=
  box12112_29_gram266_run0_eq

private def box12112_29_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram266_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram266_left : Option (Grid 12) := box12112_29_gram266_leftRows.map Grid.ofRows
private theorem box12112_29_gram266_left_eq : splitChild? row12112Orientation.signs box12112_29_gram266_run0 0 0 2 3 (47474407035858) false = box12112_29_gram266_left := by decide +kernel

private def box12112_29_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram266_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram266_right : Option (Grid 12) := box12112_29_gram266_rightRows.map Grid.ofRows
private theorem box12112_29_gram266_right_eq : splitChild? row12112Orientation.signs box12112_29_gram266_run0 0 0 2 3 (47474407035858) true = box12112_29_gram266_right := by decide +kernel

private def box12112_29_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram266_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130))).map Grid.toRows)
private def box12112_29_gram267_run0 : Option (Grid 12) := box12112_29_gram267_run0Rows.map Grid.ofRows
private theorem box12112_29_gram267_run0_eq : (box12112_29_gram266_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130)) = box12112_29_gram267_run0 := by decide +kernel

private theorem box12112_29_gram267_run : box12112_29_gram266_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130) = box12112_29_gram267_run0 :=
  box12112_29_gram267_run0_eq

def box12112_29_gram267 : Tree 12 := .close 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130
private theorem box12112_29_gram267_checked : box12112_29_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram266_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram267_run (by decide +kernel)

private def box12112_29_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram266_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b56353825182b3729362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram268_run0 : Option (Grid 12) := box12112_29_gram268_run0Rows.map Grid.ofRows
private theorem box12112_29_gram268_run0_eq : (box12112_29_gram266_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b56353825182b3729362a1526532b1328132513292712130)) = box12112_29_gram268_run0 := by decide +kernel

private theorem box12112_29_gram268_run : box12112_29_gram266_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b56353825182b3729362a1526532b1328132513292712130) = box12112_29_gram268_run0 :=
  box12112_29_gram268_run0_eq

def box12112_29_gram268 : Tree 12 := .close 15 0xb1a5a1949183b56353825182b3729362a1526532b1328132513292712130
private theorem box12112_29_gram268_checked : box12112_29_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram268_run (by decide +kernel)

def box12112_29_gram266 : Tree 12 := .split 20 0xa285a8b5b873b563b263b372b263b372b26365329286b376b1657683728371835382918286328132 2 3 (47474407035858) box12112_29_gram267 box12112_29_gram268
private theorem box12112_29_gram266_checked : box12112_29_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram262_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram266_run box12112_29_gram266_left_eq box12112_29_gram266_right_eq box12112_29_gram267_checked box12112_29_gram268_checked

def box12112_29_gram262 : Tree 12 := .split 4 0x7263816386326132 2 8 (-130578416770590) box12112_29_gram263 box12112_29_gram266
private theorem box12112_29_gram262_checked : box12112_29_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram261_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram262_run box12112_29_gram262_left_eq box12112_29_gram262_right_eq box12112_29_gram263_checked box12112_29_gram266_checked

private def box12112_29_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram261_right.bind (run row12112Orientation.signs 6 0xb16572638163865265326132))).map Grid.toRows)
private def box12112_29_gram269_run0 : Option (Grid 12) := box12112_29_gram269_run0Rows.map Grid.ofRows
private theorem box12112_29_gram269_run0_eq : (box12112_29_gram261_right.bind (run row12112Orientation.signs 6 0xb16572638163865265326132)) = box12112_29_gram269_run0 := by decide +kernel

private theorem box12112_29_gram269_run : box12112_29_gram261_right.bind (run row12112Orientation.signs 6 0xb16572638163865265326132) = box12112_29_gram269_run0 :=
  box12112_29_gram269_run0_eq

private def box12112_29_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram269_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram269_left : Option (Grid 12) := box12112_29_gram269_leftRows.map Grid.ofRows
private theorem box12112_29_gram269_left_eq : splitChild? row12112Orientation.signs box12112_29_gram269_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram269_left := by decide +kernel

private def box12112_29_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram269_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram269_right : Option (Grid 12) := box12112_29_gram269_rightRows.map Grid.ofRows
private theorem box12112_29_gram269_right_eq : splitChild? row12112Orientation.signs box12112_29_gram269_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram269_right := by decide +kernel

private def box12112_29_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram269_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b37676327283728575327521768372838632))).map Grid.toRows)
private def box12112_29_gram270_run0 : Option (Grid 12) := box12112_29_gram270_run0Rows.map Grid.ofRows
private theorem box12112_29_gram270_run0_eq : (box12112_29_gram269_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b37676327283728575327521768372838632)) = box12112_29_gram270_run0 := by decide +kernel

private theorem box12112_29_gram270_run : box12112_29_gram269_left.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b37676327283728575327521768372838632) = box12112_29_gram270_run0 :=
  box12112_29_gram270_run0_eq

private def box12112_29_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram270_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram270_left : Option (Grid 12) := box12112_29_gram270_leftRows.map Grid.ofRows
private theorem box12112_29_gram270_left_eq : splitChild? row12112Orientation.signs box12112_29_gram270_run0 0 0 2 3 (47474407035858) false = box12112_29_gram270_left := by decide +kernel

private def box12112_29_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram270_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram270_right : Option (Grid 12) := box12112_29_gram270_rightRows.map Grid.ofRows
private theorem box12112_29_gram270_right_eq : splitChild? row12112Orientation.signs box12112_29_gram270_run0 0 0 2 3 (47474407035858) true = box12112_29_gram270_right := by decide +kernel

private def box12112_29_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram270_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172917265327132513292867283538286322130))).map Grid.toRows)
private def box12112_29_gram271_run0 : Option (Grid 12) := box12112_29_gram271_run0Rows.map Grid.ofRows
private theorem box12112_29_gram271_run0_eq : (box12112_29_gram270_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172917265327132513292867283538286322130)) = box12112_29_gram271_run0 := by decide +kernel

private theorem box12112_29_gram271_run : box12112_29_gram270_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172917265327132513292867283538286322130) = box12112_29_gram271_run0 :=
  box12112_29_gram271_run0_eq

def box12112_29_gram271 : Tree 12 := .close 14 0xb1a5a194b563b372b172917265327132513292867283538286322130
private theorem box12112_29_gram271_checked : box12112_29_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram271_run (by decide +kernel)

private def box12112_29_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram270_right.bind (run row12112Orientation.signs 26 0xb1a5a1949183b563b372b1729362653251ba9286b1a5a19472839183b563b2635382936286326532b13281327132513292712130))).map Grid.toRows)
private def box12112_29_gram272_run0 : Option (Grid 12) := box12112_29_gram272_run0Rows.map Grid.ofRows
private theorem box12112_29_gram272_run0_eq : (box12112_29_gram270_right.bind (run row12112Orientation.signs 26 0xb1a5a1949183b563b372b1729362653251ba9286b1a5a19472839183b563b2635382936286326532b13281327132513292712130)) = box12112_29_gram272_run0 := by decide +kernel

private theorem box12112_29_gram272_run : box12112_29_gram270_right.bind (run row12112Orientation.signs 26 0xb1a5a1949183b563b372b1729362653251ba9286b1a5a19472839183b563b2635382936286326532b13281327132513292712130) = box12112_29_gram272_run0 :=
  box12112_29_gram272_run0_eq

def box12112_29_gram272 : Tree 12 := .close 26 0xb1a5a1949183b563b372b1729362653251ba9286b1a5a19472839183b563b2635382936286326532b13281327132513292712130
private theorem box12112_29_gram272_checked : box12112_29_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram272_run (by decide +kernel)

def box12112_29_gram270 : Tree 12 := .split 19 0xb372b263b372b263b372b263b372b263b372b263b37676327283728575327521768372838632 2 3 (47474407035858) box12112_29_gram271 box12112_29_gram272
private theorem box12112_29_gram270_checked : box12112_29_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram269_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram270_run box12112_29_gram270_left_eq box12112_29_gram270_right_eq box12112_29_gram271_checked box12112_29_gram272_checked

private def box12112_29_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram269_right.bind (run row12112Orientation.signs 19 0xb372a285b263b372a8b5b873b863b563b263b372b263b372b276768372837183538286328132))).map Grid.toRows)
private def box12112_29_gram273_run0 : Option (Grid 12) := box12112_29_gram273_run0Rows.map Grid.ofRows
private theorem box12112_29_gram273_run0_eq : (box12112_29_gram269_right.bind (run row12112Orientation.signs 19 0xb372a285b263b372a8b5b873b863b563b263b372b263b372b276768372837183538286328132)) = box12112_29_gram273_run0 := by decide +kernel

private theorem box12112_29_gram273_run : box12112_29_gram269_right.bind (run row12112Orientation.signs 19 0xb372a285b263b372a8b5b873b863b563b263b372b263b372b276768372837183538286328132) = box12112_29_gram273_run0 :=
  box12112_29_gram273_run0_eq

private def box12112_29_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram273_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram273_left : Option (Grid 12) := box12112_29_gram273_leftRows.map Grid.ofRows
private theorem box12112_29_gram273_left_eq : splitChild? row12112Orientation.signs box12112_29_gram273_run0 0 0 2 3 (47474407035858) false = box12112_29_gram273_left := by decide +kernel

private def box12112_29_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram273_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram273_right : Option (Grid 12) := box12112_29_gram273_rightRows.map Grid.ofRows
private theorem box12112_29_gram273_right_eq : splitChild? row12112Orientation.signs box12112_29_gram273_run0 0 0 2 3 (47474407035858) true = box12112_29_gram273_right := by decide +kernel

private def box12112_29_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram273_left.bind (run row12112Orientation.signs 11 0xb1a5b56353825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_29_gram274_run0 : Option (Grid 12) := box12112_29_gram274_run0Rows.map Grid.ofRows
private theorem box12112_29_gram274_run0_eq : (box12112_29_gram273_left.bind (run row12112Orientation.signs 11 0xb1a5b56353825182b372a1526532b132813251322130)) = box12112_29_gram274_run0 := by decide +kernel

private theorem box12112_29_gram274_run : box12112_29_gram273_left.bind (run row12112Orientation.signs 11 0xb1a5b56353825182b372a1526532b132813251322130) = box12112_29_gram274_run0 :=
  box12112_29_gram274_run0_eq

def box12112_29_gram274 : Tree 12 := .close 11 0xb1a5b56353825182b372a1526532b132813251322130
private theorem box12112_29_gram274_checked : box12112_29_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram274_run (by decide +kernel)

private def box12112_29_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram273_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b56353825182b3729362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram275_run0 : Option (Grid 12) := box12112_29_gram275_run0Rows.map Grid.ofRows
private theorem box12112_29_gram275_run0_eq : (box12112_29_gram273_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b56353825182b3729362a1526532b1328132513292712130)) = box12112_29_gram275_run0 := by decide +kernel

private theorem box12112_29_gram275_run : box12112_29_gram273_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b56353825182b3729362a1526532b1328132513292712130) = box12112_29_gram275_run0 :=
  box12112_29_gram275_run0_eq

def box12112_29_gram275 : Tree 12 := .close 15 0xb1a5a1949183b56353825182b3729362a1526532b1328132513292712130
private theorem box12112_29_gram275_checked : box12112_29_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram275_run (by decide +kernel)

def box12112_29_gram273 : Tree 12 := .split 19 0xb372a285b263b372a8b5b873b863b563b263b372b263b372b276768372837183538286328132 2 3 (47474407035858) box12112_29_gram274 box12112_29_gram275
private theorem box12112_29_gram273_checked : box12112_29_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram269_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram273_run box12112_29_gram273_left_eq box12112_29_gram273_right_eq box12112_29_gram274_checked box12112_29_gram275_checked

def box12112_29_gram269 : Tree 12 := .split 6 0xb16572638163865265326132 2 8 (-130578416770590) box12112_29_gram270 box12112_29_gram273
private theorem box12112_29_gram269_checked : box12112_29_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram261_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram269_run box12112_29_gram269_left_eq box12112_29_gram269_right_eq box12112_29_gram270_checked box12112_29_gram273_checked

def box12112_29_gram261 : Tree 12 := .split 3 0x865251322130 3 6 (-13858654528021) box12112_29_gram262 box12112_29_gram269
private theorem box12112_29_gram261_checked : box12112_29_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram249_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram261_run box12112_29_gram261_left_eq box12112_29_gram261_right_eq box12112_29_gram262_checked box12112_29_gram269_checked

def box12112_29_gram249 : Tree 12 := .split 0 0x0 2 3 (41425312911852) box12112_29_gram250 box12112_29_gram261
theorem box12112_29_gram249_checked : box12112_29_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram209_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram249_run box12112_29_gram249_left_eq box12112_29_gram249_right_eq box12112_29_gram250_checked box12112_29_gram261_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
