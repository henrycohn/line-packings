module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram443_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_22_gram485_run0 : Option (Grid 12) := box12112_22_gram485_run0Rows.map Grid.ofRows
private theorem box12112_22_gram485_run0_eq : (box12112_22_gram443_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_22_gram485_run0 := by decide +kernel

private theorem box12112_22_gram485_run : box12112_22_gram443_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_22_gram485_run0 :=
  box12112_22_gram485_run0_eq

private def box12112_22_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram485_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram485_left : Option (Grid 12) := box12112_22_gram485_leftRows.map Grid.ofRows
private theorem box12112_22_gram485_left_eq : splitChild? row12112Orientation.signs box12112_22_gram485_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram485_left := by decide +kernel

private def box12112_22_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram485_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram485_right : Option (Grid 12) := box12112_22_gram485_rightRows.map Grid.ofRows
private theorem box12112_22_gram485_right_eq : splitChild? row12112Orientation.signs box12112_22_gram485_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram485_right := by decide +kernel

private theorem box12112_22_gram486_run : box12112_22_gram485_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram485_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram485_left

private def box12112_22_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram485_left 0 0 2 3 (73543157803229) false).map Grid.toRows)
private def box12112_22_gram486_left : Option (Grid 12) := box12112_22_gram486_leftRows.map Grid.ofRows
private theorem box12112_22_gram486_left_eq : splitChild? row12112Orientation.signs box12112_22_gram485_left 0 0 2 3 (73543157803229) false = box12112_22_gram486_left := by decide +kernel

private def box12112_22_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram485_left 0 0 2 3 (73543157803229) true).map Grid.toRows)
private def box12112_22_gram486_right : Option (Grid 12) := box12112_22_gram486_rightRows.map Grid.ofRows
private theorem box12112_22_gram486_right_eq : splitChild? row12112Orientation.signs box12112_22_gram485_left 0 0 2 3 (73543157803229) true = box12112_22_gram486_right := by decide +kernel

private def box12112_22_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram486_left.bind (run row12112Orientation.signs 5 0x86528152653251322130))).map Grid.toRows)
private def box12112_22_gram487_run0 : Option (Grid 12) := box12112_22_gram487_run0Rows.map Grid.ofRows
private theorem box12112_22_gram487_run0_eq : (box12112_22_gram486_left.bind (run row12112Orientation.signs 5 0x86528152653251322130)) = box12112_22_gram487_run0 := by decide +kernel

private theorem box12112_22_gram487_run : box12112_22_gram486_left.bind (run row12112Orientation.signs 5 0x86528152653251322130) = box12112_22_gram487_run0 :=
  box12112_22_gram487_run0_eq

private def box12112_22_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram487_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram487_left : Option (Grid 12) := box12112_22_gram487_leftRows.map Grid.ofRows
private theorem box12112_22_gram487_left_eq : splitChild? row12112Orientation.signs box12112_22_gram487_run0 0 0 3 6 (6571999275863) false = box12112_22_gram487_left := by decide +kernel

private def box12112_22_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram487_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram487_right : Option (Grid 12) := box12112_22_gram487_rightRows.map Grid.ofRows
private theorem box12112_22_gram487_right_eq : splitChild? row12112Orientation.signs box12112_22_gram487_run0 0 0 3 6 (6571999275863) true = box12112_22_gram487_right := by decide +kernel

private def box12112_22_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram487_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3727283b26372637683b162))).map Grid.toRows)
private def box12112_22_gram488_run0 : Option (Grid 12) := box12112_22_gram488_run0Rows.map Grid.ofRows
private theorem box12112_22_gram488_run0_eq : (box12112_22_gram487_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3727283b26372637683b162)) = box12112_22_gram488_run0 := by decide +kernel

private theorem box12112_22_gram488_run : box12112_22_gram487_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3727283b26372637683b162) = box12112_22_gram488_run0 :=
  box12112_22_gram488_run0_eq

private def box12112_22_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram488_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram488_left : Option (Grid 12) := box12112_22_gram488_leftRows.map Grid.ofRows
private theorem box12112_22_gram488_left_eq : splitChild? row12112Orientation.signs box12112_22_gram488_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram488_left := by decide +kernel

private def box12112_22_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram488_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram488_right : Option (Grid 12) := box12112_22_gram488_rightRows.map Grid.ofRows
private theorem box12112_22_gram488_right_eq : splitChild? row12112Orientation.signs box12112_22_gram488_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram488_right := by decide +kernel

private def box12112_22_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram488_left.bind (run row12112Orientation.signs 4 0xb263b37272835382))).map Grid.toRows)
private def box12112_22_gram489_run0 : Option (Grid 12) := box12112_22_gram489_run0Rows.map Grid.ofRows
private theorem box12112_22_gram489_run0_eq : (box12112_22_gram488_left.bind (run row12112Orientation.signs 4 0xb263b37272835382)) = box12112_22_gram489_run0 := by decide +kernel

private theorem box12112_22_gram489_run : box12112_22_gram488_left.bind (run row12112Orientation.signs 4 0xb263b37272835382) = box12112_22_gram489_run0 :=
  box12112_22_gram489_run0_eq

private def box12112_22_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram489_run0 0 0 2 3 (65535293236874) false).map Grid.toRows)
private def box12112_22_gram489_left : Option (Grid 12) := box12112_22_gram489_leftRows.map Grid.ofRows
private theorem box12112_22_gram489_left_eq : splitChild? row12112Orientation.signs box12112_22_gram489_run0 0 0 2 3 (65535293236874) false = box12112_22_gram489_left := by decide +kernel

private def box12112_22_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram489_run0 0 0 2 3 (65535293236874) true).map Grid.toRows)
private def box12112_22_gram489_right : Option (Grid 12) := box12112_22_gram489_rightRows.map Grid.ofRows
private theorem box12112_22_gram489_right_eq : splitChild? row12112Orientation.signs box12112_22_gram489_run0 0 0 2 3 (65535293236874) true = box12112_22_gram489_right := by decide +kernel

private def box12112_22_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram489_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130))).map Grid.toRows)
private def box12112_22_gram490_run0 : Option (Grid 12) := box12112_22_gram490_run0Rows.map Grid.ofRows
private theorem box12112_22_gram490_run0_eq : (box12112_22_gram489_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130)) = box12112_22_gram490_run0 := by decide +kernel

private theorem box12112_22_gram490_run : box12112_22_gram489_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130) = box12112_22_gram490_run0 :=
  box12112_22_gram490_run0_eq

def box12112_22_gram490 : Tree 12 := .close 10 0xb1a5a194b5635382918251826532b13281322130
private theorem box12112_22_gram490_checked : box12112_22_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram489_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram490_run (by decide +kernel)

private def box12112_22_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram489_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_22_gram491_run0 : Option (Grid 12) := box12112_22_gram491_run0Rows.map Grid.ofRows
private theorem box12112_22_gram491_run0_eq : (box12112_22_gram489_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635182b37293626532b1328132513292712130)) = box12112_22_gram491_run0 := by decide +kernel

private theorem box12112_22_gram491_run : box12112_22_gram489_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635182b37293626532b1328132513292712130) = box12112_22_gram491_run0 :=
  box12112_22_gram491_run0_eq

def box12112_22_gram491 : Tree 12 := .close 13 0xb1a5a1949183b5635182b37293626532b1328132513292712130
private theorem box12112_22_gram491_checked : box12112_22_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram489_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram491_run (by decide +kernel)

def box12112_22_gram489 : Tree 12 := .split 4 0xb263b37272835382 2 3 (65535293236874) box12112_22_gram490 box12112_22_gram491
private theorem box12112_22_gram489_checked : box12112_22_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram488_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram489_run box12112_22_gram489_left_eq box12112_22_gram489_right_eq box12112_22_gram490_checked box12112_22_gram491_checked

private def box12112_22_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram488_right.bind (run row12112Orientation.signs 27 0xb1a5a1949182815251bab1a5b563a1526532b132a2b8b3875386a8b5b873b863b563b2636532b387b873b86353825182b37286328132))).map Grid.toRows)
private def box12112_22_gram492_run0 : Option (Grid 12) := box12112_22_gram492_run0Rows.map Grid.ofRows
private theorem box12112_22_gram492_run0_eq : (box12112_22_gram488_right.bind (run row12112Orientation.signs 27 0xb1a5a1949182815251bab1a5b563a1526532b132a2b8b3875386a8b5b873b863b563b2636532b387b873b86353825182b37286328132)) = box12112_22_gram492_run0 := by decide +kernel

private theorem box12112_22_gram492_run : box12112_22_gram488_right.bind (run row12112Orientation.signs 27 0xb1a5a1949182815251bab1a5b563a1526532b132a2b8b3875386a8b5b873b863b563b2636532b387b873b86353825182b37286328132) = box12112_22_gram492_run0 :=
  box12112_22_gram492_run0_eq

def box12112_22_gram492 : Tree 12 := .close 27 0xb1a5a1949182815251bab1a5b563a1526532b132a2b8b3875386a8b5b873b863b563b2636532b387b873b86353825182b37286328132
private theorem box12112_22_gram492_checked : box12112_22_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram492_run (by decide +kernel)

def box12112_22_gram488 : Tree 12 := .split 11 0xb263b372b263b372b263b3727283b26372637683b162 2 8 (-105357406632723) box12112_22_gram489 box12112_22_gram492
private theorem box12112_22_gram488_checked : box12112_22_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram487_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram488_run box12112_22_gram488_left_eq box12112_22_gram488_right_eq box12112_22_gram489_checked box12112_22_gram492_checked

private def box12112_22_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram487_right.bind (run row12112Orientation.signs 3 0x7683b1626132))).map Grid.toRows)
private def box12112_22_gram493_run0 : Option (Grid 12) := box12112_22_gram493_run0Rows.map Grid.ofRows
private theorem box12112_22_gram493_run0_eq : (box12112_22_gram487_right.bind (run row12112Orientation.signs 3 0x7683b1626132)) = box12112_22_gram493_run0 := by decide +kernel

private theorem box12112_22_gram493_run : box12112_22_gram487_right.bind (run row12112Orientation.signs 3 0x7683b1626132) = box12112_22_gram493_run0 :=
  box12112_22_gram493_run0_eq

private def box12112_22_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram493_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram493_left : Option (Grid 12) := box12112_22_gram493_leftRows.map Grid.ofRows
private theorem box12112_22_gram493_left_eq : splitChild? row12112Orientation.signs box12112_22_gram493_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram493_left := by decide +kernel

private def box12112_22_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram493_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram493_right : Option (Grid 12) := box12112_22_gram493_rightRows.map Grid.ofRows
private theorem box12112_22_gram493_right_eq : splitChild? row12112Orientation.signs box12112_22_gram493_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram493_right := by decide +kernel

private def box12112_22_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram493_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b26372635382))).map Grid.toRows)
private def box12112_22_gram494_run0 : Option (Grid 12) := box12112_22_gram494_run0Rows.map Grid.ofRows
private theorem box12112_22_gram494_run0_eq : (box12112_22_gram493_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b26372635382)) = box12112_22_gram494_run0 := by decide +kernel

private theorem box12112_22_gram494_run : box12112_22_gram493_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b26372635382) = box12112_22_gram494_run0 :=
  box12112_22_gram494_run0_eq

private def box12112_22_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram494_run0 0 0 2 3 (65535293236874) false).map Grid.toRows)
private def box12112_22_gram494_left : Option (Grid 12) := box12112_22_gram494_leftRows.map Grid.ofRows
private theorem box12112_22_gram494_left_eq : splitChild? row12112Orientation.signs box12112_22_gram494_run0 0 0 2 3 (65535293236874) false = box12112_22_gram494_left := by decide +kernel

private def box12112_22_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram494_run0 0 0 2 3 (65535293236874) true).map Grid.toRows)
private def box12112_22_gram494_right : Option (Grid 12) := box12112_22_gram494_rightRows.map Grid.ofRows
private theorem box12112_22_gram494_right_eq : splitChild? row12112Orientation.signs box12112_22_gram494_run0 0 0 2 3 (65535293236874) true = box12112_22_gram494_right := by decide +kernel

private def box12112_22_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram494_left.bind (run row12112Orientation.signs 10 0xb1a5a194b56391825182b3726532b13281322130))).map Grid.toRows)
private def box12112_22_gram495_run0 : Option (Grid 12) := box12112_22_gram495_run0Rows.map Grid.ofRows
private theorem box12112_22_gram495_run0_eq : (box12112_22_gram494_left.bind (run row12112Orientation.signs 10 0xb1a5a194b56391825182b3726532b13281322130)) = box12112_22_gram495_run0 := by decide +kernel

private theorem box12112_22_gram495_run : box12112_22_gram494_left.bind (run row12112Orientation.signs 10 0xb1a5a194b56391825182b3726532b13281322130) = box12112_22_gram495_run0 :=
  box12112_22_gram495_run0_eq

def box12112_22_gram495 : Tree 12 := .close 10 0xb1a5a194b56391825182b3726532b13281322130
private theorem box12112_22_gram495_checked : box12112_22_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram494_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram495_run (by decide +kernel)

private def box12112_22_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram494_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_22_gram496_run0 : Option (Grid 12) := box12112_22_gram496_run0Rows.map Grid.ofRows
private theorem box12112_22_gram496_run0_eq : (box12112_22_gram494_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_22_gram496_run0 := by decide +kernel

private theorem box12112_22_gram496_run : box12112_22_gram494_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_22_gram496_run0 :=
  box12112_22_gram496_run0_eq

def box12112_22_gram496 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_22_gram496_checked : box12112_22_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram494_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram496_run (by decide +kernel)

def box12112_22_gram494 : Tree 12 := .split 8 0xb263b372b263b3727283b26372635382 2 3 (65535293236874) box12112_22_gram495 box12112_22_gram496
private theorem box12112_22_gram494_checked : box12112_22_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram494_run box12112_22_gram494_left_eq box12112_22_gram494_right_eq box12112_22_gram495_checked box12112_22_gram496_checked

private def box12112_22_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram493_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_22_gram497_run0 : Option (Grid 12) := box12112_22_gram497_run0Rows.map Grid.ofRows
private theorem box12112_22_gram497_run0_eq : (box12112_22_gram493_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_22_gram497_run0 := by decide +kernel

private theorem box12112_22_gram497_run : box12112_22_gram493_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_22_gram497_run0 :=
  box12112_22_gram497_run0_eq

def box12112_22_gram497 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_22_gram497_checked : box12112_22_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram493_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram497_run (by decide +kernel)

def box12112_22_gram493 : Tree 12 := .split 3 0x7683b1626132 2 8 (-105357406632723) box12112_22_gram494 box12112_22_gram497
private theorem box12112_22_gram493_checked : box12112_22_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram487_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram493_run box12112_22_gram493_left_eq box12112_22_gram493_right_eq box12112_22_gram494_checked box12112_22_gram497_checked

def box12112_22_gram487 : Tree 12 := .split 5 0x86528152653251322130 3 6 (6571999275863) box12112_22_gram488 box12112_22_gram493
private theorem box12112_22_gram487_checked : box12112_22_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram486_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram487_run box12112_22_gram487_left_eq box12112_22_gram487_right_eq box12112_22_gram488_checked box12112_22_gram493_checked

private def box12112_22_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram486_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_22_gram498_run0 : Option (Grid 12) := box12112_22_gram498_run0Rows.map Grid.ofRows
private theorem box12112_22_gram498_run0_eq : (box12112_22_gram486_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_22_gram498_run0 := by decide +kernel

private theorem box12112_22_gram498_run : box12112_22_gram486_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_22_gram498_run0 :=
  box12112_22_gram498_run0_eq

private def box12112_22_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram498_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram498_left : Option (Grid 12) := box12112_22_gram498_leftRows.map Grid.ofRows
private theorem box12112_22_gram498_left_eq : splitChild? row12112Orientation.signs box12112_22_gram498_run0 0 0 3 6 (6571999275863) false = box12112_22_gram498_left := by decide +kernel

private def box12112_22_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram498_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram498_right : Option (Grid 12) := box12112_22_gram498_rightRows.map Grid.ofRows
private theorem box12112_22_gram498_right_eq : splitChild? row12112Orientation.signs box12112_22_gram498_run0 0 0 3 6 (6571999275863) true = box12112_22_gram498_right := by decide +kernel

private def box12112_22_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram498_left.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_22_gram499_run0 : Option (Grid 12) := box12112_22_gram499_run0Rows.map Grid.ofRows
private theorem box12112_22_gram499_run0_eq : (box12112_22_gram498_left.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_22_gram499_run0 := by decide +kernel

private theorem box12112_22_gram499_run : box12112_22_gram498_left.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_22_gram499_run0 :=
  box12112_22_gram499_run0_eq

private def box12112_22_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram499_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram499_left : Option (Grid 12) := box12112_22_gram499_leftRows.map Grid.ofRows
private theorem box12112_22_gram499_left_eq : splitChild? row12112Orientation.signs box12112_22_gram499_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram499_left := by decide +kernel

private def box12112_22_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram499_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram499_right : Option (Grid 12) := box12112_22_gram499_rightRows.map Grid.ofRows
private theorem box12112_22_gram499_right_eq : splitChild? row12112Orientation.signs box12112_22_gram499_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram499_right := by decide +kernel

private def box12112_22_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram499_left.bind (run row12112Orientation.signs 9 0x907172857063752176837283918386328132))).map Grid.toRows)
private def box12112_22_gram500_run0 : Option (Grid 12) := box12112_22_gram500_run0Rows.map Grid.ofRows
private theorem box12112_22_gram500_run0_eq : (box12112_22_gram499_left.bind (run row12112Orientation.signs 9 0x907172857063752176837283918386328132)) = box12112_22_gram500_run0 := by decide +kernel

private theorem box12112_22_gram500_run : box12112_22_gram499_left.bind (run row12112Orientation.signs 9 0x907172857063752176837283918386328132) = box12112_22_gram500_run0 :=
  box12112_22_gram500_run0_eq

private def box12112_22_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram500_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram500_left : Option (Grid 12) := box12112_22_gram500_leftRows.map Grid.ofRows
private theorem box12112_22_gram500_left_eq : splitChild? row12112Orientation.signs box12112_22_gram500_run0 0 0 2 3 (81551022369584) false = box12112_22_gram500_left := by decide +kernel

private def box12112_22_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram500_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram500_right : Option (Grid 12) := box12112_22_gram500_rightRows.map Grid.ofRows
private theorem box12112_22_gram500_right_eq : splitChild? row12112Orientation.signs box12112_22_gram500_run0 0 0 2 3 (81551022369584) true = box12112_22_gram500_right := by decide +kernel

private def box12112_22_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram500_left.bind (run row12112Orientation.signs 32 0x94818461869061988196908691839362906281328032849186909286918381638063938292719071869072839183718370639362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_22_gram501_run0 : Option (Grid 12) := box12112_22_gram501_run0Rows.map Grid.ofRows
private theorem box12112_22_gram501_run0_eq : (box12112_22_gram500_left.bind (run row12112Orientation.signs 32 0x94818461869061988196908691839362906281328032849186909286918381638063938292719071869072839183718370639362906281528632813261325132603292712130)) = box12112_22_gram501_run0 := by decide +kernel

private def box12112_22_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram501_run0.bind (run row12112Orientation.signs 3 0x948184618690))).map Grid.toRows)
private def box12112_22_gram501_run32 : Option (Grid 12) := box12112_22_gram501_run32Rows.map Grid.ofRows
private theorem box12112_22_gram501_run32_eq : (box12112_22_gram501_run0.bind (run row12112Orientation.signs 3 0x948184618690)) = box12112_22_gram501_run32 := by decide +kernel

private theorem box12112_22_gram501_run : box12112_22_gram500_left.bind (run row12112Orientation.signs 35 0x94818461869061988196908691839362906281328032849186909286918381638063938292719071869072839183718370639362906281528632813261325132603292712130) = box12112_22_gram501_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x94818461869061988196908691839362906281328032849186909286918381638063938292719071869072839183718370639362906281528632813261325132603292712130 box12112_22_gram501_run0_eq (box12112_22_gram501_run32_eq)

def box12112_22_gram501 : Tree 12 := .close 35 0x94818461869061988196908691839362906281328032849186909286918381638063938292719071869072839183718370639362906281528632813261325132603292712130
private theorem box12112_22_gram501_checked : box12112_22_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram500_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram501_run (by decide +kernel)

private def box12112_22_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram500_right.bind (run row12112Orientation.signs 10 0x9862863286908296928690628632603292712130))).map Grid.toRows)
private def box12112_22_gram502_run0 : Option (Grid 12) := box12112_22_gram502_run0Rows.map Grid.ofRows
private theorem box12112_22_gram502_run0_eq : (box12112_22_gram500_right.bind (run row12112Orientation.signs 10 0x9862863286908296928690628632603292712130)) = box12112_22_gram502_run0 := by decide +kernel

private theorem box12112_22_gram502_run : box12112_22_gram500_right.bind (run row12112Orientation.signs 10 0x9862863286908296928690628632603292712130) = box12112_22_gram502_run0 :=
  box12112_22_gram502_run0_eq

def box12112_22_gram502 : Tree 12 := .close 10 0x9862863286908296928690628632603292712130
private theorem box12112_22_gram502_checked : box12112_22_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram500_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram502_run (by decide +kernel)

def box12112_22_gram500 : Tree 12 := .split 9 0x907172857063752176837283918386328132 2 3 (81551022369584) box12112_22_gram501 box12112_22_gram502
private theorem box12112_22_gram500_checked : box12112_22_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram499_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram500_run box12112_22_gram500_left_eq box12112_22_gram500_right_eq box12112_22_gram501_checked box12112_22_gram502_checked

private def box12112_22_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram499_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b376b16576837283718372636582918286328132768386528152653251325382))).map Grid.toRows)
private def box12112_22_gram503_run0 : Option (Grid 12) := box12112_22_gram503_run0Rows.map Grid.ofRows
private theorem box12112_22_gram503_run0_eq : (box12112_22_gram499_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b376b16576837283718372636582918286328132768386528152653251325382)) = box12112_22_gram503_run0 := by decide +kernel

private theorem box12112_22_gram503_run : box12112_22_gram499_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b376b16576837283718372636582918286328132768386528152653251325382) = box12112_22_gram503_run0 :=
  box12112_22_gram503_run0_eq

private def box12112_22_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram503_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram503_left : Option (Grid 12) := box12112_22_gram503_leftRows.map Grid.ofRows
private theorem box12112_22_gram503_left_eq : splitChild? row12112Orientation.signs box12112_22_gram503_run0 0 0 2 3 (81551022369584) false = box12112_22_gram503_left := by decide +kernel

private def box12112_22_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram503_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram503_right : Option (Grid 12) := box12112_22_gram503_rightRows.map Grid.ofRows
private theorem box12112_22_gram503_right_eq : splitChild? row12112Orientation.signs box12112_22_gram503_run0 0 0 2 3 (81551022369584) true = box12112_22_gram503_right := by decide +kernel

private def box12112_22_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram503_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b263658291825182b372863281322130))).map Grid.toRows)
private def box12112_22_gram504_run0 : Option (Grid 12) := box12112_22_gram504_run0Rows.map Grid.ofRows
private theorem box12112_22_gram504_run0_eq : (box12112_22_gram503_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b263658291825182b372863281322130)) = box12112_22_gram504_run0 := by decide +kernel

private theorem box12112_22_gram504_run : box12112_22_gram503_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b263658291825182b372863281322130) = box12112_22_gram504_run0 :=
  box12112_22_gram504_run0_eq

def box12112_22_gram504 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b263658291825182b372863281322130
private theorem box12112_22_gram504_checked : box12112_22_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram503_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram504_run (by decide +kernel)

private def box12112_22_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram503_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563a9829382b372b17265327132a2b19271a251b3219286b1a5a194728391837183b563b263938253825182b372b17293628632653281327132513292712130))).map Grid.toRows)
private def box12112_22_gram505_run0 : Option (Grid 12) := box12112_22_gram505_run0Rows.map Grid.ofRows
private theorem box12112_22_gram505_run0_eq : (box12112_22_gram503_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563a9829382b372b17265327132a2b19271a251b3219286b1a5a194728391837183b563b263938253825182b372b17293628632653281327132513292712130)) = box12112_22_gram505_run0 := by decide +kernel

private def box12112_22_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram505_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949183))).map Grid.toRows)
private def box12112_22_gram505_run32 : Option (Grid 12) := box12112_22_gram505_run32Rows.map Grid.ofRows
private theorem box12112_22_gram505_run32_eq : (box12112_22_gram505_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949183)) = box12112_22_gram505_run32 := by decide +kernel

private theorem box12112_22_gram505_run : box12112_22_gram503_right.bind (run row12112Orientation.signs 35 0xb1a5a1949183b563a9829382b372b17265327132a2b19271a251b3219286b1a5a194728391837183b563b263938253825182b372b17293628632653281327132513292712130) = box12112_22_gram505_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a1949183b563a9829382b372b17265327132a2b19271a251b3219286b1a5a194728391837183b563b263938253825182b372b17293628632653281327132513292712130 box12112_22_gram505_run0_eq (box12112_22_gram505_run32_eq)

def box12112_22_gram505 : Tree 12 := .close 35 0xb1a5a1949183b563a9829382b372b17265327132a2b19271a251b3219286b1a5a194728391837183b563b263938253825182b372b17293628632653281327132513292712130
private theorem box12112_22_gram505_checked : box12112_22_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram505_run (by decide +kernel)

def box12112_22_gram503 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b376b16576837283718372636582918286328132768386528152653251325382 2 3 (81551022369584) box12112_22_gram504 box12112_22_gram505
private theorem box12112_22_gram503_checked : box12112_22_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram499_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram503_run box12112_22_gram503_left_eq box12112_22_gram503_right_eq box12112_22_gram504_checked box12112_22_gram505_checked

def box12112_22_gram499 : Tree 12 := .split 4 0x8673936290626032 2 8 (-105357406632723) box12112_22_gram500 box12112_22_gram503
private theorem box12112_22_gram499_checked : box12112_22_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram498_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram499_run box12112_22_gram499_left_eq box12112_22_gram499_right_eq box12112_22_gram500_checked box12112_22_gram503_checked

private def box12112_22_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram498_right.bind (run row12112Orientation.signs 5 0x7263b162906261326032))).map Grid.toRows)
private def box12112_22_gram506_run0 : Option (Grid 12) := box12112_22_gram506_run0Rows.map Grid.ofRows
private theorem box12112_22_gram506_run0_eq : (box12112_22_gram498_right.bind (run row12112Orientation.signs 5 0x7263b162906261326032)) = box12112_22_gram506_run0 := by decide +kernel

private theorem box12112_22_gram506_run : box12112_22_gram498_right.bind (run row12112Orientation.signs 5 0x7263b162906261326032) = box12112_22_gram506_run0 :=
  box12112_22_gram506_run0_eq

private def box12112_22_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram506_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram506_left : Option (Grid 12) := box12112_22_gram506_leftRows.map Grid.ofRows
private theorem box12112_22_gram506_left_eq : splitChild? row12112Orientation.signs box12112_22_gram506_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram506_left := by decide +kernel

private def box12112_22_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram506_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram506_right : Option (Grid 12) := box12112_22_gram506_rightRows.map Grid.ofRows
private theorem box12112_22_gram506_right_eq : splitChild? row12112Orientation.signs box12112_22_gram506_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram506_right := by decide +kernel

private def box12112_22_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram506_left.bind (run row12112Orientation.signs 13 0xb3879071b8609183b06372857063936275217683728386328132))).map Grid.toRows)
private def box12112_22_gram507_run0 : Option (Grid 12) := box12112_22_gram507_run0Rows.map Grid.ofRows
private theorem box12112_22_gram507_run0_eq : (box12112_22_gram506_left.bind (run row12112Orientation.signs 13 0xb3879071b8609183b06372857063936275217683728386328132)) = box12112_22_gram507_run0 := by decide +kernel

private theorem box12112_22_gram507_run : box12112_22_gram506_left.bind (run row12112Orientation.signs 13 0xb3879071b8609183b06372857063936275217683728386328132) = box12112_22_gram507_run0 :=
  box12112_22_gram507_run0_eq

private def box12112_22_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram507_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram507_left : Option (Grid 12) := box12112_22_gram507_leftRows.map Grid.ofRows
private theorem box12112_22_gram507_left_eq : splitChild? row12112Orientation.signs box12112_22_gram507_run0 0 0 2 3 (81551022369584) false = box12112_22_gram507_left := by decide +kernel

private def box12112_22_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram507_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram507_right : Option (Grid 12) := box12112_22_gram507_rightRows.map Grid.ofRows
private theorem box12112_22_gram507_right_eq : splitChild? row12112Orientation.signs box12112_22_gram507_run0 0 0 2 3 (81551022369584) true = box12112_22_gram507_right := by decide +kernel

private def box12112_22_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram507_left.bind (run row12112Orientation.signs 27 0xb172713272b1b1a5a194b563b263a9825182b37281329271a2518173b263b372653271325132a19472839183b2635382936292712130))).map Grid.toRows)
private def box12112_22_gram508_run0 : Option (Grid 12) := box12112_22_gram508_run0Rows.map Grid.ofRows
private theorem box12112_22_gram508_run0_eq : (box12112_22_gram507_left.bind (run row12112Orientation.signs 27 0xb172713272b1b1a5a194b563b263a9825182b37281329271a2518173b263b372653271325132a19472839183b2635382936292712130)) = box12112_22_gram508_run0 := by decide +kernel

private theorem box12112_22_gram508_run : box12112_22_gram507_left.bind (run row12112Orientation.signs 27 0xb172713272b1b1a5a194b563b263a9825182b37281329271a2518173b263b372653271325132a19472839183b2635382936292712130) = box12112_22_gram508_run0 :=
  box12112_22_gram508_run0_eq

def box12112_22_gram508 : Tree 12 := .close 27 0xb172713272b1b1a5a194b563b263a9825182b37281329271a2518173b263b372653271325132a19472839183b2635382936292712130
private theorem box12112_22_gram508_checked : box12112_22_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram507_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram508_run (by decide +kernel)

private def box12112_22_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram507_right.bind (run row12112Orientation.signs 16 0x8196918381638692936292719286918386909062865286328132613260322130))).map Grid.toRows)
private def box12112_22_gram509_run0 : Option (Grid 12) := box12112_22_gram509_run0Rows.map Grid.ofRows
private theorem box12112_22_gram509_run0_eq : (box12112_22_gram507_right.bind (run row12112Orientation.signs 16 0x8196918381638692936292719286918386909062865286328132613260322130)) = box12112_22_gram509_run0 := by decide +kernel

private theorem box12112_22_gram509_run : box12112_22_gram507_right.bind (run row12112Orientation.signs 16 0x8196918381638692936292719286918386909062865286328132613260322130) = box12112_22_gram509_run0 :=
  box12112_22_gram509_run0_eq

def box12112_22_gram509 : Tree 12 := .close 16 0x8196918381638692936292719286918386909062865286328132613260322130
private theorem box12112_22_gram509_checked : box12112_22_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram507_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram509_run (by decide +kernel)

def box12112_22_gram507 : Tree 12 := .split 13 0xb3879071b8609183b06372857063936275217683728386328132 2 3 (81551022369584) box12112_22_gram508 box12112_22_gram509
private theorem box12112_22_gram507_checked : box12112_22_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram507_run box12112_22_gram507_left_eq box12112_22_gram507_right_eq box12112_22_gram508_checked box12112_22_gram509_checked

private def box12112_22_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram506_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2637283718372638132768386528152653251325382))).map Grid.toRows)
private def box12112_22_gram510_run0 : Option (Grid 12) := box12112_22_gram510_run0Rows.map Grid.ofRows
private theorem box12112_22_gram510_run0_eq : (box12112_22_gram506_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2637283718372638132768386528152653251325382)) = box12112_22_gram510_run0 := by decide +kernel

private theorem box12112_22_gram510_run : box12112_22_gram506_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2637283718372638132768386528152653251325382) = box12112_22_gram510_run0 :=
  box12112_22_gram510_run0_eq

private def box12112_22_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram510_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram510_left : Option (Grid 12) := box12112_22_gram510_leftRows.map Grid.ofRows
private theorem box12112_22_gram510_left_eq : splitChild? row12112Orientation.signs box12112_22_gram510_run0 0 0 2 3 (81551022369584) false = box12112_22_gram510_left := by decide +kernel

private def box12112_22_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram510_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram510_right : Option (Grid 12) := box12112_22_gram510_rightRows.map Grid.ofRows
private theorem box12112_22_gram510_right_eq : splitChild? row12112Orientation.signs box12112_22_gram510_run0 0 0 2 3 (81551022369584) true = box12112_22_gram510_right := by decide +kernel

private def box12112_22_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram510_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_22_gram511_run0 : Option (Grid 12) := box12112_22_gram511_run0Rows.map Grid.ofRows
private theorem box12112_22_gram511_run0_eq : (box12112_22_gram510_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132)) = box12112_22_gram511_run0 := by decide +kernel

private theorem box12112_22_gram511_run : box12112_22_gram510_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132) = box12112_22_gram511_run0 :=
  box12112_22_gram511_run0_eq

def box12112_22_gram511 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132
private theorem box12112_22_gram511_checked : box12112_22_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram510_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram511_run (by decide +kernel)

private def box12112_22_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram510_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b26365825182b3729362863265328132513292712130))).map Grid.toRows)
private def box12112_22_gram512_run0 : Option (Grid 12) := box12112_22_gram512_run0Rows.map Grid.ofRows
private theorem box12112_22_gram512_run0_eq : (box12112_22_gram510_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b26365825182b3729362863265328132513292712130)) = box12112_22_gram512_run0 := by decide +kernel

private theorem box12112_22_gram512_run : box12112_22_gram510_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194728391837183b563b26365825182b3729362863265328132513292712130) = box12112_22_gram512_run0 :=
  box12112_22_gram512_run0_eq

def box12112_22_gram512 : Tree 12 := .close 18 0x21b7b1a5a194728391837183b563b26365825182b3729362863265328132513292712130
private theorem box12112_22_gram512_checked : box12112_22_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram510_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram512_run (by decide +kernel)

def box12112_22_gram510 : Tree 12 := .split 17 0xb263b372b263b372b263b372b2637283718372638132768386528152653251325382 2 3 (81551022369584) box12112_22_gram511 box12112_22_gram512
private theorem box12112_22_gram510_checked : box12112_22_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram506_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram510_run box12112_22_gram510_left_eq box12112_22_gram510_right_eq box12112_22_gram511_checked box12112_22_gram512_checked

def box12112_22_gram506 : Tree 12 := .split 5 0x7263b162906261326032 2 8 (-105357406632723) box12112_22_gram507 box12112_22_gram510
private theorem box12112_22_gram506_checked : box12112_22_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram498_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram506_run box12112_22_gram506_left_eq box12112_22_gram506_right_eq box12112_22_gram507_checked box12112_22_gram510_checked

def box12112_22_gram498 : Tree 12 := .split 4 0x9271728351322130 3 6 (6571999275863) box12112_22_gram499 box12112_22_gram506
private theorem box12112_22_gram498_checked : box12112_22_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram486_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram498_run box12112_22_gram498_left_eq box12112_22_gram498_right_eq box12112_22_gram499_checked box12112_22_gram506_checked

def box12112_22_gram486 : Tree 12 := .split 0 0x0 2 3 (73543157803229) box12112_22_gram487 box12112_22_gram498
private theorem box12112_22_gram486_checked : box12112_22_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram485_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram486_run box12112_22_gram486_left_eq box12112_22_gram486_right_eq box12112_22_gram487_checked box12112_22_gram498_checked

private def box12112_22_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram485_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_22_gram513_run0 : Option (Grid 12) := box12112_22_gram513_run0Rows.map Grid.ofRows
private theorem box12112_22_gram513_run0_eq : (box12112_22_gram485_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_22_gram513_run0 := by decide +kernel

private theorem box12112_22_gram513_run : box12112_22_gram485_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_22_gram513_run0 :=
  box12112_22_gram513_run0_eq

private def box12112_22_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram513_run0 0 0 2 3 (73543157803229) false).map Grid.toRows)
private def box12112_22_gram513_left : Option (Grid 12) := box12112_22_gram513_leftRows.map Grid.ofRows
private theorem box12112_22_gram513_left_eq : splitChild? row12112Orientation.signs box12112_22_gram513_run0 0 0 2 3 (73543157803229) false = box12112_22_gram513_left := by decide +kernel

private def box12112_22_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram513_run0 0 0 2 3 (73543157803229) true).map Grid.toRows)
private def box12112_22_gram513_right : Option (Grid 12) := box12112_22_gram513_rightRows.map Grid.ofRows
private theorem box12112_22_gram513_right_eq : splitChild? row12112Orientation.signs box12112_22_gram513_run0 0 0 2 3 (73543157803229) true = box12112_22_gram513_right := by decide +kernel

private def box12112_22_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram513_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130))).map Grid.toRows)
private def box12112_22_gram514_run0 : Option (Grid 12) := box12112_22_gram514_run0Rows.map Grid.ofRows
private theorem box12112_22_gram514_run0_eq : (box12112_22_gram513_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130)) = box12112_22_gram514_run0 := by decide +kernel

private theorem box12112_22_gram514_run : box12112_22_gram513_left.bind (run row12112Orientation.signs 15 0x432143984285936284618632927142107283726386526532813261322130) = box12112_22_gram514_run0 :=
  box12112_22_gram514_run0_eq

def box12112_22_gram514 : Tree 12 := .close 15 0x432143984285936284618632927142107283726386526532813261322130
private theorem box12112_22_gram514_checked : box12112_22_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram513_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram514_run (by decide +kernel)

private def box12112_22_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram513_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b263b372763242107283b26372632130))).map Grid.toRows)
private def box12112_22_gram515_run0 : Option (Grid 12) := box12112_22_gram515_run0Rows.map Grid.ofRows
private theorem box12112_22_gram515_run0_eq : (box12112_22_gram513_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b263b372763242107283b26372632130)) = box12112_22_gram515_run0 := by decide +kernel

private theorem box12112_22_gram515_run : box12112_22_gram513_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b263b372763242107283b26372632130) = box12112_22_gram515_run0 :=
  box12112_22_gram515_run0_eq

private def box12112_22_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram515_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram515_left : Option (Grid 12) := box12112_22_gram515_leftRows.map Grid.ofRows
private theorem box12112_22_gram515_left_eq : splitChild? row12112Orientation.signs box12112_22_gram515_run0 0 0 3 6 (6571999275863) false = box12112_22_gram515_left := by decide +kernel

private def box12112_22_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram515_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram515_right : Option (Grid 12) := box12112_22_gram515_rightRows.map Grid.ofRows
private theorem box12112_22_gram515_right_eq : splitChild? row12112Orientation.signs box12112_22_gram515_run0 0 0 3 6 (6571999275863) true = box12112_22_gram515_right := by decide +kernel

private def box12112_22_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram515_left.bind (run row12112Orientation.signs 2 0xb3726132))).map Grid.toRows)
private def box12112_22_gram516_run0 : Option (Grid 12) := box12112_22_gram516_run0Rows.map Grid.ofRows
private theorem box12112_22_gram516_run0_eq : (box12112_22_gram515_left.bind (run row12112Orientation.signs 2 0xb3726132)) = box12112_22_gram516_run0 := by decide +kernel

private theorem box12112_22_gram516_run : box12112_22_gram515_left.bind (run row12112Orientation.signs 2 0xb3726132) = box12112_22_gram516_run0 :=
  box12112_22_gram516_run0_eq

private def box12112_22_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram516_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram516_left : Option (Grid 12) := box12112_22_gram516_leftRows.map Grid.ofRows
private theorem box12112_22_gram516_left_eq : splitChild? row12112Orientation.signs box12112_22_gram516_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram516_left := by decide +kernel

private def box12112_22_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram516_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram516_right : Option (Grid 12) := box12112_22_gram516_rightRows.map Grid.ofRows
private theorem box12112_22_gram516_right_eq : splitChild? row12112Orientation.signs box12112_22_gram516_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram516_right := by decide +kernel

private def box12112_22_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram516_left.bind (run row12112Orientation.signs 32 0xb387a285b873b863b387a8b5b873b863b563b387b873b863b387b873b863b387b873b863b387b873b863b387b873b387b863b387b873b8636582538251828132))).map Grid.toRows)
private def box12112_22_gram517_run0 : Option (Grid 12) := box12112_22_gram517_run0Rows.map Grid.ofRows
private theorem box12112_22_gram517_run0_eq : (box12112_22_gram516_left.bind (run row12112Orientation.signs 32 0xb387a285b873b863b387a8b5b873b863b563b387b873b863b387b873b863b387b873b863b387b873b863b387b873b387b863b387b873b8636582538251828132)) = box12112_22_gram517_run0 := by decide +kernel

private theorem box12112_22_gram517_run : box12112_22_gram516_left.bind (run row12112Orientation.signs 32 0xb387a285b873b863b387a8b5b873b863b563b387b873b863b387b873b863b387b873b863b387b873b863b387b873b387b863b387b873b8636582538251828132) = box12112_22_gram517_run0 :=
  box12112_22_gram517_run0_eq

private def box12112_22_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram517_run0 0 0 2 3 (81551022369584) false).map Grid.toRows)
private def box12112_22_gram517_left : Option (Grid 12) := box12112_22_gram517_leftRows.map Grid.ofRows
private theorem box12112_22_gram517_left_eq : splitChild? row12112Orientation.signs box12112_22_gram517_run0 0 0 2 3 (81551022369584) false = box12112_22_gram517_left := by decide +kernel

private def box12112_22_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram517_run0 0 0 2 3 (81551022369584) true).map Grid.toRows)
private def box12112_22_gram517_right : Option (Grid 12) := box12112_22_gram517_rightRows.map Grid.ofRows
private theorem box12112_22_gram517_right_eq : splitChild? row12112Orientation.signs box12112_22_gram517_run0 0 0 2 3 (81551022369584) true = box12112_22_gram517_right := by decide +kernel

private def box12112_22_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram517_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263658291825182a1528632813251322130))).map Grid.toRows)
private def box12112_22_gram518_run0 : Option (Grid 12) := box12112_22_gram518_run0Rows.map Grid.ofRows
private theorem box12112_22_gram518_run0_eq : (box12112_22_gram517_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263658291825182a1528632813251322130)) = box12112_22_gram518_run0 := by decide +kernel

private theorem box12112_22_gram518_run : box12112_22_gram517_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263658291825182a1528632813251322130) = box12112_22_gram518_run0 :=
  box12112_22_gram518_run0_eq

def box12112_22_gram518 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b263658291825182a1528632813251322130
private theorem box12112_22_gram518_checked : box12112_22_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram517_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram518_run (by decide +kernel)

private def box12112_22_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram517_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182a15286326532813251322130))).map Grid.toRows)
private def box12112_22_gram519_run0 : Option (Grid 12) := box12112_22_gram519_run0Rows.map Grid.ofRows
private theorem box12112_22_gram519_run0_eq : (box12112_22_gram517_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182a15286326532813251322130)) = box12112_22_gram519_run0 := by decide +kernel

private theorem box12112_22_gram519_run : box12112_22_gram517_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b2636582538291825182a15286326532813251322130) = box12112_22_gram519_run0 :=
  box12112_22_gram519_run0_eq

def box12112_22_gram519 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b2636582538291825182a15286326532813251322130
private theorem box12112_22_gram519_checked : box12112_22_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram517_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram519_run (by decide +kernel)

def box12112_22_gram517 : Tree 12 := .split 32 0xb387a285b873b863b387a8b5b873b863b563b387b873b863b387b873b863b387b873b863b387b873b863b387b873b387b863b387b873b8636582538251828132 2 3 (81551022369584) box12112_22_gram518 box12112_22_gram519
private theorem box12112_22_gram517_checked : box12112_22_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram516_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram517_run box12112_22_gram517_left_eq box12112_22_gram517_right_eq box12112_22_gram518_checked box12112_22_gram519_checked

private def box12112_22_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram516_right.bind (run row12112Orientation.signs 15 0x619491846453548291824251842154969586538642856582518286328132))).map Grid.toRows)
private def box12112_22_gram520_run0 : Option (Grid 12) := box12112_22_gram520_run0Rows.map Grid.ofRows
private theorem box12112_22_gram520_run0_eq : (box12112_22_gram516_right.bind (run row12112Orientation.signs 15 0x619491846453548291824251842154969586538642856582518286328132)) = box12112_22_gram520_run0 := by decide +kernel

private theorem box12112_22_gram520_run : box12112_22_gram516_right.bind (run row12112Orientation.signs 15 0x619491846453548291824251842154969586538642856582518286328132) = box12112_22_gram520_run0 :=
  box12112_22_gram520_run0_eq

def box12112_22_gram520 : Tree 12 := .close 15 0x619491846453548291824251842154969586538642856582518286328132
private theorem box12112_22_gram520_checked : box12112_22_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram516_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram520_run (by decide +kernel)

def box12112_22_gram516 : Tree 12 := .split 2 0xb3726132 2 8 (-82539853424831) box12112_22_gram517 box12112_22_gram520
private theorem box12112_22_gram516_checked : box12112_22_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram516_run box12112_22_gram516_left_eq box12112_22_gram516_right_eq box12112_22_gram517_checked box12112_22_gram520_checked

private def box12112_22_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram515_right.bind (run row12112Orientation.signs 32 0xb387b873b8637263653271325132b38776b3b8737263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132))).map Grid.toRows)
private def box12112_22_gram521_run0 : Option (Grid 12) := box12112_22_gram521_run0Rows.map Grid.ofRows
private theorem box12112_22_gram521_run0_eq : (box12112_22_gram515_right.bind (run row12112Orientation.signs 32 0xb387b873b8637263653271325132b38776b3b8737263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132)) = box12112_22_gram521_run0 := by decide +kernel

private def box12112_22_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram521_run0.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_22_gram521_run32 : Option (Grid 12) := box12112_22_gram521_run32Rows.map Grid.ofRows
private theorem box12112_22_gram521_run32_eq : (box12112_22_gram521_run0.bind (run row12112Orientation.signs 1 0xb387)) = box12112_22_gram521_run32 := by decide +kernel

private theorem box12112_22_gram521_run : box12112_22_gram515_right.bind (run row12112Orientation.signs 33 0xb387b873b8637263653271325132b38776b3b8737263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132) = box12112_22_gram521_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb387b873b8637263653271325132b38776b3b8737263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132 box12112_22_gram521_run0_eq (box12112_22_gram521_run32_eq)

private def box12112_22_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram521_run32 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram521_left : Option (Grid 12) := box12112_22_gram521_leftRows.map Grid.ofRows
private theorem box12112_22_gram521_left_eq : splitChild? row12112Orientation.signs box12112_22_gram521_run32 0 0 2 8 (-82539853424831) false = box12112_22_gram521_left := by decide +kernel

private def box12112_22_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram521_run32 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram521_right : Option (Grid 12) := box12112_22_gram521_rightRows.map Grid.ofRows
private theorem box12112_22_gram521_right_eq : splitChild? row12112Orientation.signs box12112_22_gram521_run32 0 0 2 8 (-82539853424831) true = box12112_22_gram521_right := by decide +kernel

private def box12112_22_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram521_left.bind (run row12112Orientation.signs 23 0x6432428184618641843143216480431042104081403143b24251b3875496b873b863b26395826582518281329271))).map Grid.toRows)
private def box12112_22_gram522_run0 : Option (Grid 12) := box12112_22_gram522_run0Rows.map Grid.ofRows
private theorem box12112_22_gram522_run0_eq : (box12112_22_gram521_left.bind (run row12112Orientation.signs 23 0x6432428184618641843143216480431042104081403143b24251b3875496b873b863b26395826582518281329271)) = box12112_22_gram522_run0 := by decide +kernel

private theorem box12112_22_gram522_run : box12112_22_gram521_left.bind (run row12112Orientation.signs 23 0x6432428184618641843143216480431042104081403143b24251b3875496b873b863b26395826582518281329271) = box12112_22_gram522_run0 :=
  box12112_22_gram522_run0_eq

def box12112_22_gram522 : Tree 12 := .close 23 0x6432428184618641843143216480431042104081403143b24251b3875496b873b863b26395826582518281329271
private theorem box12112_22_gram522_checked : box12112_22_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram522_run (by decide +kernel)

private def box12112_22_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram521_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132))).map Grid.toRows)
private def box12112_22_gram523_run0 : Option (Grid 12) := box12112_22_gram523_run0Rows.map Grid.ofRows
private theorem box12112_22_gram523_run0_eq : (box12112_22_gram521_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132)) = box12112_22_gram523_run0 := by decide +kernel

private theorem box12112_22_gram523_run : box12112_22_gram521_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132) = box12112_22_gram523_run0 :=
  box12112_22_gram523_run0_eq

def box12112_22_gram523 : Tree 12 := .close 12 0x814242814251842154969586428584656582518286328132
private theorem box12112_22_gram523_checked : box12112_22_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram523_run (by decide +kernel)

def box12112_22_gram521 : Tree 12 := .split 33 0xb387b873b8637263653271325132b38776b3b8737263b387b873b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326132 2 8 (-82539853424831) box12112_22_gram522 box12112_22_gram523
private theorem box12112_22_gram521_checked : box12112_22_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram521_run box12112_22_gram521_left_eq box12112_22_gram521_right_eq box12112_22_gram522_checked box12112_22_gram523_checked

def box12112_22_gram515 : Tree 12 := .split 12 0xb263b37286328673b263b372763242107283b26372632130 3 6 (6571999275863) box12112_22_gram516 box12112_22_gram521
private theorem box12112_22_gram515_checked : box12112_22_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram513_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram515_run box12112_22_gram515_left_eq box12112_22_gram515_right_eq box12112_22_gram516_checked box12112_22_gram521_checked

def box12112_22_gram513 : Tree 12 := .split 1 0x4285 2 3 (73543157803229) box12112_22_gram514 box12112_22_gram515
private theorem box12112_22_gram513_checked : box12112_22_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram485_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram513_run box12112_22_gram513_left_eq box12112_22_gram513_right_eq box12112_22_gram514_checked box12112_22_gram515_checked

def box12112_22_gram485 : Tree 12 := .split 3 0x512050636532 2 8 (-93948630028777) box12112_22_gram486 box12112_22_gram513
theorem box12112_22_gram485_checked : box12112_22_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram443_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram485_run box12112_22_gram485_left_eq box12112_22_gram485_right_eq box12112_22_gram486_checked box12112_22_gram513_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
