module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15.Bounds

/-! # Gram checks for row 30373 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_15_gram22_run : box30373_15_gram21_left.bind (run row30373Orientation.signs 0 0x0) = box30373_15_gram21_left :=
  run_from_zero row30373Orientation.signs 0 box30373_15_gram21_left

private def box30373_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram21_left 0 0 0 5 (66159452896526) false).map Grid.toRows)
private def box30373_15_gram22_left : Option (Grid 12) := box30373_15_gram22_leftRows.map Grid.ofRows
private theorem box30373_15_gram22_left_eq : splitChild? row30373Orientation.signs box30373_15_gram21_left 0 0 0 5 (66159452896526) false = box30373_15_gram22_left := by decide +kernel

private def box30373_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram21_left 0 0 0 5 (66159452896526) true).map Grid.toRows)
private def box30373_15_gram22_right : Option (Grid 12) := box30373_15_gram22_rightRows.map Grid.ofRows
private theorem box30373_15_gram22_right_eq : splitChild? row30373Orientation.signs box30373_15_gram21_left 0 0 0 5 (66159452896526) true = box30373_15_gram22_right := by decide +kernel

private def box30373_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram22_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_15_gram23_run0 : Option (Grid 12) := box30373_15_gram23_run0Rows.map Grid.ofRows
private theorem box30373_15_gram23_run0_eq : (box30373_15_gram22_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_15_gram23_run0 := by decide +kernel

private theorem box30373_15_gram23_run : box30373_15_gram22_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_15_gram23_run0 :=
  box30373_15_gram23_run0_eq

def box30373_15_gram23 : Tree 12 := .close 1 0x2150
private theorem box30373_15_gram23_checked : box30373_15_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram23_run (by decide +kernel)

private def box30373_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram22_right.bind (run row30373Orientation.signs 9 0x718082108073705370859853805321509530))).map Grid.toRows)
private def box30373_15_gram24_run0 : Option (Grid 12) := box30373_15_gram24_run0Rows.map Grid.ofRows
private theorem box30373_15_gram24_run0_eq : (box30373_15_gram22_right.bind (run row30373Orientation.signs 9 0x718082108073705370859853805321509530)) = box30373_15_gram24_run0 := by decide +kernel

private theorem box30373_15_gram24_run : box30373_15_gram22_right.bind (run row30373Orientation.signs 9 0x718082108073705370859853805321509530) = box30373_15_gram24_run0 :=
  box30373_15_gram24_run0_eq

private def box30373_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram24_run0 0 0 0 9 (150382560895137) false).map Grid.toRows)
private def box30373_15_gram24_left : Option (Grid 12) := box30373_15_gram24_leftRows.map Grid.ofRows
private theorem box30373_15_gram24_left_eq : splitChild? row30373Orientation.signs box30373_15_gram24_run0 0 0 0 9 (150382560895137) false = box30373_15_gram24_left := by decide +kernel

private def box30373_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram24_run0 0 0 0 9 (150382560895137) true).map Grid.toRows)
private def box30373_15_gram24_right : Option (Grid 12) := box30373_15_gram24_rightRows.map Grid.ofRows
private theorem box30373_15_gram24_right_eq : splitChild? row30373Orientation.signs box30373_15_gram24_run0 0 0 0 9 (150382560895137) true = box30373_15_gram24_right := by decide +kernel

private def box30373_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram24_left.bind (run row30373Orientation.signs 2 0x91809870))).map Grid.toRows)
private def box30373_15_gram25_run0 : Option (Grid 12) := box30373_15_gram25_run0Rows.map Grid.ofRows
private theorem box30373_15_gram25_run0_eq : (box30373_15_gram24_left.bind (run row30373Orientation.signs 2 0x91809870)) = box30373_15_gram25_run0 := by decide +kernel

private theorem box30373_15_gram25_run : box30373_15_gram24_left.bind (run row30373Orientation.signs 2 0x91809870) = box30373_15_gram25_run0 :=
  box30373_15_gram25_run0_eq

private def box30373_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram25_run0 0 0 0 5 (84300993367988) false).map Grid.toRows)
private def box30373_15_gram25_left : Option (Grid 12) := box30373_15_gram25_leftRows.map Grid.ofRows
private theorem box30373_15_gram25_left_eq : splitChild? row30373Orientation.signs box30373_15_gram25_run0 0 0 0 5 (84300993367988) false = box30373_15_gram25_left := by decide +kernel

private def box30373_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram25_run0 0 0 0 5 (84300993367988) true).map Grid.toRows)
private def box30373_15_gram25_right : Option (Grid 12) := box30373_15_gram25_rightRows.map Grid.ofRows
private theorem box30373_15_gram25_right_eq : splitChild? row30373Orientation.signs box30373_15_gram25_run0 0 0 0 5 (84300993367988) true = box30373_15_gram25_right := by decide +kernel

private def box30373_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram25_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530))).map Grid.toRows)
private def box30373_15_gram26_run0 : Option (Grid 12) := box30373_15_gram26_run0Rows.map Grid.ofRows
private theorem box30373_15_gram26_run0_eq : (box30373_15_gram25_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530)) = box30373_15_gram26_run0 := by decide +kernel

private theorem box30373_15_gram26_run : box30373_15_gram25_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530) = box30373_15_gram26_run0 :=
  box30373_15_gram26_run0_eq

def box30373_15_gram26 : Tree 12 := .close 10 0x3120321032753150723070533190915021509530
private theorem box30373_15_gram26_checked : box30373_15_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram26_run (by decide +kernel)

private def box30373_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram25_right.bind (run row30373Orientation.signs 17 0xa07295329230728582533250b1973285847580537053405154903190825091509530))).map Grid.toRows)
private def box30373_15_gram27_run0 : Option (Grid 12) := box30373_15_gram27_run0Rows.map Grid.ofRows
private theorem box30373_15_gram27_run0_eq : (box30373_15_gram25_right.bind (run row30373Orientation.signs 17 0xa07295329230728582533250b1973285847580537053405154903190825091509530)) = box30373_15_gram27_run0 := by decide +kernel

private theorem box30373_15_gram27_run : box30373_15_gram25_right.bind (run row30373Orientation.signs 17 0xa07295329230728582533250b1973285847580537053405154903190825091509530) = box30373_15_gram27_run0 :=
  box30373_15_gram27_run0_eq

private def box30373_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram27_run0 0 0 0 9 (140496511436087) false).map Grid.toRows)
private def box30373_15_gram27_left : Option (Grid 12) := box30373_15_gram27_leftRows.map Grid.ofRows
private theorem box30373_15_gram27_left_eq : splitChild? row30373Orientation.signs box30373_15_gram27_run0 0 0 0 9 (140496511436087) false = box30373_15_gram27_left := by decide +kernel

private def box30373_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram27_run0 0 0 0 9 (140496511436087) true).map Grid.toRows)
private def box30373_15_gram27_right : Option (Grid 12) := box30373_15_gram27_rightRows.map Grid.ofRows
private theorem box30373_15_gram27_right_eq : splitChild? row30373Orientation.signs box30373_15_gram27_run0 0 0 0 9 (140496511436087) true = box30373_15_gram27_right := by decide +kernel

private def box30373_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram27_left.bind (run row30373Orientation.signs 6 0x849074909853405154904390))).map Grid.toRows)
private def box30373_15_gram28_run0 : Option (Grid 12) := box30373_15_gram28_run0Rows.map Grid.ofRows
private theorem box30373_15_gram28_run0_eq : (box30373_15_gram27_left.bind (run row30373Orientation.signs 6 0x849074909853405154904390)) = box30373_15_gram28_run0 := by decide +kernel

private theorem box30373_15_gram28_run : box30373_15_gram27_left.bind (run row30373Orientation.signs 6 0x849074909853405154904390) = box30373_15_gram28_run0 :=
  box30373_15_gram28_run0_eq

private def box30373_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram28_run0 0 0 0 5 (93371763603719) false).map Grid.toRows)
private def box30373_15_gram28_left : Option (Grid 12) := box30373_15_gram28_leftRows.map Grid.ofRows
private theorem box30373_15_gram28_left_eq : splitChild? row30373Orientation.signs box30373_15_gram28_run0 0 0 0 5 (93371763603719) false = box30373_15_gram28_left := by decide +kernel

private def box30373_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram28_run0 0 0 0 5 (93371763603719) true).map Grid.toRows)
private def box30373_15_gram28_right : Option (Grid 12) := box30373_15_gram28_rightRows.map Grid.ofRows
private theorem box30373_15_gram28_right_eq : splitChild? row30373Orientation.signs box30373_15_gram28_run0 0 0 0 5 (93371763603719) true = box30373_15_gram28_right := by decide +kernel

private def box30373_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram28_left.bind (run row30373Orientation.signs 32 0xb27676a2a271b297a2b6a194a972ba62a942ba71b780b097a2b6a194a972ba71b780b180a970b297b097a2b6a184a0849783985395328490ba80b78071808150923091307130b297b0977285a084978398539253825380537053a08140514231549032508150315021509530))).map Grid.toRows)
private def box30373_15_gram29_run0 : Option (Grid 12) := box30373_15_gram29_run0Rows.map Grid.ofRows
private theorem box30373_15_gram29_run0_eq : (box30373_15_gram28_left.bind (run row30373Orientation.signs 32 0xb27676a2a271b297a2b6a194a972ba62a942ba71b780b097a2b6a194a972ba71b780b180a970b297b097a2b6a184a0849783985395328490ba80b78071808150923091307130b297b0977285a084978398539253825380537053a08140514231549032508150315021509530)) = box30373_15_gram29_run0 := by decide +kernel

private def box30373_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram29_run0.bind (run row30373Orientation.signs 22 0xb27676a2a271b297a2b6a194a972ba62a942ba71b780b097a2b6a194a972ba71b780b180a970b297b097a2b6))).map Grid.toRows)
private def box30373_15_gram29_run32 : Option (Grid 12) := box30373_15_gram29_run32Rows.map Grid.ofRows
private theorem box30373_15_gram29_run32_eq : (box30373_15_gram29_run0.bind (run row30373Orientation.signs 22 0xb27676a2a271b297a2b6a194a972ba62a942ba71b780b097a2b6a194a972ba71b780b180a970b297b097a2b6)) = box30373_15_gram29_run32 := by decide +kernel

private theorem box30373_15_gram29_run : box30373_15_gram28_left.bind (run row30373Orientation.signs 54 0xb27676a2a271b297a2b6a194a972ba62a942ba71b780b097a2b6a194a972ba71b780b180a970b297b097a2b6a184a0849783985395328490ba80b78071808150923091307130b297b0977285a084978398539253825380537053a08140514231549032508150315021509530) = box30373_15_gram29_run32 :=
  run_from_eq row30373Orientation.signs 32 22 0xb27676a2a271b297a2b6a194a972ba62a942ba71b780b097a2b6a194a972ba71b780b180a970b297b097a2b6a184a0849783985395328490ba80b78071808150923091307130b297b0977285a084978398539253825380537053a08140514231549032508150315021509530 box30373_15_gram29_run0_eq (box30373_15_gram29_run32_eq)

def box30373_15_gram29 : Tree 12 := .close 54 0xb27676a2a271b297a2b6a194a972ba62a942ba71b780b097a2b6a194a972ba71b780b180a970b297b097a2b6a184a0849783985395328490ba80b78071808150923091307130b297b0977285a084978398539253825380537053a08140514231549032508150315021509530
private theorem box30373_15_gram29_checked : box30373_15_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram29_run (by decide +kernel)

private def box30373_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram28_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972a172ba62a942ba81a871a271b180b097a2b6a194a972a942ba71b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a1848490ba80b7807180a970927081509130b297b0977285a084978398539253825371538053705384727432a081425140514231549032508150315021509530))).map Grid.toRows)
private def box30373_15_gram30_run0 : Option (Grid 12) := box30373_15_gram30_run0Rows.map Grid.ofRows
private theorem box30373_15_gram30_run0_eq : (box30373_15_gram28_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972a172ba62a942ba81a871a271b180b097a2b6a194a972a942ba71b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a1848490ba80b7807180a970927081509130b297b0977285a084978398539253825371538053705384727432a081425140514231549032508150315021509530)) = box30373_15_gram30_run0 := by decide +kernel

private def box30373_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram30_run0.bind (run row30373Orientation.signs 31 0x21a7a2b6b2a6a194a972a172ba62a942ba81a871a271b180b097a2b6a194a972a942ba71b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6))).map Grid.toRows)
private def box30373_15_gram30_run32 : Option (Grid 12) := box30373_15_gram30_run32Rows.map Grid.ofRows
private theorem box30373_15_gram30_run32_eq : (box30373_15_gram30_run0.bind (run row30373Orientation.signs 31 0x21a7a2b6b2a6a194a972a172ba62a942ba81a871a271b180b097a2b6a194a972a942ba71b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6)) = box30373_15_gram30_run32 := by decide +kernel

private theorem box30373_15_gram30_run : box30373_15_gram28_right.bind (run row30373Orientation.signs 63 0x21a7a2b6b2a6a194a972a172ba62a942ba81a871a271b180b097a2b6a194a972a942ba71b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a1848490ba80b7807180a970927081509130b297b0977285a084978398539253825371538053705384727432a081425140514231549032508150315021509530) = box30373_15_gram30_run32 :=
  run_from_eq row30373Orientation.signs 32 31 0x21a7a2b6b2a6a194a972a172ba62a942ba81a871a271b180b097a2b6a194a972a942ba71b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a1848490ba80b7807180a970927081509130b297b0977285a084978398539253825371538053705384727432a081425140514231549032508150315021509530 box30373_15_gram30_run0_eq (box30373_15_gram30_run32_eq)

def box30373_15_gram30 : Tree 12 := .close 63 0x21a7a2b6b2a6a194a972a172ba62a942ba81a871a271b180b097a2b6a194a972a942ba71b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a1848490ba80b7807180a970927081509130b297b0977285a084978398539253825371538053705384727432a081425140514231549032508150315021509530
private theorem box30373_15_gram30_checked : box30373_15_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram30_run (by decide +kernel)

def box30373_15_gram28 : Tree 12 := .split 6 0x849074909853405154904390 0 5 (93371763603719) box30373_15_gram29 box30373_15_gram30
private theorem box30373_15_gram28_checked : box30373_15_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram28_run box30373_15_gram28_left_eq box30373_15_gram28_right_eq box30373_15_gram29_checked box30373_15_gram30_checked

private def box30373_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram27_right.bind (run row30373Orientation.signs 32 0xa2b6ba80a072b097a2b6ba80b780a072a2b6ba80a072a2b6ba80a072b097a2b6ba80b780b297b097a983a372b780b097a0814390b7808150a397b0978093978398539530))).map Grid.toRows)
private def box30373_15_gram31_run0 : Option (Grid 12) := box30373_15_gram31_run0Rows.map Grid.ofRows
private theorem box30373_15_gram31_run0_eq : (box30373_15_gram27_right.bind (run row30373Orientation.signs 32 0xa2b6ba80a072b097a2b6ba80b780a072a2b6ba80a072a2b6ba80a072b097a2b6ba80b780b297b097a983a372b780b097a0814390b7808150a397b0978093978398539530)) = box30373_15_gram31_run0 := by decide +kernel

private def box30373_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram31_run0.bind (run row30373Orientation.signs 2 0xa2b6ba80))).map Grid.toRows)
private def box30373_15_gram31_run32 : Option (Grid 12) := box30373_15_gram31_run32Rows.map Grid.ofRows
private theorem box30373_15_gram31_run32_eq : (box30373_15_gram31_run0.bind (run row30373Orientation.signs 2 0xa2b6ba80)) = box30373_15_gram31_run32 := by decide +kernel

private theorem box30373_15_gram31_run : box30373_15_gram27_right.bind (run row30373Orientation.signs 34 0xa2b6ba80a072b097a2b6ba80b780a072a2b6ba80a072a2b6ba80a072b097a2b6ba80b780b297b097a983a372b780b097a0814390b7808150a397b0978093978398539530) = box30373_15_gram31_run32 :=
  run_from_eq row30373Orientation.signs 32 2 0xa2b6ba80a072b097a2b6ba80b780a072a2b6ba80a072a2b6ba80a072b097a2b6ba80b780b297b097a983a372b780b097a0814390b7808150a397b0978093978398539530 box30373_15_gram31_run0_eq (box30373_15_gram31_run32_eq)

private def box30373_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram31_run32 0 0 0 5 (93371763603719) false).map Grid.toRows)
private def box30373_15_gram31_left : Option (Grid 12) := box30373_15_gram31_leftRows.map Grid.ofRows
private theorem box30373_15_gram31_left_eq : splitChild? row30373Orientation.signs box30373_15_gram31_run32 0 0 0 5 (93371763603719) false = box30373_15_gram31_left := by decide +kernel

private def box30373_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram31_run32 0 0 0 5 (93371763603719) true).map Grid.toRows)
private def box30373_15_gram31_right : Option (Grid 12) := box30373_15_gram31_rightRows.map Grid.ofRows
private theorem box30373_15_gram31_right_eq : splitChild? row30373Orientation.signs box30373_15_gram31_run32 0 0 0 5 (93371763603719) true = box30373_15_gram31_right := by decide +kernel

private def box30373_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram31_left.bind (run row30373Orientation.signs 32 0xb2a6ba71a271b780b180b297b097a194a972a942b78071808150b097a2b68093978398539532ba71b780b1807180815092309130b0977285a1948093a98397839853925382537053a372a942425142315490925032509150315021509530))).map Grid.toRows)
private def box30373_15_gram32_run0 : Option (Grid 12) := box30373_15_gram32_run0Rows.map Grid.ofRows
private theorem box30373_15_gram32_run0_eq : (box30373_15_gram31_left.bind (run row30373Orientation.signs 32 0xb2a6ba71a271b780b180b297b097a194a972a942b78071808150b097a2b68093978398539532ba71b780b1807180815092309130b0977285a1948093a98397839853925382537053a372a942425142315490925032509150315021509530)) = box30373_15_gram32_run0 := by decide +kernel

private def box30373_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram32_run0.bind (run row30373Orientation.signs 15 0xb2a6ba71a271b780b180b297b097a194a972a942b78071808150b097a2b6))).map Grid.toRows)
private def box30373_15_gram32_run32 : Option (Grid 12) := box30373_15_gram32_run32Rows.map Grid.ofRows
private theorem box30373_15_gram32_run32_eq : (box30373_15_gram32_run0.bind (run row30373Orientation.signs 15 0xb2a6ba71a271b780b180b297b097a194a972a942b78071808150b097a2b6)) = box30373_15_gram32_run32 := by decide +kernel

private theorem box30373_15_gram32_run : box30373_15_gram31_left.bind (run row30373Orientation.signs 47 0xb2a6ba71a271b780b180b297b097a194a972a942b78071808150b097a2b68093978398539532ba71b780b1807180815092309130b0977285a1948093a98397839853925382537053a372a942425142315490925032509150315021509530) = box30373_15_gram32_run32 :=
  run_from_eq row30373Orientation.signs 32 15 0xb2a6ba71a271b780b180b297b097a194a972a942b78071808150b097a2b68093978398539532ba71b780b1807180815092309130b0977285a1948093a98397839853925382537053a372a942425142315490925032509150315021509530 box30373_15_gram32_run0_eq (box30373_15_gram32_run32_eq)

def box30373_15_gram32 : Tree 12 := .close 47 0xb2a6ba71a271b780b180b297b097a194a972a942b78071808150b097a2b68093978398539532ba71b780b1807180815092309130b0977285a1948093a98397839853925382537053a372a942425142315490925032509150315021509530
private theorem box30373_15_gram32_checked : box30373_15_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram32_run (by decide +kernel)

private def box30373_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram31_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a243a972a372a172ba62a942a342ba71a271b780b18042a7b297b097a2b6a19474924392a972ba71b780b180718081509130b0977285a1948093978398539253825371537053a972a9424231925032509150315021509530))).map Grid.toRows)
private def box30373_15_gram33_run0 : Option (Grid 12) := box30373_15_gram33_run0Rows.map Grid.ofRows
private theorem box30373_15_gram33_run0_eq : (box30373_15_gram31_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a243a972a372a172ba62a942a342ba71a271b780b18042a7b297b097a2b6a19474924392a972ba71b780b180718081509130b0977285a1948093978398539253825371537053a972a9424231925032509150315021509530)) = box30373_15_gram33_run0 := by decide +kernel

private def box30373_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram33_run0.bind (run row30373Orientation.signs 16 0x21a7a2b6b2a6a194a243a972a372a172ba62a942a342ba71a271b780b18042a7))).map Grid.toRows)
private def box30373_15_gram33_run32 : Option (Grid 12) := box30373_15_gram33_run32Rows.map Grid.ofRows
private theorem box30373_15_gram33_run32_eq : (box30373_15_gram33_run0.bind (run row30373Orientation.signs 16 0x21a7a2b6b2a6a194a243a972a372a172ba62a942a342ba71a271b780b18042a7)) = box30373_15_gram33_run32 := by decide +kernel

private theorem box30373_15_gram33_run : box30373_15_gram31_right.bind (run row30373Orientation.signs 48 0x21a7a2b6b2a6a194a243a972a372a172ba62a942a342ba71a271b780b18042a7b297b097a2b6a19474924392a972ba71b780b180718081509130b0977285a1948093978398539253825371537053a972a9424231925032509150315021509530) = box30373_15_gram33_run32 :=
  run_from_eq row30373Orientation.signs 32 16 0x21a7a2b6b2a6a194a243a972a372a172ba62a942a342ba71a271b780b18042a7b297b097a2b6a19474924392a972ba71b780b180718081509130b0977285a1948093978398539253825371537053a972a9424231925032509150315021509530 box30373_15_gram33_run0_eq (box30373_15_gram33_run32_eq)

def box30373_15_gram33 : Tree 12 := .close 48 0x21a7a2b6b2a6a194a243a972a372a172ba62a942a342ba71a271b780b18042a7b297b097a2b6a19474924392a972ba71b780b180718081509130b0977285a1948093978398539253825371537053a972a9424231925032509150315021509530
private theorem box30373_15_gram33_checked : box30373_15_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram33_run (by decide +kernel)

def box30373_15_gram31 : Tree 12 := .split 34 0xa2b6ba80a072b097a2b6ba80b780a072a2b6ba80a072a2b6ba80a072b097a2b6ba80b780b297b097a983a372b780b097a0814390b7808150a397b0978093978398539530 0 5 (93371763603719) box30373_15_gram32 box30373_15_gram33
private theorem box30373_15_gram31_checked : box30373_15_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram31_run box30373_15_gram31_left_eq box30373_15_gram31_right_eq box30373_15_gram32_checked box30373_15_gram33_checked

def box30373_15_gram27 : Tree 12 := .split 17 0xa07295329230728582533250b1973285847580537053405154903190825091509530 0 9 (140496511436087) box30373_15_gram28 box30373_15_gram31
private theorem box30373_15_gram27_checked : box30373_15_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram27_run box30373_15_gram27_left_eq box30373_15_gram27_right_eq box30373_15_gram28_checked box30373_15_gram31_checked

def box30373_15_gram25 : Tree 12 := .split 2 0x91809870 0 5 (84300993367988) box30373_15_gram26 box30373_15_gram27
private theorem box30373_15_gram25_checked : box30373_15_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram25_run box30373_15_gram25_left_eq box30373_15_gram25_right_eq box30373_15_gram26_checked box30373_15_gram27_checked

private def box30373_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram24_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210))).map Grid.toRows)
private def box30373_15_gram34_run0 : Option (Grid 12) := box30373_15_gram34_run0Rows.map Grid.ofRows
private theorem box30373_15_gram34_run0_eq : (box30373_15_gram24_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210)) = box30373_15_gram34_run0 := by decide +kernel

private theorem box30373_15_gram34_run : box30373_15_gram24_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210) = box30373_15_gram34_run0 :=
  box30373_15_gram34_run0_eq

private def box30373_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram34_run0 0 0 0 5 (84300993367988) false).map Grid.toRows)
private def box30373_15_gram34_left : Option (Grid 12) := box30373_15_gram34_leftRows.map Grid.ofRows
private theorem box30373_15_gram34_left_eq : splitChild? row30373Orientation.signs box30373_15_gram34_run0 0 0 0 5 (84300993367988) false = box30373_15_gram34_left := by decide +kernel

private def box30373_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram34_run0 0 0 0 5 (84300993367988) true).map Grid.toRows)
private def box30373_15_gram34_right : Option (Grid 12) := box30373_15_gram34_rightRows.map Grid.ofRows
private theorem box30373_15_gram34_right_eq : splitChild? row30373Orientation.signs box30373_15_gram34_run0 0 0 0 5 (84300993367988) true = box30373_15_gram34_right := by decide +kernel

private def box30373_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram34_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530))).map Grid.toRows)
private def box30373_15_gram35_run0 : Option (Grid 12) := box30373_15_gram35_run0Rows.map Grid.ofRows
private theorem box30373_15_gram35_run0_eq : (box30373_15_gram34_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530)) = box30373_15_gram35_run0 := by decide +kernel

private theorem box30373_15_gram35_run : box30373_15_gram34_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530) = box30373_15_gram35_run0 :=
  box30373_15_gram35_run0_eq

def box30373_15_gram35 : Tree 12 := .close 10 0x3120321032753150723070533190915021509530
private theorem box30373_15_gram35_checked : box30373_15_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram35_run (by decide +kernel)

private def box30373_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram34_right.bind (run row30373Orientation.signs 10 0xa072315072858253315232503285705382502150))).map Grid.toRows)
private def box30373_15_gram36_run0 : Option (Grid 12) := box30373_15_gram36_run0Rows.map Grid.ofRows
private theorem box30373_15_gram36_run0_eq : (box30373_15_gram34_right.bind (run row30373Orientation.signs 10 0xa072315072858253315232503285705382502150)) = box30373_15_gram36_run0 := by decide +kernel

private theorem box30373_15_gram36_run : box30373_15_gram34_right.bind (run row30373Orientation.signs 10 0xa072315072858253315232503285705382502150) = box30373_15_gram36_run0 :=
  box30373_15_gram36_run0_eq

private def box30373_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram36_run0 0 0 0 9 (160268610354187) false).map Grid.toRows)
private def box30373_15_gram36_left : Option (Grid 12) := box30373_15_gram36_leftRows.map Grid.ofRows
private theorem box30373_15_gram36_left_eq : splitChild? row30373Orientation.signs box30373_15_gram36_run0 0 0 0 9 (160268610354187) false = box30373_15_gram36_left := by decide +kernel

private def box30373_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram36_run0 0 0 0 9 (160268610354187) true).map Grid.toRows)
private def box30373_15_gram36_right : Option (Grid 12) := box30373_15_gram36_rightRows.map Grid.ofRows
private theorem box30373_15_gram36_right_eq : splitChild? row30373Orientation.signs box30373_15_gram36_run0 0 0 0 9 (160268610354187) true = box30373_15_gram36_right := by decide +kernel

private def box30373_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram36_left.bind (run row30373Orientation.signs 32 0xa2b6a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780b097a2b6ba80b780b297b0974392a081b7808150b09780939783985392539532409142515490953092309130))).map Grid.toRows)
private def box30373_15_gram37_run0 : Option (Grid 12) := box30373_15_gram37_run0Rows.map Grid.ofRows
private theorem box30373_15_gram37_run0_eq : (box30373_15_gram36_left.bind (run row30373Orientation.signs 32 0xa2b6a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780b097a2b6ba80b780b297b0974392a081b7808150b09780939783985392539532409142515490953092309130)) = box30373_15_gram37_run0 := by decide +kernel

private def box30373_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram37_run0.bind (run row30373Orientation.signs 32 0xa2b6a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072ba80b097a2b6a072ba80b780a2b6a072ba80))).map Grid.toRows)
private def box30373_15_gram37_run32 : Option (Grid 12) := box30373_15_gram37_run32Rows.map Grid.ofRows
private theorem box30373_15_gram37_run32_eq : (box30373_15_gram37_run0.bind (run row30373Orientation.signs 32 0xa2b6a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072ba80b097a2b6a072ba80b780a2b6a072ba80)) = box30373_15_gram37_run32 := by decide +kernel

private def box30373_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram37_run32.bind (run row30373Orientation.signs 7 0xa2b6a072a081ba80a2b6a194a972))).map Grid.toRows)
private def box30373_15_gram37_run64 : Option (Grid 12) := box30373_15_gram37_run64Rows.map Grid.ofRows
private theorem box30373_15_gram37_run64_eq : (box30373_15_gram37_run32.bind (run row30373Orientation.signs 7 0xa2b6a072a081ba80a2b6a194a972)) = box30373_15_gram37_run64 := by decide +kernel

private theorem box30373_15_gram37_run : box30373_15_gram36_left.bind (run row30373Orientation.signs 71 0xa2b6a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780b097a2b6ba80b780b297b0974392a081b7808150b09780939783985392539532409142515490953092309130) = box30373_15_gram37_run64 :=
  run_from_eq row30373Orientation.signs 32 39 0xa2b6a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780b097a2b6ba80b780b297b0974392a081b7808150b09780939783985392539532409142515490953092309130 box30373_15_gram37_run0_eq (run_from_eq row30373Orientation.signs 32 7 0xa2b6a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072ba80b097a2b6a072ba80b780a2b6a072ba80 box30373_15_gram37_run32_eq (box30373_15_gram37_run64_eq))

private def box30373_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram37_run64 0 0 0 5 (93371763603719) false).map Grid.toRows)
private def box30373_15_gram37_left : Option (Grid 12) := box30373_15_gram37_leftRows.map Grid.ofRows
private theorem box30373_15_gram37_left_eq : splitChild? row30373Orientation.signs box30373_15_gram37_run64 0 0 0 5 (93371763603719) false = box30373_15_gram37_left := by decide +kernel

private def box30373_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram37_run64 0 0 0 5 (93371763603719) true).map Grid.toRows)
private def box30373_15_gram37_right : Option (Grid 12) := box30373_15_gram37_rightRows.map Grid.ofRows
private theorem box30373_15_gram37_right_eq : splitChild? row30373Orientation.signs box30373_15_gram37_run64 0 0 0 5 (93371763603719) true = box30373_15_gram37_right := by decide +kernel

private def box30373_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram37_left.bind (run row30373Orientation.signs 32 0xa372a342432142a7a2b6b2a6a24374924392a372ba62ba71a271b780b18071808150923042a7b297b197b097a2b67285a1948093a9839783985392538253715370537492a372a9429732425142315490ba80b18071809250325091503150215095309510))).map Grid.toRows)
private def box30373_15_gram38_run0 : Option (Grid 12) := box30373_15_gram38_run0Rows.map Grid.ofRows
private theorem box30373_15_gram38_run0_eq : (box30373_15_gram37_left.bind (run row30373Orientation.signs 32 0xa372a342432142a7a2b6b2a6a24374924392a372ba62ba71a271b780b18071808150923042a7b297b197b097a2b67285a1948093a9839783985392538253715370537492a372a9429732425142315490ba80b18071809250325091503150215095309510)) = box30373_15_gram38_run0 := by decide +kernel

private def box30373_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram38_run0.bind (run row30373Orientation.signs 18 0xa372a342432142a7a2b6b2a6a24374924392a372ba62ba71a271b780b180718081509230))).map Grid.toRows)
private def box30373_15_gram38_run32 : Option (Grid 12) := box30373_15_gram38_run32Rows.map Grid.ofRows
private theorem box30373_15_gram38_run32_eq : (box30373_15_gram38_run0.bind (run row30373Orientation.signs 18 0xa372a342432142a7a2b6b2a6a24374924392a372ba62ba71a271b780b180718081509230)) = box30373_15_gram38_run32 := by decide +kernel

private theorem box30373_15_gram38_run : box30373_15_gram37_left.bind (run row30373Orientation.signs 50 0xa372a342432142a7a2b6b2a6a24374924392a372ba62ba71a271b780b18071808150923042a7b297b197b097a2b67285a1948093a9839783985392538253715370537492a372a9429732425142315490ba80b18071809250325091503150215095309510) = box30373_15_gram38_run32 :=
  run_from_eq row30373Orientation.signs 32 18 0xa372a342432142a7a2b6b2a6a24374924392a372ba62ba71a271b780b18071808150923042a7b297b197b097a2b67285a1948093a9839783985392538253715370537492a372a9429732425142315490ba80b18071809250325091503150215095309510 box30373_15_gram38_run0_eq (box30373_15_gram38_run32_eq)

def box30373_15_gram38 : Tree 12 := .close 50 0xa372a342432142a7a2b6b2a6a24374924392a372ba62ba71a271b780b18071808150923042a7b297b197b097a2b67285a1948093a9839783985392538253715370537492a372a9429732425142315490ba80b18071809250325091503150215095309510
private theorem box30373_15_gram38_checked : box30373_15_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram38_run (by decide +kernel)

private def box30373_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram37_right.bind (run row30373Orientation.signs 32 0x9074409374a243a27492a372a342a2714051542171808150921042a7a2b6b2a67285a1948093a98397839853925382537053a2437492a3924392a372a9425432425142315490ba8092503250315021509530))).map Grid.toRows)
private def box30373_15_gram39_run0 : Option (Grid 12) := box30373_15_gram39_run0Rows.map Grid.ofRows
private theorem box30373_15_gram39_run0_eq : (box30373_15_gram37_right.bind (run row30373Orientation.signs 32 0x9074409374a243a27492a372a342a2714051542171808150921042a7a2b6b2a67285a1948093a98397839853925382537053a2437492a3924392a372a9425432425142315490ba8092503250315021509530)) = box30373_15_gram39_run0 := by decide +kernel

private def box30373_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram39_run0.bind (run row30373Orientation.signs 9 0x9074409374a243a27492a372a342a2714051))).map Grid.toRows)
private def box30373_15_gram39_run32 : Option (Grid 12) := box30373_15_gram39_run32Rows.map Grid.ofRows
private theorem box30373_15_gram39_run32_eq : (box30373_15_gram39_run0.bind (run row30373Orientation.signs 9 0x9074409374a243a27492a372a342a2714051)) = box30373_15_gram39_run32 := by decide +kernel

private theorem box30373_15_gram39_run : box30373_15_gram37_right.bind (run row30373Orientation.signs 41 0x9074409374a243a27492a372a342a2714051542171808150921042a7a2b6b2a67285a1948093a98397839853925382537053a2437492a3924392a372a9425432425142315490ba8092503250315021509530) = box30373_15_gram39_run32 :=
  run_from_eq row30373Orientation.signs 32 9 0x9074409374a243a27492a372a342a2714051542171808150921042a7a2b6b2a67285a1948093a98397839853925382537053a2437492a3924392a372a9425432425142315490ba8092503250315021509530 box30373_15_gram39_run0_eq (box30373_15_gram39_run32_eq)

def box30373_15_gram39 : Tree 12 := .close 41 0x9074409374a243a27492a372a342a2714051542171808150921042a7a2b6b2a67285a1948093a98397839853925382537053a2437492a3924392a372a9425432425142315490ba8092503250315021509530
private theorem box30373_15_gram39_checked : box30373_15_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram39_run (by decide +kernel)

def box30373_15_gram37 : Tree 12 := .split 71 0xa2b6a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a972a072a081ba80a2b6a194a983a972a372a072ba80b097a2b6a072ba80b780a2b6a072ba80b097a2b6a072ba80b780b097a2b6a072ba80b780b097a2b6ba80b780b297b0974392a081b7808150b09780939783985392539532409142515490953092309130 0 5 (93371763603719) box30373_15_gram38 box30373_15_gram39
private theorem box30373_15_gram37_checked : box30373_15_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram37_run box30373_15_gram37_left_eq box30373_15_gram37_right_eq box30373_15_gram38_checked box30373_15_gram39_checked

private def box30373_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram36_right.bind (run row30373Orientation.signs 32 0x43924231b297b09743924231b780b097a084a9834392809397839853a08142318490b780815095109210b09784938093978398539253439140913190953091309510))).map Grid.toRows)
private def box30373_15_gram40_run0 : Option (Grid 12) := box30373_15_gram40_run0Rows.map Grid.ofRows
private theorem box30373_15_gram40_run0_eq : (box30373_15_gram36_right.bind (run row30373Orientation.signs 32 0x43924231b297b09743924231b780b097a084a9834392809397839853a08142318490b780815095109210b09784938093978398539253439140913190953091309510)) = box30373_15_gram40_run0 := by decide +kernel

private def box30373_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram40_run0.bind (run row30373Orientation.signs 1 0x4392))).map Grid.toRows)
private def box30373_15_gram40_run32 : Option (Grid 12) := box30373_15_gram40_run32Rows.map Grid.ofRows
private theorem box30373_15_gram40_run32_eq : (box30373_15_gram40_run0.bind (run row30373Orientation.signs 1 0x4392)) = box30373_15_gram40_run32 := by decide +kernel

private theorem box30373_15_gram40_run : box30373_15_gram36_right.bind (run row30373Orientation.signs 33 0x43924231b297b09743924231b780b097a084a9834392809397839853a08142318490b780815095109210b09784938093978398539253439140913190953091309510) = box30373_15_gram40_run32 :=
  run_from_eq row30373Orientation.signs 32 1 0x43924231b297b09743924231b780b097a084a9834392809397839853a08142318490b780815095109210b09784938093978398539253439140913190953091309510 box30373_15_gram40_run0_eq (box30373_15_gram40_run32_eq)

private def box30373_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram40_run32 0 0 0 5 (93371763603719) false).map Grid.toRows)
private def box30373_15_gram40_left : Option (Grid 12) := box30373_15_gram40_leftRows.map Grid.ofRows
private theorem box30373_15_gram40_left_eq : splitChild? row30373Orientation.signs box30373_15_gram40_run32 0 0 0 5 (93371763603719) false = box30373_15_gram40_left := by decide +kernel

private def box30373_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram40_run32 0 0 0 5 (93371763603719) true).map Grid.toRows)
private def box30373_15_gram40_right : Option (Grid 12) := box30373_15_gram40_rightRows.map Grid.ofRows
private theorem box30373_15_gram40_right_eq : splitChild? row30373Orientation.signs box30373_15_gram40_run32 0 0 0 5 (93371763603719) true = box30373_15_gram40_right := by decide +kernel

private def box30373_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram40_left.bind (run row30373Orientation.signs 32 0x42a7a2b67492ba714251b780b1807180815071309210b297b197b0977285a174809397839853825371537053749297327432549142315490b780b180718092503250915081503150215095309510))).map Grid.toRows)
private def box30373_15_gram41_run0 : Option (Grid 12) := box30373_15_gram41_run0Rows.map Grid.ofRows
private theorem box30373_15_gram41_run0_eq : (box30373_15_gram40_left.bind (run row30373Orientation.signs 32 0x42a7a2b67492ba714251b780b1807180815071309210b297b197b0977285a174809397839853825371537053749297327432549142315490b780b180718092503250915081503150215095309510)) = box30373_15_gram41_run0 := by decide +kernel

private def box30373_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram41_run0.bind (run row30373Orientation.signs 7 0x42a7a2b67492ba714251b780b180))).map Grid.toRows)
private def box30373_15_gram41_run32 : Option (Grid 12) := box30373_15_gram41_run32Rows.map Grid.ofRows
private theorem box30373_15_gram41_run32_eq : (box30373_15_gram41_run0.bind (run row30373Orientation.signs 7 0x42a7a2b67492ba714251b780b180)) = box30373_15_gram41_run32 := by decide +kernel

private theorem box30373_15_gram41_run : box30373_15_gram40_left.bind (run row30373Orientation.signs 39 0x42a7a2b67492ba714251b780b1807180815071309210b297b197b0977285a174809397839853825371537053749297327432549142315490b780b180718092503250915081503150215095309510) = box30373_15_gram41_run32 :=
  run_from_eq row30373Orientation.signs 32 7 0x42a7a2b67492ba714251b780b1807180815071309210b297b197b0977285a174809397839853825371537053749297327432549142315490b780b180718092503250915081503150215095309510 box30373_15_gram41_run0_eq (box30373_15_gram41_run32_eq)

def box30373_15_gram41 : Tree 12 := .close 39 0x42a7a2b67492ba714251b780b1807180815071309210b297b197b0977285a174809397839853825371537053749297327432549142315490b780b180718092503250915081503150215095309510
private theorem box30373_15_gram41_checked : box30373_15_gram41.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box30373_15_gram41_run (by decide +kernel)

private def box30373_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram40_right.bind (run row30373Orientation.signs 32 0xa372a3423241432142a7a297a2b67492a942ba714231ba80b780b180718081509210b297b197b097a2b67285a084a1748493809397839853845382537153705374924392847274325432a081405142315490ba80b780718092503250b150915081503150215095309510))).map Grid.toRows)
private def box30373_15_gram42_run0 : Option (Grid 12) := box30373_15_gram42_run0Rows.map Grid.ofRows
private theorem box30373_15_gram42_run0_eq : (box30373_15_gram40_right.bind (run row30373Orientation.signs 32 0xa372a3423241432142a7a297a2b67492a942ba714231ba80b780b180718081509210b297b197b097a2b67285a084a1748493809397839853845382537153705374924392847274325432a081405142315490ba80b780718092503250b150915081503150215095309510)) = box30373_15_gram42_run0 := by decide +kernel

private def box30373_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram42_run0.bind (run row30373Orientation.signs 21 0xa372a3423241432142a7a297a2b67492a942ba714231ba80b780b180718081509210b297b197b097a2b6))).map Grid.toRows)
private def box30373_15_gram42_run32 : Option (Grid 12) := box30373_15_gram42_run32Rows.map Grid.ofRows
private theorem box30373_15_gram42_run32_eq : (box30373_15_gram42_run0.bind (run row30373Orientation.signs 21 0xa372a3423241432142a7a297a2b67492a942ba714231ba80b780b180718081509210b297b197b097a2b6)) = box30373_15_gram42_run32 := by decide +kernel

private theorem box30373_15_gram42_run : box30373_15_gram40_right.bind (run row30373Orientation.signs 53 0xa372a3423241432142a7a297a2b67492a942ba714231ba80b780b180718081509210b297b197b097a2b67285a084a1748493809397839853845382537153705374924392847274325432a081405142315490ba80b780718092503250b150915081503150215095309510) = box30373_15_gram42_run32 :=
  run_from_eq row30373Orientation.signs 32 21 0xa372a3423241432142a7a297a2b67492a942ba714231ba80b780b180718081509210b297b197b097a2b67285a084a1748493809397839853845382537153705374924392847274325432a081405142315490ba80b780718092503250b150915081503150215095309510 box30373_15_gram42_run0_eq (box30373_15_gram42_run32_eq)

def box30373_15_gram42 : Tree 12 := .close 53 0xa372a3423241432142a7a297a2b67492a942ba714231ba80b780b180718081509210b297b197b097a2b67285a084a1748493809397839853845382537153705374924392847274325432a081405142315490ba80b780718092503250b150915081503150215095309510
private theorem box30373_15_gram42_checked : box30373_15_gram42.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box30373_15_gram42_run (by decide +kernel)

def box30373_15_gram40 : Tree 12 := .split 33 0x43924231b297b09743924231b780b097a084a9834392809397839853a08142318490b780815095109210b09784938093978398539253439140913190953091309510 0 5 (93371763603719) box30373_15_gram41 box30373_15_gram42
private theorem box30373_15_gram40_checked : box30373_15_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram40_run box30373_15_gram40_left_eq box30373_15_gram40_right_eq box30373_15_gram41_checked box30373_15_gram42_checked

def box30373_15_gram36 : Tree 12 := .split 10 0xa072315072858253315232503285705382502150 0 9 (160268610354187) box30373_15_gram37 box30373_15_gram40
private theorem box30373_15_gram36_checked : box30373_15_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram36_run box30373_15_gram36_left_eq box30373_15_gram36_right_eq box30373_15_gram37_checked box30373_15_gram40_checked

def box30373_15_gram34 : Tree 12 := .split 7 0x9180985391729870925095309210 0 5 (84300993367988) box30373_15_gram35 box30373_15_gram36
private theorem box30373_15_gram34_checked : box30373_15_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram34_run box30373_15_gram34_left_eq box30373_15_gram34_right_eq box30373_15_gram35_checked box30373_15_gram36_checked

def box30373_15_gram24 : Tree 12 := .split 9 0x718082108073705370859853805321509530 0 9 (150382560895137) box30373_15_gram25 box30373_15_gram34
private theorem box30373_15_gram24_checked : box30373_15_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box30373_15_gram24_run box30373_15_gram24_left_eq box30373_15_gram24_right_eq box30373_15_gram25_checked box30373_15_gram34_checked

def box30373_15_gram22 : Tree 12 := .split 0 0x0 0 5 (66159452896526) box30373_15_gram23 box30373_15_gram24
theorem box30373_15_gram22_checked : box30373_15_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box30373_15_gram22_run box30373_15_gram22_left_eq box30373_15_gram22_right_eq box30373_15_gram23_checked box30373_15_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
