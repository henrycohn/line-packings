module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_30_gram434_run : box12112_30_gram382_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram382_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram382_right

private def box12112_30_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram382_right 0 0 3 6 (-48581038289651) false).map Grid.toRows)
private def box12112_30_gram434_left : Option (Grid 12) := box12112_30_gram434_leftRows.map Grid.ofRows
private theorem box12112_30_gram434_left_eq : splitChild? row12112Orientation.signs box12112_30_gram382_right 0 0 3 6 (-48581038289651) false = box12112_30_gram434_left := by decide +kernel

private def box12112_30_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram382_right 0 0 3 6 (-48581038289651) true).map Grid.toRows)
private def box12112_30_gram434_right : Option (Grid 12) := box12112_30_gram434_rightRows.map Grid.ofRows
private theorem box12112_30_gram434_right_eq : splitChild? row12112Orientation.signs box12112_30_gram382_right 0 0 3 6 (-48581038289651) true = box12112_30_gram434_right := by decide +kernel

private def box12112_30_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram434_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_30_gram435_run0 : Option (Grid 12) := box12112_30_gram435_run0Rows.map Grid.ofRows
private theorem box12112_30_gram435_run0_eq : (box12112_30_gram434_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_30_gram435_run0 := by decide +kernel

private theorem box12112_30_gram435_run : box12112_30_gram434_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_30_gram435_run0 :=
  box12112_30_gram435_run0_eq

private def box12112_30_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram435_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram435_left : Option (Grid 12) := box12112_30_gram435_leftRows.map Grid.ofRows
private theorem box12112_30_gram435_left_eq : splitChild? row12112Orientation.signs box12112_30_gram435_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram435_left := by decide +kernel

private def box12112_30_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram435_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram435_right : Option (Grid 12) := box12112_30_gram435_rightRows.map Grid.ofRows
private theorem box12112_30_gram435_right_eq : splitChild? row12112Orientation.signs box12112_30_gram435_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram435_right := by decide +kernel

private def box12112_30_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram435_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_30_gram436_run0 : Option (Grid 12) := box12112_30_gram436_run0Rows.map Grid.ofRows
private theorem box12112_30_gram436_run0_eq : (box12112_30_gram435_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_30_gram436_run0 := by decide +kernel

private theorem box12112_30_gram436_run : box12112_30_gram435_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_30_gram436_run0 :=
  box12112_30_gram436_run0_eq

private def box12112_30_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram436_run0 0 0 2 3 (77102596854238) false).map Grid.toRows)
private def box12112_30_gram436_left : Option (Grid 12) := box12112_30_gram436_leftRows.map Grid.ofRows
private theorem box12112_30_gram436_left_eq : splitChild? row12112Orientation.signs box12112_30_gram436_run0 0 0 2 3 (77102596854238) false = box12112_30_gram436_left := by decide +kernel

private def box12112_30_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram436_run0 0 0 2 3 (77102596854238) true).map Grid.toRows)
private def box12112_30_gram436_right : Option (Grid 12) := box12112_30_gram436_rightRows.map Grid.ofRows
private theorem box12112_30_gram436_right_eq : splitChild? row12112Orientation.signs box12112_30_gram436_run0 0 0 2 3 (77102596854238) true = box12112_30_gram436_right := by decide +kernel

private def box12112_30_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram436_left.bind (run row12112Orientation.signs 6 0x927191727132728360322130))).map Grid.toRows)
private def box12112_30_gram437_run0 : Option (Grid 12) := box12112_30_gram437_run0Rows.map Grid.ofRows
private theorem box12112_30_gram437_run0_eq : (box12112_30_gram436_left.bind (run row12112Orientation.signs 6 0x927191727132728360322130)) = box12112_30_gram437_run0 := by decide +kernel

private theorem box12112_30_gram437_run : box12112_30_gram436_left.bind (run row12112Orientation.signs 6 0x927191727132728360322130) = box12112_30_gram437_run0 :=
  box12112_30_gram437_run0_eq

private def box12112_30_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram437_run0 0 0 3 6 (-60312637288998) false).map Grid.toRows)
private def box12112_30_gram437_left : Option (Grid 12) := box12112_30_gram437_leftRows.map Grid.ofRows
private theorem box12112_30_gram437_left_eq : splitChild? row12112Orientation.signs box12112_30_gram437_run0 0 0 3 6 (-60312637288998) false = box12112_30_gram437_left := by decide +kernel

private def box12112_30_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram437_run0 0 0 3 6 (-60312637288998) true).map Grid.toRows)
private def box12112_30_gram437_right : Option (Grid 12) := box12112_30_gram437_rightRows.map Grid.ofRows
private theorem box12112_30_gram437_right_eq : splitChild? row12112Orientation.signs box12112_30_gram437_run0 0 0 3 6 (-60312637288998) true = box12112_30_gram437_right := by decide +kernel

private def box12112_30_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram437_left.bind (run row12112Orientation.signs 14 0x92859563659295829562936292718296729692867683867386326532))).map Grid.toRows)
private def box12112_30_gram438_run0 : Option (Grid 12) := box12112_30_gram438_run0Rows.map Grid.ofRows
private theorem box12112_30_gram438_run0_eq : (box12112_30_gram437_left.bind (run row12112Orientation.signs 14 0x92859563659295829562936292718296729692867683867386326532)) = box12112_30_gram438_run0 := by decide +kernel

private theorem box12112_30_gram438_run : box12112_30_gram437_left.bind (run row12112Orientation.signs 14 0x92859563659295829562936292718296729692867683867386326532) = box12112_30_gram438_run0 :=
  box12112_30_gram438_run0_eq

def box12112_30_gram438 : Tree 12 := .close 14 0x92859563659295829562936292718296729692867683867386326532
private theorem box12112_30_gram438_checked : box12112_30_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram437_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram438_run (by decide +kernel)

private def box12112_30_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram437_right.bind (run row12112Orientation.signs 7 0x9271917292868673816365326130))).map Grid.toRows)
private def box12112_30_gram439_run0 : Option (Grid 12) := box12112_30_gram439_run0Rows.map Grid.ofRows
private theorem box12112_30_gram439_run0_eq : (box12112_30_gram437_right.bind (run row12112Orientation.signs 7 0x9271917292868673816365326130)) = box12112_30_gram439_run0 := by decide +kernel

private theorem box12112_30_gram439_run : box12112_30_gram437_right.bind (run row12112Orientation.signs 7 0x9271917292868673816365326130) = box12112_30_gram439_run0 :=
  box12112_30_gram439_run0_eq

private def box12112_30_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram439_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram439_left : Option (Grid 12) := box12112_30_gram439_leftRows.map Grid.ofRows
private theorem box12112_30_gram439_left_eq : splitChild? row12112Orientation.signs box12112_30_gram439_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram439_left := by decide +kernel

private def box12112_30_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram439_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram439_right : Option (Grid 12) := box12112_30_gram439_rightRows.map Grid.ofRows
private theorem box12112_30_gram439_right_eq : splitChild? row12112Orientation.signs box12112_30_gram439_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram439_right := by decide +kernel

private def box12112_30_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram439_left.bind (run row12112Orientation.signs 8 0x86928632927182967296928676838632))).map Grid.toRows)
private def box12112_30_gram440_run0 : Option (Grid 12) := box12112_30_gram440_run0Rows.map Grid.ofRows
private theorem box12112_30_gram440_run0_eq : (box12112_30_gram439_left.bind (run row12112Orientation.signs 8 0x86928632927182967296928676838632)) = box12112_30_gram440_run0 := by decide +kernel

private theorem box12112_30_gram440_run : box12112_30_gram439_left.bind (run row12112Orientation.signs 8 0x86928632927182967296928676838632) = box12112_30_gram440_run0 :=
  box12112_30_gram440_run0_eq

def box12112_30_gram440 : Tree 12 := .close 8 0x86928632927182967296928676838632
private theorem box12112_30_gram440_checked : box12112_30_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram440_run (by decide +kernel)

private def box12112_30_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram439_right.bind (run row12112Orientation.signs 11 0x82969285956395629362927165825382918286328132))).map Grid.toRows)
private def box12112_30_gram441_run0 : Option (Grid 12) := box12112_30_gram441_run0Rows.map Grid.ofRows
private theorem box12112_30_gram441_run0_eq : (box12112_30_gram439_right.bind (run row12112Orientation.signs 11 0x82969285956395629362927165825382918286328132)) = box12112_30_gram441_run0 := by decide +kernel

private theorem box12112_30_gram441_run : box12112_30_gram439_right.bind (run row12112Orientation.signs 11 0x82969285956395629362927165825382918286328132) = box12112_30_gram441_run0 :=
  box12112_30_gram441_run0_eq

def box12112_30_gram441 : Tree 12 := .close 11 0x82969285956395629362927165825382918286328132
private theorem box12112_30_gram441_checked : box12112_30_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram441_run (by decide +kernel)

def box12112_30_gram439 : Tree 12 := .split 7 0x9271917292868673816365326130 2 8 (-108467895340889) box12112_30_gram440 box12112_30_gram441
private theorem box12112_30_gram439_checked : box12112_30_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram437_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram439_run box12112_30_gram439_left_eq box12112_30_gram439_right_eq box12112_30_gram440_checked box12112_30_gram441_checked

def box12112_30_gram437 : Tree 12 := .split 6 0x927191727132728360322130 3 6 (-60312637288998) box12112_30_gram438 box12112_30_gram439
private theorem box12112_30_gram437_checked : box12112_30_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram436_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram437_run box12112_30_gram437_left_eq box12112_30_gram437_right_eq box12112_30_gram438_checked box12112_30_gram439_checked

private def box12112_30_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram436_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_30_gram442_run0 : Option (Grid 12) := box12112_30_gram442_run0Rows.map Grid.ofRows
private theorem box12112_30_gram442_run0_eq : (box12112_30_gram436_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_30_gram442_run0 := by decide +kernel

private theorem box12112_30_gram442_run : box12112_30_gram436_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_30_gram442_run0 :=
  box12112_30_gram442_run0_eq

def box12112_30_gram442 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_30_gram442_checked : box12112_30_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram436_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram442_run (by decide +kernel)

def box12112_30_gram436 : Tree 12 := .split 2 0x72838632 2 3 (77102596854238) box12112_30_gram437 box12112_30_gram442
private theorem box12112_30_gram436_checked : box12112_30_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram435_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram436_run box12112_30_gram436_left_eq box12112_30_gram436_right_eq box12112_30_gram437_checked box12112_30_gram442_checked

private def box12112_30_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram435_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_30_gram443_run0 : Option (Grid 12) := box12112_30_gram443_run0Rows.map Grid.ofRows
private theorem box12112_30_gram443_run0_eq : (box12112_30_gram435_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_30_gram443_run0 := by decide +kernel

private theorem box12112_30_gram443_run : box12112_30_gram435_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_30_gram443_run0 :=
  box12112_30_gram443_run0_eq

private def box12112_30_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram443_run0 0 0 2 3 (77102596854238) false).map Grid.toRows)
private def box12112_30_gram443_left : Option (Grid 12) := box12112_30_gram443_leftRows.map Grid.ofRows
private theorem box12112_30_gram443_left_eq : splitChild? row12112Orientation.signs box12112_30_gram443_run0 0 0 2 3 (77102596854238) false = box12112_30_gram443_left := by decide +kernel

private def box12112_30_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram443_run0 0 0 2 3 (77102596854238) true).map Grid.toRows)
private def box12112_30_gram443_right : Option (Grid 12) := box12112_30_gram443_rightRows.map Grid.ofRows
private theorem box12112_30_gram443_right_eq : splitChild? row12112Orientation.signs box12112_30_gram443_run0 0 0 2 3 (77102596854238) true = box12112_30_gram443_right := by decide +kernel

private def box12112_30_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram443_left.bind (run row12112Orientation.signs 8 0x71325132927142107283518381322130))).map Grid.toRows)
private def box12112_30_gram444_run0 : Option (Grid 12) := box12112_30_gram444_run0Rows.map Grid.ofRows
private theorem box12112_30_gram444_run0_eq : (box12112_30_gram443_left.bind (run row12112Orientation.signs 8 0x71325132927142107283518381322130)) = box12112_30_gram444_run0 := by decide +kernel

private theorem box12112_30_gram444_run : box12112_30_gram443_left.bind (run row12112Orientation.signs 8 0x71325132927142107283518381322130) = box12112_30_gram444_run0 :=
  box12112_30_gram444_run0_eq

private def box12112_30_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram444_run0 0 0 3 6 (-60312637288998) false).map Grid.toRows)
private def box12112_30_gram444_left : Option (Grid 12) := box12112_30_gram444_leftRows.map Grid.ofRows
private theorem box12112_30_gram444_left_eq : splitChild? row12112Orientation.signs box12112_30_gram444_run0 0 0 3 6 (-60312637288998) false = box12112_30_gram444_left := by decide +kernel

private def box12112_30_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram444_run0 0 0 3 6 (-60312637288998) true).map Grid.toRows)
private def box12112_30_gram444_right : Option (Grid 12) := box12112_30_gram444_rightRows.map Grid.ofRows
private theorem box12112_30_gram444_right_eq : splitChild? row12112Orientation.signs box12112_30_gram444_run0 0 0 3 6 (-60312637288998) true = box12112_30_gram444_right := by decide +kernel

private def box12112_30_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram444_left.bind (run row12112Orientation.signs 7 0x9562927191829362928686326532))).map Grid.toRows)
private def box12112_30_gram445_run0 : Option (Grid 12) := box12112_30_gram445_run0Rows.map Grid.ofRows
private theorem box12112_30_gram445_run0_eq : (box12112_30_gram444_left.bind (run row12112Orientation.signs 7 0x9562927191829362928686326532)) = box12112_30_gram445_run0 := by decide +kernel

private theorem box12112_30_gram445_run : box12112_30_gram444_left.bind (run row12112Orientation.signs 7 0x9562927191829362928686326532) = box12112_30_gram445_run0 :=
  box12112_30_gram445_run0_eq

private def box12112_30_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram445_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram445_left : Option (Grid 12) := box12112_30_gram445_leftRows.map Grid.ofRows
private theorem box12112_30_gram445_left_eq : splitChild? row12112Orientation.signs box12112_30_gram445_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram445_left := by decide +kernel

private def box12112_30_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram445_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram445_right : Option (Grid 12) := box12112_30_gram445_rightRows.map Grid.ofRows
private theorem box12112_30_gram445_right_eq : splitChild? row12112Orientation.signs box12112_30_gram445_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram445_right := by decide +kernel

private def box12112_30_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram445_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395636582938253828632))).map Grid.toRows)
private def box12112_30_gram446_run0 : Option (Grid 12) := box12112_30_gram446_run0Rows.map Grid.ofRows
private theorem box12112_30_gram446_run0_eq : (box12112_30_gram445_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395636582938253828632)) = box12112_30_gram446_run0 := by decide +kernel

private theorem box12112_30_gram446_run : box12112_30_gram445_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395636582938253828632) = box12112_30_gram446_run0 :=
  box12112_30_gram446_run0_eq

def box12112_30_gram446 : Tree 12 := .close 10 0x9286927692857683728395636582938253828632
private theorem box12112_30_gram446_checked : box12112_30_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram445_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram446_run (by decide +kernel)

private def box12112_30_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram445_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_30_gram447_run0 : Option (Grid 12) := box12112_30_gram447_run0Rows.map Grid.ofRows
private theorem box12112_30_gram447_run0_eq : (box12112_30_gram445_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_30_gram447_run0 := by decide +kernel

private theorem box12112_30_gram447_run : box12112_30_gram445_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_30_gram447_run0 :=
  box12112_30_gram447_run0_eq

def box12112_30_gram447 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_30_gram447_checked : box12112_30_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram445_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram447_run (by decide +kernel)

def box12112_30_gram445 : Tree 12 := .split 7 0x9562927191829362928686326532 2 8 (-86013174373093) box12112_30_gram446 box12112_30_gram447
private theorem box12112_30_gram445_checked : box12112_30_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram444_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram445_run box12112_30_gram445_left_eq box12112_30_gram445_right_eq box12112_30_gram446_checked box12112_30_gram447_checked

private def box12112_30_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram444_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_30_gram448_run0 : Option (Grid 12) := box12112_30_gram448_run0Rows.map Grid.ofRows
private theorem box12112_30_gram448_run0_eq : (box12112_30_gram444_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_30_gram448_run0 := by decide +kernel

private theorem box12112_30_gram448_run : box12112_30_gram444_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_30_gram448_run0 :=
  box12112_30_gram448_run0_eq

private def box12112_30_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram448_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram448_left : Option (Grid 12) := box12112_30_gram448_leftRows.map Grid.ofRows
private theorem box12112_30_gram448_left_eq : splitChild? row12112Orientation.signs box12112_30_gram448_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram448_left := by decide +kernel

private def box12112_30_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram448_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram448_right : Option (Grid 12) := box12112_30_gram448_rightRows.map Grid.ofRows
private theorem box12112_30_gram448_right_eq : splitChild? row12112Orientation.signs box12112_30_gram448_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram448_right := by decide +kernel

private def box12112_30_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram448_left.bind (run row12112Orientation.signs 24 0x846284524281425184314321648054969563958284914391927193829182936271329286728365825382518286328132))).map Grid.toRows)
private def box12112_30_gram449_run0 : Option (Grid 12) := box12112_30_gram449_run0Rows.map Grid.ofRows
private theorem box12112_30_gram449_run0_eq : (box12112_30_gram448_left.bind (run row12112Orientation.signs 24 0x846284524281425184314321648054969563958284914391927193829182936271329286728365825382518286328132)) = box12112_30_gram449_run0 := by decide +kernel

private theorem box12112_30_gram449_run : box12112_30_gram448_left.bind (run row12112Orientation.signs 24 0x846284524281425184314321648054969563958284914391927193829182936271329286728365825382518286328132) = box12112_30_gram449_run0 :=
  box12112_30_gram449_run0_eq

def box12112_30_gram449 : Tree 12 := .close 24 0x846284524281425184314321648054969563958284914391927193829182936271329286728365825382518286328132
private theorem box12112_30_gram449_checked : box12112_30_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram448_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram449_run (by decide +kernel)

private def box12112_30_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram448_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_30_gram450_run0 : Option (Grid 12) := box12112_30_gram450_run0Rows.map Grid.ofRows
private theorem box12112_30_gram450_run0_eq : (box12112_30_gram448_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_30_gram450_run0 := by decide +kernel

private theorem box12112_30_gram450_run : box12112_30_gram448_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_30_gram450_run0 :=
  box12112_30_gram450_run0_eq

def box12112_30_gram450 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_30_gram450_checked : box12112_30_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram448_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram450_run (by decide +kernel)

def box12112_30_gram448 : Tree 12 := .split 1 0x6032 2 8 (-86013174373093) box12112_30_gram449 box12112_30_gram450
private theorem box12112_30_gram448_checked : box12112_30_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram444_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram448_run box12112_30_gram448_left_eq box12112_30_gram448_right_eq box12112_30_gram449_checked box12112_30_gram450_checked

def box12112_30_gram444 : Tree 12 := .split 8 0x71325132927142107283518381322130 3 6 (-60312637288998) box12112_30_gram445 box12112_30_gram448
private theorem box12112_30_gram444_checked : box12112_30_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram443_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram444_run box12112_30_gram444_left_eq box12112_30_gram444_right_eq box12112_30_gram445_checked box12112_30_gram448_checked

private def box12112_30_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram443_right.bind (run row12112Orientation.signs 10 0x9271918291728132817371329286728386322130))).map Grid.toRows)
private def box12112_30_gram451_run0 : Option (Grid 12) := box12112_30_gram451_run0Rows.map Grid.ofRows
private theorem box12112_30_gram451_run0_eq : (box12112_30_gram443_right.bind (run row12112Orientation.signs 10 0x9271918291728132817371329286728386322130)) = box12112_30_gram451_run0 := by decide +kernel

private theorem box12112_30_gram451_run : box12112_30_gram443_right.bind (run row12112Orientation.signs 10 0x9271918291728132817371329286728386322130) = box12112_30_gram451_run0 :=
  box12112_30_gram451_run0_eq

private def box12112_30_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram451_run0 0 0 3 6 (-60312637288998) false).map Grid.toRows)
private def box12112_30_gram451_left : Option (Grid 12) := box12112_30_gram451_leftRows.map Grid.ofRows
private theorem box12112_30_gram451_left_eq : splitChild? row12112Orientation.signs box12112_30_gram451_run0 0 0 3 6 (-60312637288998) false = box12112_30_gram451_left := by decide +kernel

private def box12112_30_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram451_run0 0 0 3 6 (-60312637288998) true).map Grid.toRows)
private def box12112_30_gram451_right : Option (Grid 12) := box12112_30_gram451_rightRows.map Grid.ofRows
private theorem box12112_30_gram451_right_eq : splitChild? row12112Orientation.signs box12112_30_gram451_run0 0 0 3 6 (-60312637288998) true = box12112_30_gram451_right := by decide +kernel

private def box12112_30_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram451_left.bind (run row12112Orientation.signs 16 0x9865659395638692659295825382936286526598829692868673956286326532))).map Grid.toRows)
private def box12112_30_gram452_run0 : Option (Grid 12) := box12112_30_gram452_run0Rows.map Grid.ofRows
private theorem box12112_30_gram452_run0_eq : (box12112_30_gram451_left.bind (run row12112Orientation.signs 16 0x9865659395638692659295825382936286526598829692868673956286326532)) = box12112_30_gram452_run0 := by decide +kernel

private theorem box12112_30_gram452_run : box12112_30_gram451_left.bind (run row12112Orientation.signs 16 0x9865659395638692659295825382936286526598829692868673956286326532) = box12112_30_gram452_run0 :=
  box12112_30_gram452_run0_eq

def box12112_30_gram452 : Tree 12 := .close 16 0x9865659395638692659295825382936286526598829692868673956286326532
private theorem box12112_30_gram452_checked : box12112_30_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram452_run (by decide +kernel)

private def box12112_30_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram451_right.bind (run row12112Orientation.signs 8 0x95629362927191829286863286736532))).map Grid.toRows)
private def box12112_30_gram453_run0 : Option (Grid 12) := box12112_30_gram453_run0Rows.map Grid.ofRows
private theorem box12112_30_gram453_run0_eq : (box12112_30_gram451_right.bind (run row12112Orientation.signs 8 0x95629362927191829286863286736532)) = box12112_30_gram453_run0 := by decide +kernel

private theorem box12112_30_gram453_run : box12112_30_gram451_right.bind (run row12112Orientation.signs 8 0x95629362927191829286863286736532) = box12112_30_gram453_run0 :=
  box12112_30_gram453_run0_eq

private def box12112_30_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram453_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram453_left : Option (Grid 12) := box12112_30_gram453_leftRows.map Grid.ofRows
private theorem box12112_30_gram453_left_eq : splitChild? row12112Orientation.signs box12112_30_gram453_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram453_left := by decide +kernel

private def box12112_30_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram453_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram453_right : Option (Grid 12) := box12112_30_gram453_rightRows.map Grid.ofRows
private theorem box12112_30_gram453_right_eq : splitChild? row12112Orientation.signs box12112_30_gram453_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram453_right := by decide +kernel

private def box12112_30_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram453_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_30_gram454_run0 : Option (Grid 12) := box12112_30_gram454_run0Rows.map Grid.ofRows
private theorem box12112_30_gram454_run0_eq : (box12112_30_gram453_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_30_gram454_run0 := by decide +kernel

private theorem box12112_30_gram454_run : box12112_30_gram453_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_30_gram454_run0 :=
  box12112_30_gram454_run0_eq

def box12112_30_gram454 : Tree 12 := .close 3 0x829692858632
private theorem box12112_30_gram454_checked : box12112_30_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram453_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram454_run (by decide +kernel)

private def box12112_30_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram453_right.bind (run row12112Orientation.signs 16 0x9286928595638692936286526598829692869285956395826582938253828632))).map Grid.toRows)
private def box12112_30_gram455_run0 : Option (Grid 12) := box12112_30_gram455_run0Rows.map Grid.ofRows
private theorem box12112_30_gram455_run0_eq : (box12112_30_gram453_right.bind (run row12112Orientation.signs 16 0x9286928595638692936286526598829692869285956395826582938253828632)) = box12112_30_gram455_run0 := by decide +kernel

private theorem box12112_30_gram455_run : box12112_30_gram453_right.bind (run row12112Orientation.signs 16 0x9286928595638692936286526598829692869285956395826582938253828632) = box12112_30_gram455_run0 :=
  box12112_30_gram455_run0_eq

def box12112_30_gram455 : Tree 12 := .close 16 0x9286928595638692936286526598829692869285956395826582938253828632
private theorem box12112_30_gram455_checked : box12112_30_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram453_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram455_run (by decide +kernel)

def box12112_30_gram453 : Tree 12 := .split 8 0x95629362927191829286863286736532 2 8 (-86013174373093) box12112_30_gram454 box12112_30_gram455
private theorem box12112_30_gram453_checked : box12112_30_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram451_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram453_run box12112_30_gram453_left_eq box12112_30_gram453_right_eq box12112_30_gram454_checked box12112_30_gram455_checked

def box12112_30_gram451 : Tree 12 := .split 10 0x9271918291728132817371329286728386322130 3 6 (-60312637288998) box12112_30_gram452 box12112_30_gram453
private theorem box12112_30_gram451_checked : box12112_30_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram443_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram451_run box12112_30_gram451_left_eq box12112_30_gram451_right_eq box12112_30_gram452_checked box12112_30_gram453_checked

def box12112_30_gram443 : Tree 12 := .split 1 0x4285 2 3 (77102596854238) box12112_30_gram444 box12112_30_gram451
private theorem box12112_30_gram443_checked : box12112_30_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram435_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram443_run box12112_30_gram443_left_eq box12112_30_gram443_right_eq box12112_30_gram444_checked box12112_30_gram451_checked

def box12112_30_gram435 : Tree 12 := .split 2 0x86737263 2 8 (-97240534856991) box12112_30_gram436 box12112_30_gram443
private theorem box12112_30_gram435_checked : box12112_30_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram434_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram435_run box12112_30_gram435_left_eq box12112_30_gram435_right_eq box12112_30_gram436_checked box12112_30_gram443_checked

private def box12112_30_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram434_right.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_30_gram456_run0 : Option (Grid 12) := box12112_30_gram456_run0Rows.map Grid.ofRows
private theorem box12112_30_gram456_run0_eq : (box12112_30_gram434_right.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_30_gram456_run0 := by decide +kernel

private theorem box12112_30_gram456_run : box12112_30_gram434_right.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_30_gram456_run0 :=
  box12112_30_gram456_run0_eq

private def box12112_30_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram456_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram456_left : Option (Grid 12) := box12112_30_gram456_leftRows.map Grid.ofRows
private theorem box12112_30_gram456_left_eq : splitChild? row12112Orientation.signs box12112_30_gram456_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram456_left := by decide +kernel

private def box12112_30_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram456_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram456_right : Option (Grid 12) := box12112_30_gram456_rightRows.map Grid.ofRows
private theorem box12112_30_gram456_right_eq : splitChild? row12112Orientation.signs box12112_30_gram456_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram456_right := by decide +kernel

private def box12112_30_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram456_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_30_gram457_run0 : Option (Grid 12) := box12112_30_gram457_run0Rows.map Grid.ofRows
private theorem box12112_30_gram457_run0_eq : (box12112_30_gram456_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_30_gram457_run0 := by decide +kernel

private theorem box12112_30_gram457_run : box12112_30_gram456_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_30_gram457_run0 :=
  box12112_30_gram457_run0_eq

private def box12112_30_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram457_run0 0 0 2 3 (77102596854238) false).map Grid.toRows)
private def box12112_30_gram457_left : Option (Grid 12) := box12112_30_gram457_leftRows.map Grid.ofRows
private theorem box12112_30_gram457_left_eq : splitChild? row12112Orientation.signs box12112_30_gram457_run0 0 0 2 3 (77102596854238) false = box12112_30_gram457_left := by decide +kernel

private def box12112_30_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram457_run0 0 0 2 3 (77102596854238) true).map Grid.toRows)
private def box12112_30_gram457_right : Option (Grid 12) := box12112_30_gram457_rightRows.map Grid.ofRows
private theorem box12112_30_gram457_right_eq : splitChild? row12112Orientation.signs box12112_30_gram457_run0 0 0 2 3 (77102596854238) true = box12112_30_gram457_right := by decide +kernel

private def box12112_30_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram457_left.bind (run row12112Orientation.signs 4 0x8173713272832130))).map Grid.toRows)
private def box12112_30_gram458_run0 : Option (Grid 12) := box12112_30_gram458_run0Rows.map Grid.ofRows
private theorem box12112_30_gram458_run0_eq : (box12112_30_gram457_left.bind (run row12112Orientation.signs 4 0x8173713272832130)) = box12112_30_gram458_run0 := by decide +kernel

private theorem box12112_30_gram458_run : box12112_30_gram457_left.bind (run row12112Orientation.signs 4 0x8173713272832130) = box12112_30_gram458_run0 :=
  box12112_30_gram458_run0_eq

private def box12112_30_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram458_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram458_left : Option (Grid 12) := box12112_30_gram458_leftRows.map Grid.ofRows
private theorem box12112_30_gram458_left_eq : splitChild? row12112Orientation.signs box12112_30_gram458_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram458_left := by decide +kernel

private def box12112_30_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram458_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram458_right : Option (Grid 12) := box12112_30_gram458_rightRows.map Grid.ofRows
private theorem box12112_30_gram458_right_eq : splitChild? row12112Orientation.signs box12112_30_gram458_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram458_right := by decide +kernel

private def box12112_30_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram458_left.bind (run row12112Orientation.signs 5 0x93629271867361326032))).map Grid.toRows)
private def box12112_30_gram459_run0 : Option (Grid 12) := box12112_30_gram459_run0Rows.map Grid.ofRows
private theorem box12112_30_gram459_run0_eq : (box12112_30_gram458_left.bind (run row12112Orientation.signs 5 0x93629271867361326032)) = box12112_30_gram459_run0 := by decide +kernel

private theorem box12112_30_gram459_run : box12112_30_gram458_left.bind (run row12112Orientation.signs 5 0x93629271867361326032) = box12112_30_gram459_run0 :=
  box12112_30_gram459_run0_eq

private def box12112_30_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram459_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram459_left : Option (Grid 12) := box12112_30_gram459_leftRows.map Grid.ofRows
private theorem box12112_30_gram459_left_eq : splitChild? row12112Orientation.signs box12112_30_gram459_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram459_left := by decide +kernel

private def box12112_30_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram459_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram459_right : Option (Grid 12) := box12112_30_gram459_rightRows.map Grid.ofRows
private theorem box12112_30_gram459_right_eq : splitChild? row12112Orientation.signs box12112_30_gram459_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram459_right := by decide +kernel

private def box12112_30_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram459_left.bind (run row12112Orientation.signs 17 0x63106198819686929172927161989286816386929172927192867283918386328132))).map Grid.toRows)
private def box12112_30_gram460_run0 : Option (Grid 12) := box12112_30_gram460_run0Rows.map Grid.ofRows
private theorem box12112_30_gram460_run0_eq : (box12112_30_gram459_left.bind (run row12112Orientation.signs 17 0x63106198819686929172927161989286816386929172927192867283918386328132)) = box12112_30_gram460_run0 := by decide +kernel

private theorem box12112_30_gram460_run : box12112_30_gram459_left.bind (run row12112Orientation.signs 17 0x63106198819686929172927161989286816386929172927192867283918386328132) = box12112_30_gram460_run0 :=
  box12112_30_gram460_run0_eq

def box12112_30_gram460 : Tree 12 := .close 17 0x63106198819686929172927161989286816386929172927192867283918386328132
private theorem box12112_30_gram460_checked : box12112_30_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram459_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram460_run (by decide +kernel)

private def box12112_30_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram459_right.bind (run row12112Orientation.signs 25 0x8642428184218490421042969286408186906480908284919271907190319182936271328032703292867283806386328132))).map Grid.toRows)
private def box12112_30_gram461_run0 : Option (Grid 12) := box12112_30_gram461_run0Rows.map Grid.ofRows
private theorem box12112_30_gram461_run0_eq : (box12112_30_gram459_right.bind (run row12112Orientation.signs 25 0x8642428184218490421042969286408186906480908284919271907190319182936271328032703292867283806386328132)) = box12112_30_gram461_run0 := by decide +kernel

private theorem box12112_30_gram461_run : box12112_30_gram459_right.bind (run row12112Orientation.signs 25 0x8642428184218490421042969286408186906480908284919271907190319182936271328032703292867283806386328132) = box12112_30_gram461_run0 :=
  box12112_30_gram461_run0_eq

def box12112_30_gram461 : Tree 12 := .close 25 0x8642428184218490421042969286408186906480908284919271907190319182936271328032703292867283806386328132
private theorem box12112_30_gram461_checked : box12112_30_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram459_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram461_run (by decide +kernel)

def box12112_30_gram459 : Tree 12 := .split 5 0x93629271867361326032 2 8 (-108467895340889) box12112_30_gram460 box12112_30_gram461
private theorem box12112_30_gram459_checked : box12112_30_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram458_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram459_run box12112_30_gram459_left_eq box12112_30_gram459_right_eq box12112_30_gram460_checked box12112_30_gram461_checked

private def box12112_30_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram458_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_30_gram462_run0 : Option (Grid 12) := box12112_30_gram462_run0Rows.map Grid.ofRows
private theorem box12112_30_gram462_run0_eq : (box12112_30_gram458_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_30_gram462_run0 := by decide +kernel

private theorem box12112_30_gram462_run : box12112_30_gram458_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_30_gram462_run0 :=
  box12112_30_gram462_run0_eq

private def box12112_30_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram462_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram462_left : Option (Grid 12) := box12112_30_gram462_leftRows.map Grid.ofRows
private theorem box12112_30_gram462_left_eq : splitChild? row12112Orientation.signs box12112_30_gram462_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram462_left := by decide +kernel

private def box12112_30_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram462_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram462_right : Option (Grid 12) := box12112_30_gram462_rightRows.map Grid.ofRows
private theorem box12112_30_gram462_right_eq : splitChild? row12112Orientation.signs box12112_30_gram462_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram462_right := by decide +kernel

private def box12112_30_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram462_left.bind (run row12112Orientation.signs 5 0x91839362927172838132))).map Grid.toRows)
private def box12112_30_gram463_run0 : Option (Grid 12) := box12112_30_gram463_run0Rows.map Grid.ofRows
private theorem box12112_30_gram463_run0_eq : (box12112_30_gram462_left.bind (run row12112Orientation.signs 5 0x91839362927172838132)) = box12112_30_gram463_run0 := by decide +kernel

private theorem box12112_30_gram463_run : box12112_30_gram462_left.bind (run row12112Orientation.signs 5 0x91839362927172838132) = box12112_30_gram463_run0 :=
  box12112_30_gram463_run0_eq

private def box12112_30_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram463_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram463_left : Option (Grid 12) := box12112_30_gram463_leftRows.map Grid.ofRows
private theorem box12112_30_gram463_left_eq : splitChild? row12112Orientation.signs box12112_30_gram463_run0 0 0 2 3 (69231559370798) false = box12112_30_gram463_left := by decide +kernel

private def box12112_30_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram463_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram463_right : Option (Grid 12) := box12112_30_gram463_rightRows.map Grid.ofRows
private theorem box12112_30_gram463_right_eq : splitChild? row12112Orientation.signs box12112_30_gram463_run0 0 0 2 3 (69231559370798) true = box12112_30_gram463_right := by decide +kernel

private def box12112_30_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram463_left.bind (run row12112Orientation.signs 13 0x8491846161988196869291826198928686328132613292712130))).map Grid.toRows)
private def box12112_30_gram464_run0 : Option (Grid 12) := box12112_30_gram464_run0Rows.map Grid.ofRows
private theorem box12112_30_gram464_run0_eq : (box12112_30_gram463_left.bind (run row12112Orientation.signs 13 0x8491846161988196869291826198928686328132613292712130)) = box12112_30_gram464_run0 := by decide +kernel

private theorem box12112_30_gram464_run : box12112_30_gram463_left.bind (run row12112Orientation.signs 13 0x8491846161988196869291826198928686328132613292712130) = box12112_30_gram464_run0 :=
  box12112_30_gram464_run0_eq

def box12112_30_gram464 : Tree 12 := .close 13 0x8491846161988196869291826198928686328132613292712130
private theorem box12112_30_gram464_checked : box12112_30_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram463_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram464_run (by decide +kernel)

private def box12112_30_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram463_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_30_gram465_run0 : Option (Grid 12) := box12112_30_gram465_run0Rows.map Grid.ofRows
private theorem box12112_30_gram465_run0_eq : (box12112_30_gram463_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_30_gram465_run0 := by decide +kernel

private theorem box12112_30_gram465_run : box12112_30_gram463_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_30_gram465_run0 :=
  box12112_30_gram465_run0_eq

def box12112_30_gram465 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_30_gram465_checked : box12112_30_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram465_run (by decide +kernel)

def box12112_30_gram463 : Tree 12 := .split 5 0x91839362927172838132 2 3 (69231559370798) box12112_30_gram464 box12112_30_gram465
private theorem box12112_30_gram463_checked : box12112_30_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram462_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram463_run box12112_30_gram463_left_eq box12112_30_gram463_right_eq box12112_30_gram464_checked box12112_30_gram465_checked

private def box12112_30_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram462_right.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_30_gram466_run0 : Option (Grid 12) := box12112_30_gram466_run0Rows.map Grid.ofRows
private theorem box12112_30_gram466_run0_eq : (box12112_30_gram462_right.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_30_gram466_run0 := by decide +kernel

private theorem box12112_30_gram466_run : box12112_30_gram462_right.bind (run row12112Orientation.signs 2 0x92868632) = box12112_30_gram466_run0 :=
  box12112_30_gram466_run0_eq

private def box12112_30_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram466_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram466_left : Option (Grid 12) := box12112_30_gram466_leftRows.map Grid.ofRows
private theorem box12112_30_gram466_left_eq : splitChild? row12112Orientation.signs box12112_30_gram466_run0 0 0 2 3 (69231559370798) false = box12112_30_gram466_left := by decide +kernel

private def box12112_30_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram466_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram466_right : Option (Grid 12) := box12112_30_gram466_rightRows.map Grid.ofRows
private theorem box12112_30_gram466_right_eq : splitChild? row12112Orientation.signs box12112_30_gram466_run0 0 0 2 3 (69231559370798) true = box12112_30_gram466_right := by decide +kernel

private def box12112_30_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram466_left.bind (run row12112Orientation.signs 8 0x91848491846191828632813261322130))).map Grid.toRows)
private def box12112_30_gram467_run0 : Option (Grid 12) := box12112_30_gram467_run0Rows.map Grid.ofRows
private theorem box12112_30_gram467_run0_eq : (box12112_30_gram466_left.bind (run row12112Orientation.signs 8 0x91848491846191828632813261322130)) = box12112_30_gram467_run0 := by decide +kernel

private theorem box12112_30_gram467_run : box12112_30_gram466_left.bind (run row12112Orientation.signs 8 0x91848491846191828632813261322130) = box12112_30_gram467_run0 :=
  box12112_30_gram467_run0_eq

def box12112_30_gram467 : Tree 12 := .close 8 0x91848491846191828632813261322130
private theorem box12112_30_gram467_checked : box12112_30_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram467_run (by decide +kernel)

private def box12112_30_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram466_right.bind (run row12112Orientation.signs 15 0x632161988196869291829271619892867283718391828632813261322130))).map Grid.toRows)
private def box12112_30_gram468_run0 : Option (Grid 12) := box12112_30_gram468_run0Rows.map Grid.ofRows
private theorem box12112_30_gram468_run0_eq : (box12112_30_gram466_right.bind (run row12112Orientation.signs 15 0x632161988196869291829271619892867283718391828632813261322130)) = box12112_30_gram468_run0 := by decide +kernel

private theorem box12112_30_gram468_run : box12112_30_gram466_right.bind (run row12112Orientation.signs 15 0x632161988196869291829271619892867283718391828632813261322130) = box12112_30_gram468_run0 :=
  box12112_30_gram468_run0_eq

def box12112_30_gram468 : Tree 12 := .close 15 0x632161988196869291829271619892867283718391828632813261322130
private theorem box12112_30_gram468_checked : box12112_30_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram468_run (by decide +kernel)

def box12112_30_gram466 : Tree 12 := .split 2 0x92868632 2 3 (69231559370798) box12112_30_gram467 box12112_30_gram468
private theorem box12112_30_gram466_checked : box12112_30_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram466_run box12112_30_gram466_left_eq box12112_30_gram466_right_eq box12112_30_gram467_checked box12112_30_gram468_checked

def box12112_30_gram462 : Tree 12 := .split 1 0x8673 2 8 (-108467895340889) box12112_30_gram463 box12112_30_gram466
private theorem box12112_30_gram462_checked : box12112_30_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram458_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram462_run box12112_30_gram462_left_eq box12112_30_gram462_right_eq box12112_30_gram463_checked box12112_30_gram466_checked

def box12112_30_gram458 : Tree 12 := .split 4 0x8173713272832130 3 6 (-36849439290305) box12112_30_gram459 box12112_30_gram462
private theorem box12112_30_gram458_checked : box12112_30_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram457_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram458_run box12112_30_gram458_left_eq box12112_30_gram458_right_eq box12112_30_gram459_checked box12112_30_gram462_checked

private def box12112_30_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram457_right.bind (run row12112Orientation.signs 23 0x82969285956286326598829695628632927182969183936271329271728391837263936286326532813292712130))).map Grid.toRows)
private def box12112_30_gram469_run0 : Option (Grid 12) := box12112_30_gram469_run0Rows.map Grid.ofRows
private theorem box12112_30_gram469_run0_eq : (box12112_30_gram457_right.bind (run row12112Orientation.signs 23 0x82969285956286326598829695628632927182969183936271329271728391837263936286326532813292712130)) = box12112_30_gram469_run0 := by decide +kernel

private theorem box12112_30_gram469_run : box12112_30_gram457_right.bind (run row12112Orientation.signs 23 0x82969285956286326598829695628632927182969183936271329271728391837263936286326532813292712130) = box12112_30_gram469_run0 :=
  box12112_30_gram469_run0_eq

def box12112_30_gram469 : Tree 12 := .close 23 0x82969285956286326598829695628632927182969183936271329271728391837263936286326532813292712130
private theorem box12112_30_gram469_checked : box12112_30_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram457_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram469_run (by decide +kernel)

def box12112_30_gram457 : Tree 12 := .split 1 0x7283 2 3 (77102596854238) box12112_30_gram458 box12112_30_gram469
private theorem box12112_30_gram457_checked : box12112_30_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram456_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram457_run box12112_30_gram457_left_eq box12112_30_gram457_right_eq box12112_30_gram458_checked box12112_30_gram469_checked

private theorem box12112_30_gram470_run : box12112_30_gram456_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram456_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram456_right

private def box12112_30_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram456_right 0 0 2 3 (77102596854238) false).map Grid.toRows)
private def box12112_30_gram470_left : Option (Grid 12) := box12112_30_gram470_leftRows.map Grid.ofRows
private theorem box12112_30_gram470_left_eq : splitChild? row12112Orientation.signs box12112_30_gram456_right 0 0 2 3 (77102596854238) false = box12112_30_gram470_left := by decide +kernel

private def box12112_30_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram456_right 0 0 2 3 (77102596854238) true).map Grid.toRows)
private def box12112_30_gram470_right : Option (Grid 12) := box12112_30_gram470_rightRows.map Grid.ofRows
private theorem box12112_30_gram470_right_eq : splitChild? row12112Orientation.signs box12112_30_gram456_right 0 0 2 3 (77102596854238) true = box12112_30_gram470_right := by decide +kernel

private def box12112_30_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram470_left.bind (run row12112Orientation.signs 5 0x42105162865265322130))).map Grid.toRows)
private def box12112_30_gram471_run0 : Option (Grid 12) := box12112_30_gram471_run0Rows.map Grid.ofRows
private theorem box12112_30_gram471_run0_eq : (box12112_30_gram470_left.bind (run row12112Orientation.signs 5 0x42105162865265322130)) = box12112_30_gram471_run0 := by decide +kernel

private theorem box12112_30_gram471_run : box12112_30_gram470_left.bind (run row12112Orientation.signs 5 0x42105162865265322130) = box12112_30_gram471_run0 :=
  box12112_30_gram471_run0_eq

private def box12112_30_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram471_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram471_left : Option (Grid 12) := box12112_30_gram471_leftRows.map Grid.ofRows
private theorem box12112_30_gram471_left_eq : splitChild? row12112Orientation.signs box12112_30_gram471_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram471_left := by decide +kernel

private def box12112_30_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram471_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram471_right : Option (Grid 12) := box12112_30_gram471_rightRows.map Grid.ofRows
private theorem box12112_30_gram471_right_eq : splitChild? row12112Orientation.signs box12112_30_gram471_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram471_right := by decide +kernel

private theorem box12112_30_gram472_run : box12112_30_gram471_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram471_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram471_left

private def box12112_30_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram471_left 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram472_left : Option (Grid 12) := box12112_30_gram472_leftRows.map Grid.ofRows
private theorem box12112_30_gram472_left_eq : splitChild? row12112Orientation.signs box12112_30_gram471_left 0 0 2 8 (-86013174373093) false = box12112_30_gram472_left := by decide +kernel

private def box12112_30_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram471_left 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram472_right : Option (Grid 12) := box12112_30_gram472_rightRows.map Grid.ofRows
private theorem box12112_30_gram472_right_eq : splitChild? row12112Orientation.signs box12112_30_gram471_left 0 0 2 8 (-86013174373093) true = box12112_30_gram472_right := by decide +kernel

private def box12112_30_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram472_left.bind (run row12112Orientation.signs 9 0x849191829286728371836582538286328132))).map Grid.toRows)
private def box12112_30_gram473_run0 : Option (Grid 12) := box12112_30_gram473_run0Rows.map Grid.ofRows
private theorem box12112_30_gram473_run0_eq : (box12112_30_gram472_left.bind (run row12112Orientation.signs 9 0x849191829286728371836582538286328132)) = box12112_30_gram473_run0 := by decide +kernel

private theorem box12112_30_gram473_run : box12112_30_gram472_left.bind (run row12112Orientation.signs 9 0x849191829286728371836582538286328132) = box12112_30_gram473_run0 :=
  box12112_30_gram473_run0_eq

private def box12112_30_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram473_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram473_left : Option (Grid 12) := box12112_30_gram473_leftRows.map Grid.ofRows
private theorem box12112_30_gram473_left_eq : splitChild? row12112Orientation.signs box12112_30_gram473_run0 0 0 2 3 (69231559370798) false = box12112_30_gram473_left := by decide +kernel

private def box12112_30_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram473_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram473_right : Option (Grid 12) := box12112_30_gram473_rightRows.map Grid.ofRows
private theorem box12112_30_gram473_right_eq : splitChild? row12112Orientation.signs box12112_30_gram473_run0 0 0 2 3 (69231559370798) true = box12112_30_gram473_right := by decide +kernel

private def box12112_30_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram473_left.bind (run row12112Orientation.signs 14 0x80646483849143914081846191829362863281326132803260322130))).map Grid.toRows)
private def box12112_30_gram474_run0 : Option (Grid 12) := box12112_30_gram474_run0Rows.map Grid.ofRows
private theorem box12112_30_gram474_run0_eq : (box12112_30_gram473_left.bind (run row12112Orientation.signs 14 0x80646483849143914081846191829362863281326132803260322130)) = box12112_30_gram474_run0 := by decide +kernel

private theorem box12112_30_gram474_run : box12112_30_gram473_left.bind (run row12112Orientation.signs 14 0x80646483849143914081846191829362863281326132803260322130) = box12112_30_gram474_run0 :=
  box12112_30_gram474_run0_eq

def box12112_30_gram474 : Tree 12 := .close 14 0x80646483849143914081846191829362863281326132803260322130
private theorem box12112_30_gram474_checked : box12112_30_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram473_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram474_run (by decide +kernel)

private def box12112_30_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram473_right.bind (run row12112Orientation.signs 27 0x648084608640643043104086869264828491408192714251549692867283718391825182956286326532813251328032603292712130))).map Grid.toRows)
private def box12112_30_gram475_run0 : Option (Grid 12) := box12112_30_gram475_run0Rows.map Grid.ofRows
private theorem box12112_30_gram475_run0_eq : (box12112_30_gram473_right.bind (run row12112Orientation.signs 27 0x648084608640643043104086869264828491408192714251549692867283718391825182956286326532813251328032603292712130)) = box12112_30_gram475_run0 := by decide +kernel

private theorem box12112_30_gram475_run : box12112_30_gram473_right.bind (run row12112Orientation.signs 27 0x648084608640643043104086869264828491408192714251549692867283718391825182956286326532813251328032603292712130) = box12112_30_gram475_run0 :=
  box12112_30_gram475_run0_eq

def box12112_30_gram475 : Tree 12 := .close 27 0x648084608640643043104086869264828491408192714251549692867283718391825182956286326532813251328032603292712130
private theorem box12112_30_gram475_checked : box12112_30_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram473_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram475_run (by decide +kernel)

def box12112_30_gram473 : Tree 12 := .split 9 0x849191829286728371836582538286328132 2 3 (69231559370798) box12112_30_gram474 box12112_30_gram475
private theorem box12112_30_gram473_checked : box12112_30_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram472_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram473_run box12112_30_gram473_left_eq box12112_30_gram473_right_eq box12112_30_gram474_checked box12112_30_gram475_checked

private def box12112_30_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram472_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_30_gram476_run0 : Option (Grid 12) := box12112_30_gram476_run0Rows.map Grid.ofRows
private theorem box12112_30_gram476_run0_eq : (box12112_30_gram472_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_30_gram476_run0 := by decide +kernel

private theorem box12112_30_gram476_run : box12112_30_gram472_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_30_gram476_run0 :=
  box12112_30_gram476_run0_eq

def box12112_30_gram476 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_30_gram476_checked : box12112_30_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram472_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram476_run (by decide +kernel)

def box12112_30_gram472 : Tree 12 := .split 0 0x0 2 8 (-86013174373093) box12112_30_gram473 box12112_30_gram476
private theorem box12112_30_gram472_checked : box12112_30_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram471_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram472_run box12112_30_gram472_left_eq box12112_30_gram472_right_eq box12112_30_gram473_checked box12112_30_gram476_checked

private theorem box12112_30_gram477_run : box12112_30_gram471_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram471_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram471_right

private def box12112_30_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram471_right 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram477_left : Option (Grid 12) := box12112_30_gram477_leftRows.map Grid.ofRows
private theorem box12112_30_gram477_left_eq : splitChild? row12112Orientation.signs box12112_30_gram471_right 0 0 2 8 (-86013174373093) false = box12112_30_gram477_left := by decide +kernel

private def box12112_30_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram471_right 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram477_right : Option (Grid 12) := box12112_30_gram477_rightRows.map Grid.ofRows
private theorem box12112_30_gram477_right_eq : splitChild? row12112Orientation.signs box12112_30_gram471_right 0 0 2 8 (-86013174373093) true = box12112_30_gram477_right := by decide +kernel

private theorem box12112_30_gram478_run : box12112_30_gram477_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram477_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram477_left

private def box12112_30_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram477_left 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram478_left : Option (Grid 12) := box12112_30_gram478_leftRows.map Grid.ofRows
private theorem box12112_30_gram478_left_eq : splitChild? row12112Orientation.signs box12112_30_gram477_left 0 0 2 3 (69231559370798) false = box12112_30_gram478_left := by decide +kernel

private def box12112_30_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram477_left 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram478_right : Option (Grid 12) := box12112_30_gram478_rightRows.map Grid.ofRows
private theorem box12112_30_gram478_right_eq : splitChild? row12112Orientation.signs box12112_30_gram477_left 0 0 2 3 (69231559370798) true = box12112_30_gram478_right := by decide +kernel

private def box12112_30_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram478_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130))).map Grid.toRows)
private def box12112_30_gram479_run0 : Option (Grid 12) := box12112_30_gram479_run0Rows.map Grid.ofRows
private theorem box12112_30_gram479_run0_eq : (box12112_30_gram478_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130)) = box12112_30_gram479_run0 := by decide +kernel

private theorem box12112_30_gram479_run : box12112_30_gram478_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130) = box12112_30_gram479_run0 :=
  box12112_30_gram479_run0_eq

def box12112_30_gram479 : Tree 12 := .close 12 0x619491846483845391824381846153828632813261322130
private theorem box12112_30_gram479_checked : box12112_30_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram478_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram479_run (by decide +kernel)

private def box12112_30_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram478_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_30_gram480_run0 : Option (Grid 12) := box12112_30_gram480_run0Rows.map Grid.ofRows
private theorem box12112_30_gram480_run0_eq : (box12112_30_gram478_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_30_gram480_run0 := by decide +kernel

private theorem box12112_30_gram480_run : box12112_30_gram478_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_30_gram480_run0 :=
  box12112_30_gram480_run0_eq

def box12112_30_gram480 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_30_gram480_checked : box12112_30_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram478_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram480_run (by decide +kernel)

def box12112_30_gram478 : Tree 12 := .split 0 0x0 2 3 (69231559370798) box12112_30_gram479 box12112_30_gram480
private theorem box12112_30_gram478_checked : box12112_30_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram478_run box12112_30_gram478_left_eq box12112_30_gram478_right_eq box12112_30_gram479_checked box12112_30_gram480_checked

private def box12112_30_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram477_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_30_gram481_run0 : Option (Grid 12) := box12112_30_gram481_run0Rows.map Grid.ofRows
private theorem box12112_30_gram481_run0_eq : (box12112_30_gram477_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_30_gram481_run0 := by decide +kernel

private theorem box12112_30_gram481_run : box12112_30_gram477_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_30_gram481_run0 :=
  box12112_30_gram481_run0_eq

def box12112_30_gram481 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_30_gram481_checked : box12112_30_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram481_run (by decide +kernel)

def box12112_30_gram477 : Tree 12 := .split 0 0x0 2 8 (-86013174373093) box12112_30_gram478 box12112_30_gram481
private theorem box12112_30_gram477_checked : box12112_30_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram471_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram477_run box12112_30_gram477_left_eq box12112_30_gram477_right_eq box12112_30_gram478_checked box12112_30_gram481_checked

def box12112_30_gram471 : Tree 12 := .split 5 0x42105162865265322130 3 6 (-36849439290305) box12112_30_gram472 box12112_30_gram477
private theorem box12112_30_gram471_checked : box12112_30_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram470_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram471_run box12112_30_gram471_left_eq box12112_30_gram471_right_eq box12112_30_gram472_checked box12112_30_gram477_checked

private def box12112_30_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram470_right.bind (run row12112Orientation.signs 6 0x817371327032421072832130))).map Grid.toRows)
private def box12112_30_gram482_run0 : Option (Grid 12) := box12112_30_gram482_run0Rows.map Grid.ofRows
private theorem box12112_30_gram482_run0_eq : (box12112_30_gram470_right.bind (run row12112Orientation.signs 6 0x817371327032421072832130)) = box12112_30_gram482_run0 := by decide +kernel

private theorem box12112_30_gram482_run : box12112_30_gram470_right.bind (run row12112Orientation.signs 6 0x817371327032421072832130) = box12112_30_gram482_run0 :=
  box12112_30_gram482_run0_eq

private def box12112_30_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram482_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram482_left : Option (Grid 12) := box12112_30_gram482_leftRows.map Grid.ofRows
private theorem box12112_30_gram482_left_eq : splitChild? row12112Orientation.signs box12112_30_gram482_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram482_left := by decide +kernel

private def box12112_30_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram482_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram482_right : Option (Grid 12) := box12112_30_gram482_rightRows.map Grid.ofRows
private theorem box12112_30_gram482_right_eq : splitChild? row12112Orientation.signs box12112_30_gram482_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram482_right := by decide +kernel

private def box12112_30_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram482_left.bind (run row12112Orientation.signs 4 0x9271867361326032))).map Grid.toRows)
private def box12112_30_gram483_run0 : Option (Grid 12) := box12112_30_gram483_run0Rows.map Grid.ofRows
private theorem box12112_30_gram483_run0_eq : (box12112_30_gram482_left.bind (run row12112Orientation.signs 4 0x9271867361326032)) = box12112_30_gram483_run0 := by decide +kernel

private theorem box12112_30_gram483_run : box12112_30_gram482_left.bind (run row12112Orientation.signs 4 0x9271867361326032) = box12112_30_gram483_run0 :=
  box12112_30_gram483_run0_eq

private def box12112_30_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram483_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram483_left : Option (Grid 12) := box12112_30_gram483_leftRows.map Grid.ofRows
private theorem box12112_30_gram483_left_eq : splitChild? row12112Orientation.signs box12112_30_gram483_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram483_left := by decide +kernel

private def box12112_30_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram483_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram483_right : Option (Grid 12) := box12112_30_gram483_rightRows.map Grid.ofRows
private theorem box12112_30_gram483_right_eq : splitChild? row12112Orientation.signs box12112_30_gram483_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram483_right := by decide +kernel

private def box12112_30_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram483_left.bind (run row12112Orientation.signs 13 0x6310619881968692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_30_gram484_run0 : Option (Grid 12) := box12112_30_gram484_run0Rows.map Grid.ofRows
private theorem box12112_30_gram484_run0_eq : (box12112_30_gram483_left.bind (run row12112Orientation.signs 13 0x6310619881968692918292716198928672837183918286328132)) = box12112_30_gram484_run0 := by decide +kernel

private theorem box12112_30_gram484_run : box12112_30_gram483_left.bind (run row12112Orientation.signs 13 0x6310619881968692918292716198928672837183918286328132) = box12112_30_gram484_run0 :=
  box12112_30_gram484_run0_eq

def box12112_30_gram484 : Tree 12 := .close 13 0x6310619881968692918292716198928672837183918286328132
private theorem box12112_30_gram484_checked : box12112_30_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram483_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram484_run (by decide +kernel)

private def box12112_30_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram483_right.bind (run row12112Orientation.signs 22 0x8241843184214321429692866483849143918690918290829362906290719286718391829082863281328032))).map Grid.toRows)
private def box12112_30_gram485_run0 : Option (Grid 12) := box12112_30_gram485_run0Rows.map Grid.ofRows
private theorem box12112_30_gram485_run0_eq : (box12112_30_gram483_right.bind (run row12112Orientation.signs 22 0x8241843184214321429692866483849143918690918290829362906290719286718391829082863281328032)) = box12112_30_gram485_run0 := by decide +kernel

private theorem box12112_30_gram485_run : box12112_30_gram483_right.bind (run row12112Orientation.signs 22 0x8241843184214321429692866483849143918690918290829362906290719286718391829082863281328032) = box12112_30_gram485_run0 :=
  box12112_30_gram485_run0_eq

def box12112_30_gram485 : Tree 12 := .close 22 0x8241843184214321429692866483849143918690918290829362906290719286718391829082863281328032
private theorem box12112_30_gram485_checked : box12112_30_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram483_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram485_run (by decide +kernel)

def box12112_30_gram483 : Tree 12 := .split 4 0x9271867361326032 2 8 (-86013174373093) box12112_30_gram484 box12112_30_gram485
private theorem box12112_30_gram483_checked : box12112_30_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram482_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram483_run box12112_30_gram483_left_eq box12112_30_gram483_right_eq box12112_30_gram484_checked box12112_30_gram485_checked

private def box12112_30_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram482_right.bind (run row12112Orientation.signs 3 0x867361326032))).map Grid.toRows)
private def box12112_30_gram486_run0 : Option (Grid 12) := box12112_30_gram486_run0Rows.map Grid.ofRows
private theorem box12112_30_gram486_run0_eq : (box12112_30_gram482_right.bind (run row12112Orientation.signs 3 0x867361326032)) = box12112_30_gram486_run0 := by decide +kernel

private theorem box12112_30_gram486_run : box12112_30_gram482_right.bind (run row12112Orientation.signs 3 0x867361326032) = box12112_30_gram486_run0 :=
  box12112_30_gram486_run0_eq

private def box12112_30_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram486_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram486_left : Option (Grid 12) := box12112_30_gram486_leftRows.map Grid.ofRows
private theorem box12112_30_gram486_left_eq : splitChild? row12112Orientation.signs box12112_30_gram486_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram486_left := by decide +kernel

private def box12112_30_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram486_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram486_right : Option (Grid 12) := box12112_30_gram486_rightRows.map Grid.ofRows
private theorem box12112_30_gram486_right_eq : splitChild? row12112Orientation.signs box12112_30_gram486_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram486_right := by decide +kernel

private def box12112_30_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram486_left.bind (run row12112Orientation.signs 20 0x61946481869064808692908284919271907191829062803270329271928672837183806386328132))).map Grid.toRows)
private def box12112_30_gram487_run0 : Option (Grid 12) := box12112_30_gram487_run0Rows.map Grid.ofRows
private theorem box12112_30_gram487_run0_eq : (box12112_30_gram486_left.bind (run row12112Orientation.signs 20 0x61946481869064808692908284919271907191829062803270329271928672837183806386328132)) = box12112_30_gram487_run0 := by decide +kernel

private theorem box12112_30_gram487_run : box12112_30_gram486_left.bind (run row12112Orientation.signs 20 0x61946481869064808692908284919271907191829062803270329271928672837183806386328132) = box12112_30_gram487_run0 :=
  box12112_30_gram487_run0_eq

def box12112_30_gram487 : Tree 12 := .close 20 0x61946481869064808692908284919271907191829062803270329271928672837183806386328132
private theorem box12112_30_gram487_checked : box12112_30_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram486_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram487_run (by decide +kernel)

private def box12112_30_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram486_right.bind (run row12112Orientation.signs 4 0x9286428586328132))).map Grid.toRows)
private def box12112_30_gram488_run0 : Option (Grid 12) := box12112_30_gram488_run0Rows.map Grid.ofRows
private theorem box12112_30_gram488_run0_eq : (box12112_30_gram486_right.bind (run row12112Orientation.signs 4 0x9286428586328132)) = box12112_30_gram488_run0 := by decide +kernel

private theorem box12112_30_gram488_run : box12112_30_gram486_right.bind (run row12112Orientation.signs 4 0x9286428586328132) = box12112_30_gram488_run0 :=
  box12112_30_gram488_run0_eq

private def box12112_30_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram488_run0 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram488_left : Option (Grid 12) := box12112_30_gram488_leftRows.map Grid.ofRows
private theorem box12112_30_gram488_left_eq : splitChild? row12112Orientation.signs box12112_30_gram488_run0 0 0 2 3 (84973634337677) false = box12112_30_gram488_left := by decide +kernel

private def box12112_30_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram488_run0 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram488_right : Option (Grid 12) := box12112_30_gram488_rightRows.map Grid.ofRows
private theorem box12112_30_gram488_right_eq : splitChild? row12112Orientation.signs box12112_30_gram488_run0 0 0 2 3 (84973634337677) true = box12112_30_gram488_right := by decide +kernel

private def box12112_30_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram488_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_30_gram489_run0 : Option (Grid 12) := box12112_30_gram489_run0Rows.map Grid.ofRows
private theorem box12112_30_gram489_run0_eq : (box12112_30_gram488_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_30_gram489_run0 := by decide +kernel

private theorem box12112_30_gram489_run : box12112_30_gram488_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_30_gram489_run0 :=
  box12112_30_gram489_run0_eq

def box12112_30_gram489 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_30_gram489_checked : box12112_30_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram489_run (by decide +kernel)

private def box12112_30_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram488_right.bind (run row12112Orientation.signs 5 0x91849182813284212130))).map Grid.toRows)
private def box12112_30_gram490_run0 : Option (Grid 12) := box12112_30_gram490_run0Rows.map Grid.ofRows
private theorem box12112_30_gram490_run0_eq : (box12112_30_gram488_right.bind (run row12112Orientation.signs 5 0x91849182813284212130)) = box12112_30_gram490_run0 := by decide +kernel

private theorem box12112_30_gram490_run : box12112_30_gram488_right.bind (run row12112Orientation.signs 5 0x91849182813284212130) = box12112_30_gram490_run0 :=
  box12112_30_gram490_run0_eq

def box12112_30_gram490 : Tree 12 := .close 5 0x91849182813284212130
private theorem box12112_30_gram490_checked : box12112_30_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram490_run (by decide +kernel)

def box12112_30_gram488 : Tree 12 := .split 4 0x9286428586328132 2 3 (84973634337677) box12112_30_gram489 box12112_30_gram490
private theorem box12112_30_gram488_checked : box12112_30_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram486_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram488_run box12112_30_gram488_left_eq box12112_30_gram488_right_eq box12112_30_gram489_checked box12112_30_gram490_checked

def box12112_30_gram486 : Tree 12 := .split 3 0x867361326032 2 8 (-86013174373093) box12112_30_gram487 box12112_30_gram488
private theorem box12112_30_gram486_checked : box12112_30_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram482_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram486_run box12112_30_gram486_left_eq box12112_30_gram486_right_eq box12112_30_gram487_checked box12112_30_gram488_checked

def box12112_30_gram482 : Tree 12 := .split 6 0x817371327032421072832130 3 6 (-36849439290305) box12112_30_gram483 box12112_30_gram486
private theorem box12112_30_gram482_checked : box12112_30_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram470_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram482_run box12112_30_gram482_left_eq box12112_30_gram482_right_eq box12112_30_gram483_checked box12112_30_gram486_checked

def box12112_30_gram470 : Tree 12 := .split 0 0x0 2 3 (77102596854238) box12112_30_gram471 box12112_30_gram482
private theorem box12112_30_gram470_checked : box12112_30_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram456_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram470_run box12112_30_gram470_left_eq box12112_30_gram470_right_eq box12112_30_gram471_checked box12112_30_gram482_checked

def box12112_30_gram456 : Tree 12 := .split 3 0x613072636032 2 8 (-97240534856991) box12112_30_gram457 box12112_30_gram470
private theorem box12112_30_gram456_checked : box12112_30_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram456_run box12112_30_gram456_left_eq box12112_30_gram456_right_eq box12112_30_gram457_checked box12112_30_gram470_checked

def box12112_30_gram434 : Tree 12 := .split 0 0x0 3 6 (-48581038289651) box12112_30_gram435 box12112_30_gram456
theorem box12112_30_gram434_checked : box12112_30_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram434_run box12112_30_gram434_left_eq box12112_30_gram434_right_eq box12112_30_gram435_checked box12112_30_gram456_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
