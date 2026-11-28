module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram336_right.bind (run row12112Orientation.signs 18 0x213032107283213032102130321021303210213061203210425365826032823172302130))).map Grid.toRows)
private def box12112_9_gram434_run0 : Option (Grid 12) := box12112_9_gram434_run0Rows.map Grid.ofRows
private theorem box12112_9_gram434_run0_eq : (box12112_9_gram336_right.bind (run row12112Orientation.signs 18 0x213032107283213032102130321021303210213061203210425365826032823172302130)) = box12112_9_gram434_run0 := by decide +kernel

private theorem box12112_9_gram434_run : box12112_9_gram336_right.bind (run row12112Orientation.signs 18 0x213032107283213032102130321021303210213061203210425365826032823172302130) = box12112_9_gram434_run0 :=
  box12112_9_gram434_run0_eq

private def box12112_9_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram434_run0 0 0 3 6 (61209304010476) false).map Grid.toRows)
private def box12112_9_gram434_left : Option (Grid 12) := box12112_9_gram434_leftRows.map Grid.ofRows
private theorem box12112_9_gram434_left_eq : splitChild? row12112Orientation.signs box12112_9_gram434_run0 0 0 3 6 (61209304010476) false = box12112_9_gram434_left := by decide +kernel

private def box12112_9_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram434_run0 0 0 3 6 (61209304010476) true).map Grid.toRows)
private def box12112_9_gram434_right : Option (Grid 12) := box12112_9_gram434_rightRows.map Grid.ofRows
private theorem box12112_9_gram434_right_eq : splitChild? row12112Orientation.signs box12112_9_gram434_run0 0 0 3 6 (61209304010476) true = box12112_9_gram434_right := by decide +kernel

private def box12112_9_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram434_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_9_gram435_run0 : Option (Grid 12) := box12112_9_gram435_run0Rows.map Grid.ofRows
private theorem box12112_9_gram435_run0_eq : (box12112_9_gram434_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_9_gram435_run0 := by decide +kernel

private theorem box12112_9_gram435_run : box12112_9_gram434_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_9_gram435_run0 :=
  box12112_9_gram435_run0_eq

private def box12112_9_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram435_run0 0 0 3 6 (37138344233359) false).map Grid.toRows)
private def box12112_9_gram435_left : Option (Grid 12) := box12112_9_gram435_leftRows.map Grid.ofRows
private theorem box12112_9_gram435_left_eq : splitChild? row12112Orientation.signs box12112_9_gram435_run0 0 0 3 6 (37138344233359) false = box12112_9_gram435_left := by decide +kernel

private def box12112_9_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram435_run0 0 0 3 6 (37138344233359) true).map Grid.toRows)
private def box12112_9_gram435_right : Option (Grid 12) := box12112_9_gram435_rightRows.map Grid.ofRows
private theorem box12112_9_gram435_right_eq : splitChild? row12112Orientation.signs box12112_9_gram435_run0 0 0 3 6 (37138344233359) true = box12112_9_gram435_right := by decide +kernel

private def box12112_9_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram435_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_9_gram436_run0 : Option (Grid 12) := box12112_9_gram436_run0Rows.map Grid.ofRows
private theorem box12112_9_gram436_run0_eq : (box12112_9_gram435_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_9_gram436_run0 := by decide +kernel

private theorem box12112_9_gram436_run : box12112_9_gram435_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_9_gram436_run0 :=
  box12112_9_gram436_run0_eq

private def box12112_9_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram436_run0 0 0 2 8 (-132620312242519) false).map Grid.toRows)
private def box12112_9_gram436_left : Option (Grid 12) := box12112_9_gram436_leftRows.map Grid.ofRows
private theorem box12112_9_gram436_left_eq : splitChild? row12112Orientation.signs box12112_9_gram436_run0 0 0 2 8 (-132620312242519) false = box12112_9_gram436_left := by decide +kernel

private def box12112_9_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram436_run0 0 0 2 8 (-132620312242519) true).map Grid.toRows)
private def box12112_9_gram436_right : Option (Grid 12) := box12112_9_gram436_rightRows.map Grid.ofRows
private theorem box12112_9_gram436_right_eq : splitChild? row12112Orientation.signs box12112_9_gram436_run0 0 0 2 8 (-132620312242519) true = box12112_9_gram436_right := by decide +kernel

private def box12112_9_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram436_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram437_run0 : Option (Grid 12) := box12112_9_gram437_run0Rows.map Grid.ofRows
private theorem box12112_9_gram437_run0_eq : (box12112_9_gram436_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram437_run0 := by decide +kernel

private theorem box12112_9_gram437_run : box12112_9_gram436_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram437_run0 :=
  box12112_9_gram437_run0_eq

def box12112_9_gram437 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram437_checked : box12112_9_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram436_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram437_run (by decide +kernel)

private def box12112_9_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram436_right.bind (run row12112Orientation.signs 3 0x869292718132))).map Grid.toRows)
private def box12112_9_gram438_run0 : Option (Grid 12) := box12112_9_gram438_run0Rows.map Grid.ofRows
private theorem box12112_9_gram438_run0_eq : (box12112_9_gram436_right.bind (run row12112Orientation.signs 3 0x869292718132)) = box12112_9_gram438_run0 := by decide +kernel

private theorem box12112_9_gram438_run : box12112_9_gram436_right.bind (run row12112Orientation.signs 3 0x869292718132) = box12112_9_gram438_run0 :=
  box12112_9_gram438_run0_eq

private def box12112_9_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram438_run0 0 0 3 6 (25102864344801) false).map Grid.toRows)
private def box12112_9_gram438_left : Option (Grid 12) := box12112_9_gram438_leftRows.map Grid.ofRows
private theorem box12112_9_gram438_left_eq : splitChild? row12112Orientation.signs box12112_9_gram438_run0 0 0 3 6 (25102864344801) false = box12112_9_gram438_left := by decide +kernel

private def box12112_9_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram438_run0 0 0 3 6 (25102864344801) true).map Grid.toRows)
private def box12112_9_gram438_right : Option (Grid 12) := box12112_9_gram438_rightRows.map Grid.ofRows
private theorem box12112_9_gram438_right_eq : splitChild? row12112Orientation.signs box12112_9_gram438_run0 0 0 3 6 (25102864344801) true = box12112_9_gram438_right := by decide +kernel

private def box12112_9_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram438_left.bind (run row12112Orientation.signs 32 0x632060988096908680639052907186909183506395826582956293629052928650639582907186907063927190719031768391837063956293628632763265326032))).map Grid.toRows)
private def box12112_9_gram439_run0 : Option (Grid 12) := box12112_9_gram439_run0Rows.map Grid.ofRows
private theorem box12112_9_gram439_run0_eq : (box12112_9_gram438_left.bind (run row12112Orientation.signs 32 0x632060988096908680639052907186909183506395826582956293629052928650639582907186907063927190719031768391837063956293628632763265326032)) = box12112_9_gram439_run0 := by decide +kernel

private def box12112_9_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram439_run0.bind (run row12112Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12112_9_gram439_run32 : Option (Grid 12) := box12112_9_gram439_run32Rows.map Grid.ofRows
private theorem box12112_9_gram439_run32_eq : (box12112_9_gram439_run0.bind (run row12112Orientation.signs 1 0x6320)) = box12112_9_gram439_run32 := by decide +kernel

private theorem box12112_9_gram439_run : box12112_9_gram438_left.bind (run row12112Orientation.signs 33 0x632060988096908680639052907186909183506395826582956293629052928650639582907186907063927190719031768391837063956293628632763265326032) = box12112_9_gram439_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x632060988096908680639052907186909183506395826582956293629052928650639582907186907063927190719031768391837063956293628632763265326032 box12112_9_gram439_run0_eq (box12112_9_gram439_run32_eq)

def box12112_9_gram439 : Tree 12 := .close 33 0x632060988096908680639052907186909183506395826582956293629052928650639582907186907063927190719031768391837063956293628632763265326032
private theorem box12112_9_gram439_checked : box12112_9_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram438_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram439_run (by decide +kernel)

private def box12112_9_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram438_right.bind (run row12112Orientation.signs 9 0x403143919071706376839183936290626032))).map Grid.toRows)
private def box12112_9_gram440_run0 : Option (Grid 12) := box12112_9_gram440_run0Rows.map Grid.ofRows
private theorem box12112_9_gram440_run0_eq : (box12112_9_gram438_right.bind (run row12112Orientation.signs 9 0x403143919071706376839183936290626032)) = box12112_9_gram440_run0 := by decide +kernel

private theorem box12112_9_gram440_run : box12112_9_gram438_right.bind (run row12112Orientation.signs 9 0x403143919071706376839183936290626032) = box12112_9_gram440_run0 :=
  box12112_9_gram440_run0_eq

private def box12112_9_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram440_run0 0 0 2 3 (88827399720628) false).map Grid.toRows)
private def box12112_9_gram440_left : Option (Grid 12) := box12112_9_gram440_leftRows.map Grid.ofRows
private theorem box12112_9_gram440_left_eq : splitChild? row12112Orientation.signs box12112_9_gram440_run0 0 0 2 3 (88827399720628) false = box12112_9_gram440_left := by decide +kernel

private def box12112_9_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram440_run0 0 0 2 3 (88827399720628) true).map Grid.toRows)
private def box12112_9_gram440_right : Option (Grid 12) := box12112_9_gram440_rightRows.map Grid.ofRows
private theorem box12112_9_gram440_right_eq : splitChild? row12112Orientation.signs box12112_9_gram440_run0 0 0 2 3 (88827399720628) true = box12112_9_gram440_right := by decide +kernel

private def box12112_9_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram440_left.bind (run row12112Orientation.signs 19 0x9164649164816430918381638491439186909183936290628152813261325132603292712130))).map Grid.toRows)
private def box12112_9_gram441_run0 : Option (Grid 12) := box12112_9_gram441_run0Rows.map Grid.ofRows
private theorem box12112_9_gram441_run0_eq : (box12112_9_gram440_left.bind (run row12112Orientation.signs 19 0x9164649164816430918381638491439186909183936290628152813261325132603292712130)) = box12112_9_gram441_run0 := by decide +kernel

private theorem box12112_9_gram441_run : box12112_9_gram440_left.bind (run row12112Orientation.signs 19 0x9164649164816430918381638491439186909183936290628152813261325132603292712130) = box12112_9_gram441_run0 :=
  box12112_9_gram441_run0_eq

def box12112_9_gram441 : Tree 12 := .close 19 0x9164649164816430918381638491439186909183936290628152813261325132603292712130
private theorem box12112_9_gram441_checked : box12112_9_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram441_run (by decide +kernel)

private def box12112_9_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram440_right.bind (run row12112Orientation.signs 4 0x8296928686329271))).map Grid.toRows)
private def box12112_9_gram442_run0 : Option (Grid 12) := box12112_9_gram442_run0Rows.map Grid.ofRows
private theorem box12112_9_gram442_run0_eq : (box12112_9_gram440_right.bind (run row12112Orientation.signs 4 0x8296928686329271)) = box12112_9_gram442_run0 := by decide +kernel

private theorem box12112_9_gram442_run : box12112_9_gram440_right.bind (run row12112Orientation.signs 4 0x8296928686329271) = box12112_9_gram442_run0 :=
  box12112_9_gram442_run0_eq

def box12112_9_gram442 : Tree 12 := .close 4 0x8296928686329271
private theorem box12112_9_gram442_checked : box12112_9_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram442_run (by decide +kernel)

def box12112_9_gram440 : Tree 12 := .split 9 0x403143919071706376839183936290626032 2 3 (88827399720628) box12112_9_gram441 box12112_9_gram442
private theorem box12112_9_gram440_checked : box12112_9_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram440_run box12112_9_gram440_left_eq box12112_9_gram440_right_eq box12112_9_gram441_checked box12112_9_gram442_checked

def box12112_9_gram438 : Tree 12 := .split 3 0x869292718132 3 6 (25102864344801) box12112_9_gram439 box12112_9_gram440
private theorem box12112_9_gram438_checked : box12112_9_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram436_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram438_run box12112_9_gram438_left_eq box12112_9_gram438_right_eq box12112_9_gram439_checked box12112_9_gram440_checked

def box12112_9_gram436 : Tree 12 := .split 1 0x8632 2 8 (-132620312242519) box12112_9_gram437 box12112_9_gram438
private theorem box12112_9_gram436_checked : box12112_9_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram435_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram436_run box12112_9_gram436_left_eq box12112_9_gram436_right_eq box12112_9_gram437_checked box12112_9_gram438_checked

private def box12112_9_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram435_right.bind (run row12112Orientation.signs 3 0x8673b1626132))).map Grid.toRows)
private def box12112_9_gram443_run0 : Option (Grid 12) := box12112_9_gram443_run0Rows.map Grid.ofRows
private theorem box12112_9_gram443_run0_eq : (box12112_9_gram435_right.bind (run row12112Orientation.signs 3 0x8673b1626132)) = box12112_9_gram443_run0 := by decide +kernel

private theorem box12112_9_gram443_run : box12112_9_gram435_right.bind (run row12112Orientation.signs 3 0x8673b1626132) = box12112_9_gram443_run0 :=
  box12112_9_gram443_run0_eq

private def box12112_9_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram443_run0 0 0 2 8 (-132620312242519) false).map Grid.toRows)
private def box12112_9_gram443_left : Option (Grid 12) := box12112_9_gram443_leftRows.map Grid.ofRows
private theorem box12112_9_gram443_left_eq : splitChild? row12112Orientation.signs box12112_9_gram443_run0 0 0 2 8 (-132620312242519) false = box12112_9_gram443_left := by decide +kernel

private def box12112_9_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram443_run0 0 0 2 8 (-132620312242519) true).map Grid.toRows)
private def box12112_9_gram443_right : Option (Grid 12) := box12112_9_gram443_rightRows.map Grid.ofRows
private theorem box12112_9_gram443_right_eq : splitChild? row12112Orientation.signs box12112_9_gram443_run0 0 0 2 8 (-132620312242519) true = box12112_9_gram443_right := by decide +kernel

private def box12112_9_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram443_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram444_run0 : Option (Grid 12) := box12112_9_gram444_run0Rows.map Grid.ofRows
private theorem box12112_9_gram444_run0_eq : (box12112_9_gram443_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram444_run0 := by decide +kernel

private theorem box12112_9_gram444_run : box12112_9_gram443_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram444_run0 :=
  box12112_9_gram444_run0_eq

def box12112_9_gram444 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram444_checked : box12112_9_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram443_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram444_run (by decide +kernel)

private def box12112_9_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram443_right.bind (run row12112Orientation.signs 3 0x927172858132))).map Grid.toRows)
private def box12112_9_gram445_run0 : Option (Grid 12) := box12112_9_gram445_run0Rows.map Grid.ofRows
private theorem box12112_9_gram445_run0_eq : (box12112_9_gram443_right.bind (run row12112Orientation.signs 3 0x927172858132)) = box12112_9_gram445_run0 := by decide +kernel

private theorem box12112_9_gram445_run : box12112_9_gram443_right.bind (run row12112Orientation.signs 3 0x927172858132) = box12112_9_gram445_run0 :=
  box12112_9_gram445_run0_eq

private def box12112_9_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram445_run0 0 0 3 6 (49173824121917) false).map Grid.toRows)
private def box12112_9_gram445_left : Option (Grid 12) := box12112_9_gram445_leftRows.map Grid.ofRows
private theorem box12112_9_gram445_left_eq : splitChild? row12112Orientation.signs box12112_9_gram445_run0 0 0 3 6 (49173824121917) false = box12112_9_gram445_left := by decide +kernel

private def box12112_9_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram445_run0 0 0 3 6 (49173824121917) true).map Grid.toRows)
private def box12112_9_gram445_right : Option (Grid 12) := box12112_9_gram445_rightRows.map Grid.ofRows
private theorem box12112_9_gram445_right_eq : splitChild? row12112Orientation.signs box12112_9_gram445_run0 0 0 3 6 (49173824121917) true = box12112_9_gram445_right := by decide +kernel

private def box12112_9_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram445_left.bind (run row12112Orientation.signs 10 0x4031869043919071918370639362906276326032))).map Grid.toRows)
private def box12112_9_gram446_run0 : Option (Grid 12) := box12112_9_gram446_run0Rows.map Grid.ofRows
private theorem box12112_9_gram446_run0_eq : (box12112_9_gram445_left.bind (run row12112Orientation.signs 10 0x4031869043919071918370639362906276326032)) = box12112_9_gram446_run0 := by decide +kernel

private theorem box12112_9_gram446_run : box12112_9_gram445_left.bind (run row12112Orientation.signs 10 0x4031869043919071918370639362906276326032) = box12112_9_gram446_run0 :=
  box12112_9_gram446_run0_eq

private def box12112_9_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram446_run0 0 0 2 3 (88827399720628) false).map Grid.toRows)
private def box12112_9_gram446_left : Option (Grid 12) := box12112_9_gram446_leftRows.map Grid.ofRows
private theorem box12112_9_gram446_left_eq : splitChild? row12112Orientation.signs box12112_9_gram446_run0 0 0 2 3 (88827399720628) false = box12112_9_gram446_left := by decide +kernel

private def box12112_9_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram446_run0 0 0 2 3 (88827399720628) true).map Grid.toRows)
private def box12112_9_gram446_right : Option (Grid 12) := box12112_9_gram446_rightRows.map Grid.ofRows
private theorem box12112_9_gram446_right_eq : splitChild? row12112Orientation.signs box12112_9_gram446_run0 0 0 2 3 (88827399720628) true = box12112_9_gram446_right := by decide +kernel

private def box12112_9_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram446_left.bind (run row12112Orientation.signs 9 0x619464304391918393628132613260322130))).map Grid.toRows)
private def box12112_9_gram447_run0 : Option (Grid 12) := box12112_9_gram447_run0Rows.map Grid.ofRows
private theorem box12112_9_gram447_run0_eq : (box12112_9_gram446_left.bind (run row12112Orientation.signs 9 0x619464304391918393628132613260322130)) = box12112_9_gram447_run0 := by decide +kernel

private theorem box12112_9_gram447_run : box12112_9_gram446_left.bind (run row12112Orientation.signs 9 0x619464304391918393628132613260322130) = box12112_9_gram447_run0 :=
  box12112_9_gram447_run0_eq

def box12112_9_gram447 : Tree 12 := .close 9 0x619464304391918393628132613260322130
private theorem box12112_9_gram447_checked : box12112_9_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram446_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram447_run (by decide +kernel)

private def box12112_9_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram446_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132))).map Grid.toRows)
private def box12112_9_gram448_run0 : Option (Grid 12) := box12112_9_gram448_run0Rows.map Grid.ofRows
private theorem box12112_9_gram448_run0_eq : (box12112_9_gram446_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132)) = box12112_9_gram448_run0 := by decide +kernel

private theorem box12112_9_gram448_run : box12112_9_gram446_right.bind (run row12112Orientation.signs 7 0x6198819691839362863281326132) = box12112_9_gram448_run0 :=
  box12112_9_gram448_run0_eq

def box12112_9_gram448 : Tree 12 := .close 7 0x6198819691839362863281326132
private theorem box12112_9_gram448_checked : box12112_9_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram446_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram448_run (by decide +kernel)

def box12112_9_gram446 : Tree 12 := .split 10 0x4031869043919071918370639362906276326032 2 3 (88827399720628) box12112_9_gram447 box12112_9_gram448
private theorem box12112_9_gram446_checked : box12112_9_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram446_run box12112_9_gram446_left_eq box12112_9_gram446_right_eq box12112_9_gram447_checked box12112_9_gram448_checked

private def box12112_9_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram445_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3728690b263b3729071b2637063b37276839183b263936290626032))).map Grid.toRows)
private def box12112_9_gram449_run0 : Option (Grid 12) := box12112_9_gram449_run0Rows.map Grid.ofRows
private theorem box12112_9_gram449_run0_eq : (box12112_9_gram445_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3728690b263b3729071b2637063b37276839183b263936290626032)) = box12112_9_gram449_run0 := by decide +kernel

private theorem box12112_9_gram449_run : box12112_9_gram445_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3728690b263b3729071b2637063b37276839183b263936290626032) = box12112_9_gram449_run0 :=
  box12112_9_gram449_run0_eq

private def box12112_9_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram449_run0 0 0 2 3 (88827399720628) false).map Grid.toRows)
private def box12112_9_gram449_left : Option (Grid 12) := box12112_9_gram449_leftRows.map Grid.ofRows
private theorem box12112_9_gram449_left_eq : splitChild? row12112Orientation.signs box12112_9_gram449_run0 0 0 2 3 (88827399720628) false = box12112_9_gram449_left := by decide +kernel

private def box12112_9_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram449_run0 0 0 2 3 (88827399720628) true).map Grid.toRows)
private def box12112_9_gram449_right : Option (Grid 12) := box12112_9_gram449_rightRows.map Grid.ofRows
private theorem box12112_9_gram449_right_eq : splitChild? row12112Orientation.signs box12112_9_gram449_run0 0 0 2 3 (88827399720628) true = box12112_9_gram449_right := by decide +kernel

private def box12112_9_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram449_left.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a194728391837183b563b263b372b17293628152653251322130))).map Grid.toRows)
private def box12112_9_gram450_run0 : Option (Grid 12) := box12112_9_gram450_run0Rows.map Grid.ofRows
private theorem box12112_9_gram450_run0_eq : (box12112_9_gram449_left.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a194728391837183b563b263b372b17293628152653251322130)) = box12112_9_gram450_run0 := by decide +kernel

private theorem box12112_9_gram450_run : box12112_9_gram449_left.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a194728391837183b563b263b372b17293628152653251322130) = box12112_9_gram450_run0 :=
  box12112_9_gram450_run0_eq

def box12112_9_gram450 : Tree 12 := .close 28 0xa1b2b1a2b172a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5a194728391837183b563b263b372b17293628152653251322130
private theorem box12112_9_gram450_checked : box12112_9_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram449_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram450_run (by decide +kernel)

private def box12112_9_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram449_right.bind (run row12112Orientation.signs 16 0x9183816386929362927132106198819692867283918393628632813261322130))).map Grid.toRows)
private def box12112_9_gram451_run0 : Option (Grid 12) := box12112_9_gram451_run0Rows.map Grid.ofRows
private theorem box12112_9_gram451_run0_eq : (box12112_9_gram449_right.bind (run row12112Orientation.signs 16 0x9183816386929362927132106198819692867283918393628632813261322130)) = box12112_9_gram451_run0 := by decide +kernel

private theorem box12112_9_gram451_run : box12112_9_gram449_right.bind (run row12112Orientation.signs 16 0x9183816386929362927132106198819692867283918393628632813261322130) = box12112_9_gram451_run0 :=
  box12112_9_gram451_run0_eq

def box12112_9_gram451 : Tree 12 := .close 16 0x9183816386929362927132106198819692867283918393628632813261322130
private theorem box12112_9_gram451_checked : box12112_9_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram449_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram451_run (by decide +kernel)

def box12112_9_gram449 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b3728690b263b3729071b2637063b37276839183b263936290626032 2 3 (88827399720628) box12112_9_gram450 box12112_9_gram451
private theorem box12112_9_gram449_checked : box12112_9_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram445_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram449_run box12112_9_gram449_left_eq box12112_9_gram449_right_eq box12112_9_gram450_checked box12112_9_gram451_checked

def box12112_9_gram445 : Tree 12 := .split 3 0x927172858132 3 6 (49173824121917) box12112_9_gram446 box12112_9_gram449
private theorem box12112_9_gram445_checked : box12112_9_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram443_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram445_run box12112_9_gram445_left_eq box12112_9_gram445_right_eq box12112_9_gram446_checked box12112_9_gram449_checked

def box12112_9_gram443 : Tree 12 := .split 3 0x8673b1626132 2 8 (-132620312242519) box12112_9_gram444 box12112_9_gram445
private theorem box12112_9_gram443_checked : box12112_9_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram435_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram443_run box12112_9_gram443_left_eq box12112_9_gram443_right_eq box12112_9_gram444_checked box12112_9_gram445_checked

def box12112_9_gram435 : Tree 12 := .split 6 0x752151325120506365326032 3 6 (37138344233359) box12112_9_gram436 box12112_9_gram443
private theorem box12112_9_gram435_checked : box12112_9_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram434_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram435_run box12112_9_gram435_left_eq box12112_9_gram435_right_eq box12112_9_gram436_checked box12112_9_gram443_checked

private def box12112_9_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram434_right.bind (run row12112Orientation.signs 7 0x9172752151325120506365326032))).map Grid.toRows)
private def box12112_9_gram452_run0 : Option (Grid 12) := box12112_9_gram452_run0Rows.map Grid.ofRows
private theorem box12112_9_gram452_run0_eq : (box12112_9_gram434_right.bind (run row12112Orientation.signs 7 0x9172752151325120506365326032)) = box12112_9_gram452_run0 := by decide +kernel

private theorem box12112_9_gram452_run : box12112_9_gram434_right.bind (run row12112Orientation.signs 7 0x9172752151325120506365326032) = box12112_9_gram452_run0 :=
  box12112_9_gram452_run0_eq

private def box12112_9_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram452_run0 0 0 3 6 (85280263787593) false).map Grid.toRows)
private def box12112_9_gram452_left : Option (Grid 12) := box12112_9_gram452_leftRows.map Grid.ofRows
private theorem box12112_9_gram452_left_eq : splitChild? row12112Orientation.signs box12112_9_gram452_run0 0 0 3 6 (85280263787593) false = box12112_9_gram452_left := by decide +kernel

private def box12112_9_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram452_run0 0 0 3 6 (85280263787593) true).map Grid.toRows)
private def box12112_9_gram452_right : Option (Grid 12) := box12112_9_gram452_rightRows.map Grid.ofRows
private theorem box12112_9_gram452_right_eq : splitChild? row12112Orientation.signs box12112_9_gram452_run0 0 0 3 6 (85280263787593) true = box12112_9_gram452_right := by decide +kernel

private def box12112_9_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram452_left.bind (run row12112Orientation.signs 3 0x9271b120b063))).map Grid.toRows)
private def box12112_9_gram453_run0 : Option (Grid 12) := box12112_9_gram453_run0Rows.map Grid.ofRows
private theorem box12112_9_gram453_run0_eq : (box12112_9_gram452_left.bind (run row12112Orientation.signs 3 0x9271b120b063)) = box12112_9_gram453_run0 := by decide +kernel

private theorem box12112_9_gram453_run : box12112_9_gram452_left.bind (run row12112Orientation.signs 3 0x9271b120b063) = box12112_9_gram453_run0 :=
  box12112_9_gram453_run0_eq

private def box12112_9_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram453_run0 0 0 2 8 (-132620312242519) false).map Grid.toRows)
private def box12112_9_gram453_left : Option (Grid 12) := box12112_9_gram453_leftRows.map Grid.ofRows
private theorem box12112_9_gram453_left_eq : splitChild? row12112Orientation.signs box12112_9_gram453_run0 0 0 2 8 (-132620312242519) false = box12112_9_gram453_left := by decide +kernel

private def box12112_9_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram453_run0 0 0 2 8 (-132620312242519) true).map Grid.toRows)
private def box12112_9_gram453_right : Option (Grid 12) := box12112_9_gram453_rightRows.map Grid.ofRows
private theorem box12112_9_gram453_right_eq : splitChild? row12112Orientation.signs box12112_9_gram453_run0 0 0 2 8 (-132620312242519) true = box12112_9_gram453_right := by decide +kernel

private def box12112_9_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram453_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram454_run0 : Option (Grid 12) := box12112_9_gram454_run0Rows.map Grid.ofRows
private theorem box12112_9_gram454_run0_eq : (box12112_9_gram453_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram454_run0 := by decide +kernel

private theorem box12112_9_gram454_run : box12112_9_gram453_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram454_run0 :=
  box12112_9_gram454_run0_eq

def box12112_9_gram454 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram454_checked : box12112_9_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram453_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram454_run (by decide +kernel)

private def box12112_9_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram453_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_9_gram455_run0 : Option (Grid 12) := box12112_9_gram455_run0Rows.map Grid.ofRows
private theorem box12112_9_gram455_run0_eq : (box12112_9_gram453_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_9_gram455_run0 := by decide +kernel

private theorem box12112_9_gram455_run : box12112_9_gram453_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_9_gram455_run0 :=
  box12112_9_gram455_run0_eq

private def box12112_9_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram455_run0 0 0 3 6 (73244783899034) false).map Grid.toRows)
private def box12112_9_gram455_left : Option (Grid 12) := box12112_9_gram455_leftRows.map Grid.ofRows
private theorem box12112_9_gram455_left_eq : splitChild? row12112Orientation.signs box12112_9_gram455_run0 0 0 3 6 (73244783899034) false = box12112_9_gram455_left := by decide +kernel

private def box12112_9_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram455_run0 0 0 3 6 (73244783899034) true).map Grid.toRows)
private def box12112_9_gram455_right : Option (Grid 12) := box12112_9_gram455_rightRows.map Grid.ofRows
private theorem box12112_9_gram455_right_eq : splitChild? row12112Orientation.signs box12112_9_gram455_run0 0 0 3 6 (73244783899034) true = box12112_9_gram455_right := by decide +kernel

private def box12112_9_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram455_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b2634391936291626132))).map Grid.toRows)
private def box12112_9_gram456_run0 : Option (Grid 12) := box12112_9_gram456_run0Rows.map Grid.ofRows
private theorem box12112_9_gram456_run0_eq : (box12112_9_gram455_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b2634391936291626132)) = box12112_9_gram456_run0 := by decide +kernel

private theorem box12112_9_gram456_run : box12112_9_gram455_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b2634391936291626132) = box12112_9_gram456_run0 :=
  box12112_9_gram456_run0_eq

private def box12112_9_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram456_run0 0 0 2 3 (88827399720628) false).map Grid.toRows)
private def box12112_9_gram456_left : Option (Grid 12) := box12112_9_gram456_leftRows.map Grid.ofRows
private theorem box12112_9_gram456_left_eq : splitChild? row12112Orientation.signs box12112_9_gram456_run0 0 0 2 3 (88827399720628) false = box12112_9_gram456_left := by decide +kernel

private def box12112_9_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram456_run0 0 0 2 3 (88827399720628) true).map Grid.toRows)
private def box12112_9_gram456_right : Option (Grid 12) := box12112_9_gram456_rightRows.map Grid.ofRows
private theorem box12112_9_gram456_right_eq : splitChild? row12112Orientation.signs box12112_9_gram456_run0 0 0 2 3 (88827399720628) true = box12112_9_gram456_right := by decide +kernel

private def box12112_9_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram456_left.bind (run row12112Orientation.signs 30 0xb42142a5b1a4b263b372b172a152b432a2b143915461b3214210b1a57285a19472837183b563b263b372b17293629162815265326132513275212130))).map Grid.toRows)
private def box12112_9_gram457_run0 : Option (Grid 12) := box12112_9_gram457_run0Rows.map Grid.ofRows
private theorem box12112_9_gram457_run0_eq : (box12112_9_gram456_left.bind (run row12112Orientation.signs 30 0xb42142a5b1a4b263b372b172a152b432a2b143915461b3214210b1a57285a19472837183b563b263b372b17293629162815265326132513275212130)) = box12112_9_gram457_run0 := by decide +kernel

private theorem box12112_9_gram457_run : box12112_9_gram456_left.bind (run row12112Orientation.signs 30 0xb42142a5b1a4b263b372b172a152b432a2b143915461b3214210b1a57285a19472837183b563b263b372b17293629162815265326132513275212130) = box12112_9_gram457_run0 :=
  box12112_9_gram457_run0_eq

def box12112_9_gram457 : Tree 12 := .close 30 0xb42142a5b1a4b263b372b172a152b432a2b143915461b3214210b1a57285a19472837183b563b263b372b17293629162815265326132513275212130
private theorem box12112_9_gram457_checked : box12112_9_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram456_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram457_run (by decide +kernel)

private def box12112_9_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram456_right.bind (run row12112Orientation.signs 18 0x6194645154ba6532b4324391421032109183b5634253b372936265328132613251322130))).map Grid.toRows)
private def box12112_9_gram458_run0 : Option (Grid 12) := box12112_9_gram458_run0Rows.map Grid.ofRows
private theorem box12112_9_gram458_run0_eq : (box12112_9_gram456_right.bind (run row12112Orientation.signs 18 0x6194645154ba6532b4324391421032109183b5634253b372936265328132613251322130)) = box12112_9_gram458_run0 := by decide +kernel

private theorem box12112_9_gram458_run : box12112_9_gram456_right.bind (run row12112Orientation.signs 18 0x6194645154ba6532b4324391421032109183b5634253b372936265328132613251322130) = box12112_9_gram458_run0 :=
  box12112_9_gram458_run0_eq

def box12112_9_gram458 : Tree 12 := .close 18 0x6194645154ba6532b4324391421032109183b5634253b372936265328132613251322130
private theorem box12112_9_gram458_checked : box12112_9_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram456_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram458_run (by decide +kernel)

def box12112_9_gram456 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b3724031b2634391936291626132 2 3 (88827399720628) box12112_9_gram457 box12112_9_gram458
private theorem box12112_9_gram456_checked : box12112_9_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram456_run box12112_9_gram456_left_eq box12112_9_gram456_right_eq box12112_9_gram457_checked box12112_9_gram458_checked

private def box12112_9_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram455_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724031b263b3724391b263b372936292717683b26391626132))).map Grid.toRows)
private def box12112_9_gram459_run0 : Option (Grid 12) := box12112_9_gram459_run0Rows.map Grid.ofRows
private theorem box12112_9_gram459_run0_eq : (box12112_9_gram455_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724031b263b3724391b263b372936292717683b26391626132)) = box12112_9_gram459_run0 := by decide +kernel

private theorem box12112_9_gram459_run : box12112_9_gram455_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724031b263b3724391b263b372936292717683b26391626132) = box12112_9_gram459_run0 :=
  box12112_9_gram459_run0_eq

private def box12112_9_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram459_run0 0 0 2 3 (88827399720628) false).map Grid.toRows)
private def box12112_9_gram459_left : Option (Grid 12) := box12112_9_gram459_leftRows.map Grid.ofRows
private theorem box12112_9_gram459_left_eq : splitChild? row12112Orientation.signs box12112_9_gram459_run0 0 0 2 3 (88827399720628) false = box12112_9_gram459_left := by decide +kernel

private def box12112_9_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram459_run0 0 0 2 3 (88827399720628) true).map Grid.toRows)
private def box12112_9_gram459_right : Option (Grid 12) := box12112_9_gram459_rightRows.map Grid.ofRows
private theorem box12112_9_gram459_right_eq : splitChild? row12112Orientation.signs box12112_9_gram459_run0 0 0 2 3 (88827399720628) true = box12112_9_gram459_right := by decide +kernel

private def box12112_9_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram459_left.bind (run row12112Orientation.signs 19 0xb1a4b172a152b432a2b143914210b1a5a194b563b263b372b172936291626532613251322130))).map Grid.toRows)
private def box12112_9_gram460_run0 : Option (Grid 12) := box12112_9_gram460_run0Rows.map Grid.ofRows
private theorem box12112_9_gram460_run0_eq : (box12112_9_gram459_left.bind (run row12112Orientation.signs 19 0xb1a4b172a152b432a2b143914210b1a5a194b563b263b372b172936291626532613251322130)) = box12112_9_gram460_run0 := by decide +kernel

private theorem box12112_9_gram460_run : box12112_9_gram459_left.bind (run row12112Orientation.signs 19 0xb1a4b172a152b432a2b143914210b1a5a194b563b263b372b172936291626532613251322130) = box12112_9_gram460_run0 :=
  box12112_9_gram460_run0_eq

def box12112_9_gram460 : Tree 12 := .close 19 0xb1a4b172a152b432a2b143914210b1a5a194b563b263b372b172936291626532613251322130
private theorem box12112_9_gram460_checked : box12112_9_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram459_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram460_run (by decide +kernel)

private def box12112_9_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram459_right.bind (run row12112Orientation.signs 32 0x326442b34263b3726451432142302130321054ba4296409672857283b563b263b3726532b4326432613251326032907140317521432121304210321072837183b26370634253b372916290628132613260322130))).map Grid.toRows)
private def box12112_9_gram461_run0 : Option (Grid 12) := box12112_9_gram461_run0Rows.map Grid.ofRows
private theorem box12112_9_gram461_run0_eq : (box12112_9_gram459_right.bind (run row12112Orientation.signs 32 0x326442b34263b3726451432142302130321054ba4296409672857283b563b263b3726532b4326432613251326032907140317521432121304210321072837183b26370634253b372916290628132613260322130)) = box12112_9_gram461_run0 := by decide +kernel

private def box12112_9_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram461_run0.bind (run row12112Orientation.signs 10 0x326442b34263b3726451432142302130321054ba))).map Grid.toRows)
private def box12112_9_gram461_run32 : Option (Grid 12) := box12112_9_gram461_run32Rows.map Grid.ofRows
private theorem box12112_9_gram461_run32_eq : (box12112_9_gram461_run0.bind (run row12112Orientation.signs 10 0x326442b34263b3726451432142302130321054ba)) = box12112_9_gram461_run32 := by decide +kernel

private theorem box12112_9_gram461_run : box12112_9_gram459_right.bind (run row12112Orientation.signs 42 0x326442b34263b3726451432142302130321054ba4296409672857283b563b263b3726532b4326432613251326032907140317521432121304210321072837183b26370634253b372916290628132613260322130) = box12112_9_gram461_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x326442b34263b3726451432142302130321054ba4296409672857283b563b263b3726532b4326432613251326032907140317521432121304210321072837183b26370634253b372916290628132613260322130 box12112_9_gram461_run0_eq (box12112_9_gram461_run32_eq)

def box12112_9_gram461 : Tree 12 := .close 42 0x326442b34263b3726451432142302130321054ba4296409672857283b563b263b3726532b4326432613251326032907140317521432121304210321072837183b26370634253b372916290628132613260322130
private theorem box12112_9_gram461_checked : box12112_9_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram459_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram461_run (by decide +kernel)

def box12112_9_gram459 : Tree 12 := .split 16 0xb263b372b263b3724031b263b3724391b263b372936292717683b26391626132 2 3 (88827399720628) box12112_9_gram460 box12112_9_gram461
private theorem box12112_9_gram459_checked : box12112_9_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram459_run box12112_9_gram459_left_eq box12112_9_gram459_right_eq box12112_9_gram460_checked box12112_9_gram461_checked

def box12112_9_gram455 : Tree 12 := .split 1 0x7285 3 6 (73244783899034) box12112_9_gram456 box12112_9_gram459
private theorem box12112_9_gram455_checked : box12112_9_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram453_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram455_run box12112_9_gram455_left_eq box12112_9_gram455_right_eq box12112_9_gram456_checked box12112_9_gram459_checked

def box12112_9_gram453 : Tree 12 := .split 3 0x9271b120b063 2 8 (-132620312242519) box12112_9_gram454 box12112_9_gram455
private theorem box12112_9_gram453_checked : box12112_9_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram452_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram453_run box12112_9_gram453_left_eq box12112_9_gram453_right_eq box12112_9_gram454_checked box12112_9_gram455_checked

private def box12112_9_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram452_right.bind (run row12112Orientation.signs 3 0x9271b120b063))).map Grid.toRows)
private def box12112_9_gram462_run0 : Option (Grid 12) := box12112_9_gram462_run0Rows.map Grid.ofRows
private theorem box12112_9_gram462_run0_eq : (box12112_9_gram452_right.bind (run row12112Orientation.signs 3 0x9271b120b063)) = box12112_9_gram462_run0 := by decide +kernel

private theorem box12112_9_gram462_run : box12112_9_gram452_right.bind (run row12112Orientation.signs 3 0x9271b120b063) = box12112_9_gram462_run0 :=
  box12112_9_gram462_run0_eq

private def box12112_9_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram462_run0 0 0 2 8 (-132620312242519) false).map Grid.toRows)
private def box12112_9_gram462_left : Option (Grid 12) := box12112_9_gram462_leftRows.map Grid.ofRows
private theorem box12112_9_gram462_left_eq : splitChild? row12112Orientation.signs box12112_9_gram462_run0 0 0 2 8 (-132620312242519) false = box12112_9_gram462_left := by decide +kernel

private def box12112_9_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram462_run0 0 0 2 8 (-132620312242519) true).map Grid.toRows)
private def box12112_9_gram462_right : Option (Grid 12) := box12112_9_gram462_rightRows.map Grid.ofRows
private theorem box12112_9_gram462_right_eq : splitChild? row12112Orientation.signs box12112_9_gram462_run0 0 0 2 8 (-132620312242519) true = box12112_9_gram462_right := by decide +kernel

private def box12112_9_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram462_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram463_run0 : Option (Grid 12) := box12112_9_gram463_run0Rows.map Grid.ofRows
private theorem box12112_9_gram463_run0_eq : (box12112_9_gram462_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram463_run0 := by decide +kernel

private theorem box12112_9_gram463_run : box12112_9_gram462_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram463_run0 :=
  box12112_9_gram463_run0_eq

def box12112_9_gram463 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram463_checked : box12112_9_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram462_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram463_run (by decide +kernel)

private def box12112_9_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram462_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_9_gram464_run0 : Option (Grid 12) := box12112_9_gram464_run0Rows.map Grid.ofRows
private theorem box12112_9_gram464_run0_eq : (box12112_9_gram462_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_9_gram464_run0 := by decide +kernel

private theorem box12112_9_gram464_run : box12112_9_gram462_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_9_gram464_run0 :=
  box12112_9_gram464_run0_eq

private def box12112_9_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram464_run0 0 0 3 6 (97315743676151) false).map Grid.toRows)
private def box12112_9_gram464_left : Option (Grid 12) := box12112_9_gram464_leftRows.map Grid.ofRows
private theorem box12112_9_gram464_left_eq : splitChild? row12112Orientation.signs box12112_9_gram464_run0 0 0 3 6 (97315743676151) false = box12112_9_gram464_left := by decide +kernel

private def box12112_9_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram464_run0 0 0 3 6 (97315743676151) true).map Grid.toRows)
private def box12112_9_gram464_right : Option (Grid 12) := box12112_9_gram464_rightRows.map Grid.ofRows
private theorem box12112_9_gram464_right_eq : splitChild? row12112Orientation.signs box12112_9_gram464_run0 0 0 3 6 (97315743676151) true = box12112_9_gram464_right := by decide +kernel

private def box12112_9_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram464_left.bind (run row12112Orientation.signs 11 0x4210b263b37240314391a1947683b263936291626132))).map Grid.toRows)
private def box12112_9_gram465_run0 : Option (Grid 12) := box12112_9_gram465_run0Rows.map Grid.ofRows
private theorem box12112_9_gram465_run0_eq : (box12112_9_gram464_left.bind (run row12112Orientation.signs 11 0x4210b263b37240314391a1947683b263936291626132)) = box12112_9_gram465_run0 := by decide +kernel

private theorem box12112_9_gram465_run : box12112_9_gram464_left.bind (run row12112Orientation.signs 11 0x4210b263b37240314391a1947683b263936291626132) = box12112_9_gram465_run0 :=
  box12112_9_gram465_run0_eq

private def box12112_9_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram465_run0 0 0 2 3 (88827399720628) false).map Grid.toRows)
private def box12112_9_gram465_left : Option (Grid 12) := box12112_9_gram465_leftRows.map Grid.ofRows
private theorem box12112_9_gram465_left_eq : splitChild? row12112Orientation.signs box12112_9_gram465_run0 0 0 2 3 (88827399720628) false = box12112_9_gram465_left := by decide +kernel

private def box12112_9_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram465_run0 0 0 2 3 (88827399720628) true).map Grid.toRows)
private def box12112_9_gram465_right : Option (Grid 12) := box12112_9_gram465_rightRows.map Grid.ofRows
private theorem box12112_9_gram465_right_eq : splitChild? row12112Orientation.signs box12112_9_gram465_run0 0 0 2 3 (88827399720628) true = box12112_9_gram465_right := by decide +kernel

private def box12112_9_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram465_left.bind (run row12112Orientation.signs 23 0xb1a4b172a152b432a2b1432142304210b1a57183b563b2637263b372b172b3628152653281325132403143212130))).map Grid.toRows)
private def box12112_9_gram466_run0 : Option (Grid 12) := box12112_9_gram466_run0Rows.map Grid.ofRows
private theorem box12112_9_gram466_run0_eq : (box12112_9_gram465_left.bind (run row12112Orientation.signs 23 0xb1a4b172a152b432a2b1432142304210b1a57183b563b2637263b372b172b3628152653281325132403143212130)) = box12112_9_gram466_run0 := by decide +kernel

private theorem box12112_9_gram466_run : box12112_9_gram465_left.bind (run row12112Orientation.signs 23 0xb1a4b172a152b432a2b1432142304210b1a57183b563b2637263b372b172b3628152653281325132403143212130) = box12112_9_gram466_run0 :=
  box12112_9_gram466_run0_eq

def box12112_9_gram466 : Tree 12 := .close 23 0xb1a4b172a152b432a2b1432142304210b1a57183b563b2637263b372b172b3628152653281325132403143212130
private theorem box12112_9_gram466_checked : box12112_9_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram465_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram466_run (by decide +kernel)

private def box12112_9_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram465_right.bind (run row12112Orientation.signs 32 0xb194b463b972b372b172b962b362b43292714321649097806430423021303210429672857283b263706376b2b372b36291629062643261326032907140317521432121304210321072837183b26370634253b3729162813260322130))).map Grid.toRows)
private def box12112_9_gram467_run0 : Option (Grid 12) := box12112_9_gram467_run0Rows.map Grid.ofRows
private theorem box12112_9_gram467_run0_eq : (box12112_9_gram465_right.bind (run row12112Orientation.signs 32 0xb194b463b972b372b172b962b362b43292714321649097806430423021303210429672857283b263706376b2b372b36291629062643261326032907140317521432121304210321072837183b26370634253b3729162813260322130)) = box12112_9_gram467_run0 := by decide +kernel

private def box12112_9_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram467_run0.bind (run row12112Orientation.signs 14 0xb194b463b972b372b172b962b362b432927143216490978064304230))).map Grid.toRows)
private def box12112_9_gram467_run32 : Option (Grid 12) := box12112_9_gram467_run32Rows.map Grid.ofRows
private theorem box12112_9_gram467_run32_eq : (box12112_9_gram467_run0.bind (run row12112Orientation.signs 14 0xb194b463b972b372b172b962b362b432927143216490978064304230)) = box12112_9_gram467_run32 := by decide +kernel

private theorem box12112_9_gram467_run : box12112_9_gram465_right.bind (run row12112Orientation.signs 46 0xb194b463b972b372b172b962b362b43292714321649097806430423021303210429672857283b263706376b2b372b36291629062643261326032907140317521432121304210321072837183b26370634253b3729162813260322130) = box12112_9_gram467_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb194b463b972b372b172b962b362b43292714321649097806430423021303210429672857283b263706376b2b372b36291629062643261326032907140317521432121304210321072837183b26370634253b3729162813260322130 box12112_9_gram467_run0_eq (box12112_9_gram467_run32_eq)

def box12112_9_gram467 : Tree 12 := .close 46 0xb194b463b972b372b172b962b362b43292714321649097806430423021303210429672857283b263706376b2b372b36291629062643261326032907140317521432121304210321072837183b26370634253b3729162813260322130
private theorem box12112_9_gram467_checked : box12112_9_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram465_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram467_run (by decide +kernel)

def box12112_9_gram465 : Tree 12 := .split 11 0x4210b263b37240314391a1947683b263936291626132 2 3 (88827399720628) box12112_9_gram466 box12112_9_gram467
private theorem box12112_9_gram465_checked : box12112_9_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram464_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram465_run box12112_9_gram465_left_eq box12112_9_gram465_right_eq box12112_9_gram466_checked box12112_9_gram467_checked

private def box12112_9_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram464_right.bind (run row12112Orientation.signs 24 0xb3624391b263b372b362b263b372b362b263b372b3629362927172857563b2637263b372a1947683b263916265326132))).map Grid.toRows)
private def box12112_9_gram468_run0 : Option (Grid 12) := box12112_9_gram468_run0Rows.map Grid.ofRows
private theorem box12112_9_gram468_run0_eq : (box12112_9_gram464_right.bind (run row12112Orientation.signs 24 0xb3624391b263b372b362b263b372b362b263b372b3629362927172857563b2637263b372a1947683b263916265326132)) = box12112_9_gram468_run0 := by decide +kernel

private theorem box12112_9_gram468_run : box12112_9_gram464_right.bind (run row12112Orientation.signs 24 0xb3624391b263b372b362b263b372b362b263b372b3629362927172857563b2637263b372a1947683b263916265326132) = box12112_9_gram468_run0 :=
  box12112_9_gram468_run0_eq

private def box12112_9_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram468_run0 0 0 2 3 (88827399720628) false).map Grid.toRows)
private def box12112_9_gram468_left : Option (Grid 12) := box12112_9_gram468_leftRows.map Grid.ofRows
private theorem box12112_9_gram468_left_eq : splitChild? row12112Orientation.signs box12112_9_gram468_run0 0 0 2 3 (88827399720628) false = box12112_9_gram468_left := by decide +kernel

private def box12112_9_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram468_run0 0 0 2 3 (88827399720628) true).map Grid.toRows)
private def box12112_9_gram468_right : Option (Grid 12) := box12112_9_gram468_rightRows.map Grid.ofRows
private theorem box12112_9_gram468_right_eq : splitChild? row12112Orientation.signs box12112_9_gram468_run0 0 0 2 3 (88827399720628) true = box12112_9_gram468_right := by decide +kernel

private def box12112_9_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram468_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130))).map Grid.toRows)
private def box12112_9_gram469_run0 : Option (Grid 12) := box12112_9_gram469_run0Rows.map Grid.ofRows
private theorem box12112_9_gram469_run0_eq : (box12112_9_gram468_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130)) = box12112_9_gram469_run0 := by decide +kernel

private theorem box12112_9_gram469_run : box12112_9_gram468_left.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130) = box12112_9_gram469_run0 :=
  box12112_9_gram469_run0_eq

def box12112_9_gram469 : Tree 12 := .close 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172b362653251322130
private theorem box12112_9_gram469_checked : box12112_9_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram468_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram469_run (by decide +kernel)

private def box12112_9_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram468_right.bind (run row12112Orientation.signs 23 0xb1a4b172a152b4325132a2b142b1432142302130421032107283b2634253b372b172b362b1324031432121304210))).map Grid.toRows)
private def box12112_9_gram470_run0 : Option (Grid 12) := box12112_9_gram470_run0Rows.map Grid.ofRows
private theorem box12112_9_gram470_run0_eq : (box12112_9_gram468_right.bind (run row12112Orientation.signs 23 0xb1a4b172a152b4325132a2b142b1432142302130421032107283b2634253b372b172b362b1324031432121304210)) = box12112_9_gram470_run0 := by decide +kernel

private theorem box12112_9_gram470_run : box12112_9_gram468_right.bind (run row12112Orientation.signs 23 0xb1a4b172a152b4325132a2b142b1432142302130421032107283b2634253b372b172b362b1324031432121304210) = box12112_9_gram470_run0 :=
  box12112_9_gram470_run0_eq

def box12112_9_gram470 : Tree 12 := .close 23 0xb1a4b172a152b4325132a2b142b1432142302130421032107283b2634253b372b172b362b1324031432121304210
private theorem box12112_9_gram470_checked : box12112_9_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram468_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram470_run (by decide +kernel)

def box12112_9_gram468 : Tree 12 := .split 24 0xb3624391b263b372b362b263b372b362b263b372b3629362927172857563b2637263b372a1947683b263916265326132 2 3 (88827399720628) box12112_9_gram469 box12112_9_gram470
private theorem box12112_9_gram468_checked : box12112_9_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram464_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram468_run box12112_9_gram468_left_eq box12112_9_gram468_right_eq box12112_9_gram469_checked box12112_9_gram470_checked

def box12112_9_gram464 : Tree 12 := .split 1 0x7285 3 6 (97315743676151) box12112_9_gram465 box12112_9_gram468
private theorem box12112_9_gram464_checked : box12112_9_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram464_run box12112_9_gram464_left_eq box12112_9_gram464_right_eq box12112_9_gram465_checked box12112_9_gram468_checked

def box12112_9_gram462 : Tree 12 := .split 3 0x9271b120b063 2 8 (-132620312242519) box12112_9_gram463 box12112_9_gram464
private theorem box12112_9_gram462_checked : box12112_9_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram452_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram462_run box12112_9_gram462_left_eq box12112_9_gram462_right_eq box12112_9_gram463_checked box12112_9_gram464_checked

def box12112_9_gram452 : Tree 12 := .split 7 0x9172752151325120506365326032 3 6 (85280263787593) box12112_9_gram453 box12112_9_gram462
private theorem box12112_9_gram452_checked : box12112_9_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram452_run box12112_9_gram452_left_eq box12112_9_gram452_right_eq box12112_9_gram453_checked box12112_9_gram462_checked

def box12112_9_gram434 : Tree 12 := .split 18 0x213032107283213032102130321021303210213061203210425365826032823172302130 3 6 (61209304010476) box12112_9_gram435 box12112_9_gram452
theorem box12112_9_gram434_checked : box12112_9_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram434_run box12112_9_gram434_left_eq box12112_9_gram434_right_eq box12112_9_gram435_checked box12112_9_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
