module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram434_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_16_gram435_run0 : Option (Grid 12) := box12112_16_gram435_run0Rows.map Grid.ofRows
private theorem box12112_16_gram435_run0_eq : (box12112_16_gram434_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_16_gram435_run0 := by decide +kernel

private theorem box12112_16_gram435_run : box12112_16_gram434_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_16_gram435_run0 :=
  box12112_16_gram435_run0_eq

private def box12112_16_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram435_run0 0 0 2 3 (47677021683513) false).map Grid.toRows)
private def box12112_16_gram435_left : Option (Grid 12) := box12112_16_gram435_leftRows.map Grid.ofRows
private theorem box12112_16_gram435_left_eq : splitChild? row12112Orientation.signs box12112_16_gram435_run0 0 0 2 3 (47677021683513) false = box12112_16_gram435_left := by decide +kernel

private def box12112_16_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram435_run0 0 0 2 3 (47677021683513) true).map Grid.toRows)
private def box12112_16_gram435_right : Option (Grid 12) := box12112_16_gram435_rightRows.map Grid.ofRows
private theorem box12112_16_gram435_right_eq : splitChild? row12112Orientation.signs box12112_16_gram435_run0 0 0 2 3 (47677021683513) true = box12112_16_gram435_right := by decide +kernel

private def box12112_16_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram435_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_16_gram436_run0 : Option (Grid 12) := box12112_16_gram436_run0Rows.map Grid.ofRows
private theorem box12112_16_gram436_run0_eq : (box12112_16_gram435_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_16_gram436_run0 := by decide +kernel

private theorem box12112_16_gram436_run : box12112_16_gram435_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_16_gram436_run0 :=
  box12112_16_gram436_run0_eq

private def box12112_16_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram436_run0 0 0 3 6 (39803604224388) false).map Grid.toRows)
private def box12112_16_gram436_left : Option (Grid 12) := box12112_16_gram436_leftRows.map Grid.ofRows
private theorem box12112_16_gram436_left_eq : splitChild? row12112Orientation.signs box12112_16_gram436_run0 0 0 3 6 (39803604224388) false = box12112_16_gram436_left := by decide +kernel

private def box12112_16_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram436_run0 0 0 3 6 (39803604224388) true).map Grid.toRows)
private def box12112_16_gram436_right : Option (Grid 12) := box12112_16_gram436_rightRows.map Grid.ofRows
private theorem box12112_16_gram436_right_eq : splitChild? row12112Orientation.signs box12112_16_gram436_run0 0 0 3 6 (39803604224388) true = box12112_16_gram436_right := by decide +kernel

private def box12112_16_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram436_left.bind (run row12112Orientation.signs 5 0x75635162763265326132))).map Grid.toRows)
private def box12112_16_gram437_run0 : Option (Grid 12) := box12112_16_gram437_run0Rows.map Grid.ofRows
private theorem box12112_16_gram437_run0_eq : (box12112_16_gram436_left.bind (run row12112Orientation.signs 5 0x75635162763265326132)) = box12112_16_gram437_run0 := by decide +kernel

private theorem box12112_16_gram437_run : box12112_16_gram436_left.bind (run row12112Orientation.signs 5 0x75635162763265326132) = box12112_16_gram437_run0 :=
  box12112_16_gram437_run0_eq

private def box12112_16_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram437_run0 0 0 2 8 (-183840956603774) false).map Grid.toRows)
private def box12112_16_gram437_left : Option (Grid 12) := box12112_16_gram437_leftRows.map Grid.ofRows
private theorem box12112_16_gram437_left_eq : splitChild? row12112Orientation.signs box12112_16_gram437_run0 0 0 2 8 (-183840956603774) false = box12112_16_gram437_left := by decide +kernel

private def box12112_16_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram437_run0 0 0 2 8 (-183840956603774) true).map Grid.toRows)
private def box12112_16_gram437_right : Option (Grid 12) := box12112_16_gram437_rightRows.map Grid.ofRows
private theorem box12112_16_gram437_right_eq : splitChild? row12112Orientation.signs box12112_16_gram437_run0 0 0 2 8 (-183840956603774) true = box12112_16_gram437_right := by decide +kernel

private def box12112_16_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram437_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_16_gram438_run0 : Option (Grid 12) := box12112_16_gram438_run0Rows.map Grid.ofRows
private theorem box12112_16_gram438_run0_eq : (box12112_16_gram437_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_16_gram438_run0 := by decide +kernel

private theorem box12112_16_gram438_run : box12112_16_gram437_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_16_gram438_run0 :=
  box12112_16_gram438_run0_eq

def box12112_16_gram438 : Tree 12 := .close 1 0x8120
private theorem box12112_16_gram438_checked : box12112_16_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram437_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram438_run (by decide +kernel)

private def box12112_16_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram437_right.bind (run row12112Orientation.signs 3 0xa28572855082))).map Grid.toRows)
private def box12112_16_gram439_run0 : Option (Grid 12) := box12112_16_gram439_run0Rows.map Grid.ofRows
private theorem box12112_16_gram439_run0_eq : (box12112_16_gram437_right.bind (run row12112Orientation.signs 3 0xa28572855082)) = box12112_16_gram439_run0 := by decide +kernel

private theorem box12112_16_gram439_run : box12112_16_gram437_right.bind (run row12112Orientation.signs 3 0xa28572855082) = box12112_16_gram439_run0 :=
  box12112_16_gram439_run0_eq

private def box12112_16_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram439_run0 0 0 2 3 (34954028040802) false).map Grid.toRows)
private def box12112_16_gram439_left : Option (Grid 12) := box12112_16_gram439_leftRows.map Grid.ofRows
private theorem box12112_16_gram439_left_eq : splitChild? row12112Orientation.signs box12112_16_gram439_run0 0 0 2 3 (34954028040802) false = box12112_16_gram439_left := by decide +kernel

private def box12112_16_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram439_run0 0 0 2 3 (34954028040802) true).map Grid.toRows)
private def box12112_16_gram439_right : Option (Grid 12) := box12112_16_gram439_rightRows.map Grid.ofRows
private theorem box12112_16_gram439_right_eq : splitChild? row12112Orientation.signs box12112_16_gram439_run0 0 0 2 3 (34954028040802) true = box12112_16_gram439_right := by decide +kernel

private def box12112_16_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram439_left.bind (run row12112Orientation.signs 7 0xb173713242107285728375322130))).map Grid.toRows)
private def box12112_16_gram440_run0 : Option (Grid 12) := box12112_16_gram440_run0Rows.map Grid.ofRows
private theorem box12112_16_gram440_run0_eq : (box12112_16_gram439_left.bind (run row12112Orientation.signs 7 0xb173713242107285728375322130)) = box12112_16_gram440_run0 := by decide +kernel

private theorem box12112_16_gram440_run : box12112_16_gram439_left.bind (run row12112Orientation.signs 7 0xb173713242107285728375322130) = box12112_16_gram440_run0 :=
  box12112_16_gram440_run0_eq

private def box12112_16_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram440_run0 0 0 3 6 (27866141072741) false).map Grid.toRows)
private def box12112_16_gram440_left : Option (Grid 12) := box12112_16_gram440_leftRows.map Grid.ofRows
private theorem box12112_16_gram440_left_eq : splitChild? row12112Orientation.signs box12112_16_gram440_run0 0 0 3 6 (27866141072741) false = box12112_16_gram440_left := by decide +kernel

private def box12112_16_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram440_run0 0 0 3 6 (27866141072741) true).map Grid.toRows)
private def box12112_16_gram440_right : Option (Grid 12) := box12112_16_gram440_rightRows.map Grid.ofRows
private theorem box12112_16_gram440_right_eq : splitChild? row12112Orientation.signs box12112_16_gram440_run0 0 0 3 6 (27866141072741) true = box12112_16_gram440_right := by decide +kernel

private def box12112_16_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram440_left.bind (run row12112Orientation.signs 25 0xb063b37254bab563b263b372b263b372b263b372b263b372b263b372a05272857563b2635163865350627632653261326032))).map Grid.toRows)
private def box12112_16_gram441_run0 : Option (Grid 12) := box12112_16_gram441_run0Rows.map Grid.ofRows
private theorem box12112_16_gram441_run0_eq : (box12112_16_gram440_left.bind (run row12112Orientation.signs 25 0xb063b37254bab563b263b372b263b372b263b372b263b372b263b372a05272857563b2635163865350627632653261326032)) = box12112_16_gram441_run0 := by decide +kernel

private theorem box12112_16_gram441_run : box12112_16_gram440_left.bind (run row12112Orientation.signs 25 0xb063b37254bab563b263b372b263b372b263b372b263b372b263b372a05272857563b2635163865350627632653261326032) = box12112_16_gram441_run0 :=
  box12112_16_gram441_run0_eq

private def box12112_16_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram441_run0 0 0 2 8 (-172297390731940) false).map Grid.toRows)
private def box12112_16_gram441_left : Option (Grid 12) := box12112_16_gram441_leftRows.map Grid.ofRows
private theorem box12112_16_gram441_left_eq : splitChild? row12112Orientation.signs box12112_16_gram441_run0 0 0 2 8 (-172297390731940) false = box12112_16_gram441_left := by decide +kernel

private def box12112_16_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram441_run0 0 0 2 8 (-172297390731940) true).map Grid.toRows)
private def box12112_16_gram441_right : Option (Grid 12) := box12112_16_gram441_rightRows.map Grid.ofRows
private theorem box12112_16_gram441_right_eq : splitChild? row12112Orientation.signs box12112_16_gram441_run0 0 0 2 8 (-172297390731940) true = box12112_16_gram441_right := by decide +kernel

private def box12112_16_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram441_left.bind (run row12112Orientation.signs 28 0xb1a5a194b56351635382b37291726532b13271323280a1505130a0b89286a8b5728575837283b563516386535382b08250828062b8328632))).map Grid.toRows)
private def box12112_16_gram442_run0 : Option (Grid 12) := box12112_16_gram442_run0Rows.map Grid.ofRows
private theorem box12112_16_gram442_run0_eq : (box12112_16_gram441_left.bind (run row12112Orientation.signs 28 0xb1a5a194b56351635382b37291726532b13271323280a1505130a0b89286a8b5728575837283b563516386535382b08250828062b8328632)) = box12112_16_gram442_run0 := by decide +kernel

private theorem box12112_16_gram442_run : box12112_16_gram441_left.bind (run row12112Orientation.signs 28 0xb1a5a194b56351635382b37291726532b13271323280a1505130a0b89286a8b5728575837283b563516386535382b08250828062b8328632) = box12112_16_gram442_run0 :=
  box12112_16_gram442_run0_eq

def box12112_16_gram442 : Tree 12 := .close 28 0xb1a5a194b56351635382b37291726532b13271323280a1505130a0b89286a8b5728575837283b563516386535382b08250828062b8328632
private theorem box12112_16_gram442_checked : box12112_16_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram441_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram442_run (by decide +kernel)

private def box12112_16_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram441_right.bind (run row12112Orientation.signs 28 0xb1a4a154b432b132431054ba4296b432643242314031431043b2b3724251405154bab4324251431054ba9265b563b263b372405172855082))).map Grid.toRows)
private def box12112_16_gram443_run0 : Option (Grid 12) := box12112_16_gram443_run0Rows.map Grid.ofRows
private theorem box12112_16_gram443_run0_eq : (box12112_16_gram441_right.bind (run row12112Orientation.signs 28 0xb1a4a154b432b132431054ba4296b432643242314031431043b2b3724251405154bab4324251431054ba9265b563b263b372405172855082)) = box12112_16_gram443_run0 := by decide +kernel

private theorem box12112_16_gram443_run : box12112_16_gram441_right.bind (run row12112Orientation.signs 28 0xb1a4a154b432b132431054ba4296b432643242314031431043b2b3724251405154bab4324251431054ba9265b563b263b372405172855082) = box12112_16_gram443_run0 :=
  box12112_16_gram443_run0_eq

def box12112_16_gram443 : Tree 12 := .close 28 0xb1a4a154b432b132431054ba4296b432643242314031431043b2b3724251405154bab4324251431054ba9265b563b263b372405172855082
private theorem box12112_16_gram443_checked : box12112_16_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram441_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram443_run (by decide +kernel)

def box12112_16_gram441 : Tree 12 := .split 25 0xb063b37254bab563b263b372b263b372b263b372b263b372b263b372a05272857563b2635163865350627632653261326032 2 8 (-172297390731940) box12112_16_gram442 box12112_16_gram443
private theorem box12112_16_gram441_checked : box12112_16_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram440_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram441_run box12112_16_gram441_left_eq box12112_16_gram441_right_eq box12112_16_gram442_checked box12112_16_gram443_checked

private def box12112_16_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram440_right.bind (run row12112Orientation.signs 18 0xa8b554bab563b372b263b372b832b263b372b263b372b263b372b2635163506365326132))).map Grid.toRows)
private def box12112_16_gram444_run0 : Option (Grid 12) := box12112_16_gram444_run0Rows.map Grid.ofRows
private theorem box12112_16_gram444_run0_eq : (box12112_16_gram440_right.bind (run row12112Orientation.signs 18 0xa8b554bab563b372b263b372b832b263b372b263b372b263b372b2635163506365326132)) = box12112_16_gram444_run0 := by decide +kernel

private theorem box12112_16_gram444_run : box12112_16_gram440_right.bind (run row12112Orientation.signs 18 0xa8b554bab563b372b263b372b832b263b372b263b372b263b372b2635163506365326132) = box12112_16_gram444_run0 :=
  box12112_16_gram444_run0_eq

private def box12112_16_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram444_run0 0 0 2 8 (-172297390731940) false).map Grid.toRows)
private def box12112_16_gram444_left : Option (Grid 12) := box12112_16_gram444_leftRows.map Grid.ofRows
private theorem box12112_16_gram444_left_eq : splitChild? row12112Orientation.signs box12112_16_gram444_run0 0 0 2 8 (-172297390731940) false = box12112_16_gram444_left := by decide +kernel

private def box12112_16_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram444_run0 0 0 2 8 (-172297390731940) true).map Grid.toRows)
private def box12112_16_gram444_right : Option (Grid 12) := box12112_16_gram444_rightRows.map Grid.ofRows
private theorem box12112_16_gram444_right_eq : splitChild? row12112Orientation.signs box12112_16_gram444_run0 0 0 2 8 (-172297390731940) true = box12112_16_gram444_right := by decide +kernel

private def box12112_16_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram444_left.bind (run row12112Orientation.signs 19 0x51bab1a5a1945163a1729172b13271329286a7b5a785a285728575837283b563865353828632))).map Grid.toRows)
private def box12112_16_gram445_run0 : Option (Grid 12) := box12112_16_gram445_run0Rows.map Grid.ofRows
private theorem box12112_16_gram445_run0_eq : (box12112_16_gram444_left.bind (run row12112Orientation.signs 19 0x51bab1a5a1945163a1729172b13271329286a7b5a785a285728575837283b563865353828632)) = box12112_16_gram445_run0 := by decide +kernel

private theorem box12112_16_gram445_run : box12112_16_gram444_left.bind (run row12112Orientation.signs 19 0x51bab1a5a1945163a1729172b13271329286a7b5a785a285728575837283b563865353828632) = box12112_16_gram445_run0 :=
  box12112_16_gram445_run0_eq

def box12112_16_gram445 : Tree 12 := .close 19 0x51bab1a5a1945163a1729172b13271329286a7b5a785a285728575837283b563865353828632
private theorem box12112_16_gram445_checked : box12112_16_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram444_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram445_run (by decide +kernel)

private def box12112_16_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram444_right.bind (run row12112Orientation.signs 27 0xb1a4a154b432b132431054bab43242314031431043b2b3724251405154bab4324251431054ba7285b563b263b3727532405172855082))).map Grid.toRows)
private def box12112_16_gram446_run0 : Option (Grid 12) := box12112_16_gram446_run0Rows.map Grid.ofRows
private theorem box12112_16_gram446_run0_eq : (box12112_16_gram444_right.bind (run row12112Orientation.signs 27 0xb1a4a154b432b132431054bab43242314031431043b2b3724251405154bab4324251431054ba7285b563b263b3727532405172855082)) = box12112_16_gram446_run0 := by decide +kernel

private theorem box12112_16_gram446_run : box12112_16_gram444_right.bind (run row12112Orientation.signs 27 0xb1a4a154b432b132431054bab43242314031431043b2b3724251405154bab4324251431054ba7285b563b263b3727532405172855082) = box12112_16_gram446_run0 :=
  box12112_16_gram446_run0_eq

def box12112_16_gram446 : Tree 12 := .close 27 0xb1a4a154b432b132431054bab43242314031431043b2b3724251405154bab4324251431054ba7285b563b263b3727532405172855082
private theorem box12112_16_gram446_checked : box12112_16_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram444_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram446_run (by decide +kernel)

def box12112_16_gram444 : Tree 12 := .split 18 0xa8b554bab563b372b263b372b832b263b372b263b372b263b372b2635163506365326132 2 8 (-172297390731940) box12112_16_gram445 box12112_16_gram446
private theorem box12112_16_gram444_checked : box12112_16_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram440_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram444_run box12112_16_gram444_left_eq box12112_16_gram444_right_eq box12112_16_gram445_checked box12112_16_gram446_checked

def box12112_16_gram440 : Tree 12 := .split 7 0xb173713242107285728375322130 3 6 (27866141072741) box12112_16_gram441 box12112_16_gram444
private theorem box12112_16_gram440_checked : box12112_16_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram439_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram440_run box12112_16_gram440_left_eq box12112_16_gram440_right_eq box12112_16_gram441_checked box12112_16_gram444_checked

private def box12112_16_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram439_right.bind (run row12112Orientation.signs 32 0xa6b3a653b372a372a632a251a721b321a321a3b7b1a5a194b563b263b372a251a941a38772859183b263b372a172936275329271a251a7215120b38792867285a194728391837183865353829362b1628152b83286327532653281326132513292712130))).map Grid.toRows)
private def box12112_16_gram447_run0 : Option (Grid 12) := box12112_16_gram447_run0Rows.map Grid.ofRows
private theorem box12112_16_gram447_run0_eq : (box12112_16_gram439_right.bind (run row12112Orientation.signs 32 0xa6b3a653b372a372a632a251a721b321a321a3b7b1a5a194b563b263b372a251a941a38772859183b263b372a172936275329271a251a7215120b38792867285a194728391837183865353829362b1628152b83286327532653281326132513292712130)) = box12112_16_gram447_run0 := by decide +kernel

private def box12112_16_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram447_run0.bind (run row12112Orientation.signs 18 0xa6b3a653b372a372a632a251a721b321a321a3b7b1a5a194b563b263b372a251a941a387))).map Grid.toRows)
private def box12112_16_gram447_run32 : Option (Grid 12) := box12112_16_gram447_run32Rows.map Grid.ofRows
private theorem box12112_16_gram447_run32_eq : (box12112_16_gram447_run0.bind (run row12112Orientation.signs 18 0xa6b3a653b372a372a632a251a721b321a321a3b7b1a5a194b563b263b372a251a941a387)) = box12112_16_gram447_run32 := by decide +kernel

private theorem box12112_16_gram447_run : box12112_16_gram439_right.bind (run row12112Orientation.signs 50 0xa6b3a653b372a372a632a251a721b321a321a3b7b1a5a194b563b263b372a251a941a38772859183b263b372a172936275329271a251a7215120b38792867285a194728391837183865353829362b1628152b83286327532653281326132513292712130) = box12112_16_gram447_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xa6b3a653b372a372a632a251a721b321a321a3b7b1a5a194b563b263b372a251a941a38772859183b263b372a172936275329271a251a7215120b38792867285a194728391837183865353829362b1628152b83286327532653281326132513292712130 box12112_16_gram447_run0_eq (box12112_16_gram447_run32_eq)

def box12112_16_gram447 : Tree 12 := .close 50 0xa6b3a653b372a372a632a251a721b321a321a3b7b1a5a194b563b263b372a251a941a38772859183b263b372a172936275329271a251a7215120b38792867285a194728391837183865353829362b1628152b83286327532653281326132513292712130
private theorem box12112_16_gram447_checked : box12112_16_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram447_run (by decide +kernel)

def box12112_16_gram439 : Tree 12 := .split 3 0xa28572855082 2 3 (34954028040802) box12112_16_gram440 box12112_16_gram447
private theorem box12112_16_gram439_checked : box12112_16_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram437_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram439_run box12112_16_gram439_left_eq box12112_16_gram439_right_eq box12112_16_gram440_checked box12112_16_gram447_checked

def box12112_16_gram437 : Tree 12 := .split 5 0x75635162763265326132 2 8 (-183840956603774) box12112_16_gram438 box12112_16_gram439
private theorem box12112_16_gram437_checked : box12112_16_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram436_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram437_run box12112_16_gram437_left_eq box12112_16_gram437_right_eq box12112_16_gram438_checked box12112_16_gram439_checked

private def box12112_16_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram436_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_16_gram448_run0 : Option (Grid 12) := box12112_16_gram448_run0Rows.map Grid.ofRows
private theorem box12112_16_gram448_run0_eq : (box12112_16_gram436_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_16_gram448_run0 := by decide +kernel

private theorem box12112_16_gram448_run : box12112_16_gram436_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_16_gram448_run0 :=
  box12112_16_gram448_run0_eq

private def box12112_16_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram448_run0 0 0 2 8 (-183840956603774) false).map Grid.toRows)
private def box12112_16_gram448_left : Option (Grid 12) := box12112_16_gram448_leftRows.map Grid.ofRows
private theorem box12112_16_gram448_left_eq : splitChild? row12112Orientation.signs box12112_16_gram448_run0 0 0 2 8 (-183840956603774) false = box12112_16_gram448_left := by decide +kernel

private def box12112_16_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram448_run0 0 0 2 8 (-183840956603774) true).map Grid.toRows)
private def box12112_16_gram448_right : Option (Grid 12) := box12112_16_gram448_rightRows.map Grid.ofRows
private theorem box12112_16_gram448_right_eq : splitChild? row12112Orientation.signs box12112_16_gram448_run0 0 0 2 8 (-183840956603774) true = box12112_16_gram448_right := by decide +kernel

private def box12112_16_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram448_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_16_gram449_run0 : Option (Grid 12) := box12112_16_gram449_run0Rows.map Grid.ofRows
private theorem box12112_16_gram449_run0_eq : (box12112_16_gram448_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_16_gram449_run0 := by decide +kernel

private theorem box12112_16_gram449_run : box12112_16_gram448_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_16_gram449_run0 :=
  box12112_16_gram449_run0_eq

def box12112_16_gram449 : Tree 12 := .close 1 0x8120
private theorem box12112_16_gram449_checked : box12112_16_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram448_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram449_run (by decide +kernel)

private def box12112_16_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram448_right.bind (run row12112Orientation.signs 27 0x7285b263b3727532b263b3727285b263b37275327285b263b372b263b37275327285b173b263b37275327285b2637532a28572855082))).map Grid.toRows)
private def box12112_16_gram450_run0 : Option (Grid 12) := box12112_16_gram450_run0Rows.map Grid.ofRows
private theorem box12112_16_gram450_run0_eq : (box12112_16_gram448_right.bind (run row12112Orientation.signs 27 0x7285b263b3727532b263b3727285b263b37275327285b263b372b263b37275327285b173b263b37275327285b2637532a28572855082)) = box12112_16_gram450_run0 := by decide +kernel

private theorem box12112_16_gram450_run : box12112_16_gram448_right.bind (run row12112Orientation.signs 27 0x7285b263b3727532b263b3727285b263b37275327285b263b372b263b37275327285b173b263b37275327285b2637532a28572855082) = box12112_16_gram450_run0 :=
  box12112_16_gram450_run0_eq

private def box12112_16_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram450_run0 0 0 2 3 (34954028040802) false).map Grid.toRows)
private def box12112_16_gram450_left : Option (Grid 12) := box12112_16_gram450_leftRows.map Grid.ofRows
private theorem box12112_16_gram450_left_eq : splitChild? row12112Orientation.signs box12112_16_gram450_run0 0 0 2 3 (34954028040802) false = box12112_16_gram450_left := by decide +kernel

private def box12112_16_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram450_run0 0 0 2 3 (34954028040802) true).map Grid.toRows)
private def box12112_16_gram450_right : Option (Grid 12) := box12112_16_gram450_rightRows.map Grid.ofRows
private theorem box12112_16_gram450_right_eq : splitChild? row12112Orientation.signs box12112_16_gram450_run0 0 0 2 3 (34954028040802) true = box12112_16_gram450_right := by decide +kernel

private def box12112_16_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram450_left.bind (run row12112Orientation.signs 15 0xb26376b2b3727285b263b37275327285b263b37275324210728351322130))).map Grid.toRows)
private def box12112_16_gram451_run0 : Option (Grid 12) := box12112_16_gram451_run0Rows.map Grid.ofRows
private theorem box12112_16_gram451_run0_eq : (box12112_16_gram450_left.bind (run row12112Orientation.signs 15 0xb26376b2b3727285b263b37275327285b263b37275324210728351322130)) = box12112_16_gram451_run0 := by decide +kernel

private theorem box12112_16_gram451_run : box12112_16_gram450_left.bind (run row12112Orientation.signs 15 0xb26376b2b3727285b263b37275327285b263b37275324210728351322130) = box12112_16_gram451_run0 :=
  box12112_16_gram451_run0_eq

private def box12112_16_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram451_run0 0 0 3 6 (51741067376034) false).map Grid.toRows)
private def box12112_16_gram451_left : Option (Grid 12) := box12112_16_gram451_leftRows.map Grid.ofRows
private theorem box12112_16_gram451_left_eq : splitChild? row12112Orientation.signs box12112_16_gram451_run0 0 0 3 6 (51741067376034) false = box12112_16_gram451_left := by decide +kernel

private def box12112_16_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram451_run0 0 0 3 6 (51741067376034) true).map Grid.toRows)
private def box12112_16_gram451_right : Option (Grid 12) := box12112_16_gram451_rightRows.map Grid.ofRows
private theorem box12112_16_gram451_right_eq : splitChild? row12112Orientation.signs box12112_16_gram451_run0 0 0 3 6 (51741067376034) true = box12112_16_gram451_right := by decide +kernel

private def box12112_16_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram451_left.bind (run row12112Orientation.signs 9 0xb37254bab563b26351635063653261326032))).map Grid.toRows)
private def box12112_16_gram452_run0 : Option (Grid 12) := box12112_16_gram452_run0Rows.map Grid.ofRows
private theorem box12112_16_gram452_run0_eq : (box12112_16_gram451_left.bind (run row12112Orientation.signs 9 0xb37254bab563b26351635063653261326032)) = box12112_16_gram452_run0 := by decide +kernel

private theorem box12112_16_gram452_run : box12112_16_gram451_left.bind (run row12112Orientation.signs 9 0xb37254bab563b26351635063653261326032) = box12112_16_gram452_run0 :=
  box12112_16_gram452_run0_eq

private def box12112_16_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram452_run0 0 0 2 8 (-172297390731940) false).map Grid.toRows)
private def box12112_16_gram452_left : Option (Grid 12) := box12112_16_gram452_leftRows.map Grid.ofRows
private theorem box12112_16_gram452_left_eq : splitChild? row12112Orientation.signs box12112_16_gram452_run0 0 0 2 8 (-172297390731940) false = box12112_16_gram452_left := by decide +kernel

private def box12112_16_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram452_run0 0 0 2 8 (-172297390731940) true).map Grid.toRows)
private def box12112_16_gram452_right : Option (Grid 12) := box12112_16_gram452_rightRows.map Grid.ofRows
private theorem box12112_16_gram452_right_eq : splitChild? row12112Orientation.signs box12112_16_gram452_run0 0 0 2 8 (-172297390731940) true = box12112_16_gram452_right := by decide +kernel

private def box12112_16_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram452_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563b3729172a152b132713251305120a2b89286a8b5728575837283b563865353825082b8328632))).map Grid.toRows)
private def box12112_16_gram453_run0 : Option (Grid 12) := box12112_16_gram453_run0Rows.map Grid.ofRows
private theorem box12112_16_gram453_run0_eq : (box12112_16_gram452_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563b3729172a152b132713251305120a2b89286a8b5728575837283b563865353825082b8328632)) = box12112_16_gram453_run0 := by decide +kernel

private theorem box12112_16_gram453_run : box12112_16_gram452_left.bind (run row12112Orientation.signs 23 0x51bab1a5a194b563b3729172a152b132713251305120a2b89286a8b5728575837283b563865353825082b8328632) = box12112_16_gram453_run0 :=
  box12112_16_gram453_run0_eq

def box12112_16_gram453 : Tree 12 := .close 23 0x51bab1a5a194b563b3729172a152b132713251305120a2b89286a8b5728575837283b563865353825082b8328632
private theorem box12112_16_gram453_checked : box12112_16_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram452_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram453_run (by decide +kernel)

private def box12112_16_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram452_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a2b8a3b5a285b56343b2b372a172b832b432713242514051431054baa3b6a8b5a7b5a2857285b5637563b263a6b276b2b372b832b43242514051431054baa8b5b863b563b263b372405172855082))).map Grid.toRows)
private def box12112_16_gram454_run0 : Option (Grid 12) := box12112_16_gram454_run0Rows.map Grid.ofRows
private theorem box12112_16_gram454_run0_eq : (box12112_16_gram452_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a2b8a3b5a285b56343b2b372a172b832b432713242514051431054baa3b6a8b5a7b5a2857285b5637563b263a6b276b2b372b832b43242514051431054baa8b5b863b563b263b372405172855082)) = box12112_16_gram454_run0 := by decide +kernel

private def box12112_16_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram454_run0.bind (run row12112Orientation.signs 14 0xb1a4b432b132a132a34142314310a2b8a3b5a285b56343b2b372a172))).map Grid.toRows)
private def box12112_16_gram454_run32 : Option (Grid 12) := box12112_16_gram454_run32Rows.map Grid.ofRows
private theorem box12112_16_gram454_run32_eq : (box12112_16_gram454_run0.bind (run row12112Orientation.signs 14 0xb1a4b432b132a132a34142314310a2b8a3b5a285b56343b2b372a172)) = box12112_16_gram454_run32 := by decide +kernel

private theorem box12112_16_gram454_run : box12112_16_gram452_right.bind (run row12112Orientation.signs 46 0xb1a4b432b132a132a34142314310a2b8a3b5a285b56343b2b372a172b832b432713242514051431054baa3b6a8b5a7b5a2857285b5637563b263a6b276b2b372b832b43242514051431054baa8b5b863b563b263b372405172855082) = box12112_16_gram454_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a4b432b132a132a34142314310a2b8a3b5a285b56343b2b372a172b832b432713242514051431054baa3b6a8b5a7b5a2857285b5637563b263a6b276b2b372b832b43242514051431054baa8b5b863b563b263b372405172855082 box12112_16_gram454_run0_eq (box12112_16_gram454_run32_eq)

def box12112_16_gram454 : Tree 12 := .close 46 0xb1a4b432b132a132a34142314310a2b8a3b5a285b56343b2b372a172b832b432713242514051431054baa3b6a8b5a7b5a2857285b5637563b263a6b276b2b372b832b43242514051431054baa8b5b863b563b263b372405172855082
private theorem box12112_16_gram454_checked : box12112_16_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram452_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram454_run (by decide +kernel)

def box12112_16_gram452 : Tree 12 := .split 9 0xb37254bab563b26351635063653261326032 2 8 (-172297390731940) box12112_16_gram453 box12112_16_gram454
private theorem box12112_16_gram452_checked : box12112_16_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram451_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram452_run box12112_16_gram452_left_eq box12112_16_gram452_right_eq box12112_16_gram453_checked box12112_16_gram454_checked

private def box12112_16_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram451_right.bind (run row12112Orientation.signs 32 0x215351bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a2b8a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b3b873b5637563b26376b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b263a6b276b2b372b362a8b57285b873b5637563b2635163b372b36265326132))).map Grid.toRows)
private def box12112_16_gram455_run0 : Option (Grid 12) := box12112_16_gram455_run0Rows.map Grid.ofRows
private theorem box12112_16_gram455_run0_eq : (box12112_16_gram451_right.bind (run row12112Orientation.signs 32 0x215351bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a2b8a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b3b873b5637563b26376b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b263a6b276b2b372b362a8b57285b873b5637563b2635163b372b36265326132)) = box12112_16_gram455_run0 := by decide +kernel

private def box12112_16_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram455_run0.bind (run row12112Orientation.signs 32 0x215351bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a2b8a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b3b873b563))).map Grid.toRows)
private def box12112_16_gram455_run32 : Option (Grid 12) := box12112_16_gram455_run32Rows.map Grid.ofRows
private theorem box12112_16_gram455_run32_eq : (box12112_16_gram455_run0.bind (run row12112Orientation.signs 32 0x215351bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a2b8a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b3b873b563)) = box12112_16_gram455_run32 := by decide +kernel

private def box12112_16_gram455_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram455_run32.bind (run row12112Orientation.signs 5 0x215351bab1a5b563b372))).map Grid.toRows)
private def box12112_16_gram455_run64 : Option (Grid 12) := box12112_16_gram455_run64Rows.map Grid.ofRows
private theorem box12112_16_gram455_run64_eq : (box12112_16_gram455_run32.bind (run row12112Orientation.signs 5 0x215351bab1a5b563b372)) = box12112_16_gram455_run64 := by decide +kernel

private theorem box12112_16_gram455_run : box12112_16_gram451_right.bind (run row12112Orientation.signs 69 0x215351bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a2b8a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b3b873b5637563b26376b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b263a6b276b2b372b362a8b57285b873b5637563b2635163b372b36265326132) = box12112_16_gram455_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x215351bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a2b8a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b3b873b5637563b26376b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b263a6b276b2b372b362a8b57285b873b5637563b2635163b372b36265326132 box12112_16_gram455_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x215351bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a2b8a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b3b873b563 box12112_16_gram455_run32_eq (box12112_16_gram455_run64_eq))

def box12112_16_gram455 : Tree 12 := .close 69 0x215351bab1a5b563b372b132a132a3b8a2b8a8b5a2857285b873b5637563b26376b2a3b2b372b362a2b8a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b3b873b5637563b26376b2b372b362a352a152a2b8a3b6a8b5a285728572b3b873b5637563b263a6b276b2b372b362a8b57285b873b5637563b2635163b372b36265326132
private theorem box12112_16_gram455_checked : box12112_16_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram455_run (by decide +kernel)

def box12112_16_gram451 : Tree 12 := .split 15 0xb26376b2b3727285b263b37275327285b263b37275324210728351322130 3 6 (51741067376034) box12112_16_gram452 box12112_16_gram455
private theorem box12112_16_gram451_checked : box12112_16_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram450_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram451_run box12112_16_gram451_left_eq box12112_16_gram451_right_eq box12112_16_gram452_checked box12112_16_gram455_checked

private def box12112_16_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram450_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1949183b563b263b372a172936275326532b1329271a72151207285a194728391837183b2635382b3729362815275328132513292712130))).map Grid.toRows)
private def box12112_16_gram456_run0 : Option (Grid 12) := box12112_16_gram456_run0Rows.map Grid.ofRows
private theorem box12112_16_gram456_run0_eq : (box12112_16_gram450_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1949183b563b263b372a172936275326532b1329271a72151207285a194728391837183b2635382b3729362815275328132513292712130)) = box12112_16_gram456_run0 := by decide +kernel

private def box12112_16_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram456_run0.bind (run row12112Orientation.signs 9 0x51bab1a5a1949183b563b3729362a152a2b1))).map Grid.toRows)
private def box12112_16_gram456_run32 : Option (Grid 12) := box12112_16_gram456_run32Rows.map Grid.ofRows
private theorem box12112_16_gram456_run32_eq : (box12112_16_gram456_run0.bind (run row12112Orientation.signs 9 0x51bab1a5a1949183b563b3729362a152a2b1)) = box12112_16_gram456_run32 := by decide +kernel

private theorem box12112_16_gram456_run : box12112_16_gram450_right.bind (run row12112Orientation.signs 41 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1949183b563b263b372a172936275326532b1329271a72151207285a194728391837183b2635382b3729362815275328132513292712130) = box12112_16_gram456_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1949183b563b263b372a172936275326532b1329271a72151207285a194728391837183b2635382b3729362815275328132513292712130 box12112_16_gram456_run0_eq (box12112_16_gram456_run32_eq)

def box12112_16_gram456 : Tree 12 := .close 41 0x51bab1a5a1949183b563b3729362a152a2b19271b321b1a57285a1949183b563b263b372a172936275326532b1329271a72151207285a194728391837183b2635382b3729362815275328132513292712130
private theorem box12112_16_gram456_checked : box12112_16_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram450_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram456_run (by decide +kernel)

def box12112_16_gram450 : Tree 12 := .split 27 0x7285b263b3727532b263b3727285b263b37275327285b263b372b263b37275327285b173b263b37275327285b2637532a28572855082 2 3 (34954028040802) box12112_16_gram451 box12112_16_gram456
private theorem box12112_16_gram450_checked : box12112_16_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram448_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram450_run box12112_16_gram450_left_eq box12112_16_gram450_right_eq box12112_16_gram451_checked box12112_16_gram456_checked

def box12112_16_gram448 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-183840956603774) box12112_16_gram449 box12112_16_gram450
private theorem box12112_16_gram448_checked : box12112_16_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram436_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram448_run box12112_16_gram448_left_eq box12112_16_gram448_right_eq box12112_16_gram449_checked box12112_16_gram450_checked

def box12112_16_gram436 : Tree 12 := .split 2 0x72832130 3 6 (39803604224388) box12112_16_gram437 box12112_16_gram448
private theorem box12112_16_gram436_checked : box12112_16_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram435_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram436_run box12112_16_gram436_left_eq box12112_16_gram436_right_eq box12112_16_gram437_checked box12112_16_gram448_checked

private def box12112_16_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram435_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_16_gram457_run0 : Option (Grid 12) := box12112_16_gram457_run0Rows.map Grid.ofRows
private theorem box12112_16_gram457_run0_eq : (box12112_16_gram435_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_16_gram457_run0 := by decide +kernel

private theorem box12112_16_gram457_run : box12112_16_gram435_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_16_gram457_run0 :=
  box12112_16_gram457_run0_eq

def box12112_16_gram457 : Tree 12 := .close 1 0x8032
private theorem box12112_16_gram457_checked : box12112_16_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram435_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram457_run (by decide +kernel)

def box12112_16_gram435 : Tree 12 := .split 1 0x8652 2 3 (47677021683513) box12112_16_gram436 box12112_16_gram457
theorem box12112_16_gram435_checked : box12112_16_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram434_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram435_run box12112_16_gram435_left_eq box12112_16_gram435_right_eq box12112_16_gram436_checked box12112_16_gram457_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
