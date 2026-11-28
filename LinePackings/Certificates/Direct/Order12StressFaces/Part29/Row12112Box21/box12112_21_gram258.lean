module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram216_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_21_gram258_run0 : Option (Grid 12) := box12112_21_gram258_run0Rows.map Grid.ofRows
private theorem box12112_21_gram258_run0_eq : (box12112_21_gram216_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_21_gram258_run0 := by decide +kernel

private theorem box12112_21_gram258_run : box12112_21_gram216_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_21_gram258_run0 :=
  box12112_21_gram258_run0_eq

private def box12112_21_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram258_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram258_left : Option (Grid 12) := box12112_21_gram258_leftRows.map Grid.ofRows
private theorem box12112_21_gram258_left_eq : splitChild? row12112Orientation.signs box12112_21_gram258_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram258_left := by decide +kernel

private def box12112_21_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram258_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram258_right : Option (Grid 12) := box12112_21_gram258_rightRows.map Grid.ofRows
private theorem box12112_21_gram258_right_eq : splitChild? row12112Orientation.signs box12112_21_gram258_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram258_right := by decide +kernel

private def box12112_21_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram258_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_21_gram259_run0 : Option (Grid 12) := box12112_21_gram259_run0Rows.map Grid.ofRows
private theorem box12112_21_gram259_run0_eq : (box12112_21_gram258_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_21_gram259_run0 := by decide +kernel

private theorem box12112_21_gram259_run : box12112_21_gram258_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_21_gram259_run0 :=
  box12112_21_gram259_run0_eq

private def box12112_21_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram259_run0 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram259_left : Option (Grid 12) := box12112_21_gram259_leftRows.map Grid.ofRows
private theorem box12112_21_gram259_left_eq : splitChild? row12112Orientation.signs box12112_21_gram259_run0 0 0 2 3 (38160245881322) false = box12112_21_gram259_left := by decide +kernel

private def box12112_21_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram259_run0 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram259_right : Option (Grid 12) := box12112_21_gram259_rightRows.map Grid.ofRows
private theorem box12112_21_gram259_right_eq : splitChild? row12112Orientation.signs box12112_21_gram259_run0 0 0 2 3 (38160245881322) true = box12112_21_gram259_right := by decide +kernel

private def box12112_21_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram259_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130))).map Grid.toRows)
private def box12112_21_gram260_run0 : Option (Grid 12) := box12112_21_gram260_run0Rows.map Grid.ofRows
private theorem box12112_21_gram260_run0_eq : (box12112_21_gram259_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130)) = box12112_21_gram260_run0 := by decide +kernel

private theorem box12112_21_gram260_run : box12112_21_gram259_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130) = box12112_21_gram260_run0 :=
  box12112_21_gram260_run0_eq

private def box12112_21_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram260_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram260_left : Option (Grid 12) := box12112_21_gram260_leftRows.map Grid.ofRows
private theorem box12112_21_gram260_left_eq : splitChild? row12112Orientation.signs box12112_21_gram260_run0 0 0 3 6 (6139022941609) false = box12112_21_gram260_left := by decide +kernel

private def box12112_21_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram260_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram260_right : Option (Grid 12) := box12112_21_gram260_rightRows.map Grid.ofRows
private theorem box12112_21_gram260_right_eq : splitChild? row12112Orientation.signs box12112_21_gram260_run0 0 0 3 6 (6139022941609) true = box12112_21_gram260_right := by decide +kernel

private def box12112_21_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram260_left.bind (run row12112Orientation.signs 4 0x7285756376326132))).map Grid.toRows)
private def box12112_21_gram261_run0 : Option (Grid 12) := box12112_21_gram261_run0Rows.map Grid.ofRows
private theorem box12112_21_gram261_run0_eq : (box12112_21_gram260_left.bind (run row12112Orientation.signs 4 0x7285756376326132)) = box12112_21_gram261_run0 := by decide +kernel

private theorem box12112_21_gram261_run : box12112_21_gram260_left.bind (run row12112Orientation.signs 4 0x7285756376326132) = box12112_21_gram261_run0 :=
  box12112_21_gram261_run0_eq

private def box12112_21_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram261_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram261_left : Option (Grid 12) := box12112_21_gram261_leftRows.map Grid.ofRows
private theorem box12112_21_gram261_left_eq : splitChild? row12112Orientation.signs box12112_21_gram261_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram261_left := by decide +kernel

private def box12112_21_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram261_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram261_right : Option (Grid 12) := box12112_21_gram261_rightRows.map Grid.ofRows
private theorem box12112_21_gram261_right_eq : splitChild? row12112Orientation.signs box12112_21_gram261_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram261_right := by decide +kernel

private def box12112_21_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram261_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37271327285b2637532b16572835082))).map Grid.toRows)
private def box12112_21_gram262_run0 : Option (Grid 12) := box12112_21_gram262_run0Rows.map Grid.ofRows
private theorem box12112_21_gram262_run0_eq : (box12112_21_gram261_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37271327285b2637532b16572835082)) = box12112_21_gram262_run0 := by decide +kernel

private theorem box12112_21_gram262_run : box12112_21_gram261_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37271327285b2637532b16572835082) = box12112_21_gram262_run0 :=
  box12112_21_gram262_run0_eq

private def box12112_21_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram262_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram262_left : Option (Grid 12) := box12112_21_gram262_leftRows.map Grid.ofRows
private theorem box12112_21_gram262_left_eq : splitChild? row12112Orientation.signs box12112_21_gram262_run0 0 0 2 3 (31555424036841) false = box12112_21_gram262_left := by decide +kernel

private def box12112_21_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram262_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram262_right : Option (Grid 12) := box12112_21_gram262_rightRows.map Grid.ofRows
private theorem box12112_21_gram262_right_eq : splitChild? row12112Orientation.signs box12112_21_gram262_run0 0 0 2 3 (31555424036841) true = box12112_21_gram262_right := by decide +kernel

private def box12112_21_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram262_left.bind (run row12112Orientation.signs 23 0x304143b2b372b4324251431054bab563b263b372b43242514051421054ba7283b563b26351636532613251322130))).map Grid.toRows)
private def box12112_21_gram263_run0 : Option (Grid 12) := box12112_21_gram263_run0Rows.map Grid.ofRows
private theorem box12112_21_gram263_run0_eq : (box12112_21_gram262_left.bind (run row12112Orientation.signs 23 0x304143b2b372b4324251431054bab563b263b372b43242514051421054ba7283b563b26351636532613251322130)) = box12112_21_gram263_run0 := by decide +kernel

private theorem box12112_21_gram263_run : box12112_21_gram262_left.bind (run row12112Orientation.signs 23 0x304143b2b372b4324251431054bab563b263b372b43242514051421054ba7283b563b26351636532613251322130) = box12112_21_gram263_run0 :=
  box12112_21_gram263_run0_eq

def box12112_21_gram263 : Tree 12 := .close 23 0x304143b2b372b4324251431054bab563b263b372b43242514051421054ba7283b563b26351636532613251322130
private theorem box12112_21_gram263_checked : box12112_21_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram262_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram263_run (by decide +kernel)

private def box12112_21_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram262_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_21_gram264_run0 : Option (Grid 12) := box12112_21_gram264_run0Rows.map Grid.ofRows
private theorem box12112_21_gram264_run0_eq : (box12112_21_gram262_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_21_gram264_run0 := by decide +kernel

private theorem box12112_21_gram264_run : box12112_21_gram262_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_21_gram264_run0 :=
  box12112_21_gram264_run0_eq

def box12112_21_gram264 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_21_gram264_checked : box12112_21_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram262_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram264_run (by decide +kernel)

def box12112_21_gram262 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b37271327285b2637532b16572835082 2 3 (31555424036841) box12112_21_gram263 box12112_21_gram264
private theorem box12112_21_gram262_checked : box12112_21_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram261_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram262_run box12112_21_gram262_left_eq box12112_21_gram262_right_eq box12112_21_gram263_checked box12112_21_gram264_checked

private def box12112_21_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram261_right.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a3414231431043b2b372a1524251405154baa2b8a8b5a3b5b432425154bab873b563b2635163b372b83265325132a3b65386b263b372b263b163b3726532b2767683728350828632))).map Grid.toRows)
private def box12112_21_gram265_run0 : Option (Grid 12) := box12112_21_gram265_run0Rows.map Grid.ofRows
private theorem box12112_21_gram265_run0_eq : (box12112_21_gram261_right.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a3414231431043b2b372a1524251405154baa2b8a8b5a3b5b432425154bab873b563b2635163b372b83265325132a3b65386b263b372b263b163b3726532b2767683728350828632)) = box12112_21_gram265_run0 := by decide +kernel

private def box12112_21_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram265_run0.bind (run row12112Orientation.signs 9 0x51bab1a4b432b132a132a3414231431043b2))).map Grid.toRows)
private def box12112_21_gram265_run32 : Option (Grid 12) := box12112_21_gram265_run32Rows.map Grid.ofRows
private theorem box12112_21_gram265_run32_eq : (box12112_21_gram265_run0.bind (run row12112Orientation.signs 9 0x51bab1a4b432b132a132a3414231431043b2)) = box12112_21_gram265_run32 := by decide +kernel

private theorem box12112_21_gram265_run : box12112_21_gram261_right.bind (run row12112Orientation.signs 41 0x51bab1a4b432b132a132a3414231431043b2b372a1524251405154baa2b8a8b5a3b5b432425154bab873b563b2635163b372b83265325132a3b65386b263b372b263b163b3726532b2767683728350828632) = box12112_21_gram265_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51bab1a4b432b132a132a3414231431043b2b372a1524251405154baa2b8a8b5a3b5b432425154bab873b563b2635163b372b83265325132a3b65386b263b372b263b163b3726532b2767683728350828632 box12112_21_gram265_run0_eq (box12112_21_gram265_run32_eq)

def box12112_21_gram265 : Tree 12 := .close 41 0x51bab1a4b432b132a132a3414231431043b2b372a1524251405154baa2b8a8b5a3b5b432425154bab873b563b2635163b372b83265325132a3b65386b263b372b263b163b3726532b2767683728350828632
private theorem box12112_21_gram265_checked : box12112_21_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram265_run (by decide +kernel)

def box12112_21_gram261 : Tree 12 := .split 4 0x7285756376326132 2 8 (-150695091889020) box12112_21_gram262 box12112_21_gram265
private theorem box12112_21_gram261_checked : box12112_21_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram261_run box12112_21_gram261_left_eq box12112_21_gram261_right_eq box12112_21_gram262_checked box12112_21_gram265_checked

private def box12112_21_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram260_right.bind (run row12112Orientation.signs 17 0xb263b3727285b263b3727532b263b3727285b165753272857563b263865265326132))).map Grid.toRows)
private def box12112_21_gram266_run0 : Option (Grid 12) := box12112_21_gram266_run0Rows.map Grid.ofRows
private theorem box12112_21_gram266_run0_eq : (box12112_21_gram260_right.bind (run row12112Orientation.signs 17 0xb263b3727285b263b3727532b263b3727285b165753272857563b263865265326132)) = box12112_21_gram266_run0 := by decide +kernel

private theorem box12112_21_gram266_run : box12112_21_gram260_right.bind (run row12112Orientation.signs 17 0xb263b3727285b263b3727532b263b3727285b165753272857563b263865265326132) = box12112_21_gram266_run0 :=
  box12112_21_gram266_run0_eq

private def box12112_21_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram266_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram266_left : Option (Grid 12) := box12112_21_gram266_leftRows.map Grid.ofRows
private theorem box12112_21_gram266_left_eq : splitChild? row12112Orientation.signs box12112_21_gram266_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram266_left := by decide +kernel

private def box12112_21_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram266_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram266_right : Option (Grid 12) := box12112_21_gram266_rightRows.map Grid.ofRows
private theorem box12112_21_gram266_right_eq : splitChild? row12112Orientation.signs box12112_21_gram266_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram266_right := by decide +kernel

private def box12112_21_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram266_left.bind (run row12112Orientation.signs 7 0xb263b3727285b263b37275327283))).map Grid.toRows)
private def box12112_21_gram267_run0 : Option (Grid 12) := box12112_21_gram267_run0Rows.map Grid.ofRows
private theorem box12112_21_gram267_run0_eq : (box12112_21_gram266_left.bind (run row12112Orientation.signs 7 0xb263b3727285b263b37275327283)) = box12112_21_gram267_run0 := by decide +kernel

private theorem box12112_21_gram267_run : box12112_21_gram266_left.bind (run row12112Orientation.signs 7 0xb263b3727285b263b37275327283) = box12112_21_gram267_run0 :=
  box12112_21_gram267_run0_eq

private def box12112_21_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram267_run0 0 0 2 3 (31555424036841) false).map Grid.toRows)
private def box12112_21_gram267_left : Option (Grid 12) := box12112_21_gram267_leftRows.map Grid.ofRows
private theorem box12112_21_gram267_left_eq : splitChild? row12112Orientation.signs box12112_21_gram267_run0 0 0 2 3 (31555424036841) false = box12112_21_gram267_left := by decide +kernel

private def box12112_21_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram267_run0 0 0 2 3 (31555424036841) true).map Grid.toRows)
private def box12112_21_gram267_right : Option (Grid 12) := box12112_21_gram267_rightRows.map Grid.ofRows
private theorem box12112_21_gram267_right_eq : splitChild? row12112Orientation.signs box12112_21_gram267_run0 0 0 2 3 (31555424036841) true = box12112_21_gram267_right := by decide +kernel

private def box12112_21_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram267_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b26381635163b3725062863265326132513260322130))).map Grid.toRows)
private def box12112_21_gram268_run0 : Option (Grid 12) := box12112_21_gram268_run0Rows.map Grid.ofRows
private theorem box12112_21_gram268_run0_eq : (box12112_21_gram267_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b26381635163b3725062863265326132513260322130)) = box12112_21_gram268_run0 := by decide +kernel

private def box12112_21_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram268_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_21_gram268_run32 : Option (Grid 12) := box12112_21_gram268_run32Rows.map Grid.ofRows
private theorem box12112_21_gram268_run32_eq : (box12112_21_gram268_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_21_gram268_run32 := by decide +kernel

private theorem box12112_21_gram268_run : box12112_21_gram267_left.bind (run row12112Orientation.signs 33 0x51baa1b8a8b5b1a4a154b832b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b26381635163b3725062863265326132513260322130) = box12112_21_gram268_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a8b5b1a4a154b832b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b26381635163b3725062863265326132513260322130 box12112_21_gram268_run0_eq (box12112_21_gram268_run32_eq)

def box12112_21_gram268 : Tree 12 := .close 33 0x51baa1b8a8b5b1a4a154b832b432b1324231431054bab563b26343b2b372b43242514051421054ba7283b563b26381635163b3725062863265326132513260322130
private theorem box12112_21_gram268_checked : box12112_21_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram268_run (by decide +kernel)

private def box12112_21_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram267_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_21_gram269_run0 : Option (Grid 12) := box12112_21_gram269_run0Rows.map Grid.ofRows
private theorem box12112_21_gram269_run0_eq : (box12112_21_gram267_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_21_gram269_run0 := by decide +kernel

private theorem box12112_21_gram269_run : box12112_21_gram267_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_21_gram269_run0 :=
  box12112_21_gram269_run0_eq

def box12112_21_gram269 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_21_gram269_checked : box12112_21_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram269_run (by decide +kernel)

def box12112_21_gram267 : Tree 12 := .split 7 0xb263b3727285b263b37275327283 2 3 (31555424036841) box12112_21_gram268 box12112_21_gram269
private theorem box12112_21_gram267_checked : box12112_21_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram267_run box12112_21_gram267_left_eq box12112_21_gram267_right_eq box12112_21_gram268_checked box12112_21_gram269_checked

private def box12112_21_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram266_right.bind (run row12112Orientation.signs 32 0xb2a3a253a3414310a3b543b2b372a15242514031431054baa2b8a8b5b873b563b26343b2b372b832b4324251405154baa3b7b563b263b3726532513253867283b26351635082b3728632))).map Grid.toRows)
private def box12112_21_gram270_run0 : Option (Grid 12) := box12112_21_gram270_run0Rows.map Grid.ofRows
private theorem box12112_21_gram270_run0_eq : (box12112_21_gram266_right.bind (run row12112Orientation.signs 32 0xb2a3a253a3414310a3b543b2b372a15242514031431054baa2b8a8b5b873b563b26343b2b372b832b4324251405154baa3b7b563b263b3726532513253867283b26351635082b3728632)) = box12112_21_gram270_run0 := by decide +kernel

private def box12112_21_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram270_run0.bind (run row12112Orientation.signs 5 0xb2a3a253a3414310a3b5))).map Grid.toRows)
private def box12112_21_gram270_run32 : Option (Grid 12) := box12112_21_gram270_run32Rows.map Grid.ofRows
private theorem box12112_21_gram270_run32_eq : (box12112_21_gram270_run0.bind (run row12112Orientation.signs 5 0xb2a3a253a3414310a3b5)) = box12112_21_gram270_run32 := by decide +kernel

private theorem box12112_21_gram270_run : box12112_21_gram266_right.bind (run row12112Orientation.signs 37 0xb2a3a253a3414310a3b543b2b372a15242514031431054baa2b8a8b5b873b563b26343b2b372b832b4324251405154baa3b7b563b263b3726532513253867283b26351635082b3728632) = box12112_21_gram270_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb2a3a253a3414310a3b543b2b372a15242514031431054baa2b8a8b5b873b563b26343b2b372b832b4324251405154baa3b7b563b263b3726532513253867283b26351635082b3728632 box12112_21_gram270_run0_eq (box12112_21_gram270_run32_eq)

def box12112_21_gram270 : Tree 12 := .close 37 0xb2a3a253a3414310a3b543b2b372a15242514031431054baa2b8a8b5b873b563b26343b2b372b832b4324251405154baa3b7b563b263b3726532513253867283b26351635082b3728632
private theorem box12112_21_gram270_checked : box12112_21_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram270_run (by decide +kernel)

def box12112_21_gram266 : Tree 12 := .split 17 0xb263b3727285b263b3727532b263b3727285b165753272857563b263865265326132 2 8 (-150695091889020) box12112_21_gram267 box12112_21_gram270
private theorem box12112_21_gram266_checked : box12112_21_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram266_run box12112_21_gram266_left_eq box12112_21_gram266_right_eq box12112_21_gram267_checked box12112_21_gram270_checked

def box12112_21_gram260 : Tree 12 := .split 6 0x421076837283865265322130 3 6 (6139022941609) box12112_21_gram261 box12112_21_gram266
private theorem box12112_21_gram260_checked : box12112_21_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram259_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram260_run box12112_21_gram260_left_eq box12112_21_gram260_right_eq box12112_21_gram261_checked box12112_21_gram266_checked

private def box12112_21_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram259_right.bind (run row12112Orientation.signs 18 0x71329271728575327285753272857532728575327285752172837263b162613251322130))).map Grid.toRows)
private def box12112_21_gram271_run0 : Option (Grid 12) := box12112_21_gram271_run0Rows.map Grid.ofRows
private theorem box12112_21_gram271_run0_eq : (box12112_21_gram259_right.bind (run row12112Orientation.signs 18 0x71329271728575327285753272857532728575327285752172837263b162613251322130)) = box12112_21_gram271_run0 := by decide +kernel

private theorem box12112_21_gram271_run : box12112_21_gram259_right.bind (run row12112Orientation.signs 18 0x71329271728575327285753272857532728575327285752172837263b162613251322130) = box12112_21_gram271_run0 :=
  box12112_21_gram271_run0_eq

private def box12112_21_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram271_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram271_left : Option (Grid 12) := box12112_21_gram271_leftRows.map Grid.ofRows
private theorem box12112_21_gram271_left_eq : splitChild? row12112Orientation.signs box12112_21_gram271_run0 0 0 3 6 (6139022941609) false = box12112_21_gram271_left := by decide +kernel

private def box12112_21_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram271_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram271_right : Option (Grid 12) := box12112_21_gram271_rightRows.map Grid.ofRows
private theorem box12112_21_gram271_right_eq : splitChild? row12112Orientation.signs box12112_21_gram271_run0 0 0 3 6 (6139022941609) true = box12112_21_gram271_right := by decide +kernel

private def box12112_21_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram271_left.bind (run row12112Orientation.signs 7 0x5032867350639362763261326032))).map Grid.toRows)
private def box12112_21_gram272_run0 : Option (Grid 12) := box12112_21_gram272_run0Rows.map Grid.ofRows
private theorem box12112_21_gram272_run0_eq : (box12112_21_gram271_left.bind (run row12112Orientation.signs 7 0x5032867350639362763261326032)) = box12112_21_gram272_run0 := by decide +kernel

private theorem box12112_21_gram272_run : box12112_21_gram271_left.bind (run row12112Orientation.signs 7 0x5032867350639362763261326032) = box12112_21_gram272_run0 :=
  box12112_21_gram272_run0_eq

private def box12112_21_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram272_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram272_left : Option (Grid 12) := box12112_21_gram272_leftRows.map Grid.ofRows
private theorem box12112_21_gram272_left_eq : splitChild? row12112Orientation.signs box12112_21_gram272_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram272_left := by decide +kernel

private def box12112_21_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram272_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram272_right : Option (Grid 12) := box12112_21_gram272_rightRows.map Grid.ofRows
private theorem box12112_21_gram272_right_eq : splitChild? row12112Orientation.signs box12112_21_gram272_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram272_right := by decide +kernel

private def box12112_21_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram272_left.bind (run row12112Orientation.signs 32 0x61946491648186906480819690868193867393627632849192719071403172858193918393629062805275327132703243919271928672857283918386328132))).map Grid.toRows)
private def box12112_21_gram273_run0 : Option (Grid 12) := box12112_21_gram273_run0Rows.map Grid.ofRows
private theorem box12112_21_gram273_run0_eq : (box12112_21_gram272_left.bind (run row12112Orientation.signs 32 0x61946491648186906480819690868193867393627632849192719071403172858193918393629062805275327132703243919271928672857283918386328132)) = box12112_21_gram273_run0 := by decide +kernel

private theorem box12112_21_gram273_run : box12112_21_gram272_left.bind (run row12112Orientation.signs 32 0x61946491648186906480819690868193867393627632849192719071403172858193918393629062805275327132703243919271928672857283918386328132) = box12112_21_gram273_run0 :=
  box12112_21_gram273_run0_eq

def box12112_21_gram273 : Tree 12 := .close 32 0x61946491648186906480819690868193867393627632849192719071403172858193918393629062805275327132703243919271928672857283918386328132
private theorem box12112_21_gram273_checked : box12112_21_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram272_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram273_run (by decide +kernel)

private def box12112_21_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram272_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b263b3727532b263b3727285b263))).map Grid.toRows)
private def box12112_21_gram274_run0 : Option (Grid 12) := box12112_21_gram274_run0Rows.map Grid.ofRows
private theorem box12112_21_gram274_run0_eq : (box12112_21_gram272_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b263b3727532b263b3727285b263)) = box12112_21_gram274_run0 := by decide +kernel

private theorem box12112_21_gram274_run : box12112_21_gram272_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b263b3727532b263b3727285b263) = box12112_21_gram274_run0 :=
  box12112_21_gram274_run0_eq

private def box12112_21_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram274_run0 0 0 2 3 (44765067725803) false).map Grid.toRows)
private def box12112_21_gram274_left : Option (Grid 12) := box12112_21_gram274_leftRows.map Grid.ofRows
private theorem box12112_21_gram274_left_eq : splitChild? row12112Orientation.signs box12112_21_gram274_run0 0 0 2 3 (44765067725803) false = box12112_21_gram274_left := by decide +kernel

private def box12112_21_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram274_run0 0 0 2 3 (44765067725803) true).map Grid.toRows)
private def box12112_21_gram274_right : Option (Grid 12) := box12112_21_gram274_rightRows.map Grid.ofRows
private theorem box12112_21_gram274_right_eq : splitChild? row12112Orientation.signs box12112_21_gram274_run0 0 0 2 3 (44765067725803) true = box12112_21_gram274_right := by decide +kernel

private def box12112_21_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram274_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b372936265328132713251322130))).map Grid.toRows)
private def box12112_21_gram275_run0 : Option (Grid 12) := box12112_21_gram275_run0Rows.map Grid.ofRows
private theorem box12112_21_gram275_run0_eq : (box12112_21_gram274_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b372936265328132713251322130)) = box12112_21_gram275_run0 := by decide +kernel

private theorem box12112_21_gram275_run : box12112_21_gram274_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b372936265328132713251322130) = box12112_21_gram275_run0 :=
  box12112_21_gram275_run0_eq

def box12112_21_gram275 : Tree 12 := .close 13 0x21b7b1a5a19472839183b563b372936265328132713251322130
private theorem box12112_21_gram275_checked : box12112_21_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram275_run (by decide +kernel)

private def box12112_21_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram274_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3726532b132813251322130))).map Grid.toRows)
private def box12112_21_gram276_run0 : Option (Grid 12) := box12112_21_gram276_run0Rows.map Grid.ofRows
private theorem box12112_21_gram276_run0_eq : (box12112_21_gram274_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3726532b132813251322130)) = box12112_21_gram276_run0 := by decide +kernel

private theorem box12112_21_gram276_run : box12112_21_gram274_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3726532b132813251322130) = box12112_21_gram276_run0 :=
  box12112_21_gram276_run0_eq

def box12112_21_gram276 : Tree 12 := .close 11 0x51bab1a5a1949183b563b3726532b132813251322130
private theorem box12112_21_gram276_checked : box12112_21_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram276_run (by decide +kernel)

def box12112_21_gram274 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b3727285b263b3727532b263b3727285b263 2 3 (44765067725803) box12112_21_gram275 box12112_21_gram276
private theorem box12112_21_gram274_checked : box12112_21_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram272_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram274_run box12112_21_gram274_left_eq box12112_21_gram274_right_eq box12112_21_gram275_checked box12112_21_gram276_checked

def box12112_21_gram272 : Tree 12 := .split 7 0x5032867350639362763261326032 2 8 (-150695091889020) box12112_21_gram273 box12112_21_gram274
private theorem box12112_21_gram272_checked : box12112_21_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram271_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram272_run box12112_21_gram272_left_eq box12112_21_gram272_right_eq box12112_21_gram273_checked box12112_21_gram274_checked

private def box12112_21_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram271_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26393626532))).map Grid.toRows)
private def box12112_21_gram277_run0 : Option (Grid 12) := box12112_21_gram277_run0Rows.map Grid.ofRows
private theorem box12112_21_gram277_run0_eq : (box12112_21_gram271_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26393626532)) = box12112_21_gram277_run0 := by decide +kernel

private theorem box12112_21_gram277_run : box12112_21_gram271_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26393626532) = box12112_21_gram277_run0 :=
  box12112_21_gram277_run0_eq

private def box12112_21_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram277_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram277_left : Option (Grid 12) := box12112_21_gram277_leftRows.map Grid.ofRows
private theorem box12112_21_gram277_left_eq : splitChild? row12112Orientation.signs box12112_21_gram277_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram277_left := by decide +kernel

private def box12112_21_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram277_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram277_right : Option (Grid 12) := box12112_21_gram277_rightRows.map Grid.ofRows
private theorem box12112_21_gram277_right_eq : splitChild? row12112Orientation.signs box12112_21_gram277_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram277_right := by decide +kernel

private def box12112_21_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram277_left.bind (run row12112Orientation.signs 15 0x51bab1a5b563b372a152b132a2b1b1a57285a1949183b563b372b1328132))).map Grid.toRows)
private def box12112_21_gram278_run0 : Option (Grid 12) := box12112_21_gram278_run0Rows.map Grid.ofRows
private theorem box12112_21_gram278_run0_eq : (box12112_21_gram277_left.bind (run row12112Orientation.signs 15 0x51bab1a5b563b372a152b132a2b1b1a57285a1949183b563b372b1328132)) = box12112_21_gram278_run0 := by decide +kernel

private theorem box12112_21_gram278_run : box12112_21_gram277_left.bind (run row12112Orientation.signs 15 0x51bab1a5b563b372a152b132a2b1b1a57285a1949183b563b372b1328132) = box12112_21_gram278_run0 :=
  box12112_21_gram278_run0_eq

def box12112_21_gram278 : Tree 12 := .close 15 0x51bab1a5b563b372a152b132a2b1b1a57285a1949183b563b372b1328132
private theorem box12112_21_gram278_checked : box12112_21_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram277_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram278_run (by decide +kernel)

private def box12112_21_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram277_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152a2b1b321b1a57285a1527532b132a2b1b1a5a1949183b563b263b3729362b132b263b372927172859183b263b37293627532713292717285b263b3728132))).map Grid.toRows)
private def box12112_21_gram279_run0 : Option (Grid 12) := box12112_21_gram279_run0Rows.map Grid.ofRows
private theorem box12112_21_gram279_run0_eq : (box12112_21_gram277_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152a2b1b321b1a57285a1527532b132a2b1b1a5a1949183b563b263b3729362b132b263b372927172859183b263b37293627532713292717285b263b3728132)) = box12112_21_gram279_run0 := by decide +kernel

private def box12112_21_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram279_run0.bind (run row12112Orientation.signs 4 0x51bab1a5b563b372))).map Grid.toRows)
private def box12112_21_gram279_run32 : Option (Grid 12) := box12112_21_gram279_run32Rows.map Grid.ofRows
private theorem box12112_21_gram279_run32_eq : (box12112_21_gram279_run0.bind (run row12112Orientation.signs 4 0x51bab1a5b563b372)) = box12112_21_gram279_run32 := by decide +kernel

private theorem box12112_21_gram279_run : box12112_21_gram277_right.bind (run row12112Orientation.signs 36 0x51bab1a5b563b372a152a2b1b321b1a57285a1527532b132a2b1b1a5a1949183b563b263b3729362b132b263b372927172859183b263b37293627532713292717285b263b3728132) = box12112_21_gram279_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a5b563b372a152a2b1b321b1a57285a1527532b132a2b1b1a5a1949183b563b263b3729362b132b263b372927172859183b263b37293627532713292717285b263b3728132 box12112_21_gram279_run0_eq (box12112_21_gram279_run32_eq)

def box12112_21_gram279 : Tree 12 := .close 36 0x51bab1a5b563b372a152a2b1b321b1a57285a1527532b132a2b1b1a5a1949183b563b263b3729362b132b263b372927172859183b263b37293627532713292717285b263b3728132
private theorem box12112_21_gram279_checked : box12112_21_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram277_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram279_run (by decide +kernel)

def box12112_21_gram277 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b372b26393626532 2 8 (-150695091889020) box12112_21_gram278 box12112_21_gram279
private theorem box12112_21_gram277_checked : box12112_21_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram271_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram277_run box12112_21_gram277_left_eq box12112_21_gram277_right_eq box12112_21_gram278_checked box12112_21_gram279_checked

def box12112_21_gram271 : Tree 12 := .split 18 0x71329271728575327285753272857532728575327285752172837263b162613251322130 3 6 (6139022941609) box12112_21_gram272 box12112_21_gram277
private theorem box12112_21_gram271_checked : box12112_21_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram259_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram271_run box12112_21_gram271_left_eq box12112_21_gram271_right_eq box12112_21_gram272_checked box12112_21_gram277_checked

def box12112_21_gram259 : Tree 12 := .split 1 0xa285 2 3 (38160245881322) box12112_21_gram260 box12112_21_gram271
private theorem box12112_21_gram259_checked : box12112_21_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram258_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram259_run box12112_21_gram259_left_eq box12112_21_gram259_right_eq box12112_21_gram260_checked box12112_21_gram271_checked

private def box12112_21_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram258_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_21_gram280_run0 : Option (Grid 12) := box12112_21_gram280_run0Rows.map Grid.ofRows
private theorem box12112_21_gram280_run0_eq : (box12112_21_gram258_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_21_gram280_run0 := by decide +kernel

private theorem box12112_21_gram280_run : box12112_21_gram258_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_21_gram280_run0 :=
  box12112_21_gram280_run0_eq

private def box12112_21_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram280_run0 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram280_left : Option (Grid 12) := box12112_21_gram280_leftRows.map Grid.ofRows
private theorem box12112_21_gram280_left_eq : splitChild? row12112Orientation.signs box12112_21_gram280_run0 0 0 2 3 (38160245881322) false = box12112_21_gram280_left := by decide +kernel

private def box12112_21_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram280_run0 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram280_right : Option (Grid 12) := box12112_21_gram280_rightRows.map Grid.ofRows
private theorem box12112_21_gram280_right_eq : splitChild? row12112Orientation.signs box12112_21_gram280_run0 0 0 2 3 (38160245881322) true = box12112_21_gram280_right := by decide +kernel

private def box12112_21_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram280_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b832b873b563b2635163b372b263b37265328132b276b16576837283726381635382863261322130))).map Grid.toRows)
private def box12112_21_gram281_run0 : Option (Grid 12) := box12112_21_gram281_run0Rows.map Grid.ofRows
private theorem box12112_21_gram281_run0_eq : (box12112_21_gram280_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b832b873b563b2635163b372b263b37265328132b276b16576837283726381635382863261322130)) = box12112_21_gram281_run0 := by decide +kernel

private def box12112_21_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram281_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_21_gram281_run32 : Option (Grid 12) := box12112_21_gram281_run32Rows.map Grid.ofRows
private theorem box12112_21_gram281_run32_eq : (box12112_21_gram281_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_21_gram281_run32 := by decide +kernel

private theorem box12112_21_gram281_run : box12112_21_gram280_left.bind (run row12112Orientation.signs 33 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b832b873b563b2635163b372b263b37265328132b276b16576837283726381635382863261322130) = box12112_21_gram281_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b832b873b563b2635163b372b263b37265328132b276b16576837283726381635382863261322130 box12112_21_gram281_run0_eq (box12112_21_gram281_run32_eq)

def box12112_21_gram281 : Tree 12 := .close 33 0x51baa1b8b1a5b873b563a1526532b1325132a2b8b3875386a8b5b832b873b563b2635163b372b263b37265328132b276b16576837283726381635382863261322130
private theorem box12112_21_gram281_checked : box12112_21_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram280_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram281_run (by decide +kernel)

private def box12112_21_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram280_right.bind (run row12112Orientation.signs 2 0x76832130))).map Grid.toRows)
private def box12112_21_gram282_run0 : Option (Grid 12) := box12112_21_gram282_run0Rows.map Grid.ofRows
private theorem box12112_21_gram282_run0_eq : (box12112_21_gram280_right.bind (run row12112Orientation.signs 2 0x76832130)) = box12112_21_gram282_run0 := by decide +kernel

private theorem box12112_21_gram282_run : box12112_21_gram280_right.bind (run row12112Orientation.signs 2 0x76832130) = box12112_21_gram282_run0 :=
  box12112_21_gram282_run0_eq

private def box12112_21_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram282_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram282_left : Option (Grid 12) := box12112_21_gram282_leftRows.map Grid.ofRows
private theorem box12112_21_gram282_left_eq : splitChild? row12112Orientation.signs box12112_21_gram282_run0 0 0 3 6 (6139022941609) false = box12112_21_gram282_left := by decide +kernel

private def box12112_21_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram282_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram282_right : Option (Grid 12) := box12112_21_gram282_rightRows.map Grid.ofRows
private theorem box12112_21_gram282_right_eq : splitChild? row12112Orientation.signs box12112_21_gram282_run0 0 0 3 6 (6139022941609) true = box12112_21_gram282_right := by decide +kernel

private def box12112_21_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram282_left.bind (run row12112Orientation.signs 32 0x726381635386a8b5a28576b3b873b563b263b372b83265325386a8b5b873b563b263b372b263b372b263b163b372a0527283b263726350638632653261326032))).map Grid.toRows)
private def box12112_21_gram283_run0 : Option (Grid 12) := box12112_21_gram283_run0Rows.map Grid.ofRows
private theorem box12112_21_gram283_run0_eq : (box12112_21_gram282_left.bind (run row12112Orientation.signs 32 0x726381635386a8b5a28576b3b873b563b263b372b83265325386a8b5b873b563b263b372b263b372b263b163b372a0527283b263726350638632653261326032)) = box12112_21_gram283_run0 := by decide +kernel

private theorem box12112_21_gram283_run : box12112_21_gram282_left.bind (run row12112Orientation.signs 32 0x726381635386a8b5a28576b3b873b563b263b372b83265325386a8b5b873b563b263b372b263b372b263b163b372a0527283b263726350638632653261326032) = box12112_21_gram283_run0 :=
  box12112_21_gram283_run0_eq

private def box12112_21_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram283_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram283_left : Option (Grid 12) := box12112_21_gram283_leftRows.map Grid.ofRows
private theorem box12112_21_gram283_left_eq : splitChild? row12112Orientation.signs box12112_21_gram283_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram283_left := by decide +kernel

private def box12112_21_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram283_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram283_right : Option (Grid 12) := box12112_21_gram283_rightRows.map Grid.ofRows
private theorem box12112_21_gram283_right_eq : splitChild? row12112Orientation.signs box12112_21_gram283_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram283_right := by decide +kernel

private def box12112_21_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram283_left.bind (run row12112Orientation.signs 30 0x51baa1b5b1a5b563b372a152b132a2b1a150a0b8a8b5b1a5b873b563b263b063b372a1526532b13251325032a2857283b263806353825082b3728632))).map Grid.toRows)
private def box12112_21_gram284_run0 : Option (Grid 12) := box12112_21_gram284_run0Rows.map Grid.ofRows
private theorem box12112_21_gram284_run0_eq : (box12112_21_gram283_left.bind (run row12112Orientation.signs 30 0x51baa1b5b1a5b563b372a152b132a2b1a150a0b8a8b5b1a5b873b563b263b063b372a1526532b13251325032a2857283b263806353825082b3728632)) = box12112_21_gram284_run0 := by decide +kernel

private theorem box12112_21_gram284_run : box12112_21_gram283_left.bind (run row12112Orientation.signs 30 0x51baa1b5b1a5b563b372a152b132a2b1a150a0b8a8b5b1a5b873b563b263b063b372a1526532b13251325032a2857283b263806353825082b3728632) = box12112_21_gram284_run0 :=
  box12112_21_gram284_run0_eq

def box12112_21_gram284 : Tree 12 := .close 30 0x51baa1b5b1a5b563b372a152b132a2b1a150a0b8a8b5b1a5b873b563b263b063b372a1526532b13251325032a2857283b263806353825082b3728632
private theorem box12112_21_gram284_checked : box12112_21_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram284_run (by decide +kernel)

private def box12112_21_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram283_right.bind (run row12112Orientation.signs 11 0x51bab1a5b5635382a1825182b3726532b13281325132))).map Grid.toRows)
private def box12112_21_gram285_run0 : Option (Grid 12) := box12112_21_gram285_run0Rows.map Grid.ofRows
private theorem box12112_21_gram285_run0_eq : (box12112_21_gram283_right.bind (run row12112Orientation.signs 11 0x51bab1a5b5635382a1825182b3726532b13281325132)) = box12112_21_gram285_run0 := by decide +kernel

private theorem box12112_21_gram285_run : box12112_21_gram283_right.bind (run row12112Orientation.signs 11 0x51bab1a5b5635382a1825182b3726532b13281325132) = box12112_21_gram285_run0 :=
  box12112_21_gram285_run0_eq

def box12112_21_gram285 : Tree 12 := .close 11 0x51bab1a5b5635382a1825182b3726532b13281325132
private theorem box12112_21_gram285_checked : box12112_21_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram283_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram285_run (by decide +kernel)

def box12112_21_gram283 : Tree 12 := .split 32 0x726381635386a8b5a28576b3b873b563b263b372b83265325386a8b5b873b563b263b372b263b372b263b163b372a0527283b263726350638632653261326032 2 8 (-127832457398718) box12112_21_gram284 box12112_21_gram285
private theorem box12112_21_gram283_checked : box12112_21_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram282_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram283_run box12112_21_gram283_left_eq box12112_21_gram283_right_eq box12112_21_gram284_checked box12112_21_gram285_checked

private def box12112_21_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram282_right.bind (run row12112Orientation.signs 32 0x853282513251532151bab1a5b563b372a152b1325132a2b85386a8b5b873b563b2637263b372b83276b3b263b3726532b263b163b372538672837263863281327683b2638163865265326132))).map Grid.toRows)
private def box12112_21_gram286_run0 : Option (Grid 12) := box12112_21_gram286_run0Rows.map Grid.ofRows
private theorem box12112_21_gram286_run0_eq : (box12112_21_gram282_right.bind (run row12112Orientation.signs 32 0x853282513251532151bab1a5b563b372a152b1325132a2b85386a8b5b873b563b2637263b372b83276b3b263b3726532b263b163b372538672837263863281327683b2638163865265326132)) = box12112_21_gram286_run0 := by decide +kernel

private def box12112_21_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram286_run0.bind (run row12112Orientation.signs 6 0x853282513251532151bab1a5))).map Grid.toRows)
private def box12112_21_gram286_run32 : Option (Grid 12) := box12112_21_gram286_run32Rows.map Grid.ofRows
private theorem box12112_21_gram286_run32_eq : (box12112_21_gram286_run0.bind (run row12112Orientation.signs 6 0x853282513251532151bab1a5)) = box12112_21_gram286_run32 := by decide +kernel

private theorem box12112_21_gram286_run : box12112_21_gram282_right.bind (run row12112Orientation.signs 38 0x853282513251532151bab1a5b563b372a152b1325132a2b85386a8b5b873b563b2637263b372b83276b3b263b3726532b263b163b372538672837263863281327683b2638163865265326132) = box12112_21_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x853282513251532151bab1a5b563b372a152b1325132a2b85386a8b5b873b563b2637263b372b83276b3b263b3726532b263b163b372538672837263863281327683b2638163865265326132 box12112_21_gram286_run0_eq (box12112_21_gram286_run32_eq)

def box12112_21_gram286 : Tree 12 := .close 38 0x853282513251532151bab1a5b563b372a152b1325132a2b85386a8b5b873b563b2637263b372b83276b3b263b3726532b263b163b372538672837263863281327683b2638163865265326132
private theorem box12112_21_gram286_checked : box12112_21_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram286_run (by decide +kernel)

def box12112_21_gram282 : Tree 12 := .split 2 0x76832130 3 6 (6139022941609) box12112_21_gram283 box12112_21_gram286
private theorem box12112_21_gram282_checked : box12112_21_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram282_run box12112_21_gram282_left_eq box12112_21_gram282_right_eq box12112_21_gram283_checked box12112_21_gram286_checked

def box12112_21_gram280 : Tree 12 := .split 1 0x8652 2 3 (38160245881322) box12112_21_gram281 box12112_21_gram282
private theorem box12112_21_gram280_checked : box12112_21_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram258_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram280_run box12112_21_gram280_left_eq box12112_21_gram280_right_eq box12112_21_gram281_checked box12112_21_gram282_checked

def box12112_21_gram258 : Tree 12 := .split 4 0x5163516265326132 2 8 (-139263774643869) box12112_21_gram259 box12112_21_gram280
theorem box12112_21_gram258_checked : box12112_21_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram258_run box12112_21_gram258_left_eq box12112_21_gram258_right_eq box12112_21_gram259_checked box12112_21_gram280_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
