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
private def box12112_21_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram415_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_21_gram416_run0 : Option (Grid 12) := box12112_21_gram416_run0Rows.map Grid.ofRows
private theorem box12112_21_gram416_run0_eq : (box12112_21_gram415_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_21_gram416_run0 := by decide +kernel

private theorem box12112_21_gram416_run : box12112_21_gram415_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_21_gram416_run0 :=
  box12112_21_gram416_run0_eq

private def box12112_21_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram416_run0 0 0 3 6 (-5726427362695) false).map Grid.toRows)
private def box12112_21_gram416_left : Option (Grid 12) := box12112_21_gram416_leftRows.map Grid.ofRows
private theorem box12112_21_gram416_left_eq : splitChild? row12112Orientation.signs box12112_21_gram416_run0 0 0 3 6 (-5726427362695) false = box12112_21_gram416_left := by decide +kernel

private def box12112_21_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram416_run0 0 0 3 6 (-5726427362695) true).map Grid.toRows)
private def box12112_21_gram416_right : Option (Grid 12) := box12112_21_gram416_rightRows.map Grid.ofRows
private theorem box12112_21_gram416_right_eq : splitChild? row12112Orientation.signs box12112_21_gram416_run0 0 0 3 6 (-5726427362695) true = box12112_21_gram416_right := by decide +kernel

private def box12112_21_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram416_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_21_gram417_run0 : Option (Grid 12) := box12112_21_gram417_run0Rows.map Grid.ofRows
private theorem box12112_21_gram417_run0_eq : (box12112_21_gram416_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_21_gram417_run0 := by decide +kernel

private theorem box12112_21_gram417_run : box12112_21_gram416_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_21_gram417_run0 :=
  box12112_21_gram417_run0_eq

private def box12112_21_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram417_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram417_left : Option (Grid 12) := box12112_21_gram417_leftRows.map Grid.ofRows
private theorem box12112_21_gram417_left_eq : splitChild? row12112Orientation.signs box12112_21_gram417_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram417_left := by decide +kernel

private def box12112_21_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram417_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram417_right : Option (Grid 12) := box12112_21_gram417_rightRows.map Grid.ofRows
private theorem box12112_21_gram417_right_eq : splitChild? row12112Orientation.signs box12112_21_gram417_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram417_right := by decide +kernel

private def box12112_21_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram417_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b173b263b3725183b263b3728132b2767683728381638632))).map Grid.toRows)
private def box12112_21_gram418_run0 : Option (Grid 12) := box12112_21_gram418_run0Rows.map Grid.ofRows
private theorem box12112_21_gram418_run0_eq : (box12112_21_gram417_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b173b263b3725183b263b3728132b2767683728381638632)) = box12112_21_gram418_run0 := by decide +kernel

private theorem box12112_21_gram418_run : box12112_21_gram417_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b173b263b3725183b263b3728132b2767683728381638632) = box12112_21_gram418_run0 :=
  box12112_21_gram418_run0_eq

private def box12112_21_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram418_run0 0 0 2 3 (41000401721159) false).map Grid.toRows)
private def box12112_21_gram418_left : Option (Grid 12) := box12112_21_gram418_leftRows.map Grid.ofRows
private theorem box12112_21_gram418_left_eq : splitChild? row12112Orientation.signs box12112_21_gram418_run0 0 0 2 3 (41000401721159) false = box12112_21_gram418_left := by decide +kernel

private def box12112_21_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram418_run0 0 0 2 3 (41000401721159) true).map Grid.toRows)
private def box12112_21_gram418_right : Option (Grid 12) := box12112_21_gram418_rightRows.map Grid.ofRows
private theorem box12112_21_gram418_right_eq : splitChild? row12112Orientation.signs box12112_21_gram418_run0 0 0 2 3 (41000401721159) true = box12112_21_gram418_right := by decide +kernel

private def box12112_21_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram418_left.bind (run row12112Orientation.signs 32 0x5321213051baa1b832b7a187a8b5a7b5b873b5637563b263b832b53275326532b1325132b387538676b3b873b273b863b26351636532b38753867283b873b863b372863281322130))).map Grid.toRows)
private def box12112_21_gram419_run0 : Option (Grid 12) := box12112_21_gram419_run0Rows.map Grid.ofRows
private theorem box12112_21_gram419_run0_eq : (box12112_21_gram418_left.bind (run row12112Orientation.signs 32 0x5321213051baa1b832b7a187a8b5a7b5b873b5637563b263b832b53275326532b1325132b387538676b3b873b273b863b26351636532b38753867283b873b863b372863281322130)) = box12112_21_gram419_run0 := by decide +kernel

private def box12112_21_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram419_run0.bind (run row12112Orientation.signs 4 0x5321213051baa1b8))).map Grid.toRows)
private def box12112_21_gram419_run32 : Option (Grid 12) := box12112_21_gram419_run32Rows.map Grid.ofRows
private theorem box12112_21_gram419_run32_eq : (box12112_21_gram419_run0.bind (run row12112Orientation.signs 4 0x5321213051baa1b8)) = box12112_21_gram419_run32 := by decide +kernel

private theorem box12112_21_gram419_run : box12112_21_gram418_left.bind (run row12112Orientation.signs 36 0x5321213051baa1b832b7a187a8b5a7b5b873b5637563b263b832b53275326532b1325132b387538676b3b873b273b863b26351636532b38753867283b873b863b372863281322130) = box12112_21_gram419_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x5321213051baa1b832b7a187a8b5a7b5b873b5637563b263b832b53275326532b1325132b387538676b3b873b273b863b26351636532b38753867283b873b863b372863281322130 box12112_21_gram419_run0_eq (box12112_21_gram419_run32_eq)

def box12112_21_gram419 : Tree 12 := .close 36 0x5321213051baa1b832b7a187a8b5a7b5b873b5637563b263b832b53275326532b1325132b387538676b3b873b273b863b26351636532b38753867283b873b863b372863281322130
private theorem box12112_21_gram419_checked : box12112_21_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram418_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram419_run (by decide +kernel)

private def box12112_21_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram418_right.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b5a26586b3b873b263b832b5326532b387538686b3b873b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b3727283b263b37281322130))).map Grid.toRows)
private def box12112_21_gram420_run0 : Option (Grid 12) := box12112_21_gram420_run0Rows.map Grid.ofRows
private theorem box12112_21_gram420_run0_eq : (box12112_21_gram418_right.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b5a26586b3b873b263b832b5326532b387538686b3b873b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b3727283b263b37281322130)) = box12112_21_gram420_run0 := by decide +kernel

private def box12112_21_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram420_run0.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b5a26586b3b873b263b832b5326532b387538686b3b873b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387))).map Grid.toRows)
private def box12112_21_gram420_run32 : Option (Grid 12) := box12112_21_gram420_run32Rows.map Grid.ofRows
private theorem box12112_21_gram420_run32_eq : (box12112_21_gram420_run0.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b5a26586b3b873b263b832b5326532b387538686b3b873b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387)) = box12112_21_gram420_run32 := by decide +kernel

private theorem box12112_21_gram420_run : box12112_21_gram418_right.bind (run row12112Orientation.signs 64 0xa2b8b3875386a8b5a26586b3b873b263b832b5326532b387538686b3b873b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b3727283b263b37281322130) = box12112_21_gram420_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xa2b8b3875386a8b5a26586b3b873b263b832b5326532b387538686b3b873b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b3727283b263b37281322130 box12112_21_gram420_run0_eq (box12112_21_gram420_run32_eq)

private def box12112_21_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram420_run32 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram420_left : Option (Grid 12) := box12112_21_gram420_leftRows.map Grid.ofRows
private theorem box12112_21_gram420_left_eq : splitChild? row12112Orientation.signs box12112_21_gram420_run32 0 0 3 6 (-17591877666999) false = box12112_21_gram420_left := by decide +kernel

private def box12112_21_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram420_run32 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram420_right : Option (Grid 12) := box12112_21_gram420_rightRows.map Grid.ofRows
private theorem box12112_21_gram420_right_eq : splitChild? row12112Orientation.signs box12112_21_gram420_run32 0 0 3 6 (-17591877666999) true = box12112_21_gram420_right := by decide +kernel

private def box12112_21_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram420_left.bind (run row12112Orientation.signs 9 0x51bab1a5b563a1526532b1325132538686b3))).map Grid.toRows)
private def box12112_21_gram421_run0 : Option (Grid 12) := box12112_21_gram421_run0Rows.map Grid.ofRows
private theorem box12112_21_gram421_run0_eq : (box12112_21_gram420_left.bind (run row12112Orientation.signs 9 0x51bab1a5b563a1526532b1325132538686b3)) = box12112_21_gram421_run0 := by decide +kernel

private theorem box12112_21_gram421_run : box12112_21_gram420_left.bind (run row12112Orientation.signs 9 0x51bab1a5b563a1526532b1325132538686b3) = box12112_21_gram421_run0 :=
  box12112_21_gram421_run0_eq

def box12112_21_gram421 : Tree 12 := .close 9 0x51bab1a5b563a1526532b1325132538686b3
private theorem box12112_21_gram421_checked : box12112_21_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram420_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram421_run (by decide +kernel)

private def box12112_21_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram420_right.bind (run row12112Orientation.signs 17 0x523151baa1b85386a8b5b1a586b3b873b863b5638163a15286326532b13261325132))).map Grid.toRows)
private def box12112_21_gram422_run0 : Option (Grid 12) := box12112_21_gram422_run0Rows.map Grid.ofRows
private theorem box12112_21_gram422_run0_eq : (box12112_21_gram420_right.bind (run row12112Orientation.signs 17 0x523151baa1b85386a8b5b1a586b3b873b863b5638163a15286326532b13261325132)) = box12112_21_gram422_run0 := by decide +kernel

private theorem box12112_21_gram422_run : box12112_21_gram420_right.bind (run row12112Orientation.signs 17 0x523151baa1b85386a8b5b1a586b3b873b863b5638163a15286326532b13261325132) = box12112_21_gram422_run0 :=
  box12112_21_gram422_run0_eq

def box12112_21_gram422 : Tree 12 := .close 17 0x523151baa1b85386a8b5b1a586b3b873b863b5638163a15286326532b13261325132
private theorem box12112_21_gram422_checked : box12112_21_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram420_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram422_run (by decide +kernel)

def box12112_21_gram420 : Tree 12 := .split 64 0xa2b8b3875386a8b5a26586b3b873b263b832b5326532b387538686b3b873b263b832b387b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b3875386b873b263b372b8326532b263b3727283b263b37281322130 3 6 (-17591877666999) box12112_21_gram421 box12112_21_gram422
private theorem box12112_21_gram420_checked : box12112_21_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram418_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram420_run box12112_21_gram420_left_eq box12112_21_gram420_right_eq box12112_21_gram421_checked box12112_21_gram422_checked

def box12112_21_gram418 : Tree 12 := .split 16 0xb263b372b263b372b173b263b3725183b263b3728132b2767683728381638632 2 3 (41000401721159) box12112_21_gram419 box12112_21_gram420
private theorem box12112_21_gram418_checked : box12112_21_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram418_run box12112_21_gram418_left_eq box12112_21_gram418_right_eq box12112_21_gram419_checked box12112_21_gram420_checked

private def box12112_21_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram417_right.bind (run row12112Orientation.signs 13 0x76b37683863263b7b3877683b873b863863263b7b37676838632))).map Grid.toRows)
private def box12112_21_gram423_run0 : Option (Grid 12) := box12112_21_gram423_run0Rows.map Grid.ofRows
private theorem box12112_21_gram423_run0_eq : (box12112_21_gram417_right.bind (run row12112Orientation.signs 13 0x76b37683863263b7b3877683b873b863863263b7b37676838632)) = box12112_21_gram423_run0 := by decide +kernel

private theorem box12112_21_gram423_run : box12112_21_gram417_right.bind (run row12112Orientation.signs 13 0x76b37683863263b7b3877683b873b863863263b7b37676838632) = box12112_21_gram423_run0 :=
  box12112_21_gram423_run0_eq

def box12112_21_gram423 : Tree 12 := .close 13 0x76b37683863263b7b3877683b873b863863263b7b37676838632
private theorem box12112_21_gram423_checked : box12112_21_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram417_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram423_run (by decide +kernel)

def box12112_21_gram417 : Tree 12 := .split 2 0x72636132 2 8 (-93538505663266) box12112_21_gram418 box12112_21_gram423
private theorem box12112_21_gram417_checked : box12112_21_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram417_run box12112_21_gram417_left_eq box12112_21_gram417_right_eq box12112_21_gram418_checked box12112_21_gram423_checked

private def box12112_21_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram416_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432b1328132613251322130a2b832b84298b387928642a582b3b873a2b8b387a8b582b3b873b563b2635163b832b532b387538682b3b873b2638163b8328632b38782b3b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372728372637683b263865265326132))).map Grid.toRows)
private def box12112_21_gram424_run0 : Option (Grid 12) := box12112_21_gram424_run0Rows.map Grid.ofRows
private theorem box12112_21_gram424_run0_eq : (box12112_21_gram416_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432b1328132613251322130a2b832b84298b387928642a582b3b873a2b8b387a8b582b3b873b563b2635163b832b532b387538682b3b873b2638163b8328632b38782b3b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372728372637683b263865265326132)) = box12112_21_gram424_run0 := by decide +kernel

private def box12112_21_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram424_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432b1328132613251322130a2b832b84298b387928642a582b3b873a2b8b387a8b582b3b873b563b2635163b832b532b387538682b3b873b2638163b8328632b387))).map Grid.toRows)
private def box12112_21_gram424_run32 : Option (Grid 12) := box12112_21_gram424_run32Rows.map Grid.ofRows
private theorem box12112_21_gram424_run32_eq : (box12112_21_gram424_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432b1328132613251322130a2b832b84298b387928642a582b3b873a2b8b387a8b582b3b873b563b2635163b832b532b387538682b3b873b2638163b8328632b387)) = box12112_21_gram424_run32 := by decide +kernel

private def box12112_21_gram424_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram424_run32.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432))).map Grid.toRows)
private def box12112_21_gram424_run64 : Option (Grid 12) := box12112_21_gram424_run64Rows.map Grid.ofRows
private theorem box12112_21_gram424_run64_eq : (box12112_21_gram424_run32.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432)) = box12112_21_gram424_run64 := by decide +kernel

private theorem box12112_21_gram424_run : box12112_21_gram416_right.bind (run row12112Orientation.signs 75 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432b1328132613251322130a2b832b84298b387928642a582b3b873a2b8b387a8b582b3b873b563b2635163b832b532b387538682b3b873b2638163b8328632b38782b3b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372728372637683b263865265326132) = box12112_21_gram424_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432b1328132613251322130a2b832b84298b387928642a582b3b873a2b8b387a8b582b3b873b563b2635163b832b532b387538682b3b873b2638163b8328632b38782b3b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372728372637683b263865265326132 box12112_21_gram424_run0_eq (run_from_eq row12112Orientation.signs 32 11 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432b1328132613251322130a2b832b84298b387928642a582b3b873a2b8b387a8b582b3b873b563b2635163b832b532b387538682b3b873b2638163b8328632b387 box12112_21_gram424_run32_eq (box12112_21_gram424_run64_eq))

def box12112_21_gram424 : Tree 12 := .close 75 0x51baa1b8a8b5b1a4b873b5638163a152b8326532b432b1328132613251322130a2b832b84298b387928642a582b3b873a2b8b387a8b582b3b873b563b2635163b832b532b387538682b3b873b2638163b8328632b38782b3b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372728372637683b263865265326132
private theorem box12112_21_gram424_checked : box12112_21_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram416_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram424_run (by decide +kernel)

def box12112_21_gram416 : Tree 12 := .split 3 0x865265322130 3 6 (-5726427362695) box12112_21_gram417 box12112_21_gram424
theorem box12112_21_gram416_checked : box12112_21_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram415_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram416_run box12112_21_gram416_left_eq box12112_21_gram416_right_eq box12112_21_gram417_checked box12112_21_gram424_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
