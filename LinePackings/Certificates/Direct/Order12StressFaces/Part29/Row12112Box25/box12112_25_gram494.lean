module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram493_left.bind (run row12112Orientation.signs 4 0x5120726350636532))).map Grid.toRows)
private def box12112_25_gram494_run0 : Option (Grid 12) := box12112_25_gram494_run0Rows.map Grid.ofRows
private theorem box12112_25_gram494_run0_eq : (box12112_25_gram493_left.bind (run row12112Orientation.signs 4 0x5120726350636532)) = box12112_25_gram494_run0 := by decide +kernel

private theorem box12112_25_gram494_run : box12112_25_gram493_left.bind (run row12112Orientation.signs 4 0x5120726350636532) = box12112_25_gram494_run0 :=
  box12112_25_gram494_run0_eq

private def box12112_25_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram494_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram494_left : Option (Grid 12) := box12112_25_gram494_leftRows.map Grid.ofRows
private theorem box12112_25_gram494_left_eq : splitChild? row12112Orientation.signs box12112_25_gram494_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram494_left := by decide +kernel

private def box12112_25_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram494_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram494_right : Option (Grid 12) := box12112_25_gram494_rightRows.map Grid.ofRows
private theorem box12112_25_gram494_right_eq : splitChild? row12112Orientation.signs box12112_25_gram494_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram494_right := by decide +kernel

private theorem box12112_25_gram495_run : box12112_25_gram494_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram494_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram494_left

private def box12112_25_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram494_left 0 0 2 3 (74874992685891) false).map Grid.toRows)
private def box12112_25_gram495_left : Option (Grid 12) := box12112_25_gram495_leftRows.map Grid.ofRows
private theorem box12112_25_gram495_left_eq : splitChild? row12112Orientation.signs box12112_25_gram494_left 0 0 2 3 (74874992685891) false = box12112_25_gram495_left := by decide +kernel

private def box12112_25_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram494_left 0 0 2 3 (74874992685891) true).map Grid.toRows)
private def box12112_25_gram495_right : Option (Grid 12) := box12112_25_gram495_rightRows.map Grid.ofRows
private theorem box12112_25_gram495_right_eq : splitChild? row12112Orientation.signs box12112_25_gram494_left 0 0 2 3 (74874992685891) true = box12112_25_gram495_right := by decide +kernel

private def box12112_25_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram495_left.bind (run row12112Orientation.signs 4 0x7283b16261322130))).map Grid.toRows)
private def box12112_25_gram496_run0 : Option (Grid 12) := box12112_25_gram496_run0Rows.map Grid.ofRows
private theorem box12112_25_gram496_run0_eq : (box12112_25_gram495_left.bind (run row12112Orientation.signs 4 0x7283b16261322130)) = box12112_25_gram496_run0 := by decide +kernel

private theorem box12112_25_gram496_run : box12112_25_gram495_left.bind (run row12112Orientation.signs 4 0x7283b16261322130) = box12112_25_gram496_run0 :=
  box12112_25_gram496_run0_eq

private def box12112_25_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram496_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram496_left : Option (Grid 12) := box12112_25_gram496_leftRows.map Grid.ofRows
private theorem box12112_25_gram496_left_eq : splitChild? row12112Orientation.signs box12112_25_gram496_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram496_left := by decide +kernel

private def box12112_25_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram496_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram496_right : Option (Grid 12) := box12112_25_gram496_rightRows.map Grid.ofRows
private theorem box12112_25_gram496_right_eq : splitChild? row12112Orientation.signs box12112_25_gram496_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram496_right := by decide +kernel

private def box12112_25_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram496_left.bind (run row12112Orientation.signs 5 0x81638632867376326032))).map Grid.toRows)
private def box12112_25_gram497_run0 : Option (Grid 12) := box12112_25_gram497_run0Rows.map Grid.ofRows
private theorem box12112_25_gram497_run0_eq : (box12112_25_gram496_left.bind (run row12112Orientation.signs 5 0x81638632867376326032)) = box12112_25_gram497_run0 := by decide +kernel

private theorem box12112_25_gram497_run : box12112_25_gram496_left.bind (run row12112Orientation.signs 5 0x81638632867376326032) = box12112_25_gram497_run0 :=
  box12112_25_gram497_run0_eq

private def box12112_25_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram497_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram497_left : Option (Grid 12) := box12112_25_gram497_leftRows.map Grid.ofRows
private theorem box12112_25_gram497_left_eq : splitChild? row12112Orientation.signs box12112_25_gram497_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram497_left := by decide +kernel

private def box12112_25_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram497_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram497_right : Option (Grid 12) := box12112_25_gram497_rightRows.map Grid.ofRows
private theorem box12112_25_gram497_right_eq : splitChild? row12112Orientation.signs box12112_25_gram497_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram497_right := by decide +kernel

private def box12112_25_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram497_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639582918292719286b3767683728371838063538286328132))).map Grid.toRows)
private def box12112_25_gram498_run0 : Option (Grid 12) := box12112_25_gram498_run0Rows.map Grid.ofRows
private theorem box12112_25_gram498_run0_eq : (box12112_25_gram497_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639582918292719286b3767683728371838063538286328132)) = box12112_25_gram498_run0 := by decide +kernel

private theorem box12112_25_gram498_run : box12112_25_gram497_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639582918292719286b3767683728371838063538286328132) = box12112_25_gram498_run0 :=
  box12112_25_gram498_run0_eq

private def box12112_25_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram498_run0 0 0 2 3 (66918324630089) false).map Grid.toRows)
private def box12112_25_gram498_left : Option (Grid 12) := box12112_25_gram498_leftRows.map Grid.ofRows
private theorem box12112_25_gram498_left_eq : splitChild? row12112Orientation.signs box12112_25_gram498_run0 0 0 2 3 (66918324630089) false = box12112_25_gram498_left := by decide +kernel

private def box12112_25_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram498_run0 0 0 2 3 (66918324630089) true).map Grid.toRows)
private def box12112_25_gram498_right : Option (Grid 12) := box12112_25_gram498_rightRows.map Grid.ofRows
private theorem box12112_25_gram498_right_eq : splitChild? row12112Orientation.signs box12112_25_gram498_run0 0 0 2 3 (66918324630089) true = box12112_25_gram498_right := by decide +kernel

private def box12112_25_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram498_left.bind (run row12112Orientation.signs 18 0x321021b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130))).map Grid.toRows)
private def box12112_25_gram499_run0 : Option (Grid 12) := box12112_25_gram499_run0Rows.map Grid.ofRows
private theorem box12112_25_gram499_run0_eq : (box12112_25_gram498_left.bind (run row12112Orientation.signs 18 0x321021b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130)) = box12112_25_gram499_run0 := by decide +kernel

private theorem box12112_25_gram499_run : box12112_25_gram498_left.bind (run row12112Orientation.signs 18 0x321021b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130) = box12112_25_gram499_run0 :=
  box12112_25_gram499_run0_eq

def box12112_25_gram499 : Tree 12 := .close 18 0x321021b7b1a5a1947283b563b2636582538291825182b372863265328132713251322130
private theorem box12112_25_gram499_checked : box12112_25_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram498_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram499_run (by decide +kernel)

private def box12112_25_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram498_right.bind (run row12112Orientation.signs 19 0x8491846186906198819690869183908293629062905286328132613280326032503292712130))).map Grid.toRows)
private def box12112_25_gram500_run0 : Option (Grid 12) := box12112_25_gram500_run0Rows.map Grid.ofRows
private theorem box12112_25_gram500_run0_eq : (box12112_25_gram498_right.bind (run row12112Orientation.signs 19 0x8491846186906198819690869183908293629062905286328132613280326032503292712130)) = box12112_25_gram500_run0 := by decide +kernel

private theorem box12112_25_gram500_run : box12112_25_gram498_right.bind (run row12112Orientation.signs 19 0x8491846186906198819690869183908293629062905286328132613280326032503292712130) = box12112_25_gram500_run0 :=
  box12112_25_gram500_run0_eq

def box12112_25_gram500 : Tree 12 := .close 19 0x8491846186906198819690869183908293629062905286328132613280326032503292712130
private theorem box12112_25_gram500_checked : box12112_25_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram498_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram500_run (by decide +kernel)

def box12112_25_gram498 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639582918292719286b3767683728371838063538286328132 2 3 (66918324630089) box12112_25_gram499 box12112_25_gram500
private theorem box12112_25_gram498_checked : box12112_25_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram497_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram498_run box12112_25_gram498_left_eq box12112_25_gram498_right_eq box12112_25_gram499_checked box12112_25_gram500_checked

private theorem box12112_25_gram501_run : box12112_25_gram497_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram497_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram497_right

private def box12112_25_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram497_right 0 0 2 3 (66918324630089) false).map Grid.toRows)
private def box12112_25_gram501_left : Option (Grid 12) := box12112_25_gram501_leftRows.map Grid.ofRows
private theorem box12112_25_gram501_left_eq : splitChild? row12112Orientation.signs box12112_25_gram497_right 0 0 2 3 (66918324630089) false = box12112_25_gram501_left := by decide +kernel

private def box12112_25_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram497_right 0 0 2 3 (66918324630089) true).map Grid.toRows)
private def box12112_25_gram501_right : Option (Grid 12) := box12112_25_gram501_rightRows.map Grid.ofRows
private theorem box12112_25_gram501_right_eq : splitChild? row12112Orientation.signs box12112_25_gram497_right 0 0 2 3 (66918324630089) true = box12112_25_gram501_right := by decide +kernel

private def box12112_25_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram501_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130))).map Grid.toRows)
private def box12112_25_gram502_run0 : Option (Grid 12) := box12112_25_gram502_run0Rows.map Grid.ofRows
private theorem box12112_25_gram502_run0_eq : (box12112_25_gram501_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130)) = box12112_25_gram502_run0 := by decide +kernel

private theorem box12112_25_gram502_run : box12112_25_gram501_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130) = box12112_25_gram502_run0 :=
  box12112_25_gram502_run0_eq

def box12112_25_gram502 : Tree 12 := .close 12 0x619491846483845391824381846153828632813261322130
private theorem box12112_25_gram502_checked : box12112_25_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram502_run (by decide +kernel)

private def box12112_25_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram501_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_25_gram503_run0 : Option (Grid 12) := box12112_25_gram503_run0Rows.map Grid.ofRows
private theorem box12112_25_gram503_run0_eq : (box12112_25_gram501_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_25_gram503_run0 := by decide +kernel

private theorem box12112_25_gram503_run : box12112_25_gram501_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_25_gram503_run0 :=
  box12112_25_gram503_run0_eq

def box12112_25_gram503 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_25_gram503_checked : box12112_25_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram503_run (by decide +kernel)

def box12112_25_gram501 : Tree 12 := .split 0 0x0 2 3 (66918324630089) box12112_25_gram502 box12112_25_gram503
private theorem box12112_25_gram501_checked : box12112_25_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram497_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram501_run box12112_25_gram501_left_eq box12112_25_gram501_right_eq box12112_25_gram502_checked box12112_25_gram503_checked

def box12112_25_gram497 : Tree 12 := .split 5 0x81638632867376326032 2 8 (-106521794291262) box12112_25_gram498 box12112_25_gram501
private theorem box12112_25_gram497_checked : box12112_25_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram496_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram497_run box12112_25_gram497_left_eq box12112_25_gram497_right_eq box12112_25_gram498_checked box12112_25_gram501_checked

private def box12112_25_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram496_right.bind (run row12112Orientation.signs 7 0xb376768381638632867376326132))).map Grid.toRows)
private def box12112_25_gram504_run0 : Option (Grid 12) := box12112_25_gram504_run0Rows.map Grid.ofRows
private theorem box12112_25_gram504_run0_eq : (box12112_25_gram496_right.bind (run row12112Orientation.signs 7 0xb376768381638632867376326132)) = box12112_25_gram504_run0 := by decide +kernel

private theorem box12112_25_gram504_run : box12112_25_gram496_right.bind (run row12112Orientation.signs 7 0xb376768381638632867376326132) = box12112_25_gram504_run0 :=
  box12112_25_gram504_run0_eq

private def box12112_25_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram504_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram504_left : Option (Grid 12) := box12112_25_gram504_leftRows.map Grid.ofRows
private theorem box12112_25_gram504_left_eq : splitChild? row12112Orientation.signs box12112_25_gram504_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram504_left := by decide +kernel

private def box12112_25_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram504_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram504_right : Option (Grid 12) := box12112_25_gram504_rightRows.map Grid.ofRows
private theorem box12112_25_gram504_right_eq : splitChild? row12112Orientation.signs box12112_25_gram504_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram504_right := by decide +kernel

private def box12112_25_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram504_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b26371327283))).map Grid.toRows)
private def box12112_25_gram505_run0 : Option (Grid 12) := box12112_25_gram505_run0Rows.map Grid.ofRows
private theorem box12112_25_gram505_run0_eq : (box12112_25_gram504_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b26371327283)) = box12112_25_gram505_run0 := by decide +kernel

private theorem box12112_25_gram505_run : box12112_25_gram504_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b26371327283) = box12112_25_gram505_run0 :=
  box12112_25_gram505_run0_eq

private def box12112_25_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram505_run0 0 0 2 3 (66918324630089) false).map Grid.toRows)
private def box12112_25_gram505_left : Option (Grid 12) := box12112_25_gram505_leftRows.map Grid.ofRows
private theorem box12112_25_gram505_left_eq : splitChild? row12112Orientation.signs box12112_25_gram505_run0 0 0 2 3 (66918324630089) false = box12112_25_gram505_left := by decide +kernel

private def box12112_25_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram505_run0 0 0 2 3 (66918324630089) true).map Grid.toRows)
private def box12112_25_gram505_right : Option (Grid 12) := box12112_25_gram505_rightRows.map Grid.ofRows
private theorem box12112_25_gram505_right_eq : splitChild? row12112Orientation.signs box12112_25_gram505_run0 0 0 2 3 (66918324630089) true = box12112_25_gram505_right := by decide +kernel

private def box12112_25_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram505_left.bind (run row12112Orientation.signs 23 0x107371b2703272b1b1a5a19472839183b563b263658253825182b372b17293628632653281327132513292712130))).map Grid.toRows)
private def box12112_25_gram506_run0 : Option (Grid 12) := box12112_25_gram506_run0Rows.map Grid.ofRows
private theorem box12112_25_gram506_run0_eq : (box12112_25_gram505_left.bind (run row12112Orientation.signs 23 0x107371b2703272b1b1a5a19472839183b563b263658253825182b372b17293628632653281327132513292712130)) = box12112_25_gram506_run0 := by decide +kernel

private theorem box12112_25_gram506_run : box12112_25_gram505_left.bind (run row12112Orientation.signs 23 0x107371b2703272b1b1a5a19472839183b563b263658253825182b372b17293628632653281327132513292712130) = box12112_25_gram506_run0 :=
  box12112_25_gram506_run0_eq

def box12112_25_gram506 : Tree 12 := .close 23 0x107371b2703272b1b1a5a19472839183b563b263658253825182b372b17293628632653281327132513292712130
private theorem box12112_25_gram506_checked : box12112_25_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram505_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram506_run (by decide +kernel)

private def box12112_25_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram505_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563a9829182b372b172653271329271a251b3219286b1a5a19472839183b563b263658253825182b372b17293628632653281327132513292712130))).map Grid.toRows)
private def box12112_25_gram507_run0 : Option (Grid 12) := box12112_25_gram507_run0Rows.map Grid.ofRows
private theorem box12112_25_gram507_run0_eq : (box12112_25_gram505_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563a9829182b372b172653271329271a251b3219286b1a5a19472839183b563b263658253825182b372b17293628632653281327132513292712130)) = box12112_25_gram507_run0 := by decide +kernel

private theorem box12112_25_gram507_run : box12112_25_gram505_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563a9829182b372b172653271329271a251b3219286b1a5a19472839183b563b263658253825182b372b17293628632653281327132513292712130) = box12112_25_gram507_run0 :=
  box12112_25_gram507_run0_eq

def box12112_25_gram507 : Tree 12 := .close 32 0xb1a5a194b563a9829182b372b172653271329271a251b3219286b1a5a19472839183b563b263658253825182b372b17293628632653281327132513292712130
private theorem box12112_25_gram507_checked : box12112_25_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram505_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram507_run (by decide +kernel)

def box12112_25_gram505 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b263b372b26371327283 2 3 (66918324630089) box12112_25_gram506 box12112_25_gram507
private theorem box12112_25_gram505_checked : box12112_25_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram504_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram505_run box12112_25_gram505_left_eq box12112_25_gram505_right_eq box12112_25_gram506_checked box12112_25_gram507_checked

private def box12112_25_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram504_right.bind (run row12112Orientation.signs 18 0xa285b372a8b5b873b563b263b372b263b372b263b372b263b3727283b263658253828632))).map Grid.toRows)
private def box12112_25_gram508_run0 : Option (Grid 12) := box12112_25_gram508_run0Rows.map Grid.ofRows
private theorem box12112_25_gram508_run0_eq : (box12112_25_gram504_right.bind (run row12112Orientation.signs 18 0xa285b372a8b5b873b563b263b372b263b372b263b372b263b3727283b263658253828632)) = box12112_25_gram508_run0 := by decide +kernel

private theorem box12112_25_gram508_run : box12112_25_gram504_right.bind (run row12112Orientation.signs 18 0xa285b372a8b5b873b563b263b372b263b372b263b372b263b3727283b263658253828632) = box12112_25_gram508_run0 :=
  box12112_25_gram508_run0_eq

private def box12112_25_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram508_run0 0 0 2 3 (66918324630089) false).map Grid.toRows)
private def box12112_25_gram508_left : Option (Grid 12) := box12112_25_gram508_leftRows.map Grid.ofRows
private theorem box12112_25_gram508_left_eq : splitChild? row12112Orientation.signs box12112_25_gram508_run0 0 0 2 3 (66918324630089) false = box12112_25_gram508_left := by decide +kernel

private def box12112_25_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram508_run0 0 0 2 3 (66918324630089) true).map Grid.toRows)
private def box12112_25_gram508_right : Option (Grid 12) := box12112_25_gram508_rightRows.map Grid.ofRows
private theorem box12112_25_gram508_right_eq : splitChild? row12112Orientation.signs box12112_25_gram508_run0 0 0 2 3 (66918324630089) true = box12112_25_gram508_right := by decide +kernel

private def box12112_25_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram508_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263918251826532813251322130))).map Grid.toRows)
private def box12112_25_gram509_run0 : Option (Grid 12) := box12112_25_gram509_run0Rows.map Grid.ofRows
private theorem box12112_25_gram509_run0_eq : (box12112_25_gram508_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263918251826532813251322130)) = box12112_25_gram509_run0 := by decide +kernel

private theorem box12112_25_gram509_run : box12112_25_gram508_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263918251826532813251322130) = box12112_25_gram509_run0 :=
  box12112_25_gram509_run0_eq

def box12112_25_gram509 : Tree 12 := .close 13 0x21b7b1a5a19472837183b563b263918251826532813251322130
private theorem box12112_25_gram509_checked : box12112_25_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram508_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram509_run (by decide +kernel)

private def box12112_25_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram508_right.bind (run row12112Orientation.signs 16 0x825151bab1a5a194b5636582538291825182a15286326532b132813251322130))).map Grid.toRows)
private def box12112_25_gram510_run0 : Option (Grid 12) := box12112_25_gram510_run0Rows.map Grid.ofRows
private theorem box12112_25_gram510_run0_eq : (box12112_25_gram508_right.bind (run row12112Orientation.signs 16 0x825151bab1a5a194b5636582538291825182a15286326532b132813251322130)) = box12112_25_gram510_run0 := by decide +kernel

private theorem box12112_25_gram510_run : box12112_25_gram508_right.bind (run row12112Orientation.signs 16 0x825151bab1a5a194b5636582538291825182a15286326532b132813251322130) = box12112_25_gram510_run0 :=
  box12112_25_gram510_run0_eq

def box12112_25_gram510 : Tree 12 := .close 16 0x825151bab1a5a194b5636582538291825182a15286326532b132813251322130
private theorem box12112_25_gram510_checked : box12112_25_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram508_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram510_run (by decide +kernel)

def box12112_25_gram508 : Tree 12 := .split 18 0xa285b372a8b5b873b563b263b372b263b372b263b372b263b3727283b263658253828632 2 3 (66918324630089) box12112_25_gram509 box12112_25_gram510
private theorem box12112_25_gram508_checked : box12112_25_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram504_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram508_run box12112_25_gram508_left_eq box12112_25_gram508_right_eq box12112_25_gram509_checked box12112_25_gram510_checked

def box12112_25_gram504 : Tree 12 := .split 7 0xb376768381638632867376326132 2 8 (-106521794291262) box12112_25_gram505 box12112_25_gram508
private theorem box12112_25_gram504_checked : box12112_25_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram504_run box12112_25_gram504_left_eq box12112_25_gram504_right_eq box12112_25_gram505_checked box12112_25_gram508_checked

def box12112_25_gram496 : Tree 12 := .split 4 0x7283b16261322130 3 6 (-15735491598025) box12112_25_gram497 box12112_25_gram504
private theorem box12112_25_gram496_checked : box12112_25_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram496_run box12112_25_gram496_left_eq box12112_25_gram496_right_eq box12112_25_gram497_checked box12112_25_gram504_checked

private def box12112_25_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram495_right.bind (run row12112Orientation.signs 4 0x9271728381322130))).map Grid.toRows)
private def box12112_25_gram511_run0 : Option (Grid 12) := box12112_25_gram511_run0Rows.map Grid.ofRows
private theorem box12112_25_gram511_run0_eq : (box12112_25_gram495_right.bind (run row12112Orientation.signs 4 0x9271728381322130)) = box12112_25_gram511_run0 := by decide +kernel

private theorem box12112_25_gram511_run : box12112_25_gram495_right.bind (run row12112Orientation.signs 4 0x9271728381322130) = box12112_25_gram511_run0 :=
  box12112_25_gram511_run0_eq

private def box12112_25_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram511_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram511_left : Option (Grid 12) := box12112_25_gram511_leftRows.map Grid.ofRows
private theorem box12112_25_gram511_left_eq : splitChild? row12112Orientation.signs box12112_25_gram511_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram511_left := by decide +kernel

private def box12112_25_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram511_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram511_right : Option (Grid 12) := box12112_25_gram511_rightRows.map Grid.ofRows
private theorem box12112_25_gram511_right_eq : splitChild? row12112Orientation.signs box12112_25_gram511_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram511_right := by decide +kernel

private def box12112_25_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram511_left.bind (run row12112Orientation.signs 4 0x9271918386739362))).map Grid.toRows)
private def box12112_25_gram512_run0 : Option (Grid 12) := box12112_25_gram512_run0Rows.map Grid.ofRows
private theorem box12112_25_gram512_run0_eq : (box12112_25_gram511_left.bind (run row12112Orientation.signs 4 0x9271918386739362)) = box12112_25_gram512_run0 := by decide +kernel

private theorem box12112_25_gram512_run : box12112_25_gram511_left.bind (run row12112Orientation.signs 4 0x9271918386739362) = box12112_25_gram512_run0 :=
  box12112_25_gram512_run0_eq

private def box12112_25_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram512_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram512_left : Option (Grid 12) := box12112_25_gram512_leftRows.map Grid.ofRows
private theorem box12112_25_gram512_left_eq : splitChild? row12112Orientation.signs box12112_25_gram512_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram512_left := by decide +kernel

private def box12112_25_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram512_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram512_right : Option (Grid 12) := box12112_25_gram512_rightRows.map Grid.ofRows
private theorem box12112_25_gram512_right_eq : splitChild? row12112Orientation.signs box12112_25_gram512_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram512_right := by decide +kernel

private def box12112_25_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram512_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132))).map Grid.toRows)
private def box12112_25_gram513_run0 : Option (Grid 12) := box12112_25_gram513_run0Rows.map Grid.ofRows
private theorem box12112_25_gram513_run0_eq : (box12112_25_gram512_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132)) = box12112_25_gram513_run0 := by decide +kernel

private theorem box12112_25_gram513_run : box12112_25_gram512_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132) = box12112_25_gram513_run0 :=
  box12112_25_gram513_run0_eq

def box12112_25_gram513 : Tree 12 := .close 10 0x9286869286329271829692867283918386328132
private theorem box12112_25_gram513_checked : box12112_25_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram512_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram513_run (by decide +kernel)

private theorem box12112_25_gram514_run : box12112_25_gram512_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram512_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram512_right

private def box12112_25_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram512_right 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram514_left : Option (Grid 12) := box12112_25_gram514_leftRows.map Grid.ofRows
private theorem box12112_25_gram514_left_eq : splitChild? row12112Orientation.signs box12112_25_gram512_right 0 0 2 3 (82831660741693) false = box12112_25_gram514_left := by decide +kernel

private def box12112_25_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram512_right 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram514_right : Option (Grid 12) := box12112_25_gram514_rightRows.map Grid.ofRows
private theorem box12112_25_gram514_right_eq : splitChild? row12112Orientation.signs box12112_25_gram512_right 0 0 2 3 (82831660741693) true = box12112_25_gram514_right := by decide +kernel

private def box12112_25_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram514_left.bind (run row12112Orientation.signs 15 0x619881969186816386929271619892867283918371838632813261322130))).map Grid.toRows)
private def box12112_25_gram515_run0 : Option (Grid 12) := box12112_25_gram515_run0Rows.map Grid.ofRows
private theorem box12112_25_gram515_run0_eq : (box12112_25_gram514_left.bind (run row12112Orientation.signs 15 0x619881969186816386929271619892867283918371838632813261322130)) = box12112_25_gram515_run0 := by decide +kernel

private theorem box12112_25_gram515_run : box12112_25_gram514_left.bind (run row12112Orientation.signs 15 0x619881969186816386929271619892867283918371838632813261322130) = box12112_25_gram515_run0 :=
  box12112_25_gram515_run0_eq

def box12112_25_gram515 : Tree 12 := .close 15 0x619881969186816386929271619892867283918371838632813261322130
private theorem box12112_25_gram515_checked : box12112_25_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram514_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram515_run (by decide +kernel)

private def box12112_25_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram514_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_25_gram516_run0 : Option (Grid 12) := box12112_25_gram516_run0Rows.map Grid.ofRows
private theorem box12112_25_gram516_run0_eq : (box12112_25_gram514_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_25_gram516_run0 := by decide +kernel

private theorem box12112_25_gram516_run : box12112_25_gram514_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_25_gram516_run0 :=
  box12112_25_gram516_run0_eq

def box12112_25_gram516 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_25_gram516_checked : box12112_25_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram514_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram516_run (by decide +kernel)

def box12112_25_gram514 : Tree 12 := .split 0 0x0 2 3 (82831660741693) box12112_25_gram515 box12112_25_gram516
private theorem box12112_25_gram514_checked : box12112_25_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram512_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram514_run box12112_25_gram514_left_eq box12112_25_gram514_right_eq box12112_25_gram515_checked box12112_25_gram516_checked

def box12112_25_gram512 : Tree 12 := .split 4 0x9271918386739362 2 8 (-106521794291262) box12112_25_gram513 box12112_25_gram514
private theorem box12112_25_gram512_checked : box12112_25_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram511_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram512_run box12112_25_gram512_left_eq box12112_25_gram512_right_eq box12112_25_gram513_checked box12112_25_gram514_checked

private def box12112_25_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram511_right.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_25_gram517_run0 : Option (Grid 12) := box12112_25_gram517_run0Rows.map Grid.ofRows
private theorem box12112_25_gram517_run0_eq : (box12112_25_gram511_right.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_25_gram517_run0 := by decide +kernel

private theorem box12112_25_gram517_run : box12112_25_gram511_right.bind (run row12112Orientation.signs 2 0x86736032) = box12112_25_gram517_run0 :=
  box12112_25_gram517_run0_eq

private def box12112_25_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram517_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram517_left : Option (Grid 12) := box12112_25_gram517_leftRows.map Grid.ofRows
private theorem box12112_25_gram517_left_eq : splitChild? row12112Orientation.signs box12112_25_gram517_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram517_left := by decide +kernel

private def box12112_25_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram517_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram517_right : Option (Grid 12) := box12112_25_gram517_rightRows.map Grid.ofRows
private theorem box12112_25_gram517_right_eq : splitChild? row12112Orientation.signs box12112_25_gram517_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram517_right := by decide +kernel

private def box12112_25_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram517_left.bind (run row12112Orientation.signs 10 0x9071903191837063936292867683728386328132))).map Grid.toRows)
private def box12112_25_gram518_run0 : Option (Grid 12) := box12112_25_gram518_run0Rows.map Grid.ofRows
private theorem box12112_25_gram518_run0_eq : (box12112_25_gram517_left.bind (run row12112Orientation.signs 10 0x9071903191837063936292867683728386328132)) = box12112_25_gram518_run0 := by decide +kernel

private theorem box12112_25_gram518_run : box12112_25_gram517_left.bind (run row12112Orientation.signs 10 0x9071903191837063936292867683728386328132) = box12112_25_gram518_run0 :=
  box12112_25_gram518_run0_eq

private def box12112_25_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram518_run0 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram518_left : Option (Grid 12) := box12112_25_gram518_leftRows.map Grid.ofRows
private theorem box12112_25_gram518_left_eq : splitChild? row12112Orientation.signs box12112_25_gram518_run0 0 0 2 3 (82831660741693) false = box12112_25_gram518_left := by decide +kernel

private def box12112_25_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram518_run0 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram518_right : Option (Grid 12) := box12112_25_gram518_rightRows.map Grid.ofRows
private theorem box12112_25_gram518_right_eq : splitChild? row12112Orientation.signs box12112_25_gram518_run0 0 0 2 3 (82831660741693) true = box12112_25_gram518_right := by decide +kernel

private def box12112_25_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram518_left.bind (run row12112Orientation.signs 19 0x8630609880968063907190318690918371837063938293629062815281325132603292712130))).map Grid.toRows)
private def box12112_25_gram519_run0 : Option (Grid 12) := box12112_25_gram519_run0Rows.map Grid.ofRows
private theorem box12112_25_gram519_run0_eq : (box12112_25_gram518_left.bind (run row12112Orientation.signs 19 0x8630609880968063907190318690918371837063938293629062815281325132603292712130)) = box12112_25_gram519_run0 := by decide +kernel

private theorem box12112_25_gram519_run : box12112_25_gram518_left.bind (run row12112Orientation.signs 19 0x8630609880968063907190318690918371837063938293629062815281325132603292712130) = box12112_25_gram519_run0 :=
  box12112_25_gram519_run0_eq

def box12112_25_gram519 : Tree 12 := .close 19 0x8630609880968063907190318690918371837063938293629062815281325132603292712130
private theorem box12112_25_gram519_checked : box12112_25_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram518_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram519_run (by decide +kernel)

private def box12112_25_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram518_right.bind (run row12112Orientation.signs 3 0x829686329271))).map Grid.toRows)
private def box12112_25_gram520_run0 : Option (Grid 12) := box12112_25_gram520_run0Rows.map Grid.ofRows
private theorem box12112_25_gram520_run0_eq : (box12112_25_gram518_right.bind (run row12112Orientation.signs 3 0x829686329271)) = box12112_25_gram520_run0 := by decide +kernel

private theorem box12112_25_gram520_run : box12112_25_gram518_right.bind (run row12112Orientation.signs 3 0x829686329271) = box12112_25_gram520_run0 :=
  box12112_25_gram520_run0_eq

def box12112_25_gram520 : Tree 12 := .close 3 0x829686329271
private theorem box12112_25_gram520_checked : box12112_25_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram520_run (by decide +kernel)

def box12112_25_gram518 : Tree 12 := .split 10 0x9071903191837063936292867683728386328132 2 3 (82831660741693) box12112_25_gram519 box12112_25_gram520
private theorem box12112_25_gram518_checked : box12112_25_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram517_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram518_run box12112_25_gram518_left_eq box12112_25_gram518_right_eq box12112_25_gram519_checked box12112_25_gram520_checked

private theorem box12112_25_gram521_run : box12112_25_gram517_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram517_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram517_right

private def box12112_25_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram517_right 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram521_left : Option (Grid 12) := box12112_25_gram521_leftRows.map Grid.ofRows
private theorem box12112_25_gram521_left_eq : splitChild? row12112Orientation.signs box12112_25_gram517_right 0 0 2 3 (82831660741693) false = box12112_25_gram521_left := by decide +kernel

private def box12112_25_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram517_right 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram521_right : Option (Grid 12) := box12112_25_gram521_rightRows.map Grid.ofRows
private theorem box12112_25_gram521_right_eq : splitChild? row12112Orientation.signs box12112_25_gram517_right 0 0 2 3 (82831660741693) true = box12112_25_gram521_right := by decide +kernel

private def box12112_25_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram521_left.bind (run row12112Orientation.signs 23 0x84918461869090869182908290529271907192868632713270325032728391829062865265328132613280322130))).map Grid.toRows)
private def box12112_25_gram522_run0 : Option (Grid 12) := box12112_25_gram522_run0Rows.map Grid.ofRows
private theorem box12112_25_gram522_run0_eq : (box12112_25_gram521_left.bind (run row12112Orientation.signs 23 0x84918461869090869182908290529271907192868632713270325032728391829062865265328132613280322130)) = box12112_25_gram522_run0 := by decide +kernel

private theorem box12112_25_gram522_run : box12112_25_gram521_left.bind (run row12112Orientation.signs 23 0x84918461869090869182908290529271907192868632713270325032728391829062865265328132613280322130) = box12112_25_gram522_run0 :=
  box12112_25_gram522_run0_eq

def box12112_25_gram522 : Tree 12 := .close 23 0x84918461869090869182908290529271907192868632713270325032728391829062865265328132613280322130
private theorem box12112_25_gram522_checked : box12112_25_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram522_run (by decide +kernel)

private def box12112_25_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram521_right.bind (run row12112Orientation.signs 23 0x80969065806395826582863292719071902192869183867393628652763265327132703250327283726381326032))).map Grid.toRows)
private def box12112_25_gram523_run0 : Option (Grid 12) := box12112_25_gram523_run0Rows.map Grid.ofRows
private theorem box12112_25_gram523_run0_eq : (box12112_25_gram521_right.bind (run row12112Orientation.signs 23 0x80969065806395826582863292719071902192869183867393628652763265327132703250327283726381326032)) = box12112_25_gram523_run0 := by decide +kernel

private theorem box12112_25_gram523_run : box12112_25_gram521_right.bind (run row12112Orientation.signs 23 0x80969065806395826582863292719071902192869183867393628652763265327132703250327283726381326032) = box12112_25_gram523_run0 :=
  box12112_25_gram523_run0_eq

def box12112_25_gram523 : Tree 12 := .close 23 0x80969065806395826582863292719071902192869183867393628652763265327132703250327283726381326032
private theorem box12112_25_gram523_checked : box12112_25_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram523_run (by decide +kernel)

def box12112_25_gram521 : Tree 12 := .split 0 0x0 2 3 (82831660741693) box12112_25_gram522 box12112_25_gram523
private theorem box12112_25_gram521_checked : box12112_25_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram517_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram521_run box12112_25_gram521_left_eq box12112_25_gram521_right_eq box12112_25_gram522_checked box12112_25_gram523_checked

def box12112_25_gram517 : Tree 12 := .split 2 0x86736032 2 8 (-106521794291262) box12112_25_gram518 box12112_25_gram521
private theorem box12112_25_gram517_checked : box12112_25_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram511_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram517_run box12112_25_gram517_left_eq box12112_25_gram517_right_eq box12112_25_gram518_checked box12112_25_gram521_checked

def box12112_25_gram511 : Tree 12 := .split 4 0x9271728381322130 3 6 (-15735491598025) box12112_25_gram512 box12112_25_gram517
private theorem box12112_25_gram511_checked : box12112_25_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram495_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram511_run box12112_25_gram511_left_eq box12112_25_gram511_right_eq box12112_25_gram512_checked box12112_25_gram517_checked

def box12112_25_gram495 : Tree 12 := .split 0 0x0 2 3 (74874992685891) box12112_25_gram496 box12112_25_gram511
private theorem box12112_25_gram495_checked : box12112_25_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram495_run box12112_25_gram495_left_eq box12112_25_gram495_right_eq box12112_25_gram496_checked box12112_25_gram511_checked

private theorem box12112_25_gram524_run : box12112_25_gram494_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram494_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram494_right

private def box12112_25_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram494_right 0 0 2 3 (74874992685891) false).map Grid.toRows)
private def box12112_25_gram524_left : Option (Grid 12) := box12112_25_gram524_leftRows.map Grid.ofRows
private theorem box12112_25_gram524_left_eq : splitChild? row12112Orientation.signs box12112_25_gram494_right 0 0 2 3 (74874992685891) false = box12112_25_gram524_left := by decide +kernel

private def box12112_25_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram494_right 0 0 2 3 (74874992685891) true).map Grid.toRows)
private def box12112_25_gram524_right : Option (Grid 12) := box12112_25_gram524_rightRows.map Grid.ofRows
private theorem box12112_25_gram524_right_eq : splitChild? row12112Orientation.signs box12112_25_gram494_right 0 0 2 3 (74874992685891) true = box12112_25_gram524_right := by decide +kernel

private def box12112_25_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram524_left.bind (run row12112Orientation.signs 22 0xb387b873b263b387b873b832b263b372b263b372b263b372b2767683863242107283b1628652653281322130))).map Grid.toRows)
private def box12112_25_gram525_run0 : Option (Grid 12) := box12112_25_gram525_run0Rows.map Grid.ofRows
private theorem box12112_25_gram525_run0_eq : (box12112_25_gram524_left.bind (run row12112Orientation.signs 22 0xb387b873b263b387b873b832b263b372b263b372b263b372b2767683863242107283b1628652653281322130)) = box12112_25_gram525_run0 := by decide +kernel

private theorem box12112_25_gram525_run : box12112_25_gram524_left.bind (run row12112Orientation.signs 22 0xb387b873b263b387b873b832b263b372b263b372b263b372b2767683863242107283b1628652653281322130) = box12112_25_gram525_run0 :=
  box12112_25_gram525_run0_eq

private def box12112_25_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram525_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram525_left : Option (Grid 12) := box12112_25_gram525_leftRows.map Grid.ofRows
private theorem box12112_25_gram525_left_eq : splitChild? row12112Orientation.signs box12112_25_gram525_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram525_left := by decide +kernel

private def box12112_25_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram525_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram525_right : Option (Grid 12) := box12112_25_gram525_rightRows.map Grid.ofRows
private theorem box12112_25_gram525_right_eq : splitChild? row12112Orientation.signs box12112_25_gram525_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram525_right := by decide +kernel

private def box12112_25_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram525_left.bind (run row12112Orientation.signs 32 0x5386928686b3b873b387b873b2638163b8326532b3875386b8738673b263b832b38776b3b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b8326132))).map Grid.toRows)
private def box12112_25_gram526_run0 : Option (Grid 12) := box12112_25_gram526_run0Rows.map Grid.ofRows
private theorem box12112_25_gram526_run0_eq : (box12112_25_gram525_left.bind (run row12112Orientation.signs 32 0x5386928686b3b873b387b873b2638163b8326532b3875386b8738673b263b832b38776b3b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b8326132)) = box12112_25_gram526_run0 := by decide +kernel

private def box12112_25_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram526_run0.bind (run row12112Orientation.signs 23 0x5386928686b3b873b387b873b2638163b8326532b3875386b8738673b263b832b38776b3b873b263b832b387b873))).map Grid.toRows)
private def box12112_25_gram526_run32 : Option (Grid 12) := box12112_25_gram526_run32Rows.map Grid.ofRows
private theorem box12112_25_gram526_run32_eq : (box12112_25_gram526_run0.bind (run row12112Orientation.signs 23 0x5386928686b3b873b387b873b2638163b8326532b3875386b8738673b263b832b38776b3b873b263b832b387b873)) = box12112_25_gram526_run32 := by decide +kernel

private theorem box12112_25_gram526_run : box12112_25_gram525_left.bind (run row12112Orientation.signs 55 0x5386928686b3b873b387b873b2638163b8326532b3875386b8738673b263b832b38776b3b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b8326132) = box12112_25_gram526_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x5386928686b3b873b387b873b2638163b8326532b3875386b8738673b263b832b38776b3b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b8326132 box12112_25_gram526_run0_eq (box12112_25_gram526_run32_eq)

private def box12112_25_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram526_run32 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram526_left : Option (Grid 12) := box12112_25_gram526_leftRows.map Grid.ofRows
private theorem box12112_25_gram526_left_eq : splitChild? row12112Orientation.signs box12112_25_gram526_run32 0 0 2 8 (-83839848594067) false = box12112_25_gram526_left := by decide +kernel

private def box12112_25_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram526_run32 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram526_right : Option (Grid 12) := box12112_25_gram526_rightRows.map Grid.ofRows
private theorem box12112_25_gram526_right_eq : splitChild? row12112Orientation.signs box12112_25_gram526_run32 0 0 2 8 (-83839848594067) true = box12112_25_gram526_right := by decide +kernel

private def box12112_25_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram526_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563658291825182b13281325132))).map Grid.toRows)
private def box12112_25_gram527_run0 : Option (Grid 12) := box12112_25_gram527_run0Rows.map Grid.ofRows
private theorem box12112_25_gram527_run0_eq : (box12112_25_gram526_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563658291825182b13281325132)) = box12112_25_gram527_run0 := by decide +kernel

private theorem box12112_25_gram527_run : box12112_25_gram526_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563658291825182b13281325132) = box12112_25_gram527_run0 :=
  box12112_25_gram527_run0_eq

def box12112_25_gram527 : Tree 12 := .close 9 0xb1a5a194b563658291825182b13281325132
private theorem box12112_25_gram527_checked : box12112_25_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram526_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram527_run (by decide +kernel)

private def box12112_25_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram526_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582b3825382b18291825182863281325132))).map Grid.toRows)
private def box12112_25_gram528_run0 : Option (Grid 12) := box12112_25_gram528_run0Rows.map Grid.ofRows
private theorem box12112_25_gram528_run0_eq : (box12112_25_gram526_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582b3825382b18291825182863281325132)) = box12112_25_gram528_run0 := by decide +kernel

private theorem box12112_25_gram528_run : box12112_25_gram526_right.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582b3825382b18291825182863281325132) = box12112_25_gram528_run0 :=
  box12112_25_gram528_run0_eq

def box12112_25_gram528 : Tree 12 := .close 12 0xb1a5a194b5636582b3825382b18291825182863281325132
private theorem box12112_25_gram528_checked : box12112_25_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram526_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram528_run (by decide +kernel)

def box12112_25_gram526 : Tree 12 := .split 55 0x5386928686b3b873b387b873b2638163b8326532b3875386b8738673b263b832b38776b3b873b263b832b387b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b8326132 2 8 (-83839848594067) box12112_25_gram527 box12112_25_gram528
private theorem box12112_25_gram526_checked : box12112_25_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram525_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram526_run box12112_25_gram526_left_eq box12112_25_gram526_right_eq box12112_25_gram527_checked box12112_25_gram528_checked

private def box12112_25_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram525_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132))).map Grid.toRows)
private def box12112_25_gram529_run0 : Option (Grid 12) := box12112_25_gram529_run0Rows.map Grid.ofRows
private theorem box12112_25_gram529_run0_eq : (box12112_25_gram525_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132)) = box12112_25_gram529_run0 := by decide +kernel

private theorem box12112_25_gram529_run : box12112_25_gram525_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132) = box12112_25_gram529_run0 :=
  box12112_25_gram529_run0_eq

def box12112_25_gram529 : Tree 12 := .close 8 0x43214398428593628461928686326132
private theorem box12112_25_gram529_checked : box12112_25_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram525_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram529_run (by decide +kernel)

def box12112_25_gram525 : Tree 12 := .split 22 0xb387b873b263b387b873b832b263b372b263b372b263b372b2767683863242107283b1628652653281322130 3 6 (-15735491598025) box12112_25_gram526 box12112_25_gram529
private theorem box12112_25_gram525_checked : box12112_25_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram525_run box12112_25_gram525_left_eq box12112_25_gram525_right_eq box12112_25_gram526_checked box12112_25_gram529_checked

private def box12112_25_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram524_right.bind (run row12112Orientation.signs 5 0x86526532421053822130))).map Grid.toRows)
private def box12112_25_gram530_run0 : Option (Grid 12) := box12112_25_gram530_run0Rows.map Grid.ofRows
private theorem box12112_25_gram530_run0_eq : (box12112_25_gram524_right.bind (run row12112Orientation.signs 5 0x86526532421053822130)) = box12112_25_gram530_run0 := by decide +kernel

private theorem box12112_25_gram530_run : box12112_25_gram524_right.bind (run row12112Orientation.signs 5 0x86526532421053822130) = box12112_25_gram530_run0 :=
  box12112_25_gram530_run0_eq

private def box12112_25_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram530_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram530_left : Option (Grid 12) := box12112_25_gram530_leftRows.map Grid.ofRows
private theorem box12112_25_gram530_left_eq : splitChild? row12112Orientation.signs box12112_25_gram530_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram530_left := by decide +kernel

private def box12112_25_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram530_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram530_right : Option (Grid 12) := box12112_25_gram530_rightRows.map Grid.ofRows
private theorem box12112_25_gram530_right_eq : splitChild? row12112Orientation.signs box12112_25_gram530_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram530_right := by decide +kernel

private theorem box12112_25_gram531_run : box12112_25_gram530_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram530_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram530_left

private def box12112_25_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram530_left 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram531_left : Option (Grid 12) := box12112_25_gram531_leftRows.map Grid.ofRows
private theorem box12112_25_gram531_left_eq : splitChild? row12112Orientation.signs box12112_25_gram530_left 0 0 2 8 (-83839848594067) false = box12112_25_gram531_left := by decide +kernel

private def box12112_25_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram530_left 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram531_right : Option (Grid 12) := box12112_25_gram531_rightRows.map Grid.ofRows
private theorem box12112_25_gram531_right_eq : splitChild? row12112Orientation.signs box12112_25_gram530_left 0 0 2 8 (-83839848594067) true = box12112_25_gram531_right := by decide +kernel

private def box12112_25_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram531_left.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_25_gram532_run0 : Option (Grid 12) := box12112_25_gram532_run0Rows.map Grid.ofRows
private theorem box12112_25_gram532_run0_eq : (box12112_25_gram531_left.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_25_gram532_run0 := by decide +kernel

private theorem box12112_25_gram532_run : box12112_25_gram531_left.bind (run row12112Orientation.signs 2 0x92868632) = box12112_25_gram532_run0 :=
  box12112_25_gram532_run0_eq

private def box12112_25_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram532_run0 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram532_left : Option (Grid 12) := box12112_25_gram532_leftRows.map Grid.ofRows
private theorem box12112_25_gram532_left_eq : splitChild? row12112Orientation.signs box12112_25_gram532_run0 0 0 2 3 (82831660741693) false = box12112_25_gram532_left := by decide +kernel

private def box12112_25_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram532_run0 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram532_right : Option (Grid 12) := box12112_25_gram532_rightRows.map Grid.ofRows
private theorem box12112_25_gram532_right_eq : splitChild? row12112Orientation.signs box12112_25_gram532_run0 0 0 2 3 (82831660741693) true = box12112_25_gram532_right := by decide +kernel

private def box12112_25_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram532_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132))).map Grid.toRows)
private def box12112_25_gram533_run0 : Option (Grid 12) := box12112_25_gram533_run0Rows.map Grid.ofRows
private theorem box12112_25_gram533_run0_eq : (box12112_25_gram532_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132)) = box12112_25_gram533_run0 := by decide +kernel

private theorem box12112_25_gram533_run : box12112_25_gram532_left.bind (run row12112Orientation.signs 7 0x9184918284619286863281326132) = box12112_25_gram533_run0 :=
  box12112_25_gram533_run0_eq

def box12112_25_gram533 : Tree 12 := .close 7 0x9184918284619286863281326132
private theorem box12112_25_gram533_checked : box12112_25_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram532_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram533_run (by decide +kernel)

private def box12112_25_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram532_right.bind (run row12112Orientation.signs 13 0x8164865464838491438184616198918286326532813261322130))).map Grid.toRows)
private def box12112_25_gram534_run0 : Option (Grid 12) := box12112_25_gram534_run0Rows.map Grid.ofRows
private theorem box12112_25_gram534_run0_eq : (box12112_25_gram532_right.bind (run row12112Orientation.signs 13 0x8164865464838491438184616198918286326532813261322130)) = box12112_25_gram534_run0 := by decide +kernel

private theorem box12112_25_gram534_run : box12112_25_gram532_right.bind (run row12112Orientation.signs 13 0x8164865464838491438184616198918286326532813261322130) = box12112_25_gram534_run0 :=
  box12112_25_gram534_run0_eq

def box12112_25_gram534 : Tree 12 := .close 13 0x8164865464838491438184616198918286326532813261322130
private theorem box12112_25_gram534_checked : box12112_25_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram532_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram534_run (by decide +kernel)

def box12112_25_gram532 : Tree 12 := .split 2 0x92868632 2 3 (82831660741693) box12112_25_gram533 box12112_25_gram534
private theorem box12112_25_gram532_checked : box12112_25_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram531_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram532_run box12112_25_gram532_left_eq box12112_25_gram532_right_eq box12112_25_gram533_checked box12112_25_gram534_checked

private def box12112_25_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram531_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_25_gram535_run0 : Option (Grid 12) := box12112_25_gram535_run0Rows.map Grid.ofRows
private theorem box12112_25_gram535_run0_eq : (box12112_25_gram531_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_25_gram535_run0 := by decide +kernel

private theorem box12112_25_gram535_run : box12112_25_gram531_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_25_gram535_run0 :=
  box12112_25_gram535_run0_eq

def box12112_25_gram535 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_25_gram535_checked : box12112_25_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram535_run (by decide +kernel)

def box12112_25_gram531 : Tree 12 := .split 0 0x0 2 8 (-83839848594067) box12112_25_gram532 box12112_25_gram535
private theorem box12112_25_gram531_checked : box12112_25_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram531_run box12112_25_gram531_left_eq box12112_25_gram531_right_eq box12112_25_gram532_checked box12112_25_gram535_checked

private def box12112_25_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram530_right.bind (run row12112Orientation.signs 8 0xb37676838632b165b563865265326132))).map Grid.toRows)
private def box12112_25_gram536_run0 : Option (Grid 12) := box12112_25_gram536_run0Rows.map Grid.ofRows
private theorem box12112_25_gram536_run0_eq : (box12112_25_gram530_right.bind (run row12112Orientation.signs 8 0xb37676838632b165b563865265326132)) = box12112_25_gram536_run0 := by decide +kernel

private theorem box12112_25_gram536_run : box12112_25_gram530_right.bind (run row12112Orientation.signs 8 0xb37676838632b165b563865265326132) = box12112_25_gram536_run0 :=
  box12112_25_gram536_run0_eq

private def box12112_25_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram536_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram536_left : Option (Grid 12) := box12112_25_gram536_leftRows.map Grid.ofRows
private theorem box12112_25_gram536_left_eq : splitChild? row12112Orientation.signs box12112_25_gram536_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram536_left := by decide +kernel

private def box12112_25_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram536_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram536_right : Option (Grid 12) := box12112_25_gram536_rightRows.map Grid.ofRows
private theorem box12112_25_gram536_right_eq : splitChild? row12112Orientation.signs box12112_25_gram536_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram536_right := by decide +kernel

private def box12112_25_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram536_left.bind (run row12112Orientation.signs 4 0x92867283b2638632))).map Grid.toRows)
private def box12112_25_gram537_run0 : Option (Grid 12) := box12112_25_gram537_run0Rows.map Grid.ofRows
private theorem box12112_25_gram537_run0_eq : (box12112_25_gram536_left.bind (run row12112Orientation.signs 4 0x92867283b2638632)) = box12112_25_gram537_run0 := by decide +kernel

private theorem box12112_25_gram537_run : box12112_25_gram536_left.bind (run row12112Orientation.signs 4 0x92867283b2638632) = box12112_25_gram537_run0 :=
  box12112_25_gram537_run0_eq

private def box12112_25_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram537_run0 0 0 2 3 (82831660741693) false).map Grid.toRows)
private def box12112_25_gram537_left : Option (Grid 12) := box12112_25_gram537_leftRows.map Grid.ofRows
private theorem box12112_25_gram537_left_eq : splitChild? row12112Orientation.signs box12112_25_gram537_run0 0 0 2 3 (82831660741693) false = box12112_25_gram537_left := by decide +kernel

private def box12112_25_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram537_run0 0 0 2 3 (82831660741693) true).map Grid.toRows)
private def box12112_25_gram537_right : Option (Grid 12) := box12112_25_gram537_rightRows.map Grid.ofRows
private theorem box12112_25_gram537_right_eq : splitChild? row12112Orientation.signs box12112_25_gram537_run0 0 0 2 3 (82831660741693) true = box12112_25_gram537_right := by decide +kernel

private def box12112_25_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram537_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132))).map Grid.toRows)
private def box12112_25_gram538_run0 : Option (Grid 12) := box12112_25_gram538_run0Rows.map Grid.ofRows
private theorem box12112_25_gram538_run0_eq : (box12112_25_gram537_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132)) = box12112_25_gram538_run0 := by decide +kernel

private theorem box12112_25_gram538_run : box12112_25_gram537_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132) = box12112_25_gram538_run0 :=
  box12112_25_gram538_run0_eq

def box12112_25_gram538 : Tree 12 := .close 9 0x619491846483918243818461863281326132
private theorem box12112_25_gram538_checked : box12112_25_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram537_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram538_run (by decide +kernel)

private def box12112_25_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram537_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263a9829182b37265329271a2519286a19472837183b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_25_gram539_run0 : Option (Grid 12) := box12112_25_gram539_run0Rows.map Grid.ofRows
private theorem box12112_25_gram539_run0_eq : (box12112_25_gram537_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263a9829182b37265329271a2519286a19472837183b263538291825182b3728632813251322130)) = box12112_25_gram539_run0 := by decide +kernel

private theorem box12112_25_gram539_run : box12112_25_gram537_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263a9829182b37265329271a2519286a19472837183b263538291825182b3728632813251322130) = box12112_25_gram539_run0 :=
  box12112_25_gram539_run0_eq

def box12112_25_gram539 : Tree 12 := .close 24 0x21b7b1a5a194b563b263a9829182b37265329271a2519286a19472837183b263538291825182b3728632813251322130
private theorem box12112_25_gram539_checked : box12112_25_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram537_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram539_run (by decide +kernel)

def box12112_25_gram537 : Tree 12 := .split 4 0x92867283b2638632 2 3 (82831660741693) box12112_25_gram538 box12112_25_gram539
private theorem box12112_25_gram537_checked : box12112_25_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram536_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram537_run box12112_25_gram537_left_eq box12112_25_gram537_right_eq box12112_25_gram538_checked box12112_25_gram539_checked

private def box12112_25_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram536_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_25_gram540_run0 : Option (Grid 12) := box12112_25_gram540_run0Rows.map Grid.ofRows
private theorem box12112_25_gram540_run0_eq : (box12112_25_gram536_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_25_gram540_run0 := by decide +kernel

private theorem box12112_25_gram540_run : box12112_25_gram536_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_25_gram540_run0 :=
  box12112_25_gram540_run0_eq

def box12112_25_gram540 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_25_gram540_checked : box12112_25_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram540_run (by decide +kernel)

def box12112_25_gram536 : Tree 12 := .split 8 0xb37676838632b165b563865265326132 2 8 (-83839848594067) box12112_25_gram537 box12112_25_gram540
private theorem box12112_25_gram536_checked : box12112_25_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram530_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram536_run box12112_25_gram536_left_eq box12112_25_gram536_right_eq box12112_25_gram537_checked box12112_25_gram540_checked

def box12112_25_gram530 : Tree 12 := .split 5 0x86526532421053822130 3 6 (-15735491598025) box12112_25_gram531 box12112_25_gram536
private theorem box12112_25_gram530_checked : box12112_25_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram530_run box12112_25_gram530_left_eq box12112_25_gram530_right_eq box12112_25_gram531_checked box12112_25_gram536_checked

def box12112_25_gram524 : Tree 12 := .split 0 0x0 2 3 (74874992685891) box12112_25_gram525 box12112_25_gram530
private theorem box12112_25_gram524_checked : box12112_25_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram524_run box12112_25_gram524_left_eq box12112_25_gram524_right_eq box12112_25_gram525_checked box12112_25_gram530_checked

def box12112_25_gram494 : Tree 12 := .split 4 0x5120726350636532 2 8 (-95180821442664) box12112_25_gram495 box12112_25_gram524
theorem box12112_25_gram494_checked : box12112_25_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram494_run box12112_25_gram494_left_eq box12112_25_gram494_right_eq box12112_25_gram495_checked box12112_25_gram524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
