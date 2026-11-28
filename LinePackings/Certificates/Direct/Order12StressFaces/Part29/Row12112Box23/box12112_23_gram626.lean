module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram625_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_23_gram626_run0 : Option (Grid 12) := box12112_23_gram626_run0Rows.map Grid.ofRows
private theorem box12112_23_gram626_run0_eq : (box12112_23_gram625_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_23_gram626_run0 := by decide +kernel

private theorem box12112_23_gram626_run : box12112_23_gram625_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_23_gram626_run0 :=
  box12112_23_gram626_run0_eq

private def box12112_23_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram626_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram626_left : Option (Grid 12) := box12112_23_gram626_leftRows.map Grid.ofRows
private theorem box12112_23_gram626_left_eq : splitChild? row12112Orientation.signs box12112_23_gram626_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram626_left := by decide +kernel

private def box12112_23_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram626_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram626_right : Option (Grid 12) := box12112_23_gram626_rightRows.map Grid.ofRows
private theorem box12112_23_gram626_right_eq : splitChild? row12112Orientation.signs box12112_23_gram626_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram626_right := by decide +kernel

private theorem box12112_23_gram627_run : box12112_23_gram626_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram626_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram626_left

private def box12112_23_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram626_left 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram627_left : Option (Grid 12) := box12112_23_gram627_leftRows.map Grid.ofRows
private theorem box12112_23_gram627_left_eq : splitChild? row12112Orientation.signs box12112_23_gram626_left 0 0 2 3 (38978760866757) false = box12112_23_gram627_left := by decide +kernel

private def box12112_23_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram626_left 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram627_right : Option (Grid 12) := box12112_23_gram627_rightRows.map Grid.ofRows
private theorem box12112_23_gram627_right_eq : splitChild? row12112Orientation.signs box12112_23_gram626_left 0 0 2 3 (38978760866757) true = box12112_23_gram627_right := by decide +kernel

private def box12112_23_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram627_left.bind (run row12112Orientation.signs 10 0x7285753242107285b16572837563516365322130))).map Grid.toRows)
private def box12112_23_gram628_run0 : Option (Grid 12) := box12112_23_gram628_run0Rows.map Grid.ofRows
private theorem box12112_23_gram628_run0_eq : (box12112_23_gram627_left.bind (run row12112Orientation.signs 10 0x7285753242107285b16572837563516365322130)) = box12112_23_gram628_run0 := by decide +kernel

private theorem box12112_23_gram628_run : box12112_23_gram627_left.bind (run row12112Orientation.signs 10 0x7285753242107285b16572837563516365322130) = box12112_23_gram628_run0 :=
  box12112_23_gram628_run0_eq

private def box12112_23_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram628_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram628_left : Option (Grid 12) := box12112_23_gram628_leftRows.map Grid.ofRows
private theorem box12112_23_gram628_left_eq : splitChild? row12112Orientation.signs box12112_23_gram628_run0 0 0 3 6 (30678468893283) false = box12112_23_gram628_left := by decide +kernel

private def box12112_23_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram628_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram628_right : Option (Grid 12) := box12112_23_gram628_rightRows.map Grid.ofRows
private theorem box12112_23_gram628_right_eq : splitChild? row12112Orientation.signs box12112_23_gram628_run0 0 0 3 6 (30678468893283) true = box12112_23_gram628_right := by decide +kernel

private def box12112_23_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram628_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26386526132))).map Grid.toRows)
private def box12112_23_gram629_run0 : Option (Grid 12) := box12112_23_gram629_run0Rows.map Grid.ofRows
private theorem box12112_23_gram629_run0_eq : (box12112_23_gram628_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26386526132)) = box12112_23_gram629_run0 := by decide +kernel

private theorem box12112_23_gram629_run : box12112_23_gram628_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26386526132) = box12112_23_gram629_run0 :=
  box12112_23_gram629_run0_eq

private def box12112_23_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram629_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram629_left : Option (Grid 12) := box12112_23_gram629_leftRows.map Grid.ofRows
private theorem box12112_23_gram629_left_eq : splitChild? row12112Orientation.signs box12112_23_gram629_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram629_left := by decide +kernel

private def box12112_23_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram629_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram629_right : Option (Grid 12) := box12112_23_gram629_rightRows.map Grid.ofRows
private theorem box12112_23_gram629_right_eq : splitChild? row12112Orientation.signs box12112_23_gram629_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram629_right := by decide +kernel

private def box12112_23_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram629_left.bind (run row12112Orientation.signs 13 0xb263b37271327285b263b37275327285b263b372753272835082))).map Grid.toRows)
private def box12112_23_gram630_run0 : Option (Grid 12) := box12112_23_gram630_run0Rows.map Grid.ofRows
private theorem box12112_23_gram630_run0_eq : (box12112_23_gram629_left.bind (run row12112Orientation.signs 13 0xb263b37271327285b263b37275327285b263b372753272835082)) = box12112_23_gram630_run0 := by decide +kernel

private theorem box12112_23_gram630_run : box12112_23_gram629_left.bind (run row12112Orientation.signs 13 0xb263b37271327285b263b37275327285b263b372753272835082) = box12112_23_gram630_run0 :=
  box12112_23_gram630_run0_eq

private def box12112_23_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram630_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram630_left : Option (Grid 12) := box12112_23_gram630_leftRows.map Grid.ofRows
private theorem box12112_23_gram630_left_eq : splitChild? row12112Orientation.signs box12112_23_gram630_run0 0 0 2 3 (32510292184609) false = box12112_23_gram630_left := by decide +kernel

private def box12112_23_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram630_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram630_right : Option (Grid 12) := box12112_23_gram630_rightRows.map Grid.ofRows
private theorem box12112_23_gram630_right_eq : splitChild? row12112Orientation.signs box12112_23_gram630_run0 0 0 2 3 (32510292184609) true = box12112_23_gram630_right := by decide +kernel

private def box12112_23_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram630_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253a3415341a150431054ba51baa0b8a8b5a3b5b1a4a154b06343b2b832b432b13242314031431054baa3b6a085b56343b2b372b43242514051421054baa8b57283b563b2635163b37280625062b83265326132513260322130))).map Grid.toRows)
private def box12112_23_gram631_run0 : Option (Grid 12) := box12112_23_gram631_run0Rows.map Grid.ofRows
private theorem box12112_23_gram631_run0_eq : (box12112_23_gram630_left.bind (run row12112Orientation.signs 32 0xb2a3b263a253a3415341a150431054ba51baa0b8a8b5a3b5b1a4a154b06343b2b832b432b13242314031431054baa3b6a085b56343b2b372b43242514051421054baa8b57283b563b2635163b37280625062b83265326132513260322130)) = box12112_23_gram631_run0 := by decide +kernel

private def box12112_23_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram631_run0.bind (run row12112Orientation.signs 15 0xb2a3b263a253a3415341a150431054ba51baa0b8a8b5a3b5b1a4a154b063))).map Grid.toRows)
private def box12112_23_gram631_run32 : Option (Grid 12) := box12112_23_gram631_run32Rows.map Grid.ofRows
private theorem box12112_23_gram631_run32_eq : (box12112_23_gram631_run0.bind (run row12112Orientation.signs 15 0xb2a3b263a253a3415341a150431054ba51baa0b8a8b5a3b5b1a4a154b063)) = box12112_23_gram631_run32 := by decide +kernel

private theorem box12112_23_gram631_run : box12112_23_gram630_left.bind (run row12112Orientation.signs 47 0xb2a3b263a253a3415341a150431054ba51baa0b8a8b5a3b5b1a4a154b06343b2b832b432b13242314031431054baa3b6a085b56343b2b372b43242514051421054baa8b57283b563b2635163b37280625062b83265326132513260322130) = box12112_23_gram631_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb2a3b263a253a3415341a150431054ba51baa0b8a8b5a3b5b1a4a154b06343b2b832b432b13242314031431054baa3b6a085b56343b2b372b43242514051421054baa8b57283b563b2635163b37280625062b83265326132513260322130 box12112_23_gram631_run0_eq (box12112_23_gram631_run32_eq)

def box12112_23_gram631 : Tree 12 := .close 47 0xb2a3b263a253a3415341a150431054ba51baa0b8a8b5a3b5b1a4a154b06343b2b832b432b13242314031431054baa3b6a085b56343b2b372b43242514051421054baa8b57283b563b2635163b37280625062b83265326132513260322130
private theorem box12112_23_gram631_checked : box12112_23_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram630_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram631_run (by decide +kernel)

private def box12112_23_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram630_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram632_run0 : Option (Grid 12) := box12112_23_gram632_run0Rows.map Grid.ofRows
private theorem box12112_23_gram632_run0_eq : (box12112_23_gram630_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130)) = box12112_23_gram632_run0 := by decide +kernel

private theorem box12112_23_gram632_run : box12112_23_gram630_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130) = box12112_23_gram632_run0 :=
  box12112_23_gram632_run0_eq

def box12112_23_gram632 : Tree 12 := .close 13 0x805151bab1a5a1949183b56393626532b1328132513292712130
private theorem box12112_23_gram632_checked : box12112_23_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram630_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram632_run (by decide +kernel)

def box12112_23_gram630 : Tree 12 := .split 13 0xb263b37271327285b263b37275327285b263b372753272835082 2 3 (32510292184609) box12112_23_gram631 box12112_23_gram632
private theorem box12112_23_gram630_checked : box12112_23_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram629_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram630_run box12112_23_gram630_left_eq box12112_23_gram630_right_eq box12112_23_gram631_checked box12112_23_gram632_checked

private def box12112_23_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram629_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a186a3b542a5a6b243b24251405154baa2b8a8b5b873b563b372b832b432b263b372a3b6a285b263b3726532513242985386928672838163516350828632))).map Grid.toRows)
private def box12112_23_gram633_run0 : Option (Grid 12) := box12112_23_gram633_run0Rows.map Grid.ofRows
private theorem box12112_23_gram633_run0_eq : (box12112_23_gram629_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a186a3b542a5a6b243b24251405154baa2b8a8b5b873b563b372b832b432b263b372a3b6a285b263b3726532513242985386928672838163516350828632)) = box12112_23_gram633_run0 := by decide +kernel

private def box12112_23_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram633_run0.bind (run row12112Orientation.signs 6 0xb1a4b432b132a132a3414231))).map Grid.toRows)
private def box12112_23_gram633_run32 : Option (Grid 12) := box12112_23_gram633_run32Rows.map Grid.ofRows
private theorem box12112_23_gram633_run32_eq : (box12112_23_gram633_run0.bind (run row12112Orientation.signs 6 0xb1a4b432b132a132a3414231)) = box12112_23_gram633_run32 := by decide +kernel

private theorem box12112_23_gram633_run : box12112_23_gram629_right.bind (run row12112Orientation.signs 38 0xb1a4b432b132a132a34142314310a186a3b542a5a6b243b24251405154baa2b8a8b5b873b563b372b832b432b263b372a3b6a285b263b3726532513242985386928672838163516350828632) = box12112_23_gram633_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4b432b132a132a34142314310a186a3b542a5a6b243b24251405154baa2b8a8b5b873b563b372b832b432b263b372a3b6a285b263b3726532513242985386928672838163516350828632 box12112_23_gram633_run0_eq (box12112_23_gram633_run32_eq)

def box12112_23_gram633 : Tree 12 := .close 38 0xb1a4b432b132a132a34142314310a186a3b542a5a6b243b24251405154baa2b8a8b5b873b563b372b832b432b263b372a3b6a285b263b3726532513242985386928672838163516350828632
private theorem box12112_23_gram633_checked : box12112_23_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram629_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram633_run (by decide +kernel)

def box12112_23_gram629 : Tree 12 := .split 7 0xb263b372b263b372b26386526132 2 8 (-151290085734444) box12112_23_gram630 box12112_23_gram633
private theorem box12112_23_gram629_checked : box12112_23_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram629_run box12112_23_gram629_left_eq box12112_23_gram629_right_eq box12112_23_gram630_checked box12112_23_gram633_checked

private def box12112_23_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram628_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2636132))).map Grid.toRows)
private def box12112_23_gram634_run0 : Option (Grid 12) := box12112_23_gram634_run0Rows.map Grid.ofRows
private theorem box12112_23_gram634_run0_eq : (box12112_23_gram628_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2636132)) = box12112_23_gram634_run0 := by decide +kernel

private theorem box12112_23_gram634_run : box12112_23_gram628_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2636132) = box12112_23_gram634_run0 :=
  box12112_23_gram634_run0_eq

private def box12112_23_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram634_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram634_left : Option (Grid 12) := box12112_23_gram634_leftRows.map Grid.ofRows
private theorem box12112_23_gram634_left_eq : splitChild? row12112Orientation.signs box12112_23_gram634_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram634_left := by decide +kernel

private def box12112_23_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram634_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram634_right : Option (Grid 12) := box12112_23_gram634_rightRows.map Grid.ofRows
private theorem box12112_23_gram634_right_eq : splitChild? row12112Orientation.signs box12112_23_gram634_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram634_right := by decide +kernel

private def box12112_23_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram634_left.bind (run row12112Orientation.signs 11 0xb3727132b263b3729172b263b3727285753272835082))).map Grid.toRows)
private def box12112_23_gram635_run0 : Option (Grid 12) := box12112_23_gram635_run0Rows.map Grid.ofRows
private theorem box12112_23_gram635_run0_eq : (box12112_23_gram634_left.bind (run row12112Orientation.signs 11 0xb3727132b263b3729172b263b3727285753272835082)) = box12112_23_gram635_run0 := by decide +kernel

private theorem box12112_23_gram635_run : box12112_23_gram634_left.bind (run row12112Orientation.signs 11 0xb3727132b263b3729172b263b3727285753272835082) = box12112_23_gram635_run0 :=
  box12112_23_gram635_run0_eq

private def box12112_23_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram635_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram635_left : Option (Grid 12) := box12112_23_gram635_leftRows.map Grid.ofRows
private theorem box12112_23_gram635_left_eq : splitChild? row12112Orientation.signs box12112_23_gram635_run0 0 0 2 3 (32510292184609) false = box12112_23_gram635_left := by decide +kernel

private def box12112_23_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram635_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram635_right : Option (Grid 12) := box12112_23_gram635_rightRows.map Grid.ofRows
private theorem box12112_23_gram635_right_eq : splitChild? row12112Orientation.signs box12112_23_gram635_run0 0 0 2 3 (32510292184609) true = box12112_23_gram635_right := by decide +kernel

private def box12112_23_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram635_left.bind (run row12112Orientation.signs 31 0x50414031431054ba51bab1a4a15443b2b432b13242314031431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b372653251322130))).map Grid.toRows)
private def box12112_23_gram636_run0 : Option (Grid 12) := box12112_23_gram636_run0Rows.map Grid.ofRows
private theorem box12112_23_gram636_run0_eq : (box12112_23_gram635_left.bind (run row12112Orientation.signs 31 0x50414031431054ba51bab1a4a15443b2b432b13242314031431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b372653251322130)) = box12112_23_gram636_run0 := by decide +kernel

private theorem box12112_23_gram636_run : box12112_23_gram635_left.bind (run row12112Orientation.signs 31 0x50414031431054ba51bab1a4a15443b2b432b13242314031431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b372653251322130) = box12112_23_gram636_run0 :=
  box12112_23_gram636_run0_eq

def box12112_23_gram636 : Tree 12 := .close 31 0x50414031431054ba51bab1a4a15443b2b432b13242314031431054bab563b26343b2b372b43242514051421054ba7283b563b2635163b372653251322130
private theorem box12112_23_gram636_checked : box12112_23_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram635_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram636_run (by decide +kernel)

private def box12112_23_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram635_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a57285a194978372839183b563b263b06393625062b832a63275326532b132813271325132603292712130))).map Grid.toRows)
private def box12112_23_gram637_run0 : Option (Grid 12) := box12112_23_gram637_run0Rows.map Grid.ofRows
private theorem box12112_23_gram637_run0_eq : (box12112_23_gram635_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a57285a194978372839183b563b263b06393625062b832a63275326532b132813271325132603292712130)) = box12112_23_gram637_run0 := by decide +kernel

private def box12112_23_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram637_run0.bind (run row12112Orientation.signs 4 0xb1a5a1949183b563))).map Grid.toRows)
private def box12112_23_gram637_run32 : Option (Grid 12) := box12112_23_gram637_run32Rows.map Grid.ofRows
private theorem box12112_23_gram637_run32_eq : (box12112_23_gram637_run0.bind (run row12112Orientation.signs 4 0xb1a5a1949183b563)) = box12112_23_gram637_run32 := by decide +kernel

private theorem box12112_23_gram637_run : box12112_23_gram635_right.bind (run row12112Orientation.signs 36 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a57285a194978372839183b563b263b06393625062b832a63275326532b132813271325132603292712130) = box12112_23_gram637_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a57285a194978372839183b563b263b06393625062b832a63275326532b132813271325132603292712130 box12112_23_gram637_run0_eq (box12112_23_gram637_run32_eq)

def box12112_23_gram637 : Tree 12 := .close 36 0xb1a5a1949183b563b3729362a152b132a2b19271a150a0b8a0b6a8b5b1a57285a194978372839183b563b263b06393625062b832a63275326532b132813271325132603292712130
private theorem box12112_23_gram637_checked : box12112_23_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram635_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram637_run (by decide +kernel)

def box12112_23_gram635 : Tree 12 := .split 11 0xb3727132b263b3729172b263b3727285753272835082 2 3 (32510292184609) box12112_23_gram636 box12112_23_gram637
private theorem box12112_23_gram635_checked : box12112_23_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram634_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram635_run box12112_23_gram635_left_eq box12112_23_gram635_right_eq box12112_23_gram636_checked box12112_23_gram637_checked

private def box12112_23_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram634_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a2b8a186a8b5a3b5a365b873b563a6b2b372b832653281325132a2b8a3b65386a8b5a285b873b863b563b2638163b3728632653272838652))).map Grid.toRows)
private def box12112_23_gram638_run0 : Option (Grid 12) := box12112_23_gram638_run0Rows.map Grid.ofRows
private theorem box12112_23_gram638_run0_eq : (box12112_23_gram634_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a2b8a186a8b5a3b5a365b873b563a6b2b372b832653281325132a2b8a3b65386a8b5a285b873b863b563b2638163b3728632653272838652)) = box12112_23_gram638_run0 := by decide +kernel

private theorem box12112_23_gram638_run : box12112_23_gram634_right.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a2b8a186a8b5a3b5a365b873b563a6b2b372b832653281325132a2b8a3b65386a8b5a285b873b863b563b2638163b3728632653272838652) = box12112_23_gram638_run0 :=
  box12112_23_gram638_run0_eq

def box12112_23_gram638 : Tree 12 := .close 32 0x51bab1a5b132a132a2b8a186a8b5a3b5a365b873b563a6b2b372b832653281325132a2b8a3b65386a8b5a285b873b863b563b2638163b3728632653272838652
private theorem box12112_23_gram638_checked : box12112_23_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram634_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram638_run (by decide +kernel)

def box12112_23_gram634 : Tree 12 := .split 6 0xb263b372b263b372b2636132 2 8 (-151290085734444) box12112_23_gram635 box12112_23_gram638
private theorem box12112_23_gram634_checked : box12112_23_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram634_run box12112_23_gram634_left_eq box12112_23_gram634_right_eq box12112_23_gram635_checked box12112_23_gram638_checked

def box12112_23_gram628 : Tree 12 := .split 10 0x7285753242107285b16572837563516365322130 3 6 (30678468893283) box12112_23_gram629 box12112_23_gram634
private theorem box12112_23_gram628_checked : box12112_23_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram627_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram628_run box12112_23_gram628_left_eq box12112_23_gram628_right_eq box12112_23_gram629_checked box12112_23_gram634_checked

private def box12112_23_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram627_right.bind (run row12112Orientation.signs 20 0x71327285b263b37275327285753272857532728575327521728575217283b263b162613251322130))).map Grid.toRows)
private def box12112_23_gram639_run0 : Option (Grid 12) := box12112_23_gram639_run0Rows.map Grid.ofRows
private theorem box12112_23_gram639_run0_eq : (box12112_23_gram627_right.bind (run row12112Orientation.signs 20 0x71327285b263b37275327285753272857532728575327521728575217283b263b162613251322130)) = box12112_23_gram639_run0 := by decide +kernel

private theorem box12112_23_gram639_run : box12112_23_gram627_right.bind (run row12112Orientation.signs 20 0x71327285b263b37275327285753272857532728575327521728575217283b263b162613251322130) = box12112_23_gram639_run0 :=
  box12112_23_gram639_run0_eq

private def box12112_23_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram639_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram639_left : Option (Grid 12) := box12112_23_gram639_leftRows.map Grid.ofRows
private theorem box12112_23_gram639_left_eq : splitChild? row12112Orientation.signs box12112_23_gram639_run0 0 0 3 6 (30678468893283) false = box12112_23_gram639_left := by decide +kernel

private def box12112_23_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram639_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram639_right : Option (Grid 12) := box12112_23_gram639_rightRows.map Grid.ofRows
private theorem box12112_23_gram639_right_eq : splitChild? row12112Orientation.signs box12112_23_gram639_run0 0 0 3 6 (30678468893283) true = box12112_23_gram639_right := by decide +kernel

private def box12112_23_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram639_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b263b063b372a05250329271b2635063b37265326032))).map Grid.toRows)
private def box12112_23_gram640_run0 : Option (Grid 12) := box12112_23_gram640_run0Rows.map Grid.ofRows
private theorem box12112_23_gram640_run0_eq : (box12112_23_gram639_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b263b063b372a05250329271b2635063b37265326032)) = box12112_23_gram640_run0 := by decide +kernel

private theorem box12112_23_gram640_run : box12112_23_gram639_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b263b063b372a05250329271b2635063b37265326032) = box12112_23_gram640_run0 :=
  box12112_23_gram640_run0_eq

private def box12112_23_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram640_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram640_left : Option (Grid 12) := box12112_23_gram640_leftRows.map Grid.ofRows
private theorem box12112_23_gram640_left_eq : splitChild? row12112Orientation.signs box12112_23_gram640_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram640_left := by decide +kernel

private def box12112_23_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram640_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram640_right : Option (Grid 12) := box12112_23_gram640_rightRows.map Grid.ofRows
private theorem box12112_23_gram640_right_eq : splitChild? row12112Orientation.signs box12112_23_gram640_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram640_right := by decide +kernel

private def box12112_23_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram640_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563b08250828052b832b1328132))).map Grid.toRows)
private def box12112_23_gram641_run0 : Option (Grid 12) := box12112_23_gram641_run0Rows.map Grid.ofRows
private theorem box12112_23_gram641_run0_eq : (box12112_23_gram640_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563b08250828052b832b1328132)) = box12112_23_gram641_run0 := by decide +kernel

private theorem box12112_23_gram641_run : box12112_23_gram640_left.bind (run row12112Orientation.signs 19 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563b08250828052b832b1328132) = box12112_23_gram641_run0 :=
  box12112_23_gram641_run0_eq

def box12112_23_gram641 : Tree 12 := .close 19 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563b08250828052b832b1328132
private theorem box12112_23_gram641_checked : box12112_23_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram640_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram641_run (by decide +kernel)

private def box12112_23_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram640_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172859183b263b3729362753271329271728591838132))).map Grid.toRows)
private def box12112_23_gram642_run0 : Option (Grid 12) := box12112_23_gram642_run0Rows.map Grid.ofRows
private theorem box12112_23_gram642_run0_eq : (box12112_23_gram640_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172859183b263b3729362753271329271728591838132)) = box12112_23_gram642_run0 := by decide +kernel

private def box12112_23_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram642_run0.bind (run row12112Orientation.signs 13 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1))).map Grid.toRows)
private def box12112_23_gram642_run32 : Option (Grid 12) := box12112_23_gram642_run32Rows.map Grid.ofRows
private theorem box12112_23_gram642_run32_eq : (box12112_23_gram642_run0.bind (run row12112Orientation.signs 13 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1)) = box12112_23_gram642_run32 := by decide +kernel

private theorem box12112_23_gram642_run : box12112_23_gram640_right.bind (run row12112Orientation.signs 45 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172859183b263b3729362753271329271728591838132) = box12112_23_gram642_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172859183b263b3729362753271329271728591838132 box12112_23_gram642_run0_eq (box12112_23_gram642_run32_eq)

def box12112_23_gram642 : Tree 12 := .close 45 0x51a4a1b2a152a2b15461a25151bab1a5b563b372a152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172859183b263b3729362753271329271728591838132
private theorem box12112_23_gram642_checked : box12112_23_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram640_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram642_run (by decide +kernel)

def box12112_23_gram640 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729362b263b063b372a05250329271b2635063b37265326032 2 8 (-151290085734444) box12112_23_gram641 box12112_23_gram642
private theorem box12112_23_gram640_checked : box12112_23_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram639_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram640_run box12112_23_gram640_left_eq box12112_23_gram640_right_eq box12112_23_gram641_checked box12112_23_gram642_checked

private def box12112_23_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram639_right.bind (run row12112Orientation.signs 12 0xb372b263b37293629271b263b372b2635063b37265326032))).map Grid.toRows)
private def box12112_23_gram643_run0 : Option (Grid 12) := box12112_23_gram643_run0Rows.map Grid.ofRows
private theorem box12112_23_gram643_run0_eq : (box12112_23_gram639_right.bind (run row12112Orientation.signs 12 0xb372b263b37293629271b263b372b2635063b37265326032)) = box12112_23_gram643_run0 := by decide +kernel

private theorem box12112_23_gram643_run : box12112_23_gram639_right.bind (run row12112Orientation.signs 12 0xb372b263b37293629271b263b372b2635063b37265326032) = box12112_23_gram643_run0 :=
  box12112_23_gram643_run0_eq

private def box12112_23_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram643_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram643_left : Option (Grid 12) := box12112_23_gram643_leftRows.map Grid.ofRows
private theorem box12112_23_gram643_left_eq : splitChild? row12112Orientation.signs box12112_23_gram643_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram643_left := by decide +kernel

private def box12112_23_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram643_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram643_right : Option (Grid 12) := box12112_23_gram643_rightRows.map Grid.ofRows
private theorem box12112_23_gram643_right_eq : splitChild? row12112Orientation.signs box12112_23_gram643_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram643_right := by decide +kernel

private def box12112_23_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram643_left.bind (run row12112Orientation.signs 8 0x805151bab1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_23_gram644_run0 : Option (Grid 12) := box12112_23_gram644_run0Rows.map Grid.ofRows
private theorem box12112_23_gram644_run0_eq : (box12112_23_gram643_left.bind (run row12112Orientation.signs 8 0x805151bab1a5a1949183b563b1328132)) = box12112_23_gram644_run0 := by decide +kernel

private theorem box12112_23_gram644_run : box12112_23_gram643_left.bind (run row12112Orientation.signs 8 0x805151bab1a5a1949183b563b1328132) = box12112_23_gram644_run0 :=
  box12112_23_gram644_run0_eq

def box12112_23_gram644 : Tree 12 := .close 8 0x805151bab1a5a1949183b563b1328132
private theorem box12112_23_gram644_checked : box12112_23_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram643_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram644_run (by decide +kernel)

private def box12112_23_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram643_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b37271327285b063))).map Grid.toRows)
private def box12112_23_gram645_run0 : Option (Grid 12) := box12112_23_gram645_run0Rows.map Grid.ofRows
private theorem box12112_23_gram645_run0_eq : (box12112_23_gram643_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b37271327285b063)) = box12112_23_gram645_run0 := by decide +kernel

private theorem box12112_23_gram645_run : box12112_23_gram643_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b37271327285b063) = box12112_23_gram645_run0 :=
  box12112_23_gram645_run0_eq

private def box12112_23_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram645_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram645_left : Option (Grid 12) := box12112_23_gram645_leftRows.map Grid.ofRows
private theorem box12112_23_gram645_left_eq : splitChild? row12112Orientation.signs box12112_23_gram645_run0 0 0 2 3 (45447229548904) false = box12112_23_gram645_left := by decide +kernel

private def box12112_23_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram645_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram645_right : Option (Grid 12) := box12112_23_gram645_rightRows.map Grid.ofRows
private theorem box12112_23_gram645_right_eq : splitChild? row12112Orientation.signs box12112_23_gram645_run0 0 0 2 3 (45447229548904) true = box12112_23_gram645_right := by decide +kernel

private def box12112_23_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram645_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_23_gram646_run0 : Option (Grid 12) := box12112_23_gram646_run0Rows.map Grid.ofRows
private theorem box12112_23_gram646_run0_eq : (box12112_23_gram645_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130)) = box12112_23_gram646_run0 := by decide +kernel

private theorem box12112_23_gram646_run : box12112_23_gram645_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130) = box12112_23_gram646_run0 :=
  box12112_23_gram646_run0_eq

def box12112_23_gram646 : Tree 12 := .close 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130
private theorem box12112_23_gram646_checked : box12112_23_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram645_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram646_run (by decide +kernel)

private def box12112_23_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram645_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130))).map Grid.toRows)
private def box12112_23_gram647_run0 : Option (Grid 12) := box12112_23_gram647_run0Rows.map Grid.ofRows
private theorem box12112_23_gram647_run0_eq : (box12112_23_gram645_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130)) = box12112_23_gram647_run0 := by decide +kernel

private theorem box12112_23_gram647_run : box12112_23_gram645_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130) = box12112_23_gram647_run0 :=
  box12112_23_gram647_run0_eq

def box12112_23_gram647 : Tree 12 := .close 8 0xb1a5a1949183b563b132813251322130
private theorem box12112_23_gram647_checked : box12112_23_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram645_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram647_run (by decide +kernel)

def box12112_23_gram645 : Tree 12 := .split 8 0xb372b263b372b263b37271327285b063 2 3 (45447229548904) box12112_23_gram646 box12112_23_gram647
private theorem box12112_23_gram645_checked : box12112_23_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram643_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram645_run box12112_23_gram645_left_eq box12112_23_gram645_right_eq box12112_23_gram646_checked box12112_23_gram647_checked

def box12112_23_gram643 : Tree 12 := .split 12 0xb372b263b37293629271b263b372b2635063b37265326032 2 8 (-151290085734444) box12112_23_gram644 box12112_23_gram645
private theorem box12112_23_gram643_checked : box12112_23_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram639_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram643_run box12112_23_gram643_left_eq box12112_23_gram643_right_eq box12112_23_gram644_checked box12112_23_gram645_checked

def box12112_23_gram639 : Tree 12 := .split 20 0x71327285b263b37275327285753272857532728575327521728575217283b263b162613251322130 3 6 (30678468893283) box12112_23_gram640 box12112_23_gram643
private theorem box12112_23_gram639_checked : box12112_23_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram627_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram639_run box12112_23_gram639_left_eq box12112_23_gram639_right_eq box12112_23_gram640_checked box12112_23_gram643_checked

def box12112_23_gram627 : Tree 12 := .split 0 0x0 2 3 (38978760866757) box12112_23_gram628 box12112_23_gram639
private theorem box12112_23_gram627_checked : box12112_23_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram626_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram627_run box12112_23_gram627_left_eq box12112_23_gram627_right_eq box12112_23_gram628_checked box12112_23_gram639_checked

private def box12112_23_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram626_right.bind (run row12112Orientation.signs 2 0x72858652))).map Grid.toRows)
private def box12112_23_gram648_run0 : Option (Grid 12) := box12112_23_gram648_run0Rows.map Grid.ofRows
private theorem box12112_23_gram648_run0_eq : (box12112_23_gram626_right.bind (run row12112Orientation.signs 2 0x72858652)) = box12112_23_gram648_run0 := by decide +kernel

private theorem box12112_23_gram648_run : box12112_23_gram626_right.bind (run row12112Orientation.signs 2 0x72858652) = box12112_23_gram648_run0 :=
  box12112_23_gram648_run0_eq

private def box12112_23_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram648_run0 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram648_left : Option (Grid 12) := box12112_23_gram648_leftRows.map Grid.ofRows
private theorem box12112_23_gram648_left_eq : splitChild? row12112Orientation.signs box12112_23_gram648_run0 0 0 2 3 (38978760866757) false = box12112_23_gram648_left := by decide +kernel

private def box12112_23_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram648_run0 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram648_right : Option (Grid 12) := box12112_23_gram648_rightRows.map Grid.ofRows
private theorem box12112_23_gram648_right_eq : splitChild? row12112Orientation.signs box12112_23_gram648_run0 0 0 2 3 (38978760866757) true = box12112_23_gram648_right := by decide +kernel

private def box12112_23_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram648_left.bind (run row12112Orientation.signs 32 0x51baa186a632b532b1325132a2b85386a8b5a3b5a385a365b873b563b263b372b83265325386a8b5b873b173b863b563b263b37281327283b263816351638632653261322130))).map Grid.toRows)
private def box12112_23_gram649_run0 : Option (Grid 12) := box12112_23_gram649_run0Rows.map Grid.ofRows
private theorem box12112_23_gram649_run0_eq : (box12112_23_gram648_left.bind (run row12112Orientation.signs 32 0x51baa186a632b532b1325132a2b85386a8b5a3b5a385a365b873b563b263b372b83265325386a8b5b873b173b863b563b263b37281327283b263816351638632653261322130)) = box12112_23_gram649_run0 := by decide +kernel

private def box12112_23_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram649_run0.bind (run row12112Orientation.signs 3 0x51baa186a632))).map Grid.toRows)
private def box12112_23_gram649_run32 : Option (Grid 12) := box12112_23_gram649_run32Rows.map Grid.ofRows
private theorem box12112_23_gram649_run32_eq : (box12112_23_gram649_run0.bind (run row12112Orientation.signs 3 0x51baa186a632)) = box12112_23_gram649_run32 := by decide +kernel

private theorem box12112_23_gram649_run : box12112_23_gram648_left.bind (run row12112Orientation.signs 35 0x51baa186a632b532b1325132a2b85386a8b5a3b5a385a365b873b563b263b372b83265325386a8b5b873b173b863b563b263b37281327283b263816351638632653261322130) = box12112_23_gram649_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51baa186a632b532b1325132a2b85386a8b5a3b5a385a365b873b563b263b372b83265325386a8b5b873b173b863b563b263b37281327283b263816351638632653261322130 box12112_23_gram649_run0_eq (box12112_23_gram649_run32_eq)

def box12112_23_gram649 : Tree 12 := .close 35 0x51baa186a632b532b1325132a2b85386a8b5a3b5a385a365b873b563b263b372b83265325386a8b5b873b173b863b563b263b37281327283b263816351638632653261322130
private theorem box12112_23_gram649_checked : box12112_23_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram648_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram649_run (by decide +kernel)

private def box12112_23_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram648_right.bind (run row12112Orientation.signs 4 0x7283b16261322130))).map Grid.toRows)
private def box12112_23_gram650_run0 : Option (Grid 12) := box12112_23_gram650_run0Rows.map Grid.ofRows
private theorem box12112_23_gram650_run0_eq : (box12112_23_gram648_right.bind (run row12112Orientation.signs 4 0x7283b16261322130)) = box12112_23_gram650_run0 := by decide +kernel

private theorem box12112_23_gram650_run : box12112_23_gram648_right.bind (run row12112Orientation.signs 4 0x7283b16261322130) = box12112_23_gram650_run0 :=
  box12112_23_gram650_run0_eq

private def box12112_23_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram650_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram650_left : Option (Grid 12) := box12112_23_gram650_leftRows.map Grid.ofRows
private theorem box12112_23_gram650_left_eq : splitChild? row12112Orientation.signs box12112_23_gram650_run0 0 0 3 6 (30678468893283) false = box12112_23_gram650_left := by decide +kernel

private def box12112_23_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram650_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram650_right : Option (Grid 12) := box12112_23_gram650_rightRows.map Grid.ofRows
private theorem box12112_23_gram650_right_eq : splitChild? row12112Orientation.signs box12112_23_gram650_run0 0 0 3 6 (30678468893283) true = box12112_23_gram650_right := by decide +kernel

private def box12112_23_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram650_left.bind (run row12112Orientation.signs 32 0x51a4a154a152a2b15461a25154ba51bab1a5b563b263b372a1526532b1325132a2b15386b1a5a265b563b263b372a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b263b3725386a2657283b2637263b3767683863265326132))).map Grid.toRows)
private def box12112_23_gram651_run0 : Option (Grid 12) := box12112_23_gram651_run0Rows.map Grid.ofRows
private theorem box12112_23_gram651_run0_eq : (box12112_23_gram650_left.bind (run row12112Orientation.signs 32 0x51a4a154a152a2b15461a25154ba51bab1a5b563b263b372a1526532b1325132a2b15386b1a5a265b563b263b372a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b263b3725386a2657283b2637263b3767683863265326132)) = box12112_23_gram651_run0 := by decide +kernel

private def box12112_23_gram651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram651_run0.bind (run row12112Orientation.signs 16 0x51a4a154a152a2b15461a25154ba51bab1a5b563b263b372a1526532b1325132))).map Grid.toRows)
private def box12112_23_gram651_run32 : Option (Grid 12) := box12112_23_gram651_run32Rows.map Grid.ofRows
private theorem box12112_23_gram651_run32_eq : (box12112_23_gram651_run0.bind (run row12112Orientation.signs 16 0x51a4a154a152a2b15461a25154ba51bab1a5b563b263b372a1526532b1325132)) = box12112_23_gram651_run32 := by decide +kernel

private theorem box12112_23_gram651_run : box12112_23_gram650_left.bind (run row12112Orientation.signs 48 0x51a4a154a152a2b15461a25154ba51bab1a5b563b263b372a1526532b1325132a2b15386b1a5a265b563b263b372a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b263b3725386a2657283b2637263b3767683863265326132) = box12112_23_gram651_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x51a4a154a152a2b15461a25154ba51bab1a5b563b263b372a1526532b1325132a2b15386b1a5a265b563b263b372a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b263b3725386a2657283b2637263b3767683863265326132 box12112_23_gram651_run0_eq (box12112_23_gram651_run32_eq)

def box12112_23_gram651 : Tree 12 := .close 48 0x51a4a154a152a2b15461a25154ba51bab1a5b563b263b372a1526532b1325132a2b15386b1a5a265b563b263b372a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b263b3725386a2657283b2637263b3767683863265326132
private theorem box12112_23_gram651_checked : box12112_23_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram650_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram651_run (by decide +kernel)

private def box12112_23_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram650_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b37265325386b263b37281327283b26372638163b3728632728576837563b26386526532))).map Grid.toRows)
private def box12112_23_gram652_run0 : Option (Grid 12) := box12112_23_gram652_run0Rows.map Grid.ofRows
private theorem box12112_23_gram652_run0_eq : (box12112_23_gram650_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b37265325386b263b37281327283b26372638163b3728632728576837563b26386526532)) = box12112_23_gram652_run0 := by decide +kernel

private def box12112_23_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram652_run0.bind (run row12112Orientation.signs 3 0x815281328251))).map Grid.toRows)
private def box12112_23_gram652_run32 : Option (Grid 12) := box12112_23_gram652_run32Rows.map Grid.ofRows
private theorem box12112_23_gram652_run32_eq : (box12112_23_gram652_run0.bind (run row12112Orientation.signs 3 0x815281328251)) = box12112_23_gram652_run32 := by decide +kernel

private theorem box12112_23_gram652_run : box12112_23_gram650_right.bind (run row12112Orientation.signs 35 0x81528132825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b37265325386b263b37281327283b26372638163b3728632728576837563b26386526532) = box12112_23_gram652_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x81528132825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b37265325386b263b37281327283b26372638163b3728632728576837563b26386526532 box12112_23_gram652_run0_eq (box12112_23_gram652_run32_eq)

def box12112_23_gram652 : Tree 12 := .close 35 0x81528132825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b37265325386b263b37281327283b26372638163b3728632728576837563b26386526532
private theorem box12112_23_gram652_checked : box12112_23_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram650_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram652_run (by decide +kernel)

def box12112_23_gram650 : Tree 12 := .split 4 0x7283b16261322130 3 6 (30678468893283) box12112_23_gram651 box12112_23_gram652
private theorem box12112_23_gram650_checked : box12112_23_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram648_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram650_run box12112_23_gram650_left_eq box12112_23_gram650_right_eq box12112_23_gram651_checked box12112_23_gram652_checked

def box12112_23_gram648 : Tree 12 := .split 2 0x72858652 2 3 (38978760866757) box12112_23_gram649 box12112_23_gram650
private theorem box12112_23_gram648_checked : box12112_23_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram626_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram648_run box12112_23_gram648_left_eq box12112_23_gram648_right_eq box12112_23_gram649_checked box12112_23_gram650_checked

def box12112_23_gram626 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-139903880076991) box12112_23_gram627 box12112_23_gram648
theorem box12112_23_gram626_checked : box12112_23_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram625_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram626_run box12112_23_gram626_left_eq box12112_23_gram626_right_eq box12112_23_gram627_checked box12112_23_gram648_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
