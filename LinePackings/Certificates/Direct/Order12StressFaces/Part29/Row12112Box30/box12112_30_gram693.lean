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
private theorem box12112_30_gram693_run : box12112_30_gram692_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram692_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram692_left

private def box12112_30_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram692_left 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram693_left : Option (Grid 12) := box12112_30_gram693_leftRows.map Grid.ofRows
private theorem box12112_30_gram693_left_eq : splitChild? row12112Orientation.signs box12112_30_gram692_left 0 0 2 3 (41831480650853) false = box12112_30_gram693_left := by decide +kernel

private def box12112_30_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram692_left 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram693_right : Option (Grid 12) := box12112_30_gram693_rightRows.map Grid.ofRows
private theorem box12112_30_gram693_right_eq : splitChild? row12112Orientation.signs box12112_30_gram692_left 0 0 2 3 (41831480650853) true = box12112_30_gram693_right := by decide +kernel

private def box12112_30_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram693_left.bind (run row12112Orientation.signs 13 0x7285b16575327285753272857563763272857283516365322130))).map Grid.toRows)
private def box12112_30_gram694_run0 : Option (Grid 12) := box12112_30_gram694_run0Rows.map Grid.ofRows
private theorem box12112_30_gram694_run0_eq : (box12112_30_gram693_left.bind (run row12112Orientation.signs 13 0x7285b16575327285753272857563763272857283516365322130)) = box12112_30_gram694_run0 := by decide +kernel

private theorem box12112_30_gram694_run : box12112_30_gram693_left.bind (run row12112Orientation.signs 13 0x7285b16575327285753272857563763272857283516365322130) = box12112_30_gram694_run0 :=
  box12112_30_gram694_run0_eq

private def box12112_30_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram694_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram694_left : Option (Grid 12) := box12112_30_gram694_leftRows.map Grid.ofRows
private theorem box12112_30_gram694_left_eq : splitChild? row12112Orientation.signs box12112_30_gram694_run0 0 0 3 6 (33540154705774) false = box12112_30_gram694_left := by decide +kernel

private def box12112_30_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram694_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram694_right : Option (Grid 12) := box12112_30_gram694_rightRows.map Grid.ofRows
private theorem box12112_30_gram694_right_eq : splitChild? row12112Orientation.signs box12112_30_gram694_run0 0 0 3 6 (33540154705774) true = box12112_30_gram694_right := by decide +kernel

private theorem box12112_30_gram695_run : box12112_30_gram694_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram694_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram694_left

private def box12112_30_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram694_left 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram695_left : Option (Grid 12) := box12112_30_gram695_leftRows.map Grid.ofRows
private theorem box12112_30_gram695_left_eq : splitChild? row12112Orientation.signs box12112_30_gram694_left 0 0 2 8 (-153377337276482) false = box12112_30_gram695_left := by decide +kernel

private def box12112_30_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram694_left 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram695_right : Option (Grid 12) := box12112_30_gram695_rightRows.map Grid.ofRows
private theorem box12112_30_gram695_right_eq : splitChild? row12112Orientation.signs box12112_30_gram694_left 0 0 2 8 (-153377337276482) true = box12112_30_gram695_right := by decide +kernel

private def box12112_30_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram695_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372917271327285b263753272835082))).map Grid.toRows)
private def box12112_30_gram696_run0 : Option (Grid 12) := box12112_30_gram696_run0Rows.map Grid.ofRows
private theorem box12112_30_gram696_run0_eq : (box12112_30_gram695_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372917271327285b263753272835082)) = box12112_30_gram696_run0 := by decide +kernel

private theorem box12112_30_gram696_run : box12112_30_gram695_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372917271327285b263753272835082) = box12112_30_gram696_run0 :=
  box12112_30_gram696_run0_eq

private def box12112_30_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram696_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram696_left : Option (Grid 12) := box12112_30_gram696_leftRows.map Grid.ofRows
private theorem box12112_30_gram696_left_eq : splitChild? row12112Orientation.signs box12112_30_gram696_run0 0 0 2 3 (35853926302227) false = box12112_30_gram696_left := by decide +kernel

private def box12112_30_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram696_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram696_right : Option (Grid 12) := box12112_30_gram696_rightRows.map Grid.ofRows
private theorem box12112_30_gram696_right_eq : splitChild? row12112Orientation.signs box12112_30_gram696_run0 0 0 2 3 (35853926302227) true = box12112_30_gram696_right := by decide +kernel

private def box12112_30_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram696_left.bind (run row12112Orientation.signs 21 0x4310b372405154ba7285b563b263b3727532b263b372421072857283b263516375326532613251322130))).map Grid.toRows)
private def box12112_30_gram697_run0 : Option (Grid 12) := box12112_30_gram697_run0Rows.map Grid.ofRows
private theorem box12112_30_gram697_run0_eq : (box12112_30_gram696_left.bind (run row12112Orientation.signs 21 0x4310b372405154ba7285b563b263b3727532b263b372421072857283b263516375326532613251322130)) = box12112_30_gram697_run0 := by decide +kernel

private theorem box12112_30_gram697_run : box12112_30_gram696_left.bind (run row12112Orientation.signs 21 0x4310b372405154ba7285b563b263b3727532b263b372421072857283b263516375326532613251322130) = box12112_30_gram697_run0 :=
  box12112_30_gram697_run0_eq

private def box12112_30_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram697_run0 0 0 3 6 (27674355206101) false).map Grid.toRows)
private def box12112_30_gram697_left : Option (Grid 12) := box12112_30_gram697_leftRows.map Grid.ofRows
private theorem box12112_30_gram697_left_eq : splitChild? row12112Orientation.signs box12112_30_gram697_run0 0 0 3 6 (27674355206101) false = box12112_30_gram697_left := by decide +kernel

private def box12112_30_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram697_run0 0 0 3 6 (27674355206101) true).map Grid.toRows)
private def box12112_30_gram697_right : Option (Grid 12) := box12112_30_gram697_rightRows.map Grid.ofRows
private theorem box12112_30_gram697_right_eq : splitChild? row12112Orientation.signs box12112_30_gram697_run0 0 0 3 6 (27674355206101) true = box12112_30_gram697_right := by decide +kernel

private def box12112_30_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram697_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b43242314031431054bab56343b2b372b432b13242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261326032))).map Grid.toRows)
private def box12112_30_gram698_run0 : Option (Grid 12) := box12112_30_gram698_run0Rows.map Grid.ofRows
private theorem box12112_30_gram698_run0_eq : (box12112_30_gram697_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b43242314031431054bab56343b2b372b432b13242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261326032)) = box12112_30_gram698_run0 := by decide +kernel

private def box12112_30_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram698_run0.bind (run row12112Orientation.signs 3 0x541054ba51ba))).map Grid.toRows)
private def box12112_30_gram698_run32 : Option (Grid 12) := box12112_30_gram698_run32Rows.map Grid.ofRows
private theorem box12112_30_gram698_run32_eq : (box12112_30_gram698_run0.bind (run row12112Orientation.signs 3 0x541054ba51ba)) = box12112_30_gram698_run32 := by decide +kernel

private theorem box12112_30_gram698_run : box12112_30_gram697_left.bind (run row12112Orientation.signs 35 0x541054ba51bab1a4a154b43242314031431054bab56343b2b372b432b13242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261326032) = box12112_30_gram698_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x541054ba51bab1a4a154b43242314031431054bab56343b2b372b432b13242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261326032 box12112_30_gram698_run0_eq (box12112_30_gram698_run32_eq)

def box12112_30_gram698 : Tree 12 := .close 35 0x541054ba51bab1a4a154b43242314031431054bab56343b2b372b432b13242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261326032
private theorem box12112_30_gram698_checked : box12112_30_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram697_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram698_run (by decide +kernel)

private def box12112_30_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram697_right.bind (run row12112Orientation.signs 25 0x541054ba51bab1a4a154b432b1324031431054ba43b2b43242514051431054bab4324251405154bab563b263516365326132))).map Grid.toRows)
private def box12112_30_gram699_run0 : Option (Grid 12) := box12112_30_gram699_run0Rows.map Grid.ofRows
private theorem box12112_30_gram699_run0_eq : (box12112_30_gram697_right.bind (run row12112Orientation.signs 25 0x541054ba51bab1a4a154b432b1324031431054ba43b2b43242514051431054bab4324251405154bab563b263516365326132)) = box12112_30_gram699_run0 := by decide +kernel

private theorem box12112_30_gram699_run : box12112_30_gram697_right.bind (run row12112Orientation.signs 25 0x541054ba51bab1a4a154b432b1324031431054ba43b2b43242514051431054bab4324251405154bab563b263516365326132) = box12112_30_gram699_run0 :=
  box12112_30_gram699_run0_eq

def box12112_30_gram699 : Tree 12 := .close 25 0x541054ba51bab1a4a154b432b1324031431054ba43b2b43242514051431054bab4324251405154bab563b263516365326132
private theorem box12112_30_gram699_checked : box12112_30_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram697_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram699_run (by decide +kernel)

def box12112_30_gram697 : Tree 12 := .split 21 0x4310b372405154ba7285b563b263b3727532b263b372421072857283b263516375326532613251322130 3 6 (27674355206101) box12112_30_gram698 box12112_30_gram699
private theorem box12112_30_gram697_checked : box12112_30_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram696_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram697_run box12112_30_gram697_left_eq box12112_30_gram697_right_eq box12112_30_gram698_checked box12112_30_gram699_checked

private def box12112_30_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram696_right.bind (run row12112Orientation.signs 31 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b5635163b0635382b372936280625062b832a6326532b132813261325132603292712130))).map Grid.toRows)
private def box12112_30_gram700_run0 : Option (Grid 12) := box12112_30_gram700_run0Rows.map Grid.ofRows
private theorem box12112_30_gram700_run0_eq : (box12112_30_gram696_right.bind (run row12112Orientation.signs 31 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b5635163b0635382b372936280625062b832a6326532b132813261325132603292712130)) = box12112_30_gram700_run0 := by decide +kernel

private theorem box12112_30_gram700_run : box12112_30_gram696_right.bind (run row12112Orientation.signs 31 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b5635163b0635382b372936280625062b832a6326532b132813261325132603292712130) = box12112_30_gram700_run0 :=
  box12112_30_gram700_run0_eq

def box12112_30_gram700 : Tree 12 := .close 31 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b5635163b0635382b372936280625062b832a6326532b132813261325132603292712130
private theorem box12112_30_gram700_checked : box12112_30_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram696_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram700_run (by decide +kernel)

def box12112_30_gram696 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372917271327285b263753272835082 2 3 (35853926302227) box12112_30_gram697 box12112_30_gram700
private theorem box12112_30_gram696_checked : box12112_30_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram695_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram696_run box12112_30_gram696_left_eq box12112_30_gram696_right_eq box12112_30_gram697_checked box12112_30_gram700_checked

private def box12112_30_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram695_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263728350828652))).map Grid.toRows)
private def box12112_30_gram701_run0 : Option (Grid 12) := box12112_30_gram701_run0Rows.map Grid.ofRows
private theorem box12112_30_gram701_run0_eq : (box12112_30_gram695_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263728350828652)) = box12112_30_gram701_run0 := by decide +kernel

private theorem box12112_30_gram701_run : box12112_30_gram695_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263728350828652) = box12112_30_gram701_run0 :=
  box12112_30_gram701_run0_eq

private def box12112_30_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram701_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram701_left : Option (Grid 12) := box12112_30_gram701_leftRows.map Grid.ofRows
private theorem box12112_30_gram701_left_eq : splitChild? row12112Orientation.signs box12112_30_gram701_run0 0 0 2 3 (35853926302227) false = box12112_30_gram701_left := by decide +kernel

private def box12112_30_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram701_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram701_right : Option (Grid 12) := box12112_30_gram701_rightRows.map Grid.ofRows
private theorem box12112_30_gram701_right_eq : splitChild? row12112Orientation.signs box12112_30_gram701_run0 0 0 2 3 (35853926302227) true = box12112_30_gram701_right := by decide +kernel

private def box12112_30_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram701_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4a6b2a152b832b532b432b1324251431054baa2b8a8b5a285b873b863b563b2635163b3726532b4328132425140514210549695867283b263816351635382b3728632613250322130))).map Grid.toRows)
private def box12112_30_gram702_run0 : Option (Grid 12) := box12112_30_gram702_run0Rows.map Grid.ofRows
private theorem box12112_30_gram702_run0_eq : (box12112_30_gram701_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4a6b2a152b832b532b432b1324251431054baa2b8a8b5a285b873b863b563b2635163b3726532b4328132425140514210549695867283b263816351635382b3728632613250322130)) = box12112_30_gram702_run0 := by decide +kernel

private def box12112_30_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram702_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a186a8b5b1a4a6b2a152b832b532))).map Grid.toRows)
private def box12112_30_gram702_run32 : Option (Grid 12) := box12112_30_gram702_run32Rows.map Grid.ofRows
private theorem box12112_30_gram702_run32_eq : (box12112_30_gram702_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a186a8b5b1a4a6b2a152b832b532)) = box12112_30_gram702_run32 := by decide +kernel

private theorem box12112_30_gram702_run : box12112_30_gram701_left.bind (run row12112Orientation.signs 41 0x51baa1b8a186a8b5b1a4a6b2a152b832b532b432b1324251431054baa2b8a8b5a285b873b863b563b2635163b3726532b4328132425140514210549695867283b263816351635382b3728632613250322130) = box12112_30_gram702_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a186a8b5b1a4a6b2a152b832b532b432b1324251431054baa2b8a8b5a285b873b863b563b2635163b3726532b4328132425140514210549695867283b263816351635382b3728632613250322130 box12112_30_gram702_run0_eq (box12112_30_gram702_run32_eq)

def box12112_30_gram702 : Tree 12 := .close 41 0x51baa1b8a186a8b5b1a4a6b2a152b832b532b432b1324251431054baa2b8a8b5a285b873b863b563b2635163b3726532b4328132425140514210549695867283b263816351635382b3728632613250322130
private theorem box12112_30_gram702_checked : box12112_30_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram701_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram702_run (by decide +kernel)

private def box12112_30_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram701_right.bind (run row12112Orientation.signs 32 0xb132b0329271a150a0b8a3b6a8b5a28597839183b563b263b3729362b832b0329271b263b37291727132a0b67283b263b063806250628652a63265328132513260322130))).map Grid.toRows)
private def box12112_30_gram703_run0 : Option (Grid 12) := box12112_30_gram703_run0Rows.map Grid.ofRows
private theorem box12112_30_gram703_run0_eq : (box12112_30_gram701_right.bind (run row12112Orientation.signs 32 0xb132b0329271a150a0b8a3b6a8b5a28597839183b563b263b3729362b832b0329271b263b37291727132a0b67283b263b063806250628652a63265328132513260322130)) = box12112_30_gram703_run0 := by decide +kernel

private def box12112_30_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram703_run0.bind (run row12112Orientation.signs 2 0xb132b032))).map Grid.toRows)
private def box12112_30_gram703_run32 : Option (Grid 12) := box12112_30_gram703_run32Rows.map Grid.ofRows
private theorem box12112_30_gram703_run32_eq : (box12112_30_gram703_run0.bind (run row12112Orientation.signs 2 0xb132b032)) = box12112_30_gram703_run32 := by decide +kernel

private theorem box12112_30_gram703_run : box12112_30_gram701_right.bind (run row12112Orientation.signs 34 0xb132b0329271a150a0b8a3b6a8b5a28597839183b563b263b3729362b832b0329271b263b37291727132a0b67283b263b063806250628652a63265328132513260322130) = box12112_30_gram703_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb132b0329271a150a0b8a3b6a8b5a28597839183b563b263b3729362b832b0329271b263b37291727132a0b67283b263b063806250628652a63265328132513260322130 box12112_30_gram703_run0_eq (box12112_30_gram703_run32_eq)

private def box12112_30_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram703_run32 0 0 3 6 (27674355206101) false).map Grid.toRows)
private def box12112_30_gram703_left : Option (Grid 12) := box12112_30_gram703_leftRows.map Grid.ofRows
private theorem box12112_30_gram703_left_eq : splitChild? row12112Orientation.signs box12112_30_gram703_run32 0 0 3 6 (27674355206101) false = box12112_30_gram703_left := by decide +kernel

private def box12112_30_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram703_run32 0 0 3 6 (27674355206101) true).map Grid.toRows)
private def box12112_30_gram703_right : Option (Grid 12) := box12112_30_gram703_rightRows.map Grid.ofRows
private theorem box12112_30_gram703_right_eq : splitChild? row12112Orientation.signs box12112_30_gram703_run32 0 0 3 6 (27674355206101) true = box12112_30_gram703_right := by decide +kernel

private def box12112_30_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram703_left.bind (run row12112Orientation.signs 21 0xa0525032a2b1a05150315321a15051baa0b8a8b5b1a5a1949183b563b263936280625062863265326032))).map Grid.toRows)
private def box12112_30_gram704_run0 : Option (Grid 12) := box12112_30_gram704_run0Rows.map Grid.ofRows
private theorem box12112_30_gram704_run0_eq : (box12112_30_gram703_left.bind (run row12112Orientation.signs 21 0xa0525032a2b1a05150315321a15051baa0b8a8b5b1a5a1949183b563b263936280625062863265326032)) = box12112_30_gram704_run0 := by decide +kernel

private theorem box12112_30_gram704_run : box12112_30_gram703_left.bind (run row12112Orientation.signs 21 0xa0525032a2b1a05150315321a15051baa0b8a8b5b1a5a1949183b563b263936280625062863265326032) = box12112_30_gram704_run0 :=
  box12112_30_gram704_run0_eq

def box12112_30_gram704 : Tree 12 := .close 21 0xa0525032a2b1a05150315321a15051baa0b8a8b5b1a5a1949183b563b263936280625062863265326032
private theorem box12112_30_gram704_checked : box12112_30_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram703_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram704_run (by decide +kernel)

private def box12112_30_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram703_right.bind (run row12112Orientation.signs 24 0x51bab1a5a1949183b563b3729362b132a132a2b19271a150a0b8a8b5a3b5b1a5a365a19497839183b563b26393626532))).map Grid.toRows)
private def box12112_30_gram705_run0 : Option (Grid 12) := box12112_30_gram705_run0Rows.map Grid.ofRows
private theorem box12112_30_gram705_run0_eq : (box12112_30_gram703_right.bind (run row12112Orientation.signs 24 0x51bab1a5a1949183b563b3729362b132a132a2b19271a150a0b8a8b5a3b5b1a5a365a19497839183b563b26393626532)) = box12112_30_gram705_run0 := by decide +kernel

private theorem box12112_30_gram705_run : box12112_30_gram703_right.bind (run row12112Orientation.signs 24 0x51bab1a5a1949183b563b3729362b132a132a2b19271a150a0b8a8b5a3b5b1a5a365a19497839183b563b26393626532) = box12112_30_gram705_run0 :=
  box12112_30_gram705_run0_eq

def box12112_30_gram705 : Tree 12 := .close 24 0x51bab1a5a1949183b563b3729362b132a132a2b19271a150a0b8a8b5a3b5b1a5a365a19497839183b563b26393626532
private theorem box12112_30_gram705_checked : box12112_30_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram703_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram705_run (by decide +kernel)

def box12112_30_gram703 : Tree 12 := .split 34 0xb132b0329271a150a0b8a3b6a8b5a28597839183b563b263b3729362b832b0329271b263b37291727132a0b67283b263b063806250628652a63265328132513260322130 3 6 (27674355206101) box12112_30_gram704 box12112_30_gram705
private theorem box12112_30_gram703_checked : box12112_30_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram701_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram703_run box12112_30_gram703_left_eq box12112_30_gram703_right_eq box12112_30_gram704_checked box12112_30_gram705_checked

def box12112_30_gram701 : Tree 12 := .split 7 0xb372b263b372b263728350828652 2 3 (35853926302227) box12112_30_gram702 box12112_30_gram703
private theorem box12112_30_gram701_checked : box12112_30_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram695_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram701_run box12112_30_gram701_left_eq box12112_30_gram701_right_eq box12112_30_gram702_checked box12112_30_gram703_checked

def box12112_30_gram695 : Tree 12 := .split 0 0x0 2 8 (-153377337276482) box12112_30_gram696 box12112_30_gram701
private theorem box12112_30_gram695_checked : box12112_30_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram694_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram695_run box12112_30_gram695_left_eq box12112_30_gram695_right_eq box12112_30_gram696_checked box12112_30_gram701_checked

private theorem box12112_30_gram706_run : box12112_30_gram694_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram694_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram694_right

private def box12112_30_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram694_right 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram706_left : Option (Grid 12) := box12112_30_gram706_leftRows.map Grid.ofRows
private theorem box12112_30_gram706_left_eq : splitChild? row12112Orientation.signs box12112_30_gram694_right 0 0 2 8 (-153377337276482) false = box12112_30_gram706_left := by decide +kernel

private def box12112_30_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram694_right 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram706_right : Option (Grid 12) := box12112_30_gram706_rightRows.map Grid.ofRows
private theorem box12112_30_gram706_right_eq : splitChild? row12112Orientation.signs box12112_30_gram694_right 0 0 2 8 (-153377337276482) true = box12112_30_gram706_right := by decide +kernel

private def box12112_30_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram706_left.bind (run row12112Orientation.signs 14 0xa8b5b563b263b372b832b263b3727285b263b3727532b26372835082))).map Grid.toRows)
private def box12112_30_gram707_run0 : Option (Grid 12) := box12112_30_gram707_run0Rows.map Grid.ofRows
private theorem box12112_30_gram707_run0_eq : (box12112_30_gram706_left.bind (run row12112Orientation.signs 14 0xa8b5b563b263b372b832b263b3727285b263b3727532b26372835082)) = box12112_30_gram707_run0 := by decide +kernel

private theorem box12112_30_gram707_run : box12112_30_gram706_left.bind (run row12112Orientation.signs 14 0xa8b5b563b263b372b832b263b3727285b263b3727532b26372835082) = box12112_30_gram707_run0 :=
  box12112_30_gram707_run0_eq

private def box12112_30_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram707_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram707_left : Option (Grid 12) := box12112_30_gram707_leftRows.map Grid.ofRows
private theorem box12112_30_gram707_left_eq : splitChild? row12112Orientation.signs box12112_30_gram707_run0 0 0 2 3 (35853926302227) false = box12112_30_gram707_left := by decide +kernel

private def box12112_30_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram707_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram707_right : Option (Grid 12) := box12112_30_gram707_rightRows.map Grid.ofRows
private theorem box12112_30_gram707_right_eq : splitChild? row12112Orientation.signs box12112_30_gram707_run0 0 0 2 3 (35853926302227) true = box12112_30_gram707_right := by decide +kernel

private def box12112_30_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram707_left.bind (run row12112Orientation.signs 20 0xb37243107285405154bab563b263b3727532421072857283b2635163b37275326532613251322130))).map Grid.toRows)
private def box12112_30_gram708_run0 : Option (Grid 12) := box12112_30_gram708_run0Rows.map Grid.ofRows
private theorem box12112_30_gram708_run0_eq : (box12112_30_gram707_left.bind (run row12112Orientation.signs 20 0xb37243107285405154bab563b263b3727532421072857283b2635163b37275326532613251322130)) = box12112_30_gram708_run0 := by decide +kernel

private theorem box12112_30_gram708_run : box12112_30_gram707_left.bind (run row12112Orientation.signs 20 0xb37243107285405154bab563b263b3727532421072857283b2635163b37275326532613251322130) = box12112_30_gram708_run0 :=
  box12112_30_gram708_run0_eq

private def box12112_30_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram708_run0 0 0 3 6 (39405954205447) false).map Grid.toRows)
private def box12112_30_gram708_left : Option (Grid 12) := box12112_30_gram708_leftRows.map Grid.ofRows
private theorem box12112_30_gram708_left_eq : splitChild? row12112Orientation.signs box12112_30_gram708_run0 0 0 3 6 (39405954205447) false = box12112_30_gram708_left := by decide +kernel

private def box12112_30_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram708_run0 0 0 3 6 (39405954205447) true).map Grid.toRows)
private def box12112_30_gram708_right : Option (Grid 12) := box12112_30_gram708_rightRows.map Grid.ofRows
private theorem box12112_30_gram708_right_eq : splitChild? row12112Orientation.signs box12112_30_gram708_run0 0 0 3 6 (39405954205447) true = box12112_30_gram708_right := by decide +kernel

private def box12112_30_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram708_left.bind (run row12112Orientation.signs 23 0x51bab1a4a154b563b432431054bab432b13242514051431054bab372b4324251405154bab563b263516365326132))).map Grid.toRows)
private def box12112_30_gram709_run0 : Option (Grid 12) := box12112_30_gram709_run0Rows.map Grid.ofRows
private theorem box12112_30_gram709_run0_eq : (box12112_30_gram708_left.bind (run row12112Orientation.signs 23 0x51bab1a4a154b563b432431054bab432b13242514051431054bab372b4324251405154bab563b263516365326132)) = box12112_30_gram709_run0 := by decide +kernel

private theorem box12112_30_gram709_run : box12112_30_gram708_left.bind (run row12112Orientation.signs 23 0x51bab1a4a154b563b432431054bab432b13242514051431054bab372b4324251405154bab563b263516365326132) = box12112_30_gram709_run0 :=
  box12112_30_gram709_run0_eq

def box12112_30_gram709 : Tree 12 := .close 23 0x51bab1a4a154b563b432431054bab432b13242514051431054bab372b4324251405154bab563b263516365326132
private theorem box12112_30_gram709_checked : box12112_30_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram708_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram709_run (by decide +kernel)

private def box12112_30_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram708_right.bind (run row12112Orientation.signs 31 0x51bab1a4a154b432b132431054bab563b263b372b43242514051431054bab563b263b372b4324251405154ba7285b5637563b26351635062763265326132))).map Grid.toRows)
private def box12112_30_gram710_run0 : Option (Grid 12) := box12112_30_gram710_run0Rows.map Grid.ofRows
private theorem box12112_30_gram710_run0_eq : (box12112_30_gram708_right.bind (run row12112Orientation.signs 31 0x51bab1a4a154b432b132431054bab563b263b372b43242514051431054bab563b263b372b4324251405154ba7285b5637563b26351635062763265326132)) = box12112_30_gram710_run0 := by decide +kernel

private theorem box12112_30_gram710_run : box12112_30_gram708_right.bind (run row12112Orientation.signs 31 0x51bab1a4a154b432b132431054bab563b263b372b43242514051431054bab563b263b372b4324251405154ba7285b5637563b26351635062763265326132) = box12112_30_gram710_run0 :=
  box12112_30_gram710_run0_eq

def box12112_30_gram710 : Tree 12 := .close 31 0x51bab1a4a154b432b132431054bab563b263b372b43242514051431054bab563b263b372b4324251405154ba7285b5637563b26351635062763265326132
private theorem box12112_30_gram710_checked : box12112_30_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram708_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram710_run (by decide +kernel)

def box12112_30_gram708 : Tree 12 := .split 20 0xb37243107285405154bab563b263b3727532421072857283b2635163b37275326532613251322130 3 6 (39405954205447) box12112_30_gram709 box12112_30_gram710
private theorem box12112_30_gram708_checked : box12112_30_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram707_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram708_run box12112_30_gram708_left_eq box12112_30_gram708_right_eq box12112_30_gram709_checked box12112_30_gram710_checked

private def box12112_30_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram707_right.bind (run row12112Orientation.signs 26 0x51bab1a5a19491839362b1329271a1505120a0b8a8b5a085b563b063b37291725062b8326532813271325132b032803260322130))).map Grid.toRows)
private def box12112_30_gram711_run0 : Option (Grid 12) := box12112_30_gram711_run0Rows.map Grid.ofRows
private theorem box12112_30_gram711_run0_eq : (box12112_30_gram707_right.bind (run row12112Orientation.signs 26 0x51bab1a5a19491839362b1329271a1505120a0b8a8b5a085b563b063b37291725062b8326532813271325132b032803260322130)) = box12112_30_gram711_run0 := by decide +kernel

private theorem box12112_30_gram711_run : box12112_30_gram707_right.bind (run row12112Orientation.signs 26 0x51bab1a5a19491839362b1329271a1505120a0b8a8b5a085b563b063b37291725062b8326532813271325132b032803260322130) = box12112_30_gram711_run0 :=
  box12112_30_gram711_run0_eq

def box12112_30_gram711 : Tree 12 := .close 26 0x51bab1a5a19491839362b1329271a1505120a0b8a8b5a085b563b063b37291725062b8326532813271325132b032803260322130
private theorem box12112_30_gram711_checked : box12112_30_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram707_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram711_run (by decide +kernel)

def box12112_30_gram707 : Tree 12 := .split 14 0xa8b5b563b263b372b832b263b3727285b263b3727532b26372835082 2 3 (35853926302227) box12112_30_gram708 box12112_30_gram711
private theorem box12112_30_gram707_checked : box12112_30_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram706_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram707_run box12112_30_gram707_left_eq box12112_30_gram707_right_eq box12112_30_gram708_checked box12112_30_gram711_checked

private def box12112_30_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram706_right.bind (run row12112Orientation.signs 12 0xa3b6b372a632b263b372b263b3728673b263763272835082))).map Grid.toRows)
private def box12112_30_gram712_run0 : Option (Grid 12) := box12112_30_gram712_run0Rows.map Grid.ofRows
private theorem box12112_30_gram712_run0_eq : (box12112_30_gram706_right.bind (run row12112Orientation.signs 12 0xa3b6b372a632b263b372b263b3728673b263763272835082)) = box12112_30_gram712_run0 := by decide +kernel

private theorem box12112_30_gram712_run : box12112_30_gram706_right.bind (run row12112Orientation.signs 12 0xa3b6b372a632b263b372b263b3728673b263763272835082) = box12112_30_gram712_run0 :=
  box12112_30_gram712_run0_eq

private def box12112_30_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram712_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram712_left : Option (Grid 12) := box12112_30_gram712_leftRows.map Grid.ofRows
private theorem box12112_30_gram712_left_eq : splitChild? row12112Orientation.signs box12112_30_gram712_run0 0 0 2 3 (35853926302227) false = box12112_30_gram712_left := by decide +kernel

private def box12112_30_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram712_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram712_right : Option (Grid 12) := box12112_30_gram712_rightRows.map Grid.ofRows
private theorem box12112_30_gram712_right_eq : splitChild? row12112Orientation.signs box12112_30_gram712_run0 0 0 2 3 (35853926302227) true = box12112_30_gram712_right := by decide +kernel

private def box12112_30_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram712_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a2b8a186a8b5a265b863b563a65343b2b372b832813242514051421054969586a3b57283b563b263816351635382b37286326532613250322130))).map Grid.toRows)
private def box12112_30_gram713_run0 : Option (Grid 12) := box12112_30_gram713_run0Rows.map Grid.ofRows
private theorem box12112_30_gram713_run0_eq : (box12112_30_gram712_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a2b8a186a8b5a265b863b563a65343b2b372b832813242514051421054969586a3b57283b563b263816351635382b37286326532613250322130)) = box12112_30_gram713_run0 := by decide +kernel

private def box12112_30_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram713_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132))).map Grid.toRows)
private def box12112_30_gram713_run32 : Option (Grid 12) := box12112_30_gram713_run32Rows.map Grid.ofRows
private theorem box12112_30_gram713_run32_eq : (box12112_30_gram713_run0.bind (run row12112Orientation.signs 4 0xb1a4b432b132a132)) = box12112_30_gram713_run32 := by decide +kernel

private theorem box12112_30_gram713_run : box12112_30_gram712_left.bind (run row12112Orientation.signs 36 0xb1a4b432b132a132a34142314310a2b8a186a8b5a265b863b563a65343b2b372b832813242514051421054969586a3b57283b563b263816351635382b37286326532613250322130) = box12112_30_gram713_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4b432b132a132a34142314310a2b8a186a8b5a265b863b563a65343b2b372b832813242514051421054969586a3b57283b563b263816351635382b37286326532613250322130 box12112_30_gram713_run0_eq (box12112_30_gram713_run32_eq)

def box12112_30_gram713 : Tree 12 := .close 36 0xb1a4b432b132a132a34142314310a2b8a186a8b5a265b863b563a65343b2b372b832813242514051421054969586a3b57283b563b263816351635382b37286326532613250322130
private theorem box12112_30_gram713_checked : box12112_30_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram712_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram713_run (by decide +kernel)

private def box12112_30_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram712_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4325432b132a13242b15461a2514251532154ba51bab1a5b563b263a132a150a0b8a8b5a3b5a285b372b832b532b132b032a3b6b563b263b372a0b6a3657283b263b0635062653261325132803260322130))).map Grid.toRows)
private def box12112_30_gram714_run0 : Option (Grid 12) := box12112_30_gram714_run0Rows.map Grid.ofRows
private theorem box12112_30_gram714_run0_eq : (box12112_30_gram712_right.bind (run row12112Orientation.signs 32 0xb1a4a154b4325432b132a13242b15461a2514251532154ba51bab1a5b563b263a132a150a0b8a8b5a3b5a285b372b832b532b132b032a3b6b563b263b372a0b6a3657283b263b0635062653261325132803260322130)) = box12112_30_gram714_run0 := by decide +kernel

private def box12112_30_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram714_run0.bind (run row12112Orientation.signs 11 0xb1a4a154b4325432b132a13242b15461a25142515321))).map Grid.toRows)
private def box12112_30_gram714_run32 : Option (Grid 12) := box12112_30_gram714_run32Rows.map Grid.ofRows
private theorem box12112_30_gram714_run32_eq : (box12112_30_gram714_run0.bind (run row12112Orientation.signs 11 0xb1a4a154b4325432b132a13242b15461a25142515321)) = box12112_30_gram714_run32 := by decide +kernel

private theorem box12112_30_gram714_run : box12112_30_gram712_right.bind (run row12112Orientation.signs 43 0xb1a4a154b4325432b132a13242b15461a2514251532154ba51bab1a5b563b263a132a150a0b8a8b5a3b5a285b372b832b532b132b032a3b6b563b263b372a0b6a3657283b263b0635062653261325132803260322130) = box12112_30_gram714_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a4a154b4325432b132a13242b15461a2514251532154ba51bab1a5b563b263a132a150a0b8a8b5a3b5a285b372b832b532b132b032a3b6b563b263b372a0b6a3657283b263b0635062653261325132803260322130 box12112_30_gram714_run0_eq (box12112_30_gram714_run32_eq)

def box12112_30_gram714 : Tree 12 := .close 43 0xb1a4a154b4325432b132a13242b15461a2514251532154ba51bab1a5b563b263a132a150a0b8a8b5a3b5a285b372b832b532b132b032a3b6b563b263b372a0b6a3657283b263b0635062653261325132803260322130
private theorem box12112_30_gram714_checked : box12112_30_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram712_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram714_run (by decide +kernel)

def box12112_30_gram712 : Tree 12 := .split 12 0xa3b6b372a632b263b372b263b3728673b263763272835082 2 3 (35853926302227) box12112_30_gram713 box12112_30_gram714
private theorem box12112_30_gram712_checked : box12112_30_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram706_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram712_run box12112_30_gram712_left_eq box12112_30_gram712_right_eq box12112_30_gram713_checked box12112_30_gram714_checked

def box12112_30_gram706 : Tree 12 := .split 0 0x0 2 8 (-153377337276482) box12112_30_gram707 box12112_30_gram712
private theorem box12112_30_gram706_checked : box12112_30_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram694_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram706_run box12112_30_gram706_left_eq box12112_30_gram706_right_eq box12112_30_gram707_checked box12112_30_gram712_checked

def box12112_30_gram694 : Tree 12 := .split 13 0x7285b16575327285753272857563763272857283516365322130 3 6 (33540154705774) box12112_30_gram695 box12112_30_gram706
private theorem box12112_30_gram694_checked : box12112_30_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram693_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram694_run box12112_30_gram694_left_eq box12112_30_gram694_right_eq box12112_30_gram695_checked box12112_30_gram706_checked

private def box12112_30_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram693_right.bind (run row12112Orientation.signs 9 0x728575327285756376327283b16261322130))).map Grid.toRows)
private def box12112_30_gram715_run0 : Option (Grid 12) := box12112_30_gram715_run0Rows.map Grid.ofRows
private theorem box12112_30_gram715_run0_eq : (box12112_30_gram693_right.bind (run row12112Orientation.signs 9 0x728575327285756376327283b16261322130)) = box12112_30_gram715_run0 := by decide +kernel

private theorem box12112_30_gram715_run : box12112_30_gram693_right.bind (run row12112Orientation.signs 9 0x728575327285756376327283b16261322130) = box12112_30_gram715_run0 :=
  box12112_30_gram715_run0_eq

private def box12112_30_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram715_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram715_left : Option (Grid 12) := box12112_30_gram715_leftRows.map Grid.ofRows
private theorem box12112_30_gram715_left_eq : splitChild? row12112Orientation.signs box12112_30_gram715_run0 0 0 3 6 (33540154705774) false = box12112_30_gram715_left := by decide +kernel

private def box12112_30_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram715_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram715_right : Option (Grid 12) := box12112_30_gram715_rightRows.map Grid.ofRows
private theorem box12112_30_gram715_right_eq : splitChild? row12112Orientation.signs box12112_30_gram715_run0 0 0 3 6 (33540154705774) true = box12112_30_gram715_right := by decide +kernel

private def box12112_30_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram715_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372936292718673b26350637632653261326032))).map Grid.toRows)
private def box12112_30_gram716_run0 : Option (Grid 12) := box12112_30_gram716_run0Rows.map Grid.ofRows
private theorem box12112_30_gram716_run0_eq : (box12112_30_gram715_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372936292718673b26350637632653261326032)) = box12112_30_gram716_run0 := by decide +kernel

private theorem box12112_30_gram716_run : box12112_30_gram715_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372936292718673b26350637632653261326032) = box12112_30_gram716_run0 :=
  box12112_30_gram716_run0_eq

private def box12112_30_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram716_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram716_left : Option (Grid 12) := box12112_30_gram716_leftRows.map Grid.ofRows
private theorem box12112_30_gram716_left_eq : splitChild? row12112Orientation.signs box12112_30_gram716_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram716_left := by decide +kernel

private def box12112_30_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram716_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram716_right : Option (Grid 12) := box12112_30_gram716_rightRows.map Grid.ofRows
private theorem box12112_30_gram716_right_eq : splitChild? row12112Orientation.signs box12112_30_gram716_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram716_right := by decide +kernel

private def box12112_30_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram716_left.bind (run row12112Orientation.signs 32 0x80323251213051baa1b8329881969286a8b5b1a591838673b563b872b372a1729362b83276326532b132713251329271a7219286a2857285a1947583728391837183b2635382b37286328132))).map Grid.toRows)
private def box12112_30_gram717_run0 : Option (Grid 12) := box12112_30_gram717_run0Rows.map Grid.ofRows
private theorem box12112_30_gram717_run0_eq : (box12112_30_gram716_left.bind (run row12112Orientation.signs 32 0x80323251213051baa1b8329881969286a8b5b1a591838673b563b872b372a1729362b83276326532b132713251329271a7219286a2857285a1947583728391837183b2635382b37286328132)) = box12112_30_gram717_run0 := by decide +kernel

private def box12112_30_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram717_run0.bind (run row12112Orientation.signs 6 0x80323251213051baa1b83298))).map Grid.toRows)
private def box12112_30_gram717_run32 : Option (Grid 12) := box12112_30_gram717_run32Rows.map Grid.ofRows
private theorem box12112_30_gram717_run32_eq : (box12112_30_gram717_run0.bind (run row12112Orientation.signs 6 0x80323251213051baa1b83298)) = box12112_30_gram717_run32 := by decide +kernel

private theorem box12112_30_gram717_run : box12112_30_gram716_left.bind (run row12112Orientation.signs 38 0x80323251213051baa1b8329881969286a8b5b1a591838673b563b872b372a1729362b83276326532b132713251329271a7219286a2857285a1947583728391837183b2635382b37286328132) = box12112_30_gram717_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x80323251213051baa1b8329881969286a8b5b1a591838673b563b872b372a1729362b83276326532b132713251329271a7219286a2857285a1947583728391837183b2635382b37286328132 box12112_30_gram717_run0_eq (box12112_30_gram717_run32_eq)

def box12112_30_gram717 : Tree 12 := .close 38 0x80323251213051baa1b8329881969286a8b5b1a591838673b563b872b372a1729362b83276326532b132713251329271a7219286a2857285a1947583728391837183b2635382b37286328132
private theorem box12112_30_gram717_checked : box12112_30_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram716_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram717_run (by decide +kernel)

private def box12112_30_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram716_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3727285918350828132))).map Grid.toRows)
private def box12112_30_gram718_run0 : Option (Grid 12) := box12112_30_gram718_run0Rows.map Grid.ofRows
private theorem box12112_30_gram718_run0_eq : (box12112_30_gram716_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3727285918350828132)) = box12112_30_gram718_run0 := by decide +kernel

private theorem box12112_30_gram718_run : box12112_30_gram716_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b3727285918350828132) = box12112_30_gram718_run0 :=
  box12112_30_gram718_run0_eq

private def box12112_30_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram718_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram718_left : Option (Grid 12) := box12112_30_gram718_leftRows.map Grid.ofRows
private theorem box12112_30_gram718_left_eq : splitChild? row12112Orientation.signs box12112_30_gram718_run0 0 0 2 3 (47809034999479) false = box12112_30_gram718_left := by decide +kernel

private def box12112_30_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram718_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram718_right : Option (Grid 12) := box12112_30_gram718_rightRows.map Grid.ofRows
private theorem box12112_30_gram718_right_eq : splitChild? row12112Orientation.signs box12112_30_gram718_run0 0 0 2 3 (47809034999479) true = box12112_30_gram718_right := by decide +kernel

private def box12112_30_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram718_left.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b0326032503292712130))).map Grid.toRows)
private def box12112_30_gram719_run0 : Option (Grid 12) := box12112_30_gram719_run0Rows.map Grid.ofRows
private theorem box12112_30_gram719_run0_eq : (box12112_30_gram718_left.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b0326032503292712130)) = box12112_30_gram719_run0 := by decide +kernel

private theorem box12112_30_gram719_run : box12112_30_gram718_left.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b0326032503292712130) = box12112_30_gram719_run0 :=
  box12112_30_gram719_run0_eq

def box12112_30_gram719 : Tree 12 := .close 26 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b0326032503292712130
private theorem box12112_30_gram719_checked : box12112_30_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram718_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram719_run (by decide +kernel)

private def box12112_30_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram718_right.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b563b132813251322130))).map Grid.toRows)
private def box12112_30_gram720_run0 : Option (Grid 12) := box12112_30_gram720_run0Rows.map Grid.ofRows
private theorem box12112_30_gram720_run0_eq : (box12112_30_gram718_right.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b563b132813251322130)) = box12112_30_gram720_run0 := by decide +kernel

private theorem box12112_30_gram720_run : box12112_30_gram718_right.bind (run row12112Orientation.signs 10 0x805151bab1a5a1949183b563b132813251322130) = box12112_30_gram720_run0 :=
  box12112_30_gram720_run0_eq

def box12112_30_gram720 : Tree 12 := .close 10 0x805151bab1a5a1949183b563b132813251322130
private theorem box12112_30_gram720_checked : box12112_30_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram718_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram720_run (by decide +kernel)

def box12112_30_gram718 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b3727285918350828132 2 3 (47809034999479) box12112_30_gram719 box12112_30_gram720
private theorem box12112_30_gram718_checked : box12112_30_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram716_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram718_run box12112_30_gram718_left_eq box12112_30_gram718_right_eq box12112_30_gram719_checked box12112_30_gram720_checked

def box12112_30_gram716 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372936292718673b26350637632653261326032 2 8 (-153377337276482) box12112_30_gram717 box12112_30_gram718
private theorem box12112_30_gram716_checked : box12112_30_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram715_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram716_run box12112_30_gram716_left_eq box12112_30_gram716_right_eq box12112_30_gram717_checked box12112_30_gram718_checked

private def box12112_30_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram715_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b37293629271b263b372b263))).map Grid.toRows)
private def box12112_30_gram721_run0 : Option (Grid 12) := box12112_30_gram721_run0Rows.map Grid.ofRows
private theorem box12112_30_gram721_run0_eq : (box12112_30_gram715_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b37293629271b263b372b263)) = box12112_30_gram721_run0 := by decide +kernel

private theorem box12112_30_gram721_run : box12112_30_gram715_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b37293629271b263b372b263) = box12112_30_gram721_run0 :=
  box12112_30_gram721_run0_eq

private def box12112_30_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram721_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram721_left : Option (Grid 12) := box12112_30_gram721_leftRows.map Grid.ofRows
private theorem box12112_30_gram721_left_eq : splitChild? row12112Orientation.signs box12112_30_gram721_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram721_left := by decide +kernel

private def box12112_30_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram721_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram721_right : Option (Grid 12) := box12112_30_gram721_rightRows.map Grid.ofRows
private theorem box12112_30_gram721_right_eq : splitChild? row12112Orientation.signs box12112_30_gram721_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram721_right := by decide +kernel

private def box12112_30_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram721_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1726532b13271325132a721a2857285a194758372839183b2635382b3728132))).map Grid.toRows)
private def box12112_30_gram722_run0 : Option (Grid 12) := box12112_30_gram722_run0Rows.map Grid.ofRows
private theorem box12112_30_gram722_run0_eq : (box12112_30_gram721_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1726532b13271325132a721a2857285a194758372839183b2635382b3728132)) = box12112_30_gram722_run0 := by decide +kernel

private theorem box12112_30_gram722_run : box12112_30_gram721_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a1726532b13271325132a721a2857285a194758372839183b2635382b3728132) = box12112_30_gram722_run0 :=
  box12112_30_gram722_run0_eq

def box12112_30_gram722 : Tree 12 := .close 20 0x51bab1a5b563b372a1726532b13271325132a721a2857285a194758372839183b2635382b3728132
private theorem box12112_30_gram722_checked : box12112_30_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram722_run (by decide +kernel)

private def box12112_30_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram721_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372713272859183b2635082b3728132))).map Grid.toRows)
private def box12112_30_gram723_run0 : Option (Grid 12) := box12112_30_gram723_run0Rows.map Grid.ofRows
private theorem box12112_30_gram723_run0_eq : (box12112_30_gram721_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372713272859183b2635082b3728132)) = box12112_30_gram723_run0 := by decide +kernel

private theorem box12112_30_gram723_run : box12112_30_gram721_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372713272859183b2635082b3728132) = box12112_30_gram723_run0 :=
  box12112_30_gram723_run0_eq

private def box12112_30_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram723_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram723_left : Option (Grid 12) := box12112_30_gram723_leftRows.map Grid.ofRows
private theorem box12112_30_gram723_left_eq : splitChild? row12112Orientation.signs box12112_30_gram723_run0 0 0 2 3 (47809034999479) false = box12112_30_gram723_left := by decide +kernel

private def box12112_30_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram723_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram723_right : Option (Grid 12) := box12112_30_gram723_rightRows.map Grid.ofRows
private theorem box12112_30_gram723_right_eq : splitChild? row12112Orientation.signs box12112_30_gram723_run0 0 0 2 3 (47809034999479) true = box12112_30_gram723_right := by decide +kernel

private def box12112_30_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram723_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063b3729362806250628652b832a6326532b132813271325132b032603292712130))).map Grid.toRows)
private def box12112_30_gram724_run0 : Option (Grid 12) := box12112_30_gram724_run0Rows.map Grid.ofRows
private theorem box12112_30_gram724_run0_eq : (box12112_30_gram723_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063b3729362806250628652b832a6326532b132813271325132b032603292712130)) = box12112_30_gram724_run0 := by decide +kernel

private def box12112_30_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram724_run0.bind (run row12112Orientation.signs 8 0x51bab1a5a1949183b563b3729362a152))).map Grid.toRows)
private def box12112_30_gram724_run32 : Option (Grid 12) := box12112_30_gram724_run32Rows.map Grid.ofRows
private theorem box12112_30_gram724_run32_eq : (box12112_30_gram724_run0.bind (run row12112Orientation.signs 8 0x51bab1a5a1949183b563b3729362a152)) = box12112_30_gram724_run32 := by decide +kernel

private theorem box12112_30_gram724_run : box12112_30_gram723_left.bind (run row12112Orientation.signs 40 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063b3729362806250628652b832a6326532b132813271325132b032603292712130) = box12112_30_gram724_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063b3729362806250628652b832a6326532b132813271325132b032603292712130 box12112_30_gram724_run0_eq (box12112_30_gram724_run32_eq)

def box12112_30_gram724 : Tree 12 := .close 40 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321a150a0b8a0b6a8b5b1a5a194978372839183b563b263b063b3729362806250628652b832a6326532b132813271325132b032603292712130
private theorem box12112_30_gram724_checked : box12112_30_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram723_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram724_run (by decide +kernel)

private def box12112_30_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram723_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132813251322130))).map Grid.toRows)
private def box12112_30_gram725_run0 : Option (Grid 12) := box12112_30_gram725_run0Rows.map Grid.ofRows
private theorem box12112_30_gram725_run0_eq : (box12112_30_gram723_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132813251322130)) = box12112_30_gram725_run0 := by decide +kernel

private theorem box12112_30_gram725_run : box12112_30_gram723_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132813251322130) = box12112_30_gram725_run0 :=
  box12112_30_gram725_run0_eq

def box12112_30_gram725 : Tree 12 := .close 11 0x51bab1a5a1949183b56393626532b132813251322130
private theorem box12112_30_gram725_checked : box12112_30_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram723_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram725_run (by decide +kernel)

def box12112_30_gram723 : Tree 12 := .split 11 0xb263b372b263b372713272859183b2635082b3728132 2 3 (47809034999479) box12112_30_gram724 box12112_30_gram725
private theorem box12112_30_gram723_checked : box12112_30_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram721_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram723_run box12112_30_gram723_left_eq box12112_30_gram723_right_eq box12112_30_gram724_checked box12112_30_gram725_checked

def box12112_30_gram721 : Tree 12 := .split 11 0xb263b372b263b372b263b37293629271b263b372b263 2 8 (-153377337276482) box12112_30_gram722 box12112_30_gram723
private theorem box12112_30_gram721_checked : box12112_30_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram715_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram721_run box12112_30_gram721_left_eq box12112_30_gram721_right_eq box12112_30_gram722_checked box12112_30_gram723_checked

def box12112_30_gram715 : Tree 12 := .split 9 0x728575327285756376327283b16261322130 3 6 (33540154705774) box12112_30_gram716 box12112_30_gram721
private theorem box12112_30_gram715_checked : box12112_30_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram693_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram715_run box12112_30_gram715_left_eq box12112_30_gram715_right_eq box12112_30_gram716_checked box12112_30_gram721_checked

def box12112_30_gram693 : Tree 12 := .split 0 0x0 2 3 (41831480650853) box12112_30_gram694 box12112_30_gram715
theorem box12112_30_gram693_checked : box12112_30_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram692_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram693_run box12112_30_gram693_left_eq box12112_30_gram693_right_eq box12112_30_gram694_checked box12112_30_gram715_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
