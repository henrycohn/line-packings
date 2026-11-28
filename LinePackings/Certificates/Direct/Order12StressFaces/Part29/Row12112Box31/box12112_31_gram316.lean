module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram294_right.bind (run row12112Orientation.signs 1 0xb165))).map Grid.toRows)
private def box12112_31_gram316_run0 : Option (Grid 12) := box12112_31_gram316_run0Rows.map Grid.ofRows
private theorem box12112_31_gram316_run0_eq : (box12112_31_gram294_right.bind (run row12112Orientation.signs 1 0xb165)) = box12112_31_gram316_run0 := by decide +kernel

private theorem box12112_31_gram316_run : box12112_31_gram294_right.bind (run row12112Orientation.signs 1 0xb165) = box12112_31_gram316_run0 :=
  box12112_31_gram316_run0_eq

private def box12112_31_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram316_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram316_left : Option (Grid 12) := box12112_31_gram316_leftRows.map Grid.ofRows
private theorem box12112_31_gram316_left_eq : splitChild? row12112Orientation.signs box12112_31_gram316_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram316_left := by decide +kernel

private def box12112_31_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram316_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram316_right : Option (Grid 12) := box12112_31_gram316_rightRows.map Grid.ofRows
private theorem box12112_31_gram316_right_eq : splitChild? row12112Orientation.signs box12112_31_gram316_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram316_right := by decide +kernel

private def box12112_31_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram316_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372917271327285753272857283b2635082))).map Grid.toRows)
private def box12112_31_gram317_run0 : Option (Grid 12) := box12112_31_gram317_run0Rows.map Grid.ofRows
private theorem box12112_31_gram317_run0_eq : (box12112_31_gram316_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372917271327285753272857283b2635082)) = box12112_31_gram317_run0 := by decide +kernel

private theorem box12112_31_gram317_run : box12112_31_gram316_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372917271327285753272857283b2635082) = box12112_31_gram317_run0 :=
  box12112_31_gram317_run0_eq

private def box12112_31_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram317_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram317_left : Option (Grid 12) := box12112_31_gram317_leftRows.map Grid.ofRows
private theorem box12112_31_gram317_left_eq : splitChild? row12112Orientation.signs box12112_31_gram317_run0 0 0 2 3 (36331608302049) false = box12112_31_gram317_left := by decide +kernel

private def box12112_31_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram317_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram317_right : Option (Grid 12) := box12112_31_gram317_rightRows.map Grid.ofRows
private theorem box12112_31_gram317_right_eq : splitChild? row12112Orientation.signs box12112_31_gram317_run0 0 0 2 3 (36331608302049) true = box12112_31_gram317_right := by decide +kernel

private def box12112_31_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram317_left.bind (run row12112Orientation.signs 6 0xa05242107283506286322130))).map Grid.toRows)
private def box12112_31_gram318_run0 : Option (Grid 12) := box12112_31_gram318_run0Rows.map Grid.ofRows
private theorem box12112_31_gram318_run0_eq : (box12112_31_gram317_left.bind (run row12112Orientation.signs 6 0xa05242107283506286322130)) = box12112_31_gram318_run0 := by decide +kernel

private theorem box12112_31_gram318_run : box12112_31_gram317_left.bind (run row12112Orientation.signs 6 0xa05242107283506286322130) = box12112_31_gram318_run0 :=
  box12112_31_gram318_run0_eq

private def box12112_31_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram318_run0 0 0 3 6 (16378429726693) false).map Grid.toRows)
private def box12112_31_gram318_left : Option (Grid 12) := box12112_31_gram318_leftRows.map Grid.ofRows
private theorem box12112_31_gram318_left_eq : splitChild? row12112Orientation.signs box12112_31_gram318_run0 0 0 3 6 (16378429726693) false = box12112_31_gram318_left := by decide +kernel

private def box12112_31_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram318_run0 0 0 3 6 (16378429726693) true).map Grid.toRows)
private def box12112_31_gram318_right : Option (Grid 12) := box12112_31_gram318_rightRows.map Grid.ofRows
private theorem box12112_31_gram318_right_eq : splitChild? row12112Orientation.signs box12112_31_gram318_run0 0 0 3 6 (16378429726693) true = box12112_31_gram318_right := by decide +kernel

private def box12112_31_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram318_left.bind (run row12112Orientation.signs 11 0x8673b263b063b3725062863276326532b13261326032))).map Grid.toRows)
private def box12112_31_gram319_run0 : Option (Grid 12) := box12112_31_gram319_run0Rows.map Grid.ofRows
private theorem box12112_31_gram319_run0_eq : (box12112_31_gram318_left.bind (run row12112Orientation.signs 11 0x8673b263b063b3725062863276326532b13261326032)) = box12112_31_gram319_run0 := by decide +kernel

private theorem box12112_31_gram319_run : box12112_31_gram318_left.bind (run row12112Orientation.signs 11 0x8673b263b063b3725062863276326532b13261326032) = box12112_31_gram319_run0 :=
  box12112_31_gram319_run0_eq

private def box12112_31_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram319_run0 0 0 2 8 (-159278395721532) false).map Grid.toRows)
private def box12112_31_gram319_left : Option (Grid 12) := box12112_31_gram319_leftRows.map Grid.ofRows
private theorem box12112_31_gram319_left_eq : splitChild? row12112Orientation.signs box12112_31_gram319_run0 0 0 2 8 (-159278395721532) false = box12112_31_gram319_left := by decide +kernel

private def box12112_31_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram319_run0 0 0 2 8 (-159278395721532) true).map Grid.toRows)
private def box12112_31_gram319_right : Option (Grid 12) := box12112_31_gram319_rightRows.map Grid.ofRows
private theorem box12112_31_gram319_right_eq : splitChild? row12112Orientation.signs box12112_31_gram319_run0 0 0 2 8 (-159278395721532) true = box12112_31_gram319_right := by decide +kernel

private def box12112_31_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram319_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563917265327132a150a0b89286a8b57283b56351635382b08250828062b8328632))).map Grid.toRows)
private def box12112_31_gram320_run0 : Option (Grid 12) := box12112_31_gram320_run0Rows.map Grid.ofRows
private theorem box12112_31_gram320_run0_eq : (box12112_31_gram319_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563917265327132a150a0b89286a8b57283b56351635382b08250828062b8328632)) = box12112_31_gram320_run0 := by decide +kernel

private theorem box12112_31_gram320_run : box12112_31_gram319_left.bind (run row12112Orientation.signs 20 0x51bab1a5a194b563917265327132a150a0b89286a8b57283b56351635382b08250828062b8328632) = box12112_31_gram320_run0 :=
  box12112_31_gram320_run0_eq

def box12112_31_gram320 : Tree 12 := .close 20 0x51bab1a5a194b563917265327132a150a0b89286a8b57283b56351635382b08250828062b8328632
private theorem box12112_31_gram320_checked : box12112_31_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram319_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram320_run (by decide +kernel)

private def box12112_31_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram319_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743164314231431043b2b3724251405154bab563b263b372b4324251431054bab563b2635163b372917265327132405154ba92867285b563756381635163538250828652))).map Grid.toRows)
private def box12112_31_gram321_run0 : Option (Grid 12) := box12112_31_gram321_run0Rows.map Grid.ofRows
private theorem box12112_31_gram321_run0_eq : (box12112_31_gram319_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743164314231431043b2b3724251405154bab563b263b372b4324251431054bab563b2635163b372917265327132405154ba92867285b563756381635163538250828652)) = box12112_31_gram321_run0 := by decide +kernel

private def box12112_31_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram321_run0.bind (run row12112Orientation.signs 8 0x81966194917474b2b432743274316431))).map Grid.toRows)
private def box12112_31_gram321_run32 : Option (Grid 12) := box12112_31_gram321_run32Rows.map Grid.ofRows
private theorem box12112_31_gram321_run32_eq : (box12112_31_gram321_run0.bind (run row12112Orientation.signs 8 0x81966194917474b2b432743274316431)) = box12112_31_gram321_run32 := by decide +kernel

private theorem box12112_31_gram321_run : box12112_31_gram319_right.bind (run row12112Orientation.signs 40 0x81966194917474b2b4327432743164314231431043b2b3724251405154bab563b263b372b4324251431054bab563b2635163b372917265327132405154ba92867285b563756381635163538250828652) = box12112_31_gram321_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x81966194917474b2b4327432743164314231431043b2b3724251405154bab563b263b372b4324251431054bab563b2635163b372917265327132405154ba92867285b563756381635163538250828652 box12112_31_gram321_run0_eq (box12112_31_gram321_run32_eq)

def box12112_31_gram321 : Tree 12 := .close 40 0x81966194917474b2b4327432743164314231431043b2b3724251405154bab563b263b372b4324251431054bab563b2635163b372917265327132405154ba92867285b563756381635163538250828652
private theorem box12112_31_gram321_checked : box12112_31_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram319_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram321_run (by decide +kernel)

def box12112_31_gram319 : Tree 12 := .split 11 0x8673b263b063b3725062863276326532b13261326032 2 8 (-159278395721532) box12112_31_gram320 box12112_31_gram321
private theorem box12112_31_gram319_checked : box12112_31_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram318_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram319_run box12112_31_gram319_left_eq box12112_31_gram319_right_eq box12112_31_gram320_checked box12112_31_gram321_checked

private def box12112_31_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram318_right.bind (run row12112Orientation.signs 18 0x4310405154bab563b063b372b263b372b263b372728586737563b2635163763265326132))).map Grid.toRows)
private def box12112_31_gram322_run0 : Option (Grid 12) := box12112_31_gram322_run0Rows.map Grid.ofRows
private theorem box12112_31_gram322_run0_eq : (box12112_31_gram318_right.bind (run row12112Orientation.signs 18 0x4310405154bab563b063b372b263b372b263b372728586737563b2635163763265326132)) = box12112_31_gram322_run0 := by decide +kernel

private theorem box12112_31_gram322_run : box12112_31_gram318_right.bind (run row12112Orientation.signs 18 0x4310405154bab563b063b372b263b372b263b372728586737563b2635163763265326132) = box12112_31_gram322_run0 :=
  box12112_31_gram322_run0_eq

private def box12112_31_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram322_run0 0 0 2 8 (-159278395721532) false).map Grid.toRows)
private def box12112_31_gram322_left : Option (Grid 12) := box12112_31_gram322_leftRows.map Grid.ofRows
private theorem box12112_31_gram322_left_eq : splitChild? row12112Orientation.signs box12112_31_gram322_run0 0 0 2 8 (-159278395721532) false = box12112_31_gram322_left := by decide +kernel

private def box12112_31_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram322_run0 0 0 2 8 (-159278395721532) true).map Grid.toRows)
private def box12112_31_gram322_right : Option (Grid 12) := box12112_31_gram322_rightRows.map Grid.ofRows
private theorem box12112_31_gram322_right_eq : splitChild? row12112Orientation.signs box12112_31_gram322_run0 0 0 2 8 (-159278395721532) true = box12112_31_gram322_right := by decide +kernel

private def box12112_31_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram322_left.bind (run row12112Orientation.signs 24 0x51bab1a5a194b5635163b372b172917265327132a150a0b89286a8b5728575837283b5635382b0825082b83286328032))).map Grid.toRows)
private def box12112_31_gram323_run0 : Option (Grid 12) := box12112_31_gram323_run0Rows.map Grid.ofRows
private theorem box12112_31_gram323_run0_eq : (box12112_31_gram322_left.bind (run row12112Orientation.signs 24 0x51bab1a5a194b5635163b372b172917265327132a150a0b89286a8b5728575837283b5635382b0825082b83286328032)) = box12112_31_gram323_run0 := by decide +kernel

private theorem box12112_31_gram323_run : box12112_31_gram322_left.bind (run row12112Orientation.signs 24 0x51bab1a5a194b5635163b372b172917265327132a150a0b89286a8b5728575837283b5635382b0825082b83286328032) = box12112_31_gram323_run0 :=
  box12112_31_gram323_run0_eq

def box12112_31_gram323 : Tree 12 := .close 24 0x51bab1a5a194b5635163b372b172917265327132a150a0b89286a8b5728575837283b5635382b0825082b83286328032
private theorem box12112_31_gram323_checked : box12112_31_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram322_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram323_run (by decide +kernel)

private def box12112_31_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram322_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b432743274316431423143104296b26343b2b37264514251405154bab563b263b3729172b4327132425154ba92867285b563756381635163538250828652))).map Grid.toRows)
private def box12112_31_gram324_run0 : Option (Grid 12) := box12112_31_gram324_run0Rows.map Grid.ofRows
private theorem box12112_31_gram324_run0_eq : (box12112_31_gram322_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b432743274316431423143104296b26343b2b37264514251405154bab563b263b3729172b4327132425154ba92867285b563756381635163538250828652)) = box12112_31_gram324_run0 := by decide +kernel

private def box12112_31_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram324_run0.bind (run row12112Orientation.signs 3 0x819661949174))).map Grid.toRows)
private def box12112_31_gram324_run32 : Option (Grid 12) := box12112_31_gram324_run32Rows.map Grid.ofRows
private theorem box12112_31_gram324_run32_eq : (box12112_31_gram324_run0.bind (run row12112Orientation.signs 3 0x819661949174)) = box12112_31_gram324_run32 := by decide +kernel

private theorem box12112_31_gram324_run : box12112_31_gram322_right.bind (run row12112Orientation.signs 35 0x81966194917474b2b432743274316431423143104296b26343b2b37264514251405154bab563b263b3729172b4327132425154ba92867285b563756381635163538250828652) = box12112_31_gram324_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x81966194917474b2b432743274316431423143104296b26343b2b37264514251405154bab563b263b3729172b4327132425154ba92867285b563756381635163538250828652 box12112_31_gram324_run0_eq (box12112_31_gram324_run32_eq)

def box12112_31_gram324 : Tree 12 := .close 35 0x81966194917474b2b432743274316431423143104296b26343b2b37264514251405154bab563b263b3729172b4327132425154ba92867285b563756381635163538250828652
private theorem box12112_31_gram324_checked : box12112_31_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram324_run (by decide +kernel)

def box12112_31_gram322 : Tree 12 := .split 18 0x4310405154bab563b063b372b263b372b263b372728586737563b2635163763265326132 2 8 (-159278395721532) box12112_31_gram323 box12112_31_gram324
private theorem box12112_31_gram322_checked : box12112_31_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram318_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram322_run box12112_31_gram322_left_eq box12112_31_gram322_right_eq box12112_31_gram323_checked box12112_31_gram324_checked

def box12112_31_gram318 : Tree 12 := .split 6 0xa05242107283506286322130 3 6 (16378429726693) box12112_31_gram319 box12112_31_gram322
private theorem box12112_31_gram318_checked : box12112_31_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram317_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram318_run box12112_31_gram318_left_eq box12112_31_gram318_right_eq box12112_31_gram319_checked box12112_31_gram322_checked

private def box12112_31_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram317_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b2635163b0635382b37293625062b832a6326532b1328132613251328032603292712130))).map Grid.toRows)
private def box12112_31_gram325_run0 : Option (Grid 12) := box12112_31_gram325_run0Rows.map Grid.ofRows
private theorem box12112_31_gram325_run0_eq : (box12112_31_gram317_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b2635163b0635382b37293625062b832a6326532b1328132613251328032603292712130)) = box12112_31_gram325_run0 := by decide +kernel

private theorem box12112_31_gram325_run : box12112_31_gram317_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b2635163b0635382b37293625062b832a6326532b1328132613251328032603292712130) = box12112_31_gram325_run0 :=
  box12112_31_gram325_run0_eq

def box12112_31_gram325 : Tree 12 := .close 32 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b2635163b0635382b37293625062b832a6326532b1328132613251328032603292712130
private theorem box12112_31_gram325_checked : box12112_31_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram325_run (by decide +kernel)

def box12112_31_gram317 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372917271327285753272857283b2635082 2 3 (36331608302049) box12112_31_gram318 box12112_31_gram325
private theorem box12112_31_gram317_checked : box12112_31_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram317_run box12112_31_gram317_left_eq box12112_31_gram317_right_eq box12112_31_gram318_checked box12112_31_gram325_checked

private def box12112_31_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram316_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372728575327285b2635082))).map Grid.toRows)
private def box12112_31_gram326_run0 : Option (Grid 12) := box12112_31_gram326_run0Rows.map Grid.ofRows
private theorem box12112_31_gram326_run0_eq : (box12112_31_gram316_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372728575327285b2635082)) = box12112_31_gram326_run0 := by decide +kernel

private theorem box12112_31_gram326_run : box12112_31_gram316_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372728575327285b2635082) = box12112_31_gram326_run0 :=
  box12112_31_gram326_run0_eq

private def box12112_31_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram326_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram326_left : Option (Grid 12) := box12112_31_gram326_leftRows.map Grid.ofRows
private theorem box12112_31_gram326_left_eq : splitChild? row12112Orientation.signs box12112_31_gram326_run0 0 0 2 3 (36331608302049) false = box12112_31_gram326_left := by decide +kernel

private def box12112_31_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram326_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram326_right : Option (Grid 12) := box12112_31_gram326_rightRows.map Grid.ofRows
private theorem box12112_31_gram326_right_eq : splitChild? row12112Orientation.signs box12112_31_gram326_run0 0 0 2 3 (36331608302049) true = box12112_31_gram326_right := by decide +kernel

private def box12112_31_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram326_left.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414310a3b5a15443b24251405154bab432425154baa3b6b563b263b3726532513242107283b2635382b37250322130))).map Grid.toRows)
private def box12112_31_gram327_run0 : Option (Grid 12) := box12112_31_gram327_run0Rows.map Grid.ofRows
private theorem box12112_31_gram327_run0_eq : (box12112_31_gram326_left.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414310a3b5a15443b24251405154bab432425154baa3b6b563b263b3726532513242107283b2635382b37250322130)) = box12112_31_gram327_run0 := by decide +kernel

private theorem box12112_31_gram327_run : box12112_31_gram326_left.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414310a3b5a15443b24251405154bab432425154baa3b6b563b263b3726532513242107283b2635382b37250322130) = box12112_31_gram327_run0 :=
  box12112_31_gram327_run0_eq

def box12112_31_gram327 : Tree 12 := .close 28 0xb1a4b432b132a132a3414310a3b5a15443b24251405154bab432425154baa3b6b563b263b3726532513242107283b2635382b37250322130
private theorem box12112_31_gram327_checked : box12112_31_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram326_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram327_run (by decide +kernel)

private def box12112_31_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram326_right.bind (run row12112Orientation.signs 12 0x7132a0b67283b063b372a632863281325132803260322130))).map Grid.toRows)
private def box12112_31_gram328_run0 : Option (Grid 12) := box12112_31_gram328_run0Rows.map Grid.ofRows
private theorem box12112_31_gram328_run0_eq : (box12112_31_gram326_right.bind (run row12112Orientation.signs 12 0x7132a0b67283b063b372a632863281325132803260322130)) = box12112_31_gram328_run0 := by decide +kernel

private theorem box12112_31_gram328_run : box12112_31_gram326_right.bind (run row12112Orientation.signs 12 0x7132a0b67283b063b372a632863281325132803260322130) = box12112_31_gram328_run0 :=
  box12112_31_gram328_run0_eq

private def box12112_31_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram328_run0 0 0 3 6 (16378429726693) false).map Grid.toRows)
private def box12112_31_gram328_left : Option (Grid 12) := box12112_31_gram328_leftRows.map Grid.ofRows
private theorem box12112_31_gram328_left_eq : splitChild? row12112Orientation.signs box12112_31_gram328_run0 0 0 3 6 (16378429726693) false = box12112_31_gram328_left := by decide +kernel

private def box12112_31_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram328_run0 0 0 3 6 (16378429726693) true).map Grid.toRows)
private def box12112_31_gram328_right : Option (Grid 12) := box12112_31_gram328_rightRows.map Grid.ofRows
private theorem box12112_31_gram328_right_eq : splitChild? row12112Orientation.signs box12112_31_gram328_run0 0 0 3 6 (16378429726693) true = box12112_31_gram328_right := by decide +kernel

private def box12112_31_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram328_left.bind (run row12112Orientation.signs 32 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372a051a150a0b8a8b5b263b372b032a1949183b863b563b263b372936292719183b263b37293629271b26350628632653261326032))).map Grid.toRows)
private def box12112_31_gram329_run0 : Option (Grid 12) := box12112_31_gram329_run0Rows.map Grid.ofRows
private theorem box12112_31_gram329_run0_eq : (box12112_31_gram328_left.bind (run row12112Orientation.signs 32 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372a051a150a0b8a8b5b263b372b032a1949183b863b563b263b372936292719183b263b37293629271b26350628632653261326032)) = box12112_31_gram329_run0 := by decide +kernel

private def box12112_31_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram329_run0.bind (run row12112Orientation.signs 6 0xa150a0b8b132b032a051a150))).map Grid.toRows)
private def box12112_31_gram329_run32 : Option (Grid 12) := box12112_31_gram329_run32Rows.map Grid.ofRows
private theorem box12112_31_gram329_run32_eq : (box12112_31_gram329_run0.bind (run row12112Orientation.signs 6 0xa150a0b8b132b032a051a150)) = box12112_31_gram329_run32 := by decide +kernel

private theorem box12112_31_gram329_run : box12112_31_gram328_left.bind (run row12112Orientation.signs 38 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372a051a150a0b8a8b5b263b372b032a1949183b863b563b263b372936292719183b263b37293629271b26350628632653261326032) = box12112_31_gram329_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372a051a150a0b8a8b5b263b372b032a1949183b863b563b263b372936292719183b263b37293629271b26350628632653261326032 box12112_31_gram329_run0_eq (box12112_31_gram329_run32_eq)

private def box12112_31_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram329_run32 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram329_left : Option (Grid 12) := box12112_31_gram329_leftRows.map Grid.ofRows
private theorem box12112_31_gram329_left_eq : splitChild? row12112Orientation.signs box12112_31_gram329_run32 0 0 2 8 (-148073848626442) false = box12112_31_gram329_left := by decide +kernel

private def box12112_31_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram329_run32 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram329_right : Option (Grid 12) := box12112_31_gram329_rightRows.map Grid.ofRows
private theorem box12112_31_gram329_right_eq : splitChild? row12112Orientation.signs box12112_31_gram329_run32 0 0 2 8 (-148073848626442) true = box12112_31_gram329_right := by decide +kernel

private def box12112_31_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram329_left.bind (run row12112Orientation.signs 8 0x51bab1a5a1949183b563516353828132))).map Grid.toRows)
private def box12112_31_gram330_run0 : Option (Grid 12) := box12112_31_gram330_run0Rows.map Grid.ofRows
private theorem box12112_31_gram330_run0_eq : (box12112_31_gram329_left.bind (run row12112Orientation.signs 8 0x51bab1a5a1949183b563516353828132)) = box12112_31_gram330_run0 := by decide +kernel

private theorem box12112_31_gram330_run : box12112_31_gram329_left.bind (run row12112Orientation.signs 8 0x51bab1a5a1949183b563516353828132) = box12112_31_gram330_run0 :=
  box12112_31_gram330_run0_eq

def box12112_31_gram330 : Tree 12 := .close 8 0x51bab1a5a1949183b563516353828132
private theorem box12112_31_gram330_checked : box12112_31_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram330_run (by decide +kernel)

private def box12112_31_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram329_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a251a15051bab1a5a1949183b563516353828132))).map Grid.toRows)
private def box12112_31_gram331_run0 : Option (Grid 12) := box12112_31_gram331_run0Rows.map Grid.ofRows
private theorem box12112_31_gram331_run0_eq : (box12112_31_gram329_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a251a15051bab1a5a1949183b563516353828132)) = box12112_31_gram331_run0 := by decide +kernel

private theorem box12112_31_gram331_run : box12112_31_gram329_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a251a15051bab1a5a1949183b563516353828132) = box12112_31_gram331_run0 :=
  box12112_31_gram331_run0_eq

def box12112_31_gram331 : Tree 12 := .close 13 0xb1a2a152a2b1a251a15051bab1a5a1949183b563516353828132
private theorem box12112_31_gram331_checked : box12112_31_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram329_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram331_run (by decide +kernel)

def box12112_31_gram329 : Tree 12 := .split 38 0xa150a0b8b132b032a051a150a0b8a8b5b863b563b263b372a051a150a0b8a8b5b263b372b032a1949183b863b563b263b372936292719183b263b37293629271b26350628632653261326032 2 8 (-148073848626442) box12112_31_gram330 box12112_31_gram331
private theorem box12112_31_gram329_checked : box12112_31_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram328_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram329_run box12112_31_gram329_left_eq box12112_31_gram329_right_eq box12112_31_gram330_checked box12112_31_gram331_checked

private def box12112_31_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram328_right.bind (run row12112Orientation.signs 32 0x9362b132b0329271a051a150a0b8a8b5a285a1949183b863b563b263b3729362b0329271a8b59183b863b563b263b3729362b263b3729271b263816350628652653261326032))).map Grid.toRows)
private def box12112_31_gram332_run0 : Option (Grid 12) := box12112_31_gram332_run0Rows.map Grid.ofRows
private theorem box12112_31_gram332_run0_eq : (box12112_31_gram328_right.bind (run row12112Orientation.signs 32 0x9362b132b0329271a051a150a0b8a8b5a285a1949183b863b563b263b3729362b0329271a8b59183b863b563b263b3729362b263b3729271b263816350628652653261326032)) = box12112_31_gram332_run0 := by decide +kernel

private def box12112_31_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram332_run0.bind (run row12112Orientation.signs 3 0x9362b132b032))).map Grid.toRows)
private def box12112_31_gram332_run32 : Option (Grid 12) := box12112_31_gram332_run32Rows.map Grid.ofRows
private theorem box12112_31_gram332_run32_eq : (box12112_31_gram332_run0.bind (run row12112Orientation.signs 3 0x9362b132b032)) = box12112_31_gram332_run32 := by decide +kernel

private theorem box12112_31_gram332_run : box12112_31_gram328_right.bind (run row12112Orientation.signs 35 0x9362b132b0329271a051a150a0b8a8b5a285a1949183b863b563b263b3729362b0329271a8b59183b863b563b263b3729362b263b3729271b263816350628652653261326032) = box12112_31_gram332_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x9362b132b0329271a051a150a0b8a8b5a285a1949183b863b563b263b3729362b0329271a8b59183b863b563b263b3729362b263b3729271b263816350628652653261326032 box12112_31_gram332_run0_eq (box12112_31_gram332_run32_eq)

private def box12112_31_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram332_run32 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram332_left : Option (Grid 12) := box12112_31_gram332_leftRows.map Grid.ofRows
private theorem box12112_31_gram332_left_eq : splitChild? row12112Orientation.signs box12112_31_gram332_run32 0 0 2 8 (-148073848626442) false = box12112_31_gram332_left := by decide +kernel

private def box12112_31_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram332_run32 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram332_right : Option (Grid 12) := box12112_31_gram332_rightRows.map Grid.ofRows
private theorem box12112_31_gram332_right_eq : splitChild? row12112Orientation.signs box12112_31_gram332_run32 0 0 2 8 (-148073848626442) true = box12112_31_gram332_right := by decide +kernel

private def box12112_31_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram332_left.bind (run row12112Orientation.signs 7 0x51bab1a5a1949183516353828132))).map Grid.toRows)
private def box12112_31_gram333_run0 : Option (Grid 12) := box12112_31_gram333_run0Rows.map Grid.ofRows
private theorem box12112_31_gram333_run0_eq : (box12112_31_gram332_left.bind (run row12112Orientation.signs 7 0x51bab1a5a1949183516353828132)) = box12112_31_gram333_run0 := by decide +kernel

private theorem box12112_31_gram333_run : box12112_31_gram332_left.bind (run row12112Orientation.signs 7 0x51bab1a5a1949183516353828132) = box12112_31_gram333_run0 :=
  box12112_31_gram333_run0_eq

def box12112_31_gram333 : Tree 12 := .close 7 0x51bab1a5a1949183516353828132
private theorem box12112_31_gram333_checked : box12112_31_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram333_run (by decide +kernel)

private def box12112_31_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram332_right.bind (run row12112Orientation.signs 22 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a1949183b863b563516350635382a1825082b872806286328132))).map Grid.toRows)
private def box12112_31_gram334_run0 : Option (Grid 12) := box12112_31_gram334_run0Rows.map Grid.ofRows
private theorem box12112_31_gram334_run0_eq : (box12112_31_gram332_right.bind (run row12112Orientation.signs 22 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a1949183b863b563516350635382a1825082b872806286328132)) = box12112_31_gram334_run0 := by decide +kernel

private theorem box12112_31_gram334_run : box12112_31_gram332_right.bind (run row12112Orientation.signs 22 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a1949183b863b563516350635382a1825082b872806286328132) = box12112_31_gram334_run0 :=
  box12112_31_gram334_run0_eq

def box12112_31_gram334 : Tree 12 := .close 22 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a1949183b863b563516350635382a1825082b872806286328132
private theorem box12112_31_gram334_checked : box12112_31_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram334_run (by decide +kernel)

def box12112_31_gram332 : Tree 12 := .split 35 0x9362b132b0329271a051a150a0b8a8b5a285a1949183b863b563b263b3729362b0329271a8b59183b863b563b263b3729362b263b3729271b263816350628652653261326032 2 8 (-148073848626442) box12112_31_gram333 box12112_31_gram334
private theorem box12112_31_gram332_checked : box12112_31_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram328_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram332_run box12112_31_gram332_left_eq box12112_31_gram332_right_eq box12112_31_gram333_checked box12112_31_gram334_checked

def box12112_31_gram328 : Tree 12 := .split 12 0x7132a0b67283b063b372a632863281325132803260322130 3 6 (16378429726693) box12112_31_gram329 box12112_31_gram332
private theorem box12112_31_gram328_checked : box12112_31_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram328_run box12112_31_gram328_left_eq box12112_31_gram328_right_eq box12112_31_gram329_checked box12112_31_gram332_checked

def box12112_31_gram326 : Tree 12 := .split 11 0xb263b372b263b372b263b372728575327285b2635082 2 3 (36331608302049) box12112_31_gram327 box12112_31_gram328
private theorem box12112_31_gram326_checked : box12112_31_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram316_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram326_run box12112_31_gram326_left_eq box12112_31_gram326_right_eq box12112_31_gram327_checked box12112_31_gram328_checked

def box12112_31_gram316 : Tree 12 := .split 1 0xb165 2 8 (-153676122173987) box12112_31_gram317 box12112_31_gram326
theorem box12112_31_gram316_checked : box12112_31_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram294_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram316_run box12112_31_gram316_left_eq box12112_31_gram316_right_eq box12112_31_gram317_checked box12112_31_gram326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
