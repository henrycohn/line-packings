module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_28_gram279_run : box12112_28_gram278_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram278_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram278_left

private def box12112_28_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram278_left 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram279_left : Option (Grid 12) := box12112_28_gram279_leftRows.map Grid.ofRows
private theorem box12112_28_gram279_left_eq : splitChild? row12112Orientation.signs box12112_28_gram278_left 0 0 2 3 (41018641933202) false = box12112_28_gram279_left := by decide +kernel

private def box12112_28_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram278_left 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram279_right : Option (Grid 12) := box12112_28_gram279_rightRows.map Grid.ofRows
private theorem box12112_28_gram279_right_eq : splitChild? row12112Orientation.signs box12112_28_gram278_left 0 0 2 3 (41018641933202) true = box12112_28_gram279_right := by decide +kernel

private def box12112_28_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram279_left.bind (run row12112Orientation.signs 7 0x7285753272857563763272836532))).map Grid.toRows)
private def box12112_28_gram280_run0 : Option (Grid 12) := box12112_28_gram280_run0Rows.map Grid.ofRows
private theorem box12112_28_gram280_run0_eq : (box12112_28_gram279_left.bind (run row12112Orientation.signs 7 0x7285753272857563763272836532)) = box12112_28_gram280_run0 := by decide +kernel

private theorem box12112_28_gram280_run : box12112_28_gram279_left.bind (run row12112Orientation.signs 7 0x7285753272857563763272836532) = box12112_28_gram280_run0 :=
  box12112_28_gram280_run0_eq

private def box12112_28_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram280_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram280_left : Option (Grid 12) := box12112_28_gram280_leftRows.map Grid.ofRows
private theorem box12112_28_gram280_left_eq : splitChild? row12112Orientation.signs box12112_28_gram280_run0 0 0 3 6 (9193845359897) false = box12112_28_gram280_left := by decide +kernel

private def box12112_28_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram280_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram280_right : Option (Grid 12) := box12112_28_gram280_rightRows.map Grid.ofRows
private theorem box12112_28_gram280_right_eq : splitChild? row12112Orientation.signs box12112_28_gram280_run0 0 0 3 6 (9193845359897) true = box12112_28_gram280_right := by decide +kernel

private theorem box12112_28_gram281_run : box12112_28_gram280_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram280_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram280_left

private def box12112_28_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram280_left 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram281_left : Option (Grid 12) := box12112_28_gram281_leftRows.map Grid.ofRows
private theorem box12112_28_gram281_left_eq : splitChild? row12112Orientation.signs box12112_28_gram280_left 0 0 2 8 (-152780222060812) false = box12112_28_gram281_left := by decide +kernel

private def box12112_28_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram280_left 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram281_right : Option (Grid 12) := box12112_28_gram281_rightRows.map Grid.ofRows
private theorem box12112_28_gram281_right_eq : splitChild? row12112Orientation.signs box12112_28_gram280_left 0 0 2 8 (-152780222060812) true = box12112_28_gram281_right := by decide +kernel

private def box12112_28_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram281_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b37271327285b165b263b3729172753271327285b2637532b3877283b86350828632))).map Grid.toRows)
private def box12112_28_gram282_run0 : Option (Grid 12) := box12112_28_gram282_run0Rows.map Grid.ofRows
private theorem box12112_28_gram282_run0_eq : (box12112_28_gram281_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b37271327285b165b263b3729172753271327285b2637532b3877283b86350828632)) = box12112_28_gram282_run0 := by decide +kernel

private theorem box12112_28_gram282_run : box12112_28_gram281_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b37271327285b165b263b3729172753271327285b2637532b3877283b86350828632) = box12112_28_gram282_run0 :=
  box12112_28_gram282_run0_eq

private def box12112_28_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram282_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram282_left : Option (Grid 12) := box12112_28_gram282_leftRows.map Grid.ofRows
private theorem box12112_28_gram282_left_eq : splitChild? row12112Orientation.signs box12112_28_gram282_run0 0 0 2 3 (34898502095956) false = box12112_28_gram282_left := by decide +kernel

private def box12112_28_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram282_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram282_right : Option (Grid 12) := box12112_28_gram282_rightRows.map Grid.ofRows
private theorem box12112_28_gram282_right_eq : splitChild? row12112Orientation.signs box12112_28_gram282_run0 0 0 2 3 (34898502095956) true = box12112_28_gram282_right := by decide +kernel

private def box12112_28_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram282_left.bind (run row12112Orientation.signs 13 0x4210a8b572857283b863b563b263b37286528632753265322130))).map Grid.toRows)
private def box12112_28_gram283_run0 : Option (Grid 12) := box12112_28_gram283_run0Rows.map Grid.ofRows
private theorem box12112_28_gram283_run0_eq : (box12112_28_gram282_left.bind (run row12112Orientation.signs 13 0x4210a8b572857283b863b563b263b37286528632753265322130)) = box12112_28_gram283_run0 := by decide +kernel

private theorem box12112_28_gram283_run : box12112_28_gram282_left.bind (run row12112Orientation.signs 13 0x4210a8b572857283b863b563b263b37286528632753265322130) = box12112_28_gram283_run0 :=
  box12112_28_gram283_run0_eq

private def box12112_28_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram283_run0 0 0 3 6 (3312937759040) false).map Grid.toRows)
private def box12112_28_gram283_left : Option (Grid 12) := box12112_28_gram283_leftRows.map Grid.ofRows
private theorem box12112_28_gram283_left_eq : splitChild? row12112Orientation.signs box12112_28_gram283_run0 0 0 3 6 (3312937759040) false = box12112_28_gram283_left := by decide +kernel

private def box12112_28_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram283_run0 0 0 3 6 (3312937759040) true).map Grid.toRows)
private def box12112_28_gram283_right : Option (Grid 12) := box12112_28_gram283_rightRows.map Grid.ofRows
private theorem box12112_28_gram283_right_eq : splitChild? row12112Orientation.signs box12112_28_gram283_run0 0 0 3 6 (3312937759040) true = box12112_28_gram283_right := by decide +kernel

private def box12112_28_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram283_left.bind (run row12112Orientation.signs 9 0xa085b263b063b37250626532b13261326032))).map Grid.toRows)
private def box12112_28_gram284_run0 : Option (Grid 12) := box12112_28_gram284_run0Rows.map Grid.ofRows
private theorem box12112_28_gram284_run0_eq : (box12112_28_gram283_left.bind (run row12112Orientation.signs 9 0xa085b263b063b37250626532b13261326032)) = box12112_28_gram284_run0 := by decide +kernel

private theorem box12112_28_gram284_run : box12112_28_gram283_left.bind (run row12112Orientation.signs 9 0xa085b263b063b37250626532b13261326032) = box12112_28_gram284_run0 :=
  box12112_28_gram284_run0_eq

private def box12112_28_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram284_run0 0 0 2 8 (-158416670233635) false).map Grid.toRows)
private def box12112_28_gram284_left : Option (Grid 12) := box12112_28_gram284_leftRows.map Grid.ofRows
private theorem box12112_28_gram284_left_eq : splitChild? row12112Orientation.signs box12112_28_gram284_run0 0 0 2 8 (-158416670233635) false = box12112_28_gram284_left := by decide +kernel

private def box12112_28_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram284_run0 0 0 2 8 (-158416670233635) true).map Grid.toRows)
private def box12112_28_gram284_right : Option (Grid 12) := box12112_28_gram284_rightRows.map Grid.ofRows
private theorem box12112_28_gram284_right_eq : splitChild? row12112Orientation.signs box12112_28_gram284_run0 0 0 2 8 (-158416670233635) true = box12112_28_gram284_right := by decide +kernel

private def box12112_28_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram284_left.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5a194b563b872b372917265327132a150a0b89286a8b57283b863b56381635163538250828632))).map Grid.toRows)
private def box12112_28_gram285_run0 : Option (Grid 12) := box12112_28_gram285_run0Rows.map Grid.ofRows
private theorem box12112_28_gram285_run0_eq : (box12112_28_gram284_left.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5a194b563b872b372917265327132a150a0b89286a8b57283b863b56381635163538250828632)) = box12112_28_gram285_run0 := by decide +kernel

private theorem box12112_28_gram285_run : box12112_28_gram284_left.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5a194b563b872b372917265327132a150a0b89286a8b57283b863b56381635163538250828632) = box12112_28_gram285_run0 :=
  box12112_28_gram285_run0_eq

def box12112_28_gram285 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5a194b563b872b372917265327132a150a0b89286a8b57283b863b56381635163538250828632
private theorem box12112_28_gram285_checked : box12112_28_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram284_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram285_run (by decide +kernel)

private def box12112_28_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram284_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b863b5635163b3729172653281327132a150a0b89286a8b57283b5638163516353825082b87280628632))).map Grid.toRows)
private def box12112_28_gram286_run0 : Option (Grid 12) := box12112_28_gram286_run0Rows.map Grid.ofRows
private theorem box12112_28_gram286_run0_eq : (box12112_28_gram284_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b863b5635163b3729172653281327132a150a0b89286a8b57283b5638163516353825082b87280628632)) = box12112_28_gram286_run0 := by decide +kernel

private theorem box12112_28_gram286_run : box12112_28_gram284_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b863b5635163b3729172653281327132a150a0b89286a8b57283b5638163516353825082b87280628632) = box12112_28_gram286_run0 :=
  box12112_28_gram286_run0_eq

def box12112_28_gram286 : Tree 12 := .close 26 0x51baa1b8a8b5b1a5a194b863b5635163b3729172653281327132a150a0b89286a8b57283b5638163516353825082b87280628632
private theorem box12112_28_gram286_checked : box12112_28_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram284_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram286_run (by decide +kernel)

def box12112_28_gram284 : Tree 12 := .split 9 0xa085b263b063b37250626532b13261326032 2 8 (-158416670233635) box12112_28_gram285 box12112_28_gram286
private theorem box12112_28_gram284_checked : box12112_28_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram283_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram284_run box12112_28_gram284_left_eq box12112_28_gram284_right_eq box12112_28_gram285_checked box12112_28_gram286_checked

private def box12112_28_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram283_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b432743242314310429643b2b372b4327431643142314031431043b264514251405154bab563b263b372b4324251431054ba9265b563b263b37291727132405154ba958692867285b5637563b26381635163b3728652763265326132))).map Grid.toRows)
private def box12112_28_gram287_run0 : Option (Grid 12) := box12112_28_gram287_run0Rows.map Grid.ofRows
private theorem box12112_28_gram287_run0_eq : (box12112_28_gram283_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b432743242314310429643b2b372b4327431643142314031431043b264514251405154bab563b263b372b4324251431054ba9265b563b263b37291727132405154ba958692867285b5637563b26381635163b3728652763265326132)) = box12112_28_gram287_run0 := by decide +kernel

private def box12112_28_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram287_run0.bind (run row12112Orientation.signs 18 0x81966194917474b2b432743242314310429643b2b372b4327431643142314031431043b2))).map Grid.toRows)
private def box12112_28_gram287_run32 : Option (Grid 12) := box12112_28_gram287_run32Rows.map Grid.ofRows
private theorem box12112_28_gram287_run32_eq : (box12112_28_gram287_run0.bind (run row12112Orientation.signs 18 0x81966194917474b2b432743242314310429643b2b372b4327431643142314031431043b2)) = box12112_28_gram287_run32 := by decide +kernel

private theorem box12112_28_gram287_run : box12112_28_gram283_right.bind (run row12112Orientation.signs 50 0x81966194917474b2b432743242314310429643b2b372b4327431643142314031431043b264514251405154bab563b263b372b4324251431054ba9265b563b263b37291727132405154ba958692867285b5637563b26381635163b3728652763265326132) = box12112_28_gram287_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x81966194917474b2b432743242314310429643b2b372b4327431643142314031431043b264514251405154bab563b263b372b4324251431054ba9265b563b263b37291727132405154ba958692867285b5637563b26381635163b3728652763265326132 box12112_28_gram287_run0_eq (box12112_28_gram287_run32_eq)

def box12112_28_gram287 : Tree 12 := .close 50 0x81966194917474b2b432743242314310429643b2b372b4327431643142314031431043b264514251405154bab563b263b372b4324251431054ba9265b563b263b37291727132405154ba958692867285b5637563b26381635163b3728652763265326132
private theorem box12112_28_gram287_checked : box12112_28_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram283_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram287_run (by decide +kernel)

def box12112_28_gram283 : Tree 12 := .split 13 0x4210a8b572857283b863b563b263b37286528632753265322130 3 6 (3312937759040) box12112_28_gram284 box12112_28_gram287
private theorem box12112_28_gram283_checked : box12112_28_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram282_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram283_run box12112_28_gram283_left_eq box12112_28_gram283_right_eq box12112_28_gram284_checked box12112_28_gram287_checked

private def box12112_28_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram282_right.bind (run row12112Orientation.signs 25 0xb1a5b563b372a1526532b132a2b1a251b321512051bab1a5a1949183b563b2635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram288_run0 : Option (Grid 12) := box12112_28_gram288_run0Rows.map Grid.ofRows
private theorem box12112_28_gram288_run0_eq : (box12112_28_gram282_right.bind (run row12112Orientation.signs 25 0xb1a5b563b372a1526532b132a2b1a251b321512051bab1a5a1949183b563b2635382b37293626532b1328132513292712130)) = box12112_28_gram288_run0 := by decide +kernel

private theorem box12112_28_gram288_run : box12112_28_gram282_right.bind (run row12112Orientation.signs 25 0xb1a5b563b372a1526532b132a2b1a251b321512051bab1a5a1949183b563b2635382b37293626532b1328132513292712130) = box12112_28_gram288_run0 :=
  box12112_28_gram288_run0_eq

def box12112_28_gram288 : Tree 12 := .close 25 0xb1a5b563b372a1526532b132a2b1a251b321512051bab1a5a1949183b563b2635382b37293626532b1328132513292712130
private theorem box12112_28_gram288_checked : box12112_28_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram288_run (by decide +kernel)

def box12112_28_gram282 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b37271327285b165b263b3729172753271327285b2637532b3877283b86350828632 2 3 (34898502095956) box12112_28_gram283 box12112_28_gram288
private theorem box12112_28_gram282_checked : box12112_28_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram282_run box12112_28_gram282_left_eq box12112_28_gram282_right_eq box12112_28_gram283_checked box12112_28_gram288_checked

private def box12112_28_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram281_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b263b372b263b165728350828652))).map Grid.toRows)
private def box12112_28_gram289_run0 : Option (Grid 12) := box12112_28_gram289_run0Rows.map Grid.ofRows
private theorem box12112_28_gram289_run0_eq : (box12112_28_gram281_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b263b372b263b165728350828652)) = box12112_28_gram289_run0 := by decide +kernel

private theorem box12112_28_gram289_run : box12112_28_gram281_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b263b372b263b165728350828652) = box12112_28_gram289_run0 :=
  box12112_28_gram289_run0_eq

private def box12112_28_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram289_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram289_left : Option (Grid 12) := box12112_28_gram289_leftRows.map Grid.ofRows
private theorem box12112_28_gram289_left_eq : splitChild? row12112Orientation.signs box12112_28_gram289_run0 0 0 2 3 (34898502095956) false = box12112_28_gram289_left := by decide +kernel

private def box12112_28_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram289_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram289_right : Option (Grid 12) := box12112_28_gram289_rightRows.map Grid.ofRows
private theorem box12112_28_gram289_right_eq : splitChild? row12112Orientation.signs box12112_28_gram289_run0 0 0 2 3 (34898502095956) true = box12112_28_gram289_right := by decide +kernel

private def box12112_28_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram289_left.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4a152b832b432b13242514310a2b8a8b5b873b563b263b3724051421054ba7283b563b263816351635382b83286326532613250322130))).map Grid.toRows)
private def box12112_28_gram290_run0 : Option (Grid 12) := box12112_28_gram290_run0Rows.map Grid.ofRows
private theorem box12112_28_gram290_run0_eq : (box12112_28_gram289_left.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4a152b832b432b13242514310a2b8a8b5b873b563b263b3724051421054ba7283b563b263816351635382b83286326532613250322130)) = box12112_28_gram290_run0 := by decide +kernel

private theorem box12112_28_gram290_run : box12112_28_gram289_left.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4a152b832b432b13242514310a2b8a8b5b873b563b263b3724051421054ba7283b563b263816351635382b83286326532613250322130) = box12112_28_gram290_run0 :=
  box12112_28_gram290_run0_eq

def box12112_28_gram290 : Tree 12 := .close 30 0x51baa1b8b1a4a152b832b432b13242514310a2b8a8b5b873b563b263b3724051421054ba7283b563b263816351635382b83286326532613250322130
private theorem box12112_28_gram290_checked : box12112_28_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram290_run (by decide +kernel)

private def box12112_28_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram289_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b0329271a150a0b8a0b69286a8b572839183b563b263b063936280625062b83286326532b132813271325132b032603292712130))).map Grid.toRows)
private def box12112_28_gram291_run0 : Option (Grid 12) := box12112_28_gram291_run0Rows.map Grid.ofRows
private theorem box12112_28_gram291_run0_eq : (box12112_28_gram289_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b0329271a150a0b8a0b69286a8b572839183b563b263b063936280625062b83286326532b132813271325132b032603292712130)) = box12112_28_gram291_run0 := by decide +kernel

private def box12112_28_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram291_run0.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a194))).map Grid.toRows)
private def box12112_28_gram291_run32 : Option (Grid 12) := box12112_28_gram291_run32Rows.map Grid.ofRows
private theorem box12112_28_gram291_run32_eq : (box12112_28_gram291_run0.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a194)) = box12112_28_gram291_run32 := by decide +kernel

private theorem box12112_28_gram291_run : box12112_28_gram289_right.bind (run row12112Orientation.signs 42 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b0329271a150a0b8a0b69286a8b572839183b563b263b063936280625062b83286326532b132813271325132b032603292712130) = box12112_28_gram291_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b0329271a150a0b8a0b69286a8b572839183b563b263b063936280625062b83286326532b132813271325132b032603292712130 box12112_28_gram291_run0_eq (box12112_28_gram291_run32_eq)

def box12112_28_gram291 : Tree 12 := .close 42 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362b832b0329271a150a0b8a0b69286a8b572839183b563b263b063936280625062b83286326532b132813271325132b032603292712130
private theorem box12112_28_gram291_checked : box12112_28_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram289_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram291_run (by decide +kernel)

def box12112_28_gram289 : Tree 12 := .split 14 0xb372b263b372b263b372b263b372b263b372b263b165728350828652 2 3 (34898502095956) box12112_28_gram290 box12112_28_gram291
private theorem box12112_28_gram289_checked : box12112_28_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram289_run box12112_28_gram289_left_eq box12112_28_gram289_right_eq box12112_28_gram290_checked box12112_28_gram291_checked

def box12112_28_gram281 : Tree 12 := .split 0 0x0 2 8 (-152780222060812) box12112_28_gram282 box12112_28_gram289
private theorem box12112_28_gram281_checked : box12112_28_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram281_run box12112_28_gram281_left_eq box12112_28_gram281_right_eq box12112_28_gram282_checked box12112_28_gram289_checked

private def box12112_28_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram280_right.bind (run row12112Orientation.signs 2 0xb1656532))).map Grid.toRows)
private def box12112_28_gram292_run0 : Option (Grid 12) := box12112_28_gram292_run0Rows.map Grid.ofRows
private theorem box12112_28_gram292_run0_eq : (box12112_28_gram280_right.bind (run row12112Orientation.signs 2 0xb1656532)) = box12112_28_gram292_run0 := by decide +kernel

private theorem box12112_28_gram292_run : box12112_28_gram280_right.bind (run row12112Orientation.signs 2 0xb1656532) = box12112_28_gram292_run0 :=
  box12112_28_gram292_run0_eq

private def box12112_28_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram292_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram292_left : Option (Grid 12) := box12112_28_gram292_leftRows.map Grid.ofRows
private theorem box12112_28_gram292_left_eq : splitChild? row12112Orientation.signs box12112_28_gram292_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram292_left := by decide +kernel

private def box12112_28_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram292_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram292_right : Option (Grid 12) := box12112_28_gram292_rightRows.map Grid.ofRows
private theorem box12112_28_gram292_right_eq : splitChild? row12112Orientation.signs box12112_28_gram292_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram292_right := by decide +kernel

private def box12112_28_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram292_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372917271327285b263b37275327285b263b37275327283b2635082))).map Grid.toRows)
private def box12112_28_gram293_run0 : Option (Grid 12) := box12112_28_gram293_run0Rows.map Grid.ofRows
private theorem box12112_28_gram293_run0_eq : (box12112_28_gram292_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372917271327285b263b37275327285b263b37275327283b2635082)) = box12112_28_gram293_run0 := by decide +kernel

private theorem box12112_28_gram293_run : box12112_28_gram292_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372917271327285b263b37275327285b263b37275327283b2635082) = box12112_28_gram293_run0 :=
  box12112_28_gram293_run0_eq

private def box12112_28_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram293_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram293_left : Option (Grid 12) := box12112_28_gram293_leftRows.map Grid.ofRows
private theorem box12112_28_gram293_left_eq : splitChild? row12112Orientation.signs box12112_28_gram293_run0 0 0 2 3 (34898502095956) false = box12112_28_gram293_left := by decide +kernel

private def box12112_28_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram293_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram293_right : Option (Grid 12) := box12112_28_gram293_rightRows.map Grid.ofRows
private theorem box12112_28_gram293_right_eq : splitChild? row12112Orientation.signs box12112_28_gram293_run0 0 0 2 3 (34898502095956) true = box12112_28_gram293_right := by decide +kernel

private def box12112_28_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram293_left.bind (run row12112Orientation.signs 14 0xb372405154bab563b263b3724210b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_28_gram294_run0 : Option (Grid 12) := box12112_28_gram294_run0Rows.map Grid.ofRows
private theorem box12112_28_gram294_run0_eq : (box12112_28_gram293_left.bind (run row12112Orientation.signs 14 0xb372405154bab563b263b3724210b2635163b3726532613251322130)) = box12112_28_gram294_run0 := by decide +kernel

private theorem box12112_28_gram294_run : box12112_28_gram293_left.bind (run row12112Orientation.signs 14 0xb372405154bab563b263b3724210b2635163b3726532613251322130) = box12112_28_gram294_run0 :=
  box12112_28_gram294_run0_eq

private def box12112_28_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram294_run0 0 0 3 6 (15074752960754) false).map Grid.toRows)
private def box12112_28_gram294_left : Option (Grid 12) := box12112_28_gram294_leftRows.map Grid.ofRows
private theorem box12112_28_gram294_left_eq : splitChild? row12112Orientation.signs box12112_28_gram294_run0 0 0 3 6 (15074752960754) false = box12112_28_gram294_left := by decide +kernel

private def box12112_28_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram294_run0 0 0 3 6 (15074752960754) true).map Grid.toRows)
private def box12112_28_gram294_right : Option (Grid 12) := box12112_28_gram294_rightRows.map Grid.ofRows
private theorem box12112_28_gram294_right_eq : splitChild? row12112Orientation.signs box12112_28_gram294_run0 0 0 3 6 (15074752960754) true = box12112_28_gram294_right := by decide +kernel

private def box12112_28_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram294_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261324310))).map Grid.toRows)
private def box12112_28_gram295_run0 : Option (Grid 12) := box12112_28_gram295_run0Rows.map Grid.ofRows
private theorem box12112_28_gram295_run0_eq : (box12112_28_gram294_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261324310)) = box12112_28_gram295_run0 := by decide +kernel

private def box12112_28_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram295_run0.bind (run row12112Orientation.signs 3 0x541054ba51ba))).map Grid.toRows)
private def box12112_28_gram295_run32 : Option (Grid 12) := box12112_28_gram295_run32Rows.map Grid.ofRows
private theorem box12112_28_gram295_run32_eq : (box12112_28_gram295_run0.bind (run row12112Orientation.signs 3 0x541054ba51ba)) = box12112_28_gram295_run32 := by decide +kernel

private theorem box12112_28_gram295_run : box12112_28_gram294_left.bind (run row12112Orientation.signs 35 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261324310) = box12112_28_gram295_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261324310 box12112_28_gram295_run0_eq (box12112_28_gram295_run32_eq)

def box12112_28_gram295 : Tree 12 := .close 35 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab263b372b4324251405154ba7285b5637563b263516350627632653261324310
private theorem box12112_28_gram295_checked : box12112_28_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram294_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram295_run (by decide +kernel)

private def box12112_28_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram294_right.bind (run row12112Orientation.signs 24 0x51bab1a4a154b563b432b132431054bab372b43242514051431054bab4324251405154bab563b2635163653261324310))).map Grid.toRows)
private def box12112_28_gram296_run0 : Option (Grid 12) := box12112_28_gram296_run0Rows.map Grid.ofRows
private theorem box12112_28_gram296_run0_eq : (box12112_28_gram294_right.bind (run row12112Orientation.signs 24 0x51bab1a4a154b563b432b132431054bab372b43242514051431054bab4324251405154bab563b2635163653261324310)) = box12112_28_gram296_run0 := by decide +kernel

private theorem box12112_28_gram296_run : box12112_28_gram294_right.bind (run row12112Orientation.signs 24 0x51bab1a4a154b563b432b132431054bab372b43242514051431054bab4324251405154bab563b2635163653261324310) = box12112_28_gram296_run0 :=
  box12112_28_gram296_run0_eq

def box12112_28_gram296 : Tree 12 := .close 24 0x51bab1a4a154b563b432b132431054bab372b43242514051431054bab4324251405154bab563b2635163653261324310
private theorem box12112_28_gram296_checked : box12112_28_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram294_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram296_run (by decide +kernel)

def box12112_28_gram294 : Tree 12 := .split 14 0xb372405154bab563b263b3724210b2635163b3726532613251322130 3 6 (15074752960754) box12112_28_gram295 box12112_28_gram296
private theorem box12112_28_gram294_checked : box12112_28_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram293_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram294_run box12112_28_gram294_left_eq box12112_28_gram294_right_eq box12112_28_gram295_checked box12112_28_gram296_checked

private def box12112_28_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram293_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130))).map Grid.toRows)
private def box12112_28_gram297_run0 : Option (Grid 12) := box12112_28_gram297_run0Rows.map Grid.ofRows
private theorem box12112_28_gram297_run0_eq : (box12112_28_gram293_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130)) = box12112_28_gram297_run0 := by decide +kernel

private theorem box12112_28_gram297_run : box12112_28_gram293_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130) = box12112_28_gram297_run0 :=
  box12112_28_gram297_run0_eq

def box12112_28_gram297 : Tree 12 := .close 32 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b37293625062b832a6326532b132813251328032603292712130
private theorem box12112_28_gram297_checked : box12112_28_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram293_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram297_run (by decide +kernel)

def box12112_28_gram293 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372917271327285b263b37275327285b263b37275327283b2635082 2 3 (34898502095956) box12112_28_gram294 box12112_28_gram297
private theorem box12112_28_gram293_checked : box12112_28_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram292_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram293_run box12112_28_gram293_left_eq box12112_28_gram293_right_eq box12112_28_gram294_checked box12112_28_gram297_checked

private def box12112_28_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram292_right.bind (run row12112Orientation.signs 13 0xb372a3b6a285b263b372b263b372b263b3727283b26350828652))).map Grid.toRows)
private def box12112_28_gram298_run0 : Option (Grid 12) := box12112_28_gram298_run0Rows.map Grid.ofRows
private theorem box12112_28_gram298_run0_eq : (box12112_28_gram292_right.bind (run row12112Orientation.signs 13 0xb372a3b6a285b263b372b263b372b263b3727283b26350828652)) = box12112_28_gram298_run0 := by decide +kernel

private theorem box12112_28_gram298_run : box12112_28_gram292_right.bind (run row12112Orientation.signs 13 0xb372a3b6a285b263b372b263b372b263b3727283b26350828652) = box12112_28_gram298_run0 :=
  box12112_28_gram298_run0_eq

private def box12112_28_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram298_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram298_left : Option (Grid 12) := box12112_28_gram298_leftRows.map Grid.ofRows
private theorem box12112_28_gram298_left_eq : splitChild? row12112Orientation.signs box12112_28_gram298_run0 0 0 2 3 (34898502095956) false = box12112_28_gram298_left := by decide +kernel

private def box12112_28_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram298_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram298_right : Option (Grid 12) := box12112_28_gram298_rightRows.map Grid.ofRows
private theorem box12112_28_gram298_right_eq : splitChild? row12112Orientation.signs box12112_28_gram298_run0 0 0 2 3 (34898502095956) true = box12112_28_gram298_right := by decide +kernel

private def box12112_28_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram298_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a186a8b5b863b563a653a25343b2b372b8326532813242514051421054baa3b57283b563b263816351635382b37286326532613250322130))).map Grid.toRows)
private def box12112_28_gram299_run0 : Option (Grid 12) := box12112_28_gram299_run0Rows.map Grid.ofRows
private theorem box12112_28_gram299_run0_eq : (box12112_28_gram298_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a186a8b5b863b563a653a25343b2b372b8326532813242514051421054baa3b57283b563b263816351635382b37286326532613250322130)) = box12112_28_gram299_run0 := by decide +kernel

private def box12112_28_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram299_run0.bind (run row12112Orientation.signs 2 0xb1a4b432))).map Grid.toRows)
private def box12112_28_gram299_run32 : Option (Grid 12) := box12112_28_gram299_run32Rows.map Grid.ofRows
private theorem box12112_28_gram299_run32_eq : (box12112_28_gram299_run0.bind (run row12112Orientation.signs 2 0xb1a4b432)) = box12112_28_gram299_run32 := by decide +kernel

private theorem box12112_28_gram299_run : box12112_28_gram298_left.bind (run row12112Orientation.signs 34 0xb1a4b432b132a132a3414310a186a8b5b863b563a653a25343b2b372b8326532813242514051421054baa3b57283b563b263816351635382b37286326532613250322130) = box12112_28_gram299_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4b432b132a132a3414310a186a8b5b863b563a653a25343b2b372b8326532813242514051421054baa3b57283b563b263816351635382b37286326532613250322130 box12112_28_gram299_run0_eq (box12112_28_gram299_run32_eq)

def box12112_28_gram299 : Tree 12 := .close 34 0xb1a4b432b132a132a3414310a186a8b5b863b563a653a25343b2b372b8326532813242514051421054baa3b57283b563b263816351635382b37286326532613250322130
private theorem box12112_28_gram299_checked : box12112_28_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram299_run (by decide +kernel)

private def box12112_28_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram298_right.bind (run row12112Orientation.signs 32 0xb0a2b032a2b1a251a051a15051baa0b8b1a5a1949183b563b263b3729362b0329271a150a0b8a0b6a8b57283b563b263b063917280625062b832a63286326532b13281327132513260322130))).map Grid.toRows)
private def box12112_28_gram300_run0 : Option (Grid 12) := box12112_28_gram300_run0Rows.map Grid.ofRows
private theorem box12112_28_gram300_run0_eq : (box12112_28_gram298_right.bind (run row12112Orientation.signs 32 0xb0a2b032a2b1a251a051a15051baa0b8b1a5a1949183b563b263b3729362b0329271a150a0b8a0b6a8b57283b563b263b063917280625062b832a63286326532b13281327132513260322130)) = box12112_28_gram300_run0 := by decide +kernel

private def box12112_28_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram300_run0.bind (run row12112Orientation.signs 6 0xb0a2b032a2b1a251a051a150))).map Grid.toRows)
private def box12112_28_gram300_run32 : Option (Grid 12) := box12112_28_gram300_run32Rows.map Grid.ofRows
private theorem box12112_28_gram300_run32_eq : (box12112_28_gram300_run0.bind (run row12112Orientation.signs 6 0xb0a2b032a2b1a251a051a150)) = box12112_28_gram300_run32 := by decide +kernel

private theorem box12112_28_gram300_run : box12112_28_gram298_right.bind (run row12112Orientation.signs 38 0xb0a2b032a2b1a251a051a15051baa0b8b1a5a1949183b563b263b3729362b0329271a150a0b8a0b6a8b57283b563b263b063917280625062b832a63286326532b13281327132513260322130) = box12112_28_gram300_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb0a2b032a2b1a251a051a15051baa0b8b1a5a1949183b563b263b3729362b0329271a150a0b8a0b6a8b57283b563b263b063917280625062b832a63286326532b13281327132513260322130 box12112_28_gram300_run0_eq (box12112_28_gram300_run32_eq)

def box12112_28_gram300 : Tree 12 := .close 38 0xb0a2b032a2b1a251a051a15051baa0b8b1a5a1949183b563b263b3729362b0329271a150a0b8a0b6a8b57283b563b263b063917280625062b832a63286326532b13281327132513260322130
private theorem box12112_28_gram300_checked : box12112_28_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram300_run (by decide +kernel)

def box12112_28_gram298 : Tree 12 := .split 13 0xb372a3b6a285b263b372b263b372b263b3727283b26350828652 2 3 (34898502095956) box12112_28_gram299 box12112_28_gram300
private theorem box12112_28_gram298_checked : box12112_28_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram298_run box12112_28_gram298_left_eq box12112_28_gram298_right_eq box12112_28_gram299_checked box12112_28_gram300_checked

def box12112_28_gram292 : Tree 12 := .split 2 0xb1656532 2 8 (-152780222060812) box12112_28_gram293 box12112_28_gram298
private theorem box12112_28_gram292_checked : box12112_28_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram292_run box12112_28_gram292_left_eq box12112_28_gram292_right_eq box12112_28_gram293_checked box12112_28_gram298_checked

def box12112_28_gram280 : Tree 12 := .split 7 0x7285753272857563763272836532 3 6 (9193845359897) box12112_28_gram281 box12112_28_gram292
private theorem box12112_28_gram280_checked : box12112_28_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram280_run box12112_28_gram280_left_eq box12112_28_gram280_right_eq box12112_28_gram281_checked box12112_28_gram292_checked

private def box12112_28_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram279_right.bind (run row12112Orientation.signs 11 0x9271728575327285752172837263b162613251322130))).map Grid.toRows)
private def box12112_28_gram301_run0 : Option (Grid 12) := box12112_28_gram301_run0Rows.map Grid.ofRows
private theorem box12112_28_gram301_run0_eq : (box12112_28_gram279_right.bind (run row12112Orientation.signs 11 0x9271728575327285752172837263b162613251322130)) = box12112_28_gram301_run0 := by decide +kernel

private theorem box12112_28_gram301_run : box12112_28_gram279_right.bind (run row12112Orientation.signs 11 0x9271728575327285752172837263b162613251322130) = box12112_28_gram301_run0 :=
  box12112_28_gram301_run0_eq

private def box12112_28_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram301_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram301_left : Option (Grid 12) := box12112_28_gram301_leftRows.map Grid.ofRows
private theorem box12112_28_gram301_left_eq : splitChild? row12112Orientation.signs box12112_28_gram301_run0 0 0 3 6 (9193845359897) false = box12112_28_gram301_left := by decide +kernel

private def box12112_28_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram301_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram301_right : Option (Grid 12) := box12112_28_gram301_rightRows.map Grid.ofRows
private theorem box12112_28_gram301_right_eq : splitChild? row12112Orientation.signs box12112_28_gram301_run0 0 0 3 6 (9193845359897) true = box12112_28_gram301_right := by decide +kernel

private def box12112_28_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram301_left.bind (run row12112Orientation.signs 3 0x867393628632))).map Grid.toRows)
private def box12112_28_gram302_run0 : Option (Grid 12) := box12112_28_gram302_run0Rows.map Grid.ofRows
private theorem box12112_28_gram302_run0_eq : (box12112_28_gram301_left.bind (run row12112Orientation.signs 3 0x867393628632)) = box12112_28_gram302_run0 := by decide +kernel

private theorem box12112_28_gram302_run : box12112_28_gram301_left.bind (run row12112Orientation.signs 3 0x867393628632) = box12112_28_gram302_run0 :=
  box12112_28_gram302_run0_eq

private def box12112_28_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram302_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram302_left : Option (Grid 12) := box12112_28_gram302_leftRows.map Grid.ofRows
private theorem box12112_28_gram302_left_eq : splitChild? row12112Orientation.signs box12112_28_gram302_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram302_left := by decide +kernel

private def box12112_28_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram302_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram302_right : Option (Grid 12) := box12112_28_gram302_rightRows.map Grid.ofRows
private theorem box12112_28_gram302_right_eq : splitChild? row12112Orientation.signs box12112_28_gram302_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram302_right := by decide +kernel

private def box12112_28_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram302_left.bind (run row12112Orientation.signs 20 0x61946132649164812130329861988196918393626132849192719286728391837183815286328132))).map Grid.toRows)
private def box12112_28_gram303_run0 : Option (Grid 12) := box12112_28_gram303_run0Rows.map Grid.ofRows
private theorem box12112_28_gram303_run0_eq : (box12112_28_gram302_left.bind (run row12112Orientation.signs 20 0x61946132649164812130329861988196918393626132849192719286728391837183815286328132)) = box12112_28_gram303_run0 := by decide +kernel

private theorem box12112_28_gram303_run : box12112_28_gram302_left.bind (run row12112Orientation.signs 20 0x61946132649164812130329861988196918393626132849192719286728391837183815286328132) = box12112_28_gram303_run0 :=
  box12112_28_gram303_run0_eq

def box12112_28_gram303 : Tree 12 := .close 20 0x61946132649164812130329861988196918393626132849192719286728391837183815286328132
private theorem box12112_28_gram303_checked : box12112_28_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram303_run (by decide +kernel)

private def box12112_28_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram302_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863))).map Grid.toRows)
private def box12112_28_gram304_run0 : Option (Grid 12) := box12112_28_gram304_run0Rows.map Grid.ofRows
private theorem box12112_28_gram304_run0_eq : (box12112_28_gram302_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863)) = box12112_28_gram304_run0 := by decide +kernel

private theorem box12112_28_gram304_run : box12112_28_gram302_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863) = box12112_28_gram304_run0 :=
  box12112_28_gram304_run0_eq

private def box12112_28_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram304_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram304_left : Option (Grid 12) := box12112_28_gram304_leftRows.map Grid.ofRows
private theorem box12112_28_gram304_left_eq : splitChild? row12112Orientation.signs box12112_28_gram304_run0 0 0 2 3 (47138781770448) false = box12112_28_gram304_left := by decide +kernel

private def box12112_28_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram304_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram304_right : Option (Grid 12) := box12112_28_gram304_rightRows.map Grid.ofRows
private theorem box12112_28_gram304_right_eq : splitChild? row12112Orientation.signs box12112_28_gram304_run0 0 0 2 3 (47138781770448) true = box12112_28_gram304_right := by decide +kernel

private def box12112_28_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram304_left.bind (run row12112Orientation.signs 19 0xb1a5b563b372b132532151bab1a5a1949183b563b263b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram305_run0 : Option (Grid 12) := box12112_28_gram305_run0Rows.map Grid.ofRows
private theorem box12112_28_gram305_run0_eq : (box12112_28_gram304_left.bind (run row12112Orientation.signs 19 0xb1a5b563b372b132532151bab1a5a1949183b563b263b37293626532b1328132513292712130)) = box12112_28_gram305_run0 := by decide +kernel

private theorem box12112_28_gram305_run : box12112_28_gram304_left.bind (run row12112Orientation.signs 19 0xb1a5b563b372b132532151bab1a5a1949183b563b263b37293626532b1328132513292712130) = box12112_28_gram305_run0 :=
  box12112_28_gram305_run0_eq

def box12112_28_gram305 : Tree 12 := .close 19 0xb1a5b563b372b132532151bab1a5a1949183b563b263b37293626532b1328132513292712130
private theorem box12112_28_gram305_checked : box12112_28_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram305_run (by decide +kernel)

private def box12112_28_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram304_right.bind (run row12112Orientation.signs 24 0x51bab1a5b5635182b372a152a2b172818196b1a5a19491838673b563b2638152863276326532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram306_run0 : Option (Grid 12) := box12112_28_gram306_run0Rows.map Grid.ofRows
private theorem box12112_28_gram306_run0_eq : (box12112_28_gram304_right.bind (run row12112Orientation.signs 24 0x51bab1a5b5635182b372a152a2b172818196b1a5a19491838673b563b2638152863276326532b1328132613251322130)) = box12112_28_gram306_run0 := by decide +kernel

private theorem box12112_28_gram306_run : box12112_28_gram304_right.bind (run row12112Orientation.signs 24 0x51bab1a5b5635182b372a152a2b172818196b1a5a19491838673b563b2638152863276326532b1328132613251322130) = box12112_28_gram306_run0 :=
  box12112_28_gram306_run0_eq

def box12112_28_gram306 : Tree 12 := .close 24 0x51bab1a5b5635182b372a152a2b172818196b1a5a19491838673b563b2638152863276326532b1328132613251322130
private theorem box12112_28_gram306_checked : box12112_28_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram306_run (by decide +kernel)

def box12112_28_gram304 : Tree 12 := .split 19 0xb372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863 2 3 (47138781770448) box12112_28_gram305 box12112_28_gram306
private theorem box12112_28_gram304_checked : box12112_28_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram304_run box12112_28_gram304_left_eq box12112_28_gram304_right_eq box12112_28_gram305_checked box12112_28_gram306_checked

def box12112_28_gram302 : Tree 12 := .split 3 0x867393628632 2 8 (-152780222060812) box12112_28_gram303 box12112_28_gram304
private theorem box12112_28_gram302_checked : box12112_28_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram301_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram302_run box12112_28_gram302_left_eq box12112_28_gram302_right_eq box12112_28_gram303_checked box12112_28_gram304_checked

private def box12112_28_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram301_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326132))).map Grid.toRows)
private def box12112_28_gram307_run0 : Option (Grid 12) := box12112_28_gram307_run0Rows.map Grid.ofRows
private theorem box12112_28_gram307_run0_eq : (box12112_28_gram301_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326132)) = box12112_28_gram307_run0 := by decide +kernel

private theorem box12112_28_gram307_run : box12112_28_gram301_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326132) = box12112_28_gram307_run0 :=
  box12112_28_gram307_run0_eq

private def box12112_28_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram307_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram307_left : Option (Grid 12) := box12112_28_gram307_leftRows.map Grid.ofRows
private theorem box12112_28_gram307_left_eq : splitChild? row12112Orientation.signs box12112_28_gram307_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram307_left := by decide +kernel

private def box12112_28_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram307_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram307_right : Option (Grid 12) := box12112_28_gram307_rightRows.map Grid.ofRows
private theorem box12112_28_gram307_right_eq : splitChild? row12112Orientation.signs box12112_28_gram307_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram307_right := by decide +kernel

private def box12112_28_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram307_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285a1947183b5637563b2635382b372a1726532b132813271325132a9412130329881969286728591838673b263b372a17293627632753271329271a7219286a2857285a1947583728391837183b2635382b372815286328132))).map Grid.toRows)
private def box12112_28_gram308_run0 : Option (Grid 12) := box12112_28_gram308_run0Rows.map Grid.ofRows
private theorem box12112_28_gram308_run0_eq : (box12112_28_gram307_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285a1947183b5637563b2635382b372a1726532b132813271325132a9412130329881969286728591838673b263b372a17293627632753271329271a7219286a2857285a1947583728391837183b2635382b372815286328132)) = box12112_28_gram308_run0 := by decide +kernel

private def box12112_28_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram308_run0.bind (run row12112Orientation.signs 15 0x21b7b1a57285a1947183b5637563b2635382b372a1726532b13281327132))).map Grid.toRows)
private def box12112_28_gram308_run32 : Option (Grid 12) := box12112_28_gram308_run32Rows.map Grid.ofRows
private theorem box12112_28_gram308_run32_eq : (box12112_28_gram308_run0.bind (run row12112Orientation.signs 15 0x21b7b1a57285a1947183b5637563b2635382b372a1726532b13281327132)) = box12112_28_gram308_run32 := by decide +kernel

private theorem box12112_28_gram308_run : box12112_28_gram307_left.bind (run row12112Orientation.signs 47 0x21b7b1a57285a1947183b5637563b2635382b372a1726532b132813271325132a9412130329881969286728591838673b263b372a17293627632753271329271a7219286a2857285a1947583728391837183b2635382b372815286328132) = box12112_28_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x21b7b1a57285a1947183b5637563b2635382b372a1726532b132813271325132a9412130329881969286728591838673b263b372a17293627632753271329271a7219286a2857285a1947583728391837183b2635382b372815286328132 box12112_28_gram308_run0_eq (box12112_28_gram308_run32_eq)

def box12112_28_gram308 : Tree 12 := .close 47 0x21b7b1a57285a1947183b5637563b2635382b372a1726532b132813271325132a9412130329881969286728591838673b263b372a17293627632753271329271a7219286a2857285a1947583728391837183b2635382b372815286328132
private theorem box12112_28_gram308_checked : box12112_28_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram308_run (by decide +kernel)

private def box12112_28_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram307_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b37272855082))).map Grid.toRows)
private def box12112_28_gram309_run0 : Option (Grid 12) := box12112_28_gram309_run0Rows.map Grid.ofRows
private theorem box12112_28_gram309_run0_eq : (box12112_28_gram307_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b37272855082)) = box12112_28_gram309_run0 := by decide +kernel

private theorem box12112_28_gram309_run : box12112_28_gram307_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b37272855082) = box12112_28_gram309_run0 :=
  box12112_28_gram309_run0_eq

private def box12112_28_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram309_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram309_left : Option (Grid 12) := box12112_28_gram309_leftRows.map Grid.ofRows
private theorem box12112_28_gram309_left_eq : splitChild? row12112Orientation.signs box12112_28_gram309_run0 0 0 2 3 (47138781770448) false = box12112_28_gram309_left := by decide +kernel

private def box12112_28_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram309_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram309_right : Option (Grid 12) := box12112_28_gram309_rightRows.map Grid.ofRows
private theorem box12112_28_gram309_right_eq : splitChild? row12112Orientation.signs box12112_28_gram309_run0 0 0 2 3 (47138781770448) true = box12112_28_gram309_right := by decide +kernel

private def box12112_28_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram309_left.bind (run row12112Orientation.signs 20 0xa0525032a2b1a0515321502151bab1a5a1949183b563b263b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram310_run0 : Option (Grid 12) := box12112_28_gram310_run0Rows.map Grid.ofRows
private theorem box12112_28_gram310_run0_eq : (box12112_28_gram309_left.bind (run row12112Orientation.signs 20 0xa0525032a2b1a0515321502151bab1a5a1949183b563b263b37293626532b1328132513292712130)) = box12112_28_gram310_run0 := by decide +kernel

private theorem box12112_28_gram310_run : box12112_28_gram309_left.bind (run row12112Orientation.signs 20 0xa0525032a2b1a0515321502151bab1a5a1949183b563b263b37293626532b1328132513292712130) = box12112_28_gram310_run0 :=
  box12112_28_gram310_run0_eq

def box12112_28_gram310 : Tree 12 := .close 20 0xa0525032a2b1a0515321502151bab1a5a1949183b563b263b37293626532b1328132513292712130
private theorem box12112_28_gram310_checked : box12112_28_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram310_run (by decide +kernel)

private def box12112_28_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram309_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b5635382b3726532b132813251322130))).map Grid.toRows)
private def box12112_28_gram311_run0 : Option (Grid 12) := box12112_28_gram311_run0Rows.map Grid.ofRows
private theorem box12112_28_gram311_run0_eq : (box12112_28_gram309_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b5635382b3726532b132813251322130)) = box12112_28_gram311_run0 := by decide +kernel

private theorem box12112_28_gram311_run : box12112_28_gram309_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b5635382b3726532b132813251322130) = box12112_28_gram311_run0 :=
  box12112_28_gram311_run0_eq

def box12112_28_gram311 : Tree 12 := .close 13 0x805151bab1a5a1949183b5635382b3726532b132813251322130
private theorem box12112_28_gram311_checked : box12112_28_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram311_run (by decide +kernel)

def box12112_28_gram309 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b37272855082 2 3 (47138781770448) box12112_28_gram310 box12112_28_gram311
private theorem box12112_28_gram309_checked : box12112_28_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram309_run box12112_28_gram309_left_eq box12112_28_gram309_right_eq box12112_28_gram310_checked box12112_28_gram311_checked

def box12112_28_gram307 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326132 2 8 (-152780222060812) box12112_28_gram308 box12112_28_gram309
private theorem box12112_28_gram307_checked : box12112_28_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram301_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram307_run box12112_28_gram307_left_eq box12112_28_gram307_right_eq box12112_28_gram308_checked box12112_28_gram309_checked

def box12112_28_gram301 : Tree 12 := .split 11 0x9271728575327285752172837263b162613251322130 3 6 (9193845359897) box12112_28_gram302 box12112_28_gram307
private theorem box12112_28_gram301_checked : box12112_28_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram301_run box12112_28_gram301_left_eq box12112_28_gram301_right_eq box12112_28_gram302_checked box12112_28_gram307_checked

def box12112_28_gram279 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram280 box12112_28_gram301
theorem box12112_28_gram279_checked : box12112_28_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram279_run box12112_28_gram279_left_eq box12112_28_gram279_right_eq box12112_28_gram280_checked box12112_28_gram301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
