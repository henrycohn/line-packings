module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_27_gram279_run : box12112_27_gram278_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram278_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram278_left

private def box12112_27_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram278_left 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram279_left : Option (Grid 12) := box12112_27_gram279_leftRows.map Grid.ofRows
private theorem box12112_27_gram279_left_eq : splitChild? row12112Orientation.signs box12112_27_gram278_left 0 0 2 3 (40611498548930) false = box12112_27_gram279_left := by decide +kernel

private def box12112_27_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram278_left 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram279_right : Option (Grid 12) := box12112_27_gram279_rightRows.map Grid.ofRows
private theorem box12112_27_gram279_right_eq : splitChild? row12112Orientation.signs box12112_27_gram278_left 0 0 2 3 (40611498548930) true = box12112_27_gram279_right := by decide +kernel

private def box12112_27_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram279_left.bind (run row12112Orientation.signs 7 0x7285753272857563763272836532))).map Grid.toRows)
private def box12112_27_gram280_run0 : Option (Grid 12) := box12112_27_gram280_run0Rows.map Grid.ofRows
private theorem box12112_27_gram280_run0_eq : (box12112_27_gram279_left.bind (run row12112Orientation.signs 7 0x7285753272857563763272836532)) = box12112_27_gram280_run0 := by decide +kernel

private theorem box12112_27_gram280_run : box12112_27_gram279_left.bind (run row12112Orientation.signs 7 0x7285753272857563763272836532) = box12112_27_gram280_run0 :=
  box12112_27_gram280_run0_eq

private def box12112_27_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram280_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram280_left : Option (Grid 12) := box12112_27_gram280_leftRows.map Grid.ofRows
private theorem box12112_27_gram280_left_eq : splitChild? row12112Orientation.signs box12112_27_gram280_run0 0 0 3 6 (8754010218727) false = box12112_27_gram280_left := by decide +kernel

private def box12112_27_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram280_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram280_right : Option (Grid 12) := box12112_27_gram280_rightRows.map Grid.ofRows
private theorem box12112_27_gram280_right_eq : splitChild? row12112Orientation.signs box12112_27_gram280_run0 0 0 3 6 (8754010218727) true = box12112_27_gram280_right := by decide +kernel

private theorem box12112_27_gram281_run : box12112_27_gram280_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram280_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram280_left

private def box12112_27_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram280_left 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram281_left : Option (Grid 12) := box12112_27_gram281_leftRows.map Grid.ofRows
private theorem box12112_27_gram281_left_eq : splitChild? row12112Orientation.signs box12112_27_gram280_left 0 0 2 8 (-152481891742646) false = box12112_27_gram281_left := by decide +kernel

private def box12112_27_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram280_left 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram281_right : Option (Grid 12) := box12112_27_gram281_rightRows.map Grid.ofRows
private theorem box12112_27_gram281_right_eq : splitChild? row12112Orientation.signs box12112_27_gram280_left 0 0 2 8 (-152481891742646) true = box12112_27_gram281_right := by decide +kernel

private def box12112_27_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram281_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b26371327285b1657532b3877283b86350828632))).map Grid.toRows)
private def box12112_27_gram282_run0 : Option (Grid 12) := box12112_27_gram282_run0Rows.map Grid.ofRows
private theorem box12112_27_gram282_run0_eq : (box12112_27_gram281_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b26371327285b1657532b3877283b86350828632)) = box12112_27_gram282_run0 := by decide +kernel

private theorem box12112_27_gram282_run : box12112_27_gram281_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b26371327285b1657532b3877283b86350828632) = box12112_27_gram282_run0 :=
  box12112_27_gram282_run0_eq

private def box12112_27_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram282_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram282_left : Option (Grid 12) := box12112_27_gram282_leftRows.map Grid.ofRows
private theorem box12112_27_gram282_left_eq : splitChild? row12112Orientation.signs box12112_27_gram282_run0 0 0 2 3 (34420791643567) false = box12112_27_gram282_left := by decide +kernel

private def box12112_27_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram282_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram282_right : Option (Grid 12) := box12112_27_gram282_rightRows.map Grid.ofRows
private theorem box12112_27_gram282_right_eq : splitChild? row12112Orientation.signs box12112_27_gram282_run0 0 0 2 3 (34420791643567) true = box12112_27_gram282_right := by decide +kernel

private def box12112_27_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram282_left.bind (run row12112Orientation.signs 17 0xb3727285b263b3727532b263b372421072857283b263b37286528632753265322130))).map Grid.toRows)
private def box12112_27_gram283_run0 : Option (Grid 12) := box12112_27_gram283_run0Rows.map Grid.ofRows
private theorem box12112_27_gram283_run0_eq : (box12112_27_gram282_left.bind (run row12112Orientation.signs 17 0xb3727285b263b3727532b263b372421072857283b263b37286528632753265322130)) = box12112_27_gram283_run0 := by decide +kernel

private theorem box12112_27_gram283_run : box12112_27_gram282_left.bind (run row12112Orientation.signs 17 0xb3727285b263b3727532b263b372421072857283b263b37286528632753265322130) = box12112_27_gram283_run0 :=
  box12112_27_gram283_run0_eq

private def box12112_27_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram283_run0 0 0 3 6 (2865599171173) false).map Grid.toRows)
private def box12112_27_gram283_left : Option (Grid 12) := box12112_27_gram283_leftRows.map Grid.ofRows
private theorem box12112_27_gram283_left_eq : splitChild? row12112Orientation.signs box12112_27_gram283_run0 0 0 3 6 (2865599171173) false = box12112_27_gram283_left := by decide +kernel

private def box12112_27_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram283_run0 0 0 3 6 (2865599171173) true).map Grid.toRows)
private def box12112_27_gram283_right : Option (Grid 12) := box12112_27_gram283_rightRows.map Grid.ofRows
private theorem box12112_27_gram283_right_eq : splitChild? row12112Orientation.signs box12112_27_gram283_run0 0 0 3 6 (2865599171173) true = box12112_27_gram283_right := by decide +kernel

private def box12112_27_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram283_left.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743164314231431043b2b43242314031431043b24251405154bab5639172b43271324310b3724251405154ba92867285b5637563b2638163516350628632763265326132))).map Grid.toRows)
private def box12112_27_gram284_run0 : Option (Grid 12) := box12112_27_gram284_run0Rows.map Grid.ofRows
private theorem box12112_27_gram284_run0_eq : (box12112_27_gram283_left.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743164314231431043b2b43242314031431043b24251405154bab5639172b43271324310b3724251405154ba92867285b5637563b2638163516350628632763265326132)) = box12112_27_gram284_run0 := by decide +kernel

private def box12112_27_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram284_run0.bind (run row12112Orientation.signs 8 0x81966194917474b2b432743274316431))).map Grid.toRows)
private def box12112_27_gram284_run32 : Option (Grid 12) := box12112_27_gram284_run32Rows.map Grid.ofRows
private theorem box12112_27_gram284_run32_eq : (box12112_27_gram284_run0.bind (run row12112Orientation.signs 8 0x81966194917474b2b432743274316431)) = box12112_27_gram284_run32 := by decide +kernel

private theorem box12112_27_gram284_run : box12112_27_gram283_left.bind (run row12112Orientation.signs 40 0x81966194917474b2b4327432743164314231431043b2b43242314031431043b24251405154bab5639172b43271324310b3724251405154ba92867285b5637563b2638163516350628632763265326132) = box12112_27_gram284_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x81966194917474b2b4327432743164314231431043b2b43242314031431043b24251405154bab5639172b43271324310b3724251405154ba92867285b5637563b2638163516350628632763265326132 box12112_27_gram284_run0_eq (box12112_27_gram284_run32_eq)

def box12112_27_gram284 : Tree 12 := .close 40 0x81966194917474b2b4327432743164314231431043b2b43242314031431043b24251405154bab5639172b43271324310b3724251405154ba92867285b5637563b2638163516350628632763265326132
private theorem box12112_27_gram284_checked : box12112_27_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram284_run (by decide +kernel)

private def box12112_27_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram283_right.bind (run row12112Orientation.signs 32 0x6198819661949174645374b2b43274324231431074b243b2b372b43242514051431054bab563b263b372b43242514051431054bab263b3729172b43271324251405154ba92867285b5637563b2638163516350628652763265326132))).map Grid.toRows)
private def box12112_27_gram285_run0 : Option (Grid 12) := box12112_27_gram285_run0Rows.map Grid.ofRows
private theorem box12112_27_gram285_run0_eq : (box12112_27_gram283_right.bind (run row12112Orientation.signs 32 0x6198819661949174645374b2b43274324231431074b243b2b372b43242514051431054bab563b263b372b43242514051431054bab263b3729172b43271324251405154ba92867285b5637563b2638163516350628652763265326132)) = box12112_27_gram285_run0 := by decide +kernel

private def box12112_27_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram285_run0.bind (run row12112Orientation.signs 14 0x6198819661949174645374b2b43274324231431074b243b2b372b432))).map Grid.toRows)
private def box12112_27_gram285_run32 : Option (Grid 12) := box12112_27_gram285_run32Rows.map Grid.ofRows
private theorem box12112_27_gram285_run32_eq : (box12112_27_gram285_run0.bind (run row12112Orientation.signs 14 0x6198819661949174645374b2b43274324231431074b243b2b372b432)) = box12112_27_gram285_run32 := by decide +kernel

private theorem box12112_27_gram285_run : box12112_27_gram283_right.bind (run row12112Orientation.signs 46 0x6198819661949174645374b2b43274324231431074b243b2b372b43242514051431054bab563b263b372b43242514051431054bab263b3729172b43271324251405154ba92867285b5637563b2638163516350628652763265326132) = box12112_27_gram285_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x6198819661949174645374b2b43274324231431074b243b2b372b43242514051431054bab563b263b372b43242514051431054bab263b3729172b43271324251405154ba92867285b5637563b2638163516350628652763265326132 box12112_27_gram285_run0_eq (box12112_27_gram285_run32_eq)

def box12112_27_gram285 : Tree 12 := .close 46 0x6198819661949174645374b2b43274324231431074b243b2b372b43242514051431054bab563b263b372b43242514051431054bab263b3729172b43271324251405154ba92867285b5637563b2638163516350628652763265326132
private theorem box12112_27_gram285_checked : box12112_27_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram283_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram285_run (by decide +kernel)

def box12112_27_gram283 : Tree 12 := .split 17 0xb3727285b263b3727532b263b372421072857283b263b37286528632753265322130 3 6 (2865599171173) box12112_27_gram284 box12112_27_gram285
private theorem box12112_27_gram283_checked : box12112_27_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram282_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram283_run box12112_27_gram283_left_eq box12112_27_gram283_right_eq box12112_27_gram284_checked box12112_27_gram285_checked

private def box12112_27_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram282_right.bind (run row12112Orientation.signs 17 0xb1a5b132512051bab1a5a1949183b563b263b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram286_run0 : Option (Grid 12) := box12112_27_gram286_run0Rows.map Grid.ofRows
private theorem box12112_27_gram286_run0_eq : (box12112_27_gram282_right.bind (run row12112Orientation.signs 17 0xb1a5b132512051bab1a5a1949183b563b263b37293626532b1328132513292712130)) = box12112_27_gram286_run0 := by decide +kernel

private theorem box12112_27_gram286_run : box12112_27_gram282_right.bind (run row12112Orientation.signs 17 0xb1a5b132512051bab1a5a1949183b563b263b37293626532b1328132513292712130) = box12112_27_gram286_run0 :=
  box12112_27_gram286_run0_eq

def box12112_27_gram286 : Tree 12 := .close 17 0xb1a5b132512051bab1a5a1949183b563b263b37293626532b1328132513292712130
private theorem box12112_27_gram286_checked : box12112_27_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram286_run (by decide +kernel)

def box12112_27_gram282 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b26371327285b1657532b3877283b86350828632 2 3 (34420791643567) box12112_27_gram283 box12112_27_gram286
private theorem box12112_27_gram282_checked : box12112_27_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram282_run box12112_27_gram282_left_eq box12112_27_gram282_right_eq box12112_27_gram283_checked box12112_27_gram286_checked

private def box12112_27_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram281_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b173b263728350828652))).map Grid.toRows)
private def box12112_27_gram287_run0 : Option (Grid 12) := box12112_27_gram287_run0Rows.map Grid.ofRows
private theorem box12112_27_gram287_run0_eq : (box12112_27_gram281_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b173b263728350828652)) = box12112_27_gram287_run0 := by decide +kernel

private theorem box12112_27_gram287_run : box12112_27_gram281_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b173b263728350828652) = box12112_27_gram287_run0 :=
  box12112_27_gram287_run0_eq

private def box12112_27_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram287_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram287_left : Option (Grid 12) := box12112_27_gram287_leftRows.map Grid.ofRows
private theorem box12112_27_gram287_left_eq : splitChild? row12112Orientation.signs box12112_27_gram287_run0 0 0 2 3 (34420791643567) false = box12112_27_gram287_left := by decide +kernel

private def box12112_27_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram287_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram287_right : Option (Grid 12) := box12112_27_gram287_rightRows.map Grid.ofRows
private theorem box12112_27_gram287_right_eq : splitChild? row12112Orientation.signs box12112_27_gram287_run0 0 0 2 3 (34420791643567) true = box12112_27_gram287_right := by decide +kernel

private def box12112_27_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram287_left.bind (run row12112Orientation.signs 30 0xb1a4a152b432b1324251431054baa2b8a8b5b873b563b2635163b372b8326532b43242514051421054ba7283b563b26351635382b372613250322130))).map Grid.toRows)
private def box12112_27_gram288_run0 : Option (Grid 12) := box12112_27_gram288_run0Rows.map Grid.ofRows
private theorem box12112_27_gram288_run0_eq : (box12112_27_gram287_left.bind (run row12112Orientation.signs 30 0xb1a4a152b432b1324251431054baa2b8a8b5b873b563b2635163b372b8326532b43242514051421054ba7283b563b26351635382b372613250322130)) = box12112_27_gram288_run0 := by decide +kernel

private theorem box12112_27_gram288_run : box12112_27_gram287_left.bind (run row12112Orientation.signs 30 0xb1a4a152b432b1324251431054baa2b8a8b5b873b563b2635163b372b8326532b43242514051421054ba7283b563b26351635382b372613250322130) = box12112_27_gram288_run0 :=
  box12112_27_gram288_run0_eq

def box12112_27_gram288 : Tree 12 := .close 30 0xb1a4a152b432b1324251431054baa2b8a8b5b873b563b2635163b372b8326532b43242514051421054ba7283b563b26351635382b372613250322130
private theorem box12112_27_gram288_checked : box12112_27_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram287_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram288_run (by decide +kernel)

private def box12112_27_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram287_right.bind (run row12112Orientation.signs 32 0x543254b142b154616451425154ba51bab1a5a1949183b563b263b37293626532b13251329271a150a0b8a0b69286a8b572839183b563b263b0635382b372936280625062b832863265328132713261325132b032603292712130))).map Grid.toRows)
private def box12112_27_gram289_run0 : Option (Grid 12) := box12112_27_gram289_run0Rows.map Grid.ofRows
private theorem box12112_27_gram289_run0_eq : (box12112_27_gram287_right.bind (run row12112Orientation.signs 32 0x543254b142b154616451425154ba51bab1a5a1949183b563b263b37293626532b13251329271a150a0b8a0b69286a8b572839183b563b263b0635382b372936280625062b832863265328132713261325132b032603292712130)) = box12112_27_gram289_run0 := by decide +kernel

private def box12112_27_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram289_run0.bind (run row12112Orientation.signs 13 0x543254b142b154616451425154ba51bab1a5a1949183b563b263))).map Grid.toRows)
private def box12112_27_gram289_run32 : Option (Grid 12) := box12112_27_gram289_run32Rows.map Grid.ofRows
private theorem box12112_27_gram289_run32_eq : (box12112_27_gram289_run0.bind (run row12112Orientation.signs 13 0x543254b142b154616451425154ba51bab1a5a1949183b563b263)) = box12112_27_gram289_run32 := by decide +kernel

private theorem box12112_27_gram289_run : box12112_27_gram287_right.bind (run row12112Orientation.signs 45 0x543254b142b154616451425154ba51bab1a5a1949183b563b263b37293626532b13251329271a150a0b8a0b69286a8b572839183b563b263b0635382b372936280625062b832863265328132713261325132b032603292712130) = box12112_27_gram289_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x543254b142b154616451425154ba51bab1a5a1949183b563b263b37293626532b13251329271a150a0b8a0b69286a8b572839183b563b263b0635382b372936280625062b832863265328132713261325132b032603292712130 box12112_27_gram289_run0_eq (box12112_27_gram289_run32_eq)

def box12112_27_gram289 : Tree 12 := .close 45 0x543254b142b154616451425154ba51bab1a5a1949183b563b263b37293626532b13251329271a150a0b8a0b69286a8b572839183b563b263b0635382b372936280625062b832863265328132713261325132b032603292712130
private theorem box12112_27_gram289_checked : box12112_27_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram289_run (by decide +kernel)

def box12112_27_gram287 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b173b263728350828652 2 3 (34420791643567) box12112_27_gram288 box12112_27_gram289
private theorem box12112_27_gram287_checked : box12112_27_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram287_run box12112_27_gram287_left_eq box12112_27_gram287_right_eq box12112_27_gram288_checked box12112_27_gram289_checked

def box12112_27_gram281 : Tree 12 := .split 0 0x0 2 8 (-152481891742646) box12112_27_gram282 box12112_27_gram287
private theorem box12112_27_gram281_checked : box12112_27_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram280_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram281_run box12112_27_gram281_left_eq box12112_27_gram281_right_eq box12112_27_gram282_checked box12112_27_gram287_checked

private def box12112_27_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram280_right.bind (run row12112Orientation.signs 2 0xb1656532))).map Grid.toRows)
private def box12112_27_gram290_run0 : Option (Grid 12) := box12112_27_gram290_run0Rows.map Grid.ofRows
private theorem box12112_27_gram290_run0_eq : (box12112_27_gram280_right.bind (run row12112Orientation.signs 2 0xb1656532)) = box12112_27_gram290_run0 := by decide +kernel

private theorem box12112_27_gram290_run : box12112_27_gram280_right.bind (run row12112Orientation.signs 2 0xb1656532) = box12112_27_gram290_run0 :=
  box12112_27_gram290_run0_eq

private def box12112_27_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram290_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram290_left : Option (Grid 12) := box12112_27_gram290_leftRows.map Grid.ofRows
private theorem box12112_27_gram290_left_eq : splitChild? row12112Orientation.signs box12112_27_gram290_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram290_left := by decide +kernel

private def box12112_27_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram290_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram290_right : Option (Grid 12) := box12112_27_gram290_rightRows.map Grid.ofRows
private theorem box12112_27_gram290_right_eq : splitChild? row12112Orientation.signs box12112_27_gram290_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram290_right := by decide +kernel

private def box12112_27_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram290_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37271327285b263753272835082))).map Grid.toRows)
private def box12112_27_gram291_run0 : Option (Grid 12) := box12112_27_gram291_run0Rows.map Grid.ofRows
private theorem box12112_27_gram291_run0_eq : (box12112_27_gram290_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37271327285b263753272835082)) = box12112_27_gram291_run0 := by decide +kernel

private theorem box12112_27_gram291_run : box12112_27_gram290_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37271327285b263753272835082) = box12112_27_gram291_run0 :=
  box12112_27_gram291_run0_eq

private def box12112_27_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram291_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram291_left : Option (Grid 12) := box12112_27_gram291_leftRows.map Grid.ofRows
private theorem box12112_27_gram291_left_eq : splitChild? row12112Orientation.signs box12112_27_gram291_run0 0 0 2 3 (34420791643567) false = box12112_27_gram291_left := by decide +kernel

private def box12112_27_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram291_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram291_right : Option (Grid 12) := box12112_27_gram291_rightRows.map Grid.ofRows
private theorem box12112_27_gram291_right_eq : splitChild? row12112Orientation.signs box12112_27_gram291_run0 0 0 2 3 (34420791643567) true = box12112_27_gram291_right := by decide +kernel

private def box12112_27_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram291_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b37275326532613251322130))).map Grid.toRows)
private def box12112_27_gram292_run0 : Option (Grid 12) := box12112_27_gram292_run0Rows.map Grid.ofRows
private theorem box12112_27_gram292_run0_eq : (box12112_27_gram291_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b37275326532613251322130)) = box12112_27_gram292_run0 := by decide +kernel

private def box12112_27_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram292_run0.bind (run row12112Orientation.signs 12 0xb1a4a154b432b1324231431054bab26343b2b43242314031))).map Grid.toRows)
private def box12112_27_gram292_run32 : Option (Grid 12) := box12112_27_gram292_run32Rows.map Grid.ofRows
private theorem box12112_27_gram292_run32_eq : (box12112_27_gram292_run0.bind (run row12112Orientation.signs 12 0xb1a4a154b432b1324231431054bab26343b2b43242314031)) = box12112_27_gram292_run32 := by decide +kernel

private theorem box12112_27_gram292_run : box12112_27_gram291_left.bind (run row12112Orientation.signs 44 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b37275326532613251322130) = box12112_27_gram292_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b37275326532613251322130 box12112_27_gram292_run0_eq (box12112_27_gram292_run32_eq)

def box12112_27_gram292 : Tree 12 := .close 44 0xb1a4a154b432b1324231431054bab26343b2b43242314031431043b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b37275326532613251322130
private theorem box12112_27_gram292_checked : box12112_27_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram292_run (by decide +kernel)

private def box12112_27_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram291_right.bind (run row12112Orientation.signs 28 0xa0525032a2b1a05153215021a15051baa0b8a0b6a8b5b1a5a1949183b563b06393625062b832a6326532b132813251328032603292712130))).map Grid.toRows)
private def box12112_27_gram293_run0 : Option (Grid 12) := box12112_27_gram293_run0Rows.map Grid.ofRows
private theorem box12112_27_gram293_run0_eq : (box12112_27_gram291_right.bind (run row12112Orientation.signs 28 0xa0525032a2b1a05153215021a15051baa0b8a0b6a8b5b1a5a1949183b563b06393625062b832a6326532b132813251328032603292712130)) = box12112_27_gram293_run0 := by decide +kernel

private theorem box12112_27_gram293_run : box12112_27_gram291_right.bind (run row12112Orientation.signs 28 0xa0525032a2b1a05153215021a15051baa0b8a0b6a8b5b1a5a1949183b563b06393625062b832a6326532b132813251328032603292712130) = box12112_27_gram293_run0 :=
  box12112_27_gram293_run0_eq

def box12112_27_gram293 : Tree 12 := .close 28 0xa0525032a2b1a05153215021a15051baa0b8a0b6a8b5b1a5a1949183b563b06393625062b832a6326532b132813251328032603292712130
private theorem box12112_27_gram293_checked : box12112_27_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram293_run (by decide +kernel)

def box12112_27_gram291 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b37271327285b263753272835082 2 3 (34420791643567) box12112_27_gram292 box12112_27_gram293
private theorem box12112_27_gram291_checked : box12112_27_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram291_run box12112_27_gram291_left_eq box12112_27_gram291_right_eq box12112_27_gram292_checked box12112_27_gram293_checked

private def box12112_27_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram290_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b3727283b26350828652))).map Grid.toRows)
private def box12112_27_gram294_run0 : Option (Grid 12) := box12112_27_gram294_run0Rows.map Grid.ofRows
private theorem box12112_27_gram294_run0_eq : (box12112_27_gram290_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b3727283b26350828652)) = box12112_27_gram294_run0 := by decide +kernel

private theorem box12112_27_gram294_run : box12112_27_gram290_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b3727283b26350828652) = box12112_27_gram294_run0 :=
  box12112_27_gram294_run0_eq

private def box12112_27_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram294_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram294_left : Option (Grid 12) := box12112_27_gram294_leftRows.map Grid.ofRows
private theorem box12112_27_gram294_left_eq : splitChild? row12112Orientation.signs box12112_27_gram294_run0 0 0 2 3 (34420791643567) false = box12112_27_gram294_left := by decide +kernel

private def box12112_27_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram294_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram294_right : Option (Grid 12) := box12112_27_gram294_rightRows.map Grid.ofRows
private theorem box12112_27_gram294_right_eq : splitChild? row12112Orientation.signs box12112_27_gram294_run0 0 0 2 3 (34420791643567) true = box12112_27_gram294_right := by decide +kernel

private def box12112_27_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram294_left.bind (run row12112Orientation.signs 31 0x51baa1b8a186a8b5b1a5b873b563b372a152b832a6326532b1325132a2b85386a8b5a3657283b873b563b263816351635382b372b8328632653261322130))).map Grid.toRows)
private def box12112_27_gram295_run0 : Option (Grid 12) := box12112_27_gram295_run0Rows.map Grid.ofRows
private theorem box12112_27_gram295_run0_eq : (box12112_27_gram294_left.bind (run row12112Orientation.signs 31 0x51baa1b8a186a8b5b1a5b873b563b372a152b832a6326532b1325132a2b85386a8b5a3657283b873b563b263816351635382b372b8328632653261322130)) = box12112_27_gram295_run0 := by decide +kernel

private theorem box12112_27_gram295_run : box12112_27_gram294_left.bind (run row12112Orientation.signs 31 0x51baa1b8a186a8b5b1a5b873b563b372a152b832a6326532b1325132a2b85386a8b5a3657283b873b563b263816351635382b372b8328632653261322130) = box12112_27_gram295_run0 :=
  box12112_27_gram295_run0_eq

def box12112_27_gram295 : Tree 12 := .close 31 0x51baa1b8a186a8b5b1a5b873b563b372a152b832a6326532b1325132a2b85386a8b5a3657283b873b563b263816351635382b372b8328632653261322130
private theorem box12112_27_gram295_checked : box12112_27_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram294_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram295_run (by decide +kernel)

private def box12112_27_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram294_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b37293626532b13251329271a150a0b8a0b6a8b57283b563b0635382917280625062b8328632813271325132b03260322130))).map Grid.toRows)
private def box12112_27_gram296_run0 : Option (Grid 12) := box12112_27_gram296_run0Rows.map Grid.ofRows
private theorem box12112_27_gram296_run0_eq : (box12112_27_gram294_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b37293626532b13251329271a150a0b8a0b6a8b57283b563b0635382917280625062b8328632813271325132b03260322130)) = box12112_27_gram296_run0 := by decide +kernel

private theorem box12112_27_gram296_run : box12112_27_gram294_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b37293626532b13251329271a150a0b8a0b6a8b57283b563b0635382917280625062b8328632813271325132b03260322130) = box12112_27_gram296_run0 :=
  box12112_27_gram296_run0_eq

def box12112_27_gram296 : Tree 12 := .close 30 0x51bab1a5a1949183b563b37293626532b13251329271a150a0b8a0b6a8b57283b563b0635382917280625062b8328632813271325132b03260322130
private theorem box12112_27_gram296_checked : box12112_27_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram294_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram296_run (by decide +kernel)

def box12112_27_gram294 : Tree 12 := .split 11 0xb372b263b372b263b372b263b3727283b26350828652 2 3 (34420791643567) box12112_27_gram295 box12112_27_gram296
private theorem box12112_27_gram294_checked : box12112_27_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram290_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram294_run box12112_27_gram294_left_eq box12112_27_gram294_right_eq box12112_27_gram295_checked box12112_27_gram296_checked

def box12112_27_gram290 : Tree 12 := .split 2 0xb1656532 2 8 (-152481891742646) box12112_27_gram291 box12112_27_gram294
private theorem box12112_27_gram290_checked : box12112_27_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram290_run box12112_27_gram290_left_eq box12112_27_gram290_right_eq box12112_27_gram291_checked box12112_27_gram294_checked

def box12112_27_gram280 : Tree 12 := .split 7 0x7285753272857563763272836532 3 6 (8754010218727) box12112_27_gram281 box12112_27_gram290
private theorem box12112_27_gram280_checked : box12112_27_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram280_run box12112_27_gram280_left_eq box12112_27_gram280_right_eq box12112_27_gram281_checked box12112_27_gram290_checked

private def box12112_27_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram279_right.bind (run row12112Orientation.signs 13 0x728575329271728575327285752172837263b162613251322130))).map Grid.toRows)
private def box12112_27_gram297_run0 : Option (Grid 12) := box12112_27_gram297_run0Rows.map Grid.ofRows
private theorem box12112_27_gram297_run0_eq : (box12112_27_gram279_right.bind (run row12112Orientation.signs 13 0x728575329271728575327285752172837263b162613251322130)) = box12112_27_gram297_run0 := by decide +kernel

private theorem box12112_27_gram297_run : box12112_27_gram279_right.bind (run row12112Orientation.signs 13 0x728575329271728575327285752172837263b162613251322130) = box12112_27_gram297_run0 :=
  box12112_27_gram297_run0_eq

private def box12112_27_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram297_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram297_left : Option (Grid 12) := box12112_27_gram297_leftRows.map Grid.ofRows
private theorem box12112_27_gram297_left_eq : splitChild? row12112Orientation.signs box12112_27_gram297_run0 0 0 3 6 (8754010218727) false = box12112_27_gram297_left := by decide +kernel

private def box12112_27_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram297_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram297_right : Option (Grid 12) := box12112_27_gram297_rightRows.map Grid.ofRows
private theorem box12112_27_gram297_right_eq : splitChild? row12112Orientation.signs box12112_27_gram297_run0 0 0 3 6 (8754010218727) true = box12112_27_gram297_right := by decide +kernel

private def box12112_27_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram297_left.bind (run row12112Orientation.signs 4 0x8673936286326132))).map Grid.toRows)
private def box12112_27_gram298_run0 : Option (Grid 12) := box12112_27_gram298_run0Rows.map Grid.ofRows
private theorem box12112_27_gram298_run0_eq : (box12112_27_gram297_left.bind (run row12112Orientation.signs 4 0x8673936286326132)) = box12112_27_gram298_run0 := by decide +kernel

private theorem box12112_27_gram298_run : box12112_27_gram297_left.bind (run row12112Orientation.signs 4 0x8673936286326132) = box12112_27_gram298_run0 :=
  box12112_27_gram298_run0_eq

private def box12112_27_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram298_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram298_left : Option (Grid 12) := box12112_27_gram298_leftRows.map Grid.ofRows
private theorem box12112_27_gram298_left_eq : splitChild? row12112Orientation.signs box12112_27_gram298_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram298_left := by decide +kernel

private def box12112_27_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram298_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram298_right : Option (Grid 12) := box12112_27_gram298_rightRows.map Grid.ofRows
private theorem box12112_27_gram298_right_eq : splitChild? row12112Orientation.signs box12112_27_gram298_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram298_right := by decide +kernel

private def box12112_27_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram298_left.bind (run row12112Orientation.signs 20 0x61946132649164812130329861988196918386929362849192719286728391837183815286328132))).map Grid.toRows)
private def box12112_27_gram299_run0 : Option (Grid 12) := box12112_27_gram299_run0Rows.map Grid.ofRows
private theorem box12112_27_gram299_run0_eq : (box12112_27_gram298_left.bind (run row12112Orientation.signs 20 0x61946132649164812130329861988196918386929362849192719286728391837183815286328132)) = box12112_27_gram299_run0 := by decide +kernel

private theorem box12112_27_gram299_run : box12112_27_gram298_left.bind (run row12112Orientation.signs 20 0x61946132649164812130329861988196918386929362849192719286728391837183815286328132) = box12112_27_gram299_run0 :=
  box12112_27_gram299_run0_eq

def box12112_27_gram299 : Tree 12 := .close 20 0x61946132649164812130329861988196918386929362849192719286728391837183815286328132
private theorem box12112_27_gram299_checked : box12112_27_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram299_run (by decide +kernel)

private def box12112_27_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram298_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863))).map Grid.toRows)
private def box12112_27_gram300_run0 : Option (Grid 12) := box12112_27_gram300_run0Rows.map Grid.ofRows
private theorem box12112_27_gram300_run0_eq : (box12112_27_gram298_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863)) = box12112_27_gram300_run0 := by decide +kernel

private theorem box12112_27_gram300_run : box12112_27_gram298_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863) = box12112_27_gram300_run0 :=
  box12112_27_gram300_run0_eq

private def box12112_27_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram300_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram300_left : Option (Grid 12) := box12112_27_gram300_leftRows.map Grid.ofRows
private theorem box12112_27_gram300_left_eq : splitChild? row12112Orientation.signs box12112_27_gram300_run0 0 0 2 3 (46802205454293) false = box12112_27_gram300_left := by decide +kernel

private def box12112_27_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram300_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram300_right : Option (Grid 12) := box12112_27_gram300_rightRows.map Grid.ofRows
private theorem box12112_27_gram300_right_eq : splitChild? row12112Orientation.signs box12112_27_gram300_run0 0 0 2 3 (46802205454293) true = box12112_27_gram300_right := by decide +kernel

private def box12112_27_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram300_left.bind (run row12112Orientation.signs 19 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram301_run0 : Option (Grid 12) := box12112_27_gram301_run0Rows.map Grid.ofRows
private theorem box12112_27_gram301_run0_eq : (box12112_27_gram300_left.bind (run row12112Orientation.signs 19 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b37293626532b1328132513292712130)) = box12112_27_gram301_run0 := by decide +kernel

private theorem box12112_27_gram301_run : box12112_27_gram300_left.bind (run row12112Orientation.signs 19 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b37293626532b1328132513292712130) = box12112_27_gram301_run0 :=
  box12112_27_gram301_run0_eq

def box12112_27_gram301 : Tree 12 := .close 19 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b37293626532b1328132513292712130
private theorem box12112_27_gram301_checked : box12112_27_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram301_run (by decide +kernel)

private def box12112_27_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram300_right.bind (run row12112Orientation.signs 17 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b3726532b132813251322130))).map Grid.toRows)
private def box12112_27_gram302_run0 : Option (Grid 12) := box12112_27_gram302_run0Rows.map Grid.ofRows
private theorem box12112_27_gram302_run0_eq : (box12112_27_gram300_right.bind (run row12112Orientation.signs 17 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b3726532b132813251322130)) = box12112_27_gram302_run0 := by decide +kernel

private theorem box12112_27_gram302_run : box12112_27_gram300_right.bind (run row12112Orientation.signs 17 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b3726532b132813251322130) = box12112_27_gram302_run0 :=
  box12112_27_gram302_run0_eq

def box12112_27_gram302 : Tree 12 := .close 17 0xb1a2a152b132a2b1a25151bab1a5a1949183b563b263b3726532b132813251322130
private theorem box12112_27_gram302_checked : box12112_27_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram302_run (by decide +kernel)

def box12112_27_gram300 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863 2 3 (46802205454293) box12112_27_gram301 box12112_27_gram302
private theorem box12112_27_gram300_checked : box12112_27_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram300_run box12112_27_gram300_left_eq box12112_27_gram300_right_eq box12112_27_gram301_checked box12112_27_gram302_checked

def box12112_27_gram298 : Tree 12 := .split 4 0x8673936286326132 2 8 (-152481891742646) box12112_27_gram299 box12112_27_gram300
private theorem box12112_27_gram298_checked : box12112_27_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram298_run box12112_27_gram298_left_eq box12112_27_gram298_right_eq box12112_27_gram299_checked box12112_27_gram300_checked

private def box12112_27_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram297_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293628673b2635063763261326032))).map Grid.toRows)
private def box12112_27_gram303_run0 : Option (Grid 12) := box12112_27_gram303_run0Rows.map Grid.ofRows
private theorem box12112_27_gram303_run0_eq : (box12112_27_gram297_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293628673b2635063763261326032)) = box12112_27_gram303_run0 := by decide +kernel

private theorem box12112_27_gram303_run : box12112_27_gram297_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293628673b2635063763261326032) = box12112_27_gram303_run0 :=
  box12112_27_gram303_run0_eq

private def box12112_27_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram303_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram303_left : Option (Grid 12) := box12112_27_gram303_leftRows.map Grid.ofRows
private theorem box12112_27_gram303_left_eq : splitChild? row12112Orientation.signs box12112_27_gram303_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram303_left := by decide +kernel

private def box12112_27_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram303_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram303_right : Option (Grid 12) := box12112_27_gram303_rightRows.map Grid.ofRows
private theorem box12112_27_gram303_right_eq : splitChild? row12112Orientation.signs box12112_27_gram303_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram303_right := by decide +kernel

private def box12112_27_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram303_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285a1947183b5637563b2635382b372a152653281325132a2b1a941b321a1502130a0b8329881969286a8b5b1a591838673b563b263b063b872b372a1729362a052805276326532b13250329271a05151209286a2857285a1947583728391837183b863b26353825082b372815286328132))).map Grid.toRows)
private def box12112_27_gram304_run0 : Option (Grid 12) := box12112_27_gram304_run0Rows.map Grid.ofRows
private theorem box12112_27_gram304_run0_eq : (box12112_27_gram303_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285a1947183b5637563b2635382b372a152653281325132a2b1a941b321a1502130a0b8329881969286a8b5b1a591838673b563b263b063b872b372a1729362a052805276326532b13250329271a05151209286a2857285a1947583728391837183b863b26353825082b372815286328132)) = box12112_27_gram304_run0 := by decide +kernel

private def box12112_27_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram304_run0.bind (run row12112Orientation.signs 27 0x21b7b1a57285a1947183b5637563b2635382b372a152653281325132a2b1a941b321a1502130a0b8329881969286a8b5b1a591838673))).map Grid.toRows)
private def box12112_27_gram304_run32 : Option (Grid 12) := box12112_27_gram304_run32Rows.map Grid.ofRows
private theorem box12112_27_gram304_run32_eq : (box12112_27_gram304_run0.bind (run row12112Orientation.signs 27 0x21b7b1a57285a1947183b5637563b2635382b372a152653281325132a2b1a941b321a1502130a0b8329881969286a8b5b1a591838673)) = box12112_27_gram304_run32 := by decide +kernel

private theorem box12112_27_gram304_run : box12112_27_gram303_left.bind (run row12112Orientation.signs 59 0x21b7b1a57285a1947183b5637563b2635382b372a152653281325132a2b1a941b321a1502130a0b8329881969286a8b5b1a591838673b563b263b063b872b372a1729362a052805276326532b13250329271a05151209286a2857285a1947583728391837183b863b26353825082b372815286328132) = box12112_27_gram304_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x21b7b1a57285a1947183b5637563b2635382b372a152653281325132a2b1a941b321a1502130a0b8329881969286a8b5b1a591838673b563b263b063b872b372a1729362a052805276326532b13250329271a05151209286a2857285a1947583728391837183b863b26353825082b372815286328132 box12112_27_gram304_run0_eq (box12112_27_gram304_run32_eq)

def box12112_27_gram304 : Tree 12 := .close 59 0x21b7b1a57285a1947183b5637563b2635382b372a152653281325132a2b1a941b321a1502130a0b8329881969286a8b5b1a591838673b563b263b063b872b372a1729362a052805276326532b13250329271a05151209286a2857285a1947583728391837183b863b26353825082b372815286328132
private theorem box12112_27_gram304_checked : box12112_27_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram303_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram304_run (by decide +kernel)

private def box12112_27_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram303_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082))).map Grid.toRows)
private def box12112_27_gram305_run0 : Option (Grid 12) := box12112_27_gram305_run0Rows.map Grid.ofRows
private theorem box12112_27_gram305_run0_eq : (box12112_27_gram303_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082)) = box12112_27_gram305_run0 := by decide +kernel

private theorem box12112_27_gram305_run : box12112_27_gram303_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082) = box12112_27_gram305_run0 :=
  box12112_27_gram305_run0_eq

private def box12112_27_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram305_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram305_left : Option (Grid 12) := box12112_27_gram305_leftRows.map Grid.ofRows
private theorem box12112_27_gram305_left_eq : splitChild? row12112Orientation.signs box12112_27_gram305_run0 0 0 2 3 (46802205454293) false = box12112_27_gram305_left := by decide +kernel

private def box12112_27_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram305_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram305_right : Option (Grid 12) := box12112_27_gram305_rightRows.map Grid.ofRows
private theorem box12112_27_gram305_right_eq : splitChild? row12112Orientation.signs box12112_27_gram305_run0 0 0 2 3 (46802205454293) true = box12112_27_gram305_right := by decide +kernel

private def box12112_27_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram305_left.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b863b563b263b063b3729362a052805286326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_27_gram306_run0 : Option (Grid 12) := box12112_27_gram306_run0Rows.map Grid.ofRows
private theorem box12112_27_gram306_run0_eq : (box12112_27_gram305_left.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b863b563b263b063b3729362a052805286326532b13281325132b032503292712130)) = box12112_27_gram306_run0 := by decide +kernel

private theorem box12112_27_gram306_run : box12112_27_gram305_left.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b863b563b263b063b3729362a052805286326532b13281325132b032503292712130) = box12112_27_gram306_run0 :=
  box12112_27_gram306_run0_eq

def box12112_27_gram306 : Tree 12 := .close 26 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b863b563b263b063b3729362a052805286326532b13281325132b032503292712130
private theorem box12112_27_gram306_checked : box12112_27_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram305_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram306_run (by decide +kernel)

private def box12112_27_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram305_right.bind (run row12112Orientation.signs 11 0x805151bab1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_27_gram307_run0 : Option (Grid 12) := box12112_27_gram307_run0Rows.map Grid.ofRows
private theorem box12112_27_gram307_run0_eq : (box12112_27_gram305_right.bind (run row12112Orientation.signs 11 0x805151bab1a5a1949183b5636532b132813251322130)) = box12112_27_gram307_run0 := by decide +kernel

private theorem box12112_27_gram307_run : box12112_27_gram305_right.bind (run row12112Orientation.signs 11 0x805151bab1a5a1949183b5636532b132813251322130) = box12112_27_gram307_run0 :=
  box12112_27_gram307_run0_eq

def box12112_27_gram307 : Tree 12 := .close 11 0x805151bab1a5a1949183b5636532b132813251322130
private theorem box12112_27_gram307_checked : box12112_27_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram305_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram307_run (by decide +kernel)

def box12112_27_gram305 : Tree 12 := .split 6 0xb263b372b263b37272855082 2 3 (46802205454293) box12112_27_gram306 box12112_27_gram307
private theorem box12112_27_gram305_checked : box12112_27_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram303_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram305_run box12112_27_gram305_left_eq box12112_27_gram305_right_eq box12112_27_gram306_checked box12112_27_gram307_checked

def box12112_27_gram303 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293628673b2635063763261326032 2 8 (-152481891742646) box12112_27_gram304 box12112_27_gram305
private theorem box12112_27_gram303_checked : box12112_27_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram303_run box12112_27_gram303_left_eq box12112_27_gram303_right_eq box12112_27_gram304_checked box12112_27_gram305_checked

def box12112_27_gram297 : Tree 12 := .split 13 0x728575329271728575327285752172837263b162613251322130 3 6 (8754010218727) box12112_27_gram298 box12112_27_gram303
private theorem box12112_27_gram297_checked : box12112_27_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram297_run box12112_27_gram297_left_eq box12112_27_gram297_right_eq box12112_27_gram298_checked box12112_27_gram303_checked

def box12112_27_gram279 : Tree 12 := .split 0 0x0 2 3 (40611498548930) box12112_27_gram280 box12112_27_gram297
theorem box12112_27_gram279_checked : box12112_27_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram279_run box12112_27_gram279_left_eq box12112_27_gram279_right_eq box12112_27_gram280_checked box12112_27_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
