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
private def box12112_23_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram220_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_23_gram274_run0 : Option (Grid 12) := box12112_23_gram274_run0Rows.map Grid.ofRows
private theorem box12112_23_gram274_run0_eq : (box12112_23_gram220_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_23_gram274_run0 := by decide +kernel

private theorem box12112_23_gram274_run : box12112_23_gram220_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_23_gram274_run0 :=
  box12112_23_gram274_run0_eq

private def box12112_23_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram274_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram274_left : Option (Grid 12) := box12112_23_gram274_leftRows.map Grid.ofRows
private theorem box12112_23_gram274_left_eq : splitChild? row12112Orientation.signs box12112_23_gram274_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram274_left := by decide +kernel

private def box12112_23_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram274_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram274_right : Option (Grid 12) := box12112_23_gram274_rightRows.map Grid.ofRows
private theorem box12112_23_gram274_right_eq : splitChild? row12112Orientation.signs box12112_23_gram274_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram274_right := by decide +kernel

private theorem box12112_23_gram275_run : box12112_23_gram274_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram274_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram274_left

private def box12112_23_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram274_left 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram275_left : Option (Grid 12) := box12112_23_gram275_leftRows.map Grid.ofRows
private theorem box12112_23_gram275_left_eq : splitChild? row12112Orientation.signs box12112_23_gram274_left 0 0 2 3 (38978760866757) false = box12112_23_gram275_left := by decide +kernel

private def box12112_23_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram274_left 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram275_right : Option (Grid 12) := box12112_23_gram275_rightRows.map Grid.ofRows
private theorem box12112_23_gram275_right_eq : splitChild? row12112Orientation.signs box12112_23_gram274_left 0 0 2 3 (38978760866757) true = box12112_23_gram275_right := by decide +kernel

private def box12112_23_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram275_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130))).map Grid.toRows)
private def box12112_23_gram276_run0 : Option (Grid 12) := box12112_23_gram276_run0Rows.map Grid.ofRows
private theorem box12112_23_gram276_run0_eq : (box12112_23_gram275_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130)) = box12112_23_gram276_run0 := by decide +kernel

private theorem box12112_23_gram276_run : box12112_23_gram275_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130) = box12112_23_gram276_run0 :=
  box12112_23_gram276_run0_eq

private def box12112_23_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram276_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram276_left : Option (Grid 12) := box12112_23_gram276_leftRows.map Grid.ofRows
private theorem box12112_23_gram276_left_eq : splitChild? row12112Orientation.signs box12112_23_gram276_run0 0 0 3 6 (7006116209494) false = box12112_23_gram276_left := by decide +kernel

private def box12112_23_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram276_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram276_right : Option (Grid 12) := box12112_23_gram276_rightRows.map Grid.ofRows
private theorem box12112_23_gram276_right_eq : splitChild? row12112Orientation.signs box12112_23_gram276_run0 0 0 3 6 (7006116209494) true = box12112_23_gram276_right := by decide +kernel

private def box12112_23_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram276_left.bind (run row12112Orientation.signs 3 0x728575637632))).map Grid.toRows)
private def box12112_23_gram277_run0 : Option (Grid 12) := box12112_23_gram277_run0Rows.map Grid.ofRows
private theorem box12112_23_gram277_run0_eq : (box12112_23_gram276_left.bind (run row12112Orientation.signs 3 0x728575637632)) = box12112_23_gram277_run0 := by decide +kernel

private theorem box12112_23_gram277_run : box12112_23_gram276_left.bind (run row12112Orientation.signs 3 0x728575637632) = box12112_23_gram277_run0 :=
  box12112_23_gram277_run0_eq

private def box12112_23_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram277_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram277_left : Option (Grid 12) := box12112_23_gram277_leftRows.map Grid.ofRows
private theorem box12112_23_gram277_left_eq : splitChild? row12112Orientation.signs box12112_23_gram277_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram277_left := by decide +kernel

private def box12112_23_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram277_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram277_right : Option (Grid 12) := box12112_23_gram277_rightRows.map Grid.ofRows
private theorem box12112_23_gram277_right_eq : splitChild? row12112Orientation.signs box12112_23_gram277_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram277_right := by decide +kernel

private def box12112_23_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram277_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b37271327285b165b263753272835082))).map Grid.toRows)
private def box12112_23_gram278_run0 : Option (Grid 12) := box12112_23_gram278_run0Rows.map Grid.ofRows
private theorem box12112_23_gram278_run0_eq : (box12112_23_gram277_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b37271327285b165b263753272835082)) = box12112_23_gram278_run0 := by decide +kernel

private theorem box12112_23_gram278_run : box12112_23_gram277_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b37271327285b165b263753272835082) = box12112_23_gram278_run0 :=
  box12112_23_gram278_run0_eq

private def box12112_23_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram278_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram278_left : Option (Grid 12) := box12112_23_gram278_leftRows.map Grid.ofRows
private theorem box12112_23_gram278_left_eq : splitChild? row12112Orientation.signs box12112_23_gram278_run0 0 0 2 3 (32510292184609) false = box12112_23_gram278_left := by decide +kernel

private def box12112_23_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram278_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram278_right : Option (Grid 12) := box12112_23_gram278_rightRows.map Grid.ofRows
private theorem box12112_23_gram278_right_eq : splitChild? row12112Orientation.signs box12112_23_gram278_run0 0 0 2 3 (32510292184609) true = box12112_23_gram278_right := by decide +kernel

private def box12112_23_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram278_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab263b372b43242514051421054ba7283b563b2635163b3725062653261322130))).map Grid.toRows)
private def box12112_23_gram279_run0 : Option (Grid 12) := box12112_23_gram279_run0Rows.map Grid.ofRows
private theorem box12112_23_gram279_run0_eq : (box12112_23_gram278_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab263b372b43242514051421054ba7283b563b2635163b3725062653261322130)) = box12112_23_gram279_run0 := by decide +kernel

private theorem box12112_23_gram279_run : box12112_23_gram278_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab263b372b43242514051421054ba7283b563b2635163b3725062653261322130) = box12112_23_gram279_run0 :=
  box12112_23_gram279_run0_eq

def box12112_23_gram279 : Tree 12 := .close 32 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab263b372b43242514051421054ba7283b563b2635163b3725062653261322130
private theorem box12112_23_gram279_checked : box12112_23_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram279_run (by decide +kernel)

private def box12112_23_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram278_right.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b563b063a653b37293625062b8326532b13281325132b0328032603292712130))).map Grid.toRows)
private def box12112_23_gram280_run0 : Option (Grid 12) := box12112_23_gram280_run0Rows.map Grid.ofRows
private theorem box12112_23_gram280_run0_eq : (box12112_23_gram278_right.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b563b063a653b37293625062b8326532b13281325132b0328032603292712130)) = box12112_23_gram280_run0 := by decide +kernel

private theorem box12112_23_gram280_run : box12112_23_gram278_right.bind (run row12112Orientation.signs 26 0xa2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b563b063a653b37293625062b8326532b13281325132b0328032603292712130) = box12112_23_gram280_run0 :=
  box12112_23_gram280_run0_eq

def box12112_23_gram280 : Tree 12 := .close 26 0xa2b1a251a15051baa0b8a0b6a8b5b1a5a1949183b563b063a653b37293625062b8326532b13281325132b0328032603292712130
private theorem box12112_23_gram280_checked : box12112_23_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram280_run (by decide +kernel)

def box12112_23_gram278 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b37271327285b165b263753272835082 2 3 (32510292184609) box12112_23_gram279 box12112_23_gram280
private theorem box12112_23_gram278_checked : box12112_23_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram278_run box12112_23_gram278_left_eq box12112_23_gram278_right_eq box12112_23_gram279_checked box12112_23_gram280_checked

private def box12112_23_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram277_right.bind (run row12112Orientation.signs 17 0xb263a253a3b5b563b372a3b6b263b163b372b263b3726532b2767683728353828632))).map Grid.toRows)
private def box12112_23_gram281_run0 : Option (Grid 12) := box12112_23_gram281_run0Rows.map Grid.ofRows
private theorem box12112_23_gram281_run0_eq : (box12112_23_gram277_right.bind (run row12112Orientation.signs 17 0xb263a253a3b5b563b372a3b6b263b163b372b263b3726532b2767683728353828632)) = box12112_23_gram281_run0 := by decide +kernel

private theorem box12112_23_gram281_run : box12112_23_gram277_right.bind (run row12112Orientation.signs 17 0xb263a253a3b5b563b372a3b6b263b163b372b263b3726532b2767683728353828632) = box12112_23_gram281_run0 :=
  box12112_23_gram281_run0_eq

private def box12112_23_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram281_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram281_left : Option (Grid 12) := box12112_23_gram281_leftRows.map Grid.ofRows
private theorem box12112_23_gram281_left_eq : splitChild? row12112Orientation.signs box12112_23_gram281_run0 0 0 2 3 (32510292184609) false = box12112_23_gram281_left := by decide +kernel

private def box12112_23_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram281_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram281_right : Option (Grid 12) := box12112_23_gram281_rightRows.map Grid.ofRows
private theorem box12112_23_gram281_right_eq : splitChild? row12112Orientation.signs box12112_23_gram281_run0 0 0 2 3 (32510292184609) true = box12112_23_gram281_right := by decide +kernel

private def box12112_23_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram281_left.bind (run row12112Orientation.signs 20 0x51baa1b8a186a8b5b1a5b873b56381635163a6535382b372a152b83286326532b132613251322130))).map Grid.toRows)
private def box12112_23_gram282_run0 : Option (Grid 12) := box12112_23_gram282_run0Rows.map Grid.ofRows
private theorem box12112_23_gram282_run0_eq : (box12112_23_gram281_left.bind (run row12112Orientation.signs 20 0x51baa1b8a186a8b5b1a5b873b56381635163a6535382b372a152b83286326532b132613251322130)) = box12112_23_gram282_run0 := by decide +kernel

private theorem box12112_23_gram282_run : box12112_23_gram281_left.bind (run row12112Orientation.signs 20 0x51baa1b8a186a8b5b1a5b873b56381635163a6535382b372a152b83286326532b132613251322130) = box12112_23_gram282_run0 :=
  box12112_23_gram282_run0_eq

def box12112_23_gram282 : Tree 12 := .close 20 0x51baa1b8a186a8b5b1a5b873b56381635163a6535382b372a152b83286326532b132613251322130
private theorem box12112_23_gram282_checked : box12112_23_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram281_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram282_run (by decide +kernel)

private def box12112_23_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram281_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram283_run0 : Option (Grid 12) := box12112_23_gram283_run0Rows.map Grid.ofRows
private theorem box12112_23_gram283_run0_eq : (box12112_23_gram281_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130)) = box12112_23_gram283_run0 := by decide +kernel

private theorem box12112_23_gram283_run : box12112_23_gram281_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130) = box12112_23_gram283_run0 :=
  box12112_23_gram283_run0_eq

def box12112_23_gram283 : Tree 12 := .close 10 0xb1a5a19491839362a152b1328132513292712130
private theorem box12112_23_gram283_checked : box12112_23_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram283_run (by decide +kernel)

def box12112_23_gram281 : Tree 12 := .split 17 0xb263a253a3b5b563b372a3b6b263b163b372b263b3726532b2767683728353828632 2 3 (32510292184609) box12112_23_gram282 box12112_23_gram283
private theorem box12112_23_gram281_checked : box12112_23_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram281_run box12112_23_gram281_left_eq box12112_23_gram281_right_eq box12112_23_gram282_checked box12112_23_gram283_checked

def box12112_23_gram277 : Tree 12 := .split 3 0x728575637632 2 8 (-151290085734444) box12112_23_gram278 box12112_23_gram281
private theorem box12112_23_gram277_checked : box12112_23_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram276_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram277_run box12112_23_gram277_left_eq box12112_23_gram277_right_eq box12112_23_gram278_checked box12112_23_gram281_checked

private def box12112_23_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram276_right.bind (run row12112Orientation.signs 13 0xb263b372728575327285b165753272857563b263865265326132))).map Grid.toRows)
private def box12112_23_gram284_run0 : Option (Grid 12) := box12112_23_gram284_run0Rows.map Grid.ofRows
private theorem box12112_23_gram284_run0_eq : (box12112_23_gram276_right.bind (run row12112Orientation.signs 13 0xb263b372728575327285b165753272857563b263865265326132)) = box12112_23_gram284_run0 := by decide +kernel

private theorem box12112_23_gram284_run : box12112_23_gram276_right.bind (run row12112Orientation.signs 13 0xb263b372728575327285b165753272857563b263865265326132) = box12112_23_gram284_run0 :=
  box12112_23_gram284_run0_eq

private def box12112_23_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram284_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram284_left : Option (Grid 12) := box12112_23_gram284_leftRows.map Grid.ofRows
private theorem box12112_23_gram284_left_eq : splitChild? row12112Orientation.signs box12112_23_gram284_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram284_left := by decide +kernel

private def box12112_23_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram284_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram284_right : Option (Grid 12) := box12112_23_gram284_rightRows.map Grid.ofRows
private theorem box12112_23_gram284_right_eq : splitChild? row12112Orientation.signs box12112_23_gram284_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram284_right := by decide +kernel

private def box12112_23_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram284_left.bind (run row12112Orientation.signs 14 0xb263b372b263b37271327285b263b37291727532a2857283b263b372))).map Grid.toRows)
private def box12112_23_gram285_run0 : Option (Grid 12) := box12112_23_gram285_run0Rows.map Grid.ofRows
private theorem box12112_23_gram285_run0_eq : (box12112_23_gram284_left.bind (run row12112Orientation.signs 14 0xb263b372b263b37271327285b263b37291727532a2857283b263b372)) = box12112_23_gram285_run0 := by decide +kernel

private theorem box12112_23_gram285_run : box12112_23_gram284_left.bind (run row12112Orientation.signs 14 0xb263b372b263b37271327285b263b37291727532a2857283b263b372) = box12112_23_gram285_run0 :=
  box12112_23_gram285_run0_eq

private def box12112_23_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram285_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram285_left : Option (Grid 12) := box12112_23_gram285_leftRows.map Grid.ofRows
private theorem box12112_23_gram285_left_eq : splitChild? row12112Orientation.signs box12112_23_gram285_run0 0 0 2 3 (32510292184609) false = box12112_23_gram285_left := by decide +kernel

private def box12112_23_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram285_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram285_right : Option (Grid 12) := box12112_23_gram285_rightRows.map Grid.ofRows
private theorem box12112_23_gram285_right_eq : splitChild? row12112Orientation.signs box12112_23_gram285_run0 0 0 2 3 (32510292184609) true = box12112_23_gram285_right := by decide +kernel

private def box12112_23_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram285_left.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a3b5a154b56343b24251405154baa3b6b372a632b4324251421054ba7283b563b2635163b37250626532613260322130))).map Grid.toRows)
private def box12112_23_gram286_run0 : Option (Grid 12) := box12112_23_gram286_run0Rows.map Grid.ofRows
private theorem box12112_23_gram286_run0_eq : (box12112_23_gram285_left.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a3b5a154b56343b24251405154baa3b6b372a632b4324251421054ba7283b563b2635163b37250626532613260322130)) = box12112_23_gram286_run0 := by decide +kernel

private theorem box12112_23_gram286_run : box12112_23_gram285_left.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a3b5a154b56343b24251405154baa3b6b372a632b4324251421054ba7283b563b2635163b37250626532613260322130) = box12112_23_gram286_run0 :=
  box12112_23_gram286_run0_eq

def box12112_23_gram286 : Tree 12 := .close 30 0xb1a4b432b132a132a3414310a3b5a154b56343b24251405154baa3b6b372a632b4324251421054ba7283b563b2635163b37250626532613260322130
private theorem box12112_23_gram286_checked : box12112_23_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram286_run (by decide +kernel)

private def box12112_23_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram285_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram287_run0 : Option (Grid 12) := box12112_23_gram287_run0Rows.map Grid.ofRows
private theorem box12112_23_gram287_run0_eq : (box12112_23_gram285_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_23_gram287_run0 := by decide +kernel

private theorem box12112_23_gram287_run : box12112_23_gram285_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_23_gram287_run0 :=
  box12112_23_gram287_run0_eq

def box12112_23_gram287 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_23_gram287_checked : box12112_23_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram285_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram287_run (by decide +kernel)

def box12112_23_gram285 : Tree 12 := .split 14 0xb263b372b263b37271327285b263b37291727532a2857283b263b372 2 3 (32510292184609) box12112_23_gram286 box12112_23_gram287
private theorem box12112_23_gram285_checked : box12112_23_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram284_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram285_run box12112_23_gram285_left_eq box12112_23_gram285_right_eq box12112_23_gram286_checked box12112_23_gram287_checked

private def box12112_23_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram284_right.bind (run row12112Orientation.signs 32 0xb1a4a163b432b132a34143104031a6b243b2425154bab432425154bab432425154bab563b263b372a152b432425154baa2b8a8b5a3b5b873b563b263b372b832b263b372a3b6b263b3726532513253867283b2635163b3728632))).map Grid.toRows)
private def box12112_23_gram288_run0 : Option (Grid 12) := box12112_23_gram288_run0Rows.map Grid.ofRows
private theorem box12112_23_gram288_run0_eq : (box12112_23_gram284_right.bind (run row12112Orientation.signs 32 0xb1a4a163b432b132a34143104031a6b243b2425154bab432425154bab432425154bab563b263b372a152b432425154baa2b8a8b5a3b5b873b563b263b372b832b263b372a3b6b263b3726532513253867283b2635163b3728632)) = box12112_23_gram288_run0 := by decide +kernel

private def box12112_23_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram288_run0.bind (run row12112Orientation.signs 13 0xb1a4a163b432b132a34143104031a6b243b2425154bab4324251))).map Grid.toRows)
private def box12112_23_gram288_run32 : Option (Grid 12) := box12112_23_gram288_run32Rows.map Grid.ofRows
private theorem box12112_23_gram288_run32_eq : (box12112_23_gram288_run0.bind (run row12112Orientation.signs 13 0xb1a4a163b432b132a34143104031a6b243b2425154bab4324251)) = box12112_23_gram288_run32 := by decide +kernel

private theorem box12112_23_gram288_run : box12112_23_gram284_right.bind (run row12112Orientation.signs 45 0xb1a4a163b432b132a34143104031a6b243b2425154bab432425154bab432425154bab563b263b372a152b432425154baa2b8a8b5a3b5b873b563b263b372b832b263b372a3b6b263b3726532513253867283b2635163b3728632) = box12112_23_gram288_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4a163b432b132a34143104031a6b243b2425154bab432425154bab432425154bab563b263b372a152b432425154baa2b8a8b5a3b5b873b563b263b372b832b263b372a3b6b263b3726532513253867283b2635163b3728632 box12112_23_gram288_run0_eq (box12112_23_gram288_run32_eq)

def box12112_23_gram288 : Tree 12 := .close 45 0xb1a4a163b432b132a34143104031a6b243b2425154bab432425154bab432425154bab563b263b372a152b432425154baa2b8a8b5a3b5b873b563b263b372b832b263b372a3b6b263b3726532513253867283b2635163b3728632
private theorem box12112_23_gram288_checked : box12112_23_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram284_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram288_run (by decide +kernel)

def box12112_23_gram284 : Tree 12 := .split 13 0xb263b372728575327285b165753272857563b263865265326132 2 8 (-151290085734444) box12112_23_gram285 box12112_23_gram288
private theorem box12112_23_gram284_checked : box12112_23_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram276_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram284_run box12112_23_gram284_left_eq box12112_23_gram284_right_eq box12112_23_gram285_checked box12112_23_gram288_checked

def box12112_23_gram276 : Tree 12 := .split 6 0x421076837283865265322130 3 6 (7006116209494) box12112_23_gram277 box12112_23_gram284
private theorem box12112_23_gram276_checked : box12112_23_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram275_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram276_run box12112_23_gram276_left_eq box12112_23_gram276_right_eq box12112_23_gram277_checked box12112_23_gram284_checked

private def box12112_23_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram275_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575327285752172837263b162613251322130))).map Grid.toRows)
private def box12112_23_gram289_run0 : Option (Grid 12) := box12112_23_gram289_run0Rows.map Grid.ofRows
private theorem box12112_23_gram289_run0_eq : (box12112_23_gram275_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575327285752172837263b162613251322130)) = box12112_23_gram289_run0 := by decide +kernel

private theorem box12112_23_gram289_run : box12112_23_gram275_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575327285752172837263b162613251322130) = box12112_23_gram289_run0 :=
  box12112_23_gram289_run0_eq

private def box12112_23_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram289_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram289_left : Option (Grid 12) := box12112_23_gram289_leftRows.map Grid.ofRows
private theorem box12112_23_gram289_left_eq : splitChild? row12112Orientation.signs box12112_23_gram289_run0 0 0 3 6 (7006116209494) false = box12112_23_gram289_left := by decide +kernel

private def box12112_23_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram289_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram289_right : Option (Grid 12) := box12112_23_gram289_rightRows.map Grid.ofRows
private theorem box12112_23_gram289_right_eq : splitChild? row12112Orientation.signs box12112_23_gram289_run0 0 0 3 6 (7006116209494) true = box12112_23_gram289_right := by decide +kernel

private def box12112_23_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram289_left.bind (run row12112Orientation.signs 4 0x8673506376326032))).map Grid.toRows)
private def box12112_23_gram290_run0 : Option (Grid 12) := box12112_23_gram290_run0Rows.map Grid.ofRows
private theorem box12112_23_gram290_run0_eq : (box12112_23_gram289_left.bind (run row12112Orientation.signs 4 0x8673506376326032)) = box12112_23_gram290_run0 := by decide +kernel

private theorem box12112_23_gram290_run : box12112_23_gram289_left.bind (run row12112Orientation.signs 4 0x8673506376326032) = box12112_23_gram290_run0 :=
  box12112_23_gram290_run0_eq

private def box12112_23_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram290_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram290_left : Option (Grid 12) := box12112_23_gram290_leftRows.map Grid.ofRows
private theorem box12112_23_gram290_left_eq : splitChild? row12112Orientation.signs box12112_23_gram290_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram290_left := by decide +kernel

private def box12112_23_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram290_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram290_right : Option (Grid 12) := box12112_23_gram290_rightRows.map Grid.ofRows
private theorem box12112_23_gram290_right_eq : splitChild? row12112Orientation.signs box12112_23_gram290_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram290_right := by decide +kernel

private def box12112_23_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram290_left.bind (run row12112Orientation.signs 29 0x61946132649164818690648021303298619881969062805261325032849192719071918370639362927192867285768372837183815286328132))).map Grid.toRows)
private def box12112_23_gram291_run0 : Option (Grid 12) := box12112_23_gram291_run0Rows.map Grid.ofRows
private theorem box12112_23_gram291_run0_eq : (box12112_23_gram290_left.bind (run row12112Orientation.signs 29 0x61946132649164818690648021303298619881969062805261325032849192719071918370639362927192867285768372837183815286328132)) = box12112_23_gram291_run0 := by decide +kernel

private theorem box12112_23_gram291_run : box12112_23_gram290_left.bind (run row12112Orientation.signs 29 0x61946132649164818690648021303298619881969062805261325032849192719071918370639362927192867285768372837183815286328132) = box12112_23_gram291_run0 :=
  box12112_23_gram291_run0_eq

def box12112_23_gram291 : Tree 12 := .close 29 0x61946132649164818690648021303298619881969062805261325032849192719071918370639362927192867285768372837183815286328132
private theorem box12112_23_gram291_checked : box12112_23_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram290_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram291_run (by decide +kernel)

private def box12112_23_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram290_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b26375327285))).map Grid.toRows)
private def box12112_23_gram292_run0 : Option (Grid 12) := box12112_23_gram292_run0Rows.map Grid.ofRows
private theorem box12112_23_gram292_run0_eq : (box12112_23_gram290_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b26375327285)) = box12112_23_gram292_run0 := by decide +kernel

private theorem box12112_23_gram292_run : box12112_23_gram290_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b26375327285) = box12112_23_gram292_run0 :=
  box12112_23_gram292_run0_eq

private def box12112_23_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram292_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram292_left : Option (Grid 12) := box12112_23_gram292_leftRows.map Grid.ofRows
private theorem box12112_23_gram292_left_eq : splitChild? row12112Orientation.signs box12112_23_gram292_run0 0 0 2 3 (45447229548904) false = box12112_23_gram292_left := by decide +kernel

private def box12112_23_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram292_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram292_right : Option (Grid 12) := box12112_23_gram292_rightRows.map Grid.ofRows
private theorem box12112_23_gram292_right_eq : splitChild? row12112Orientation.signs box12112_23_gram292_run0 0 0 2 3 (45447229548904) true = box12112_23_gram292_right := by decide +kernel

private def box12112_23_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram292_left.bind (run row12112Orientation.signs 25 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_23_gram293_run0 : Option (Grid 12) := box12112_23_gram293_run0Rows.map Grid.ofRows
private theorem box12112_23_gram293_run0_eq : (box12112_23_gram292_left.bind (run row12112Orientation.signs 25 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b032503292712130)) = box12112_23_gram293_run0 := by decide +kernel

private theorem box12112_23_gram293_run : box12112_23_gram292_left.bind (run row12112Orientation.signs 25 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b032503292712130) = box12112_23_gram293_run0 :=
  box12112_23_gram293_run0_eq

def box12112_23_gram293 : Tree 12 := .close 25 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b063b3729362a0528052b8326532b13281325132b032503292712130
private theorem box12112_23_gram293_checked : box12112_23_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram292_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram293_run (by decide +kernel)

private def box12112_23_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram292_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram294_run0 : Option (Grid 12) := box12112_23_gram294_run0Rows.map Grid.ofRows
private theorem box12112_23_gram294_run0_eq : (box12112_23_gram292_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130)) = box12112_23_gram294_run0 := by decide +kernel

private theorem box12112_23_gram294_run : box12112_23_gram292_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130) = box12112_23_gram294_run0 :=
  box12112_23_gram294_run0_eq

def box12112_23_gram294 : Tree 12 := .close 13 0x805151bab1a5a1949183b56393626532b1328132513292712130
private theorem box12112_23_gram294_checked : box12112_23_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram292_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram294_run (by decide +kernel)

def box12112_23_gram292 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b26375327285 2 3 (45447229548904) box12112_23_gram293 box12112_23_gram294
private theorem box12112_23_gram292_checked : box12112_23_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram290_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram292_run box12112_23_gram292_left_eq box12112_23_gram292_right_eq box12112_23_gram293_checked box12112_23_gram294_checked

def box12112_23_gram290 : Tree 12 := .split 4 0x8673506376326032 2 8 (-151290085734444) box12112_23_gram291 box12112_23_gram292
private theorem box12112_23_gram290_checked : box12112_23_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram290_run box12112_23_gram290_left_eq box12112_23_gram290_right_eq box12112_23_gram291_checked box12112_23_gram292_checked

private def box12112_23_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram289_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532))).map Grid.toRows)
private def box12112_23_gram295_run0 : Option (Grid 12) := box12112_23_gram295_run0Rows.map Grid.ofRows
private theorem box12112_23_gram295_run0_eq : (box12112_23_gram289_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532)) = box12112_23_gram295_run0 := by decide +kernel

private theorem box12112_23_gram295_run : box12112_23_gram289_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532) = box12112_23_gram295_run0 :=
  box12112_23_gram295_run0_eq

private def box12112_23_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram295_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram295_left : Option (Grid 12) := box12112_23_gram295_leftRows.map Grid.ofRows
private theorem box12112_23_gram295_left_eq : splitChild? row12112Orientation.signs box12112_23_gram295_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram295_left := by decide +kernel

private def box12112_23_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram295_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram295_right : Option (Grid 12) := box12112_23_gram295_rightRows.map Grid.ofRows
private theorem box12112_23_gram295_right_eq : splitChild? row12112Orientation.signs box12112_23_gram295_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram295_right := by decide +kernel

private def box12112_23_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram295_left.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a152a2b1b3215120b1a57285a1949183b56353825082b1328132))).map Grid.toRows)
private def box12112_23_gram296_run0 : Option (Grid 12) := box12112_23_gram296_run0Rows.map Grid.ofRows
private theorem box12112_23_gram296_run0_eq : (box12112_23_gram295_left.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a152a2b1b3215120b1a57285a1949183b56353825082b1328132)) = box12112_23_gram296_run0 := by decide +kernel

private theorem box12112_23_gram296_run : box12112_23_gram295_left.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a152a2b1b3215120b1a57285a1949183b56353825082b1328132) = box12112_23_gram296_run0 :=
  box12112_23_gram296_run0_eq

def box12112_23_gram296 : Tree 12 := .close 17 0x51bab1a5b563b372a152a2b1b3215120b1a57285a1949183b56353825082b1328132
private theorem box12112_23_gram296_checked : box12112_23_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram296_run (by decide +kernel)

private def box12112_23_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram295_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37271327285b263b37275327285))).map Grid.toRows)
private def box12112_23_gram297_run0 : Option (Grid 12) := box12112_23_gram297_run0Rows.map Grid.ofRows
private theorem box12112_23_gram297_run0_eq : (box12112_23_gram295_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37271327285b263b37275327285)) = box12112_23_gram297_run0 := by decide +kernel

private theorem box12112_23_gram297_run : box12112_23_gram295_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37271327285b263b37275327285) = box12112_23_gram297_run0 :=
  box12112_23_gram297_run0_eq

private def box12112_23_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram297_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram297_left : Option (Grid 12) := box12112_23_gram297_leftRows.map Grid.ofRows
private theorem box12112_23_gram297_left_eq : splitChild? row12112Orientation.signs box12112_23_gram297_run0 0 0 2 3 (45447229548904) false = box12112_23_gram297_left := by decide +kernel

private def box12112_23_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram297_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram297_right : Option (Grid 12) := box12112_23_gram297_rightRows.map Grid.ofRows
private theorem box12112_23_gram297_right_eq : splitChild? row12112Orientation.signs box12112_23_gram297_run0 0 0 2 3 (45447229548904) true = box12112_23_gram297_right := by decide +kernel

private def box12112_23_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram297_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram298_run0 : Option (Grid 12) := box12112_23_gram298_run0Rows.map Grid.ofRows
private theorem box12112_23_gram298_run0_eq : (box12112_23_gram297_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130)) = box12112_23_gram298_run0 := by decide +kernel

private theorem box12112_23_gram298_run : box12112_23_gram297_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b37293626532b1328132513292712130) = box12112_23_gram298_run0 :=
  box12112_23_gram298_run0_eq

def box12112_23_gram298 : Tree 12 := .close 12 0xb1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_23_gram298_checked : box12112_23_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram297_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram298_run (by decide +kernel)

private def box12112_23_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram297_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130))).map Grid.toRows)
private def box12112_23_gram299_run0 : Option (Grid 12) := box12112_23_gram299_run0Rows.map Grid.ofRows
private theorem box12112_23_gram299_run0_eq : (box12112_23_gram297_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130)) = box12112_23_gram299_run0 := by decide +kernel

private theorem box12112_23_gram299_run : box12112_23_gram297_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130) = box12112_23_gram299_run0 :=
  box12112_23_gram299_run0_eq

def box12112_23_gram299 : Tree 12 := .close 8 0xb1a5a1949183b563b132813251322130
private theorem box12112_23_gram299_checked : box12112_23_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram297_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram299_run (by decide +kernel)

def box12112_23_gram297 : Tree 12 := .split 10 0xb263b372b263b37271327285b263b37275327285 2 3 (45447229548904) box12112_23_gram298 box12112_23_gram299
private theorem box12112_23_gram297_checked : box12112_23_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram297_run box12112_23_gram297_left_eq box12112_23_gram297_right_eq box12112_23_gram298_checked box12112_23_gram299_checked

def box12112_23_gram295 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532 2 8 (-151290085734444) box12112_23_gram296 box12112_23_gram297
private theorem box12112_23_gram295_checked : box12112_23_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram295_run box12112_23_gram295_left_eq box12112_23_gram295_right_eq box12112_23_gram296_checked box12112_23_gram297_checked

def box12112_23_gram289 : Tree 12 := .split 14 0x7285753272857532728575327285752172837263b162613251322130 3 6 (7006116209494) box12112_23_gram290 box12112_23_gram295
private theorem box12112_23_gram289_checked : box12112_23_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram275_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram289_run box12112_23_gram289_left_eq box12112_23_gram289_right_eq box12112_23_gram290_checked box12112_23_gram295_checked

def box12112_23_gram275 : Tree 12 := .split 0 0x0 2 3 (38978760866757) box12112_23_gram276 box12112_23_gram289
private theorem box12112_23_gram275_checked : box12112_23_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram275_run box12112_23_gram275_left_eq box12112_23_gram275_right_eq box12112_23_gram276_checked box12112_23_gram289_checked

private def box12112_23_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram274_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_23_gram300_run0 : Option (Grid 12) := box12112_23_gram300_run0Rows.map Grid.ofRows
private theorem box12112_23_gram300_run0_eq : (box12112_23_gram274_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_23_gram300_run0 := by decide +kernel

private theorem box12112_23_gram300_run : box12112_23_gram274_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_23_gram300_run0 :=
  box12112_23_gram300_run0_eq

private def box12112_23_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram300_run0 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram300_left : Option (Grid 12) := box12112_23_gram300_leftRows.map Grid.ofRows
private theorem box12112_23_gram300_left_eq : splitChild? row12112Orientation.signs box12112_23_gram300_run0 0 0 2 3 (38978760866757) false = box12112_23_gram300_left := by decide +kernel

private def box12112_23_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram300_run0 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram300_right : Option (Grid 12) := box12112_23_gram300_rightRows.map Grid.ofRows
private theorem box12112_23_gram300_right_eq : splitChild? row12112Orientation.signs box12112_23_gram300_run0 0 0 2 3 (38978760866757) true = box12112_23_gram300_right := by decide +kernel

private def box12112_23_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram300_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a341423143b24251431054baa152b43242514051431054baa2b8b387a8b5a3b5a265b873b563b263b832405154bab387b873b563b2635163b372b83265325132a3b65386b263b3726532b1305386b263b063b372653242105386b27676837283726386326532613250322130))).map Grid.toRows)
private def box12112_23_gram301_run0 : Option (Grid 12) := box12112_23_gram301_run0Rows.map Grid.ofRows
private theorem box12112_23_gram301_run0_eq : (box12112_23_gram300_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a341423143b24251431054baa152b43242514051431054baa2b8b387a8b5a3b5a265b873b563b263b832405154bab387b873b563b2635163b372b83265325132a3b65386b263b3726532b1305386b263b063b372653242105386b27676837283726386326532613250322130)) = box12112_23_gram301_run0 := by decide +kernel

private def box12112_23_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram301_run0.bind (run row12112Orientation.signs 27 0x51bab1a4b432b132a132a341423143b24251431054baa152b43242514051431054baa2b8b387a8b5a3b5a265b873b563b263b8324051))).map Grid.toRows)
private def box12112_23_gram301_run32 : Option (Grid 12) := box12112_23_gram301_run32Rows.map Grid.ofRows
private theorem box12112_23_gram301_run32_eq : (box12112_23_gram301_run0.bind (run row12112Orientation.signs 27 0x51bab1a4b432b132a132a341423143b24251431054baa152b43242514051431054baa2b8b387a8b5a3b5a265b873b563b263b8324051)) = box12112_23_gram301_run32 := by decide +kernel

private theorem box12112_23_gram301_run : box12112_23_gram300_left.bind (run row12112Orientation.signs 59 0x51bab1a4b432b132a132a341423143b24251431054baa152b43242514051431054baa2b8b387a8b5a3b5a265b873b563b263b832405154bab387b873b563b2635163b372b83265325132a3b65386b263b3726532b1305386b263b063b372653242105386b27676837283726386326532613250322130) = box12112_23_gram301_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x51bab1a4b432b132a132a341423143b24251431054baa152b43242514051431054baa2b8b387a8b5a3b5a265b873b563b263b832405154bab387b873b563b2635163b372b83265325132a3b65386b263b3726532b1305386b263b063b372653242105386b27676837283726386326532613250322130 box12112_23_gram301_run0_eq (box12112_23_gram301_run32_eq)

def box12112_23_gram301 : Tree 12 := .close 59 0x51bab1a4b432b132a132a341423143b24251431054baa152b43242514051431054baa2b8b387a8b5a3b5a265b873b563b263b832405154bab387b873b563b2635163b372b83265325132a3b65386b263b3726532b1305386b263b063b372653242105386b27676837283726386326532613250322130
private theorem box12112_23_gram301_checked : box12112_23_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram301_run (by decide +kernel)

private def box12112_23_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram300_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_23_gram302_run0 : Option (Grid 12) := box12112_23_gram302_run0Rows.map Grid.ofRows
private theorem box12112_23_gram302_run0_eq : (box12112_23_gram300_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_23_gram302_run0 := by decide +kernel

private theorem box12112_23_gram302_run : box12112_23_gram300_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_23_gram302_run0 :=
  box12112_23_gram302_run0_eq

private def box12112_23_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram302_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram302_left : Option (Grid 12) := box12112_23_gram302_leftRows.map Grid.ofRows
private theorem box12112_23_gram302_left_eq : splitChild? row12112Orientation.signs box12112_23_gram302_run0 0 0 3 6 (7006116209494) false = box12112_23_gram302_left := by decide +kernel

private def box12112_23_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram302_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram302_right : Option (Grid 12) := box12112_23_gram302_rightRows.map Grid.ofRows
private theorem box12112_23_gram302_right_eq : splitChild? row12112Orientation.signs box12112_23_gram302_run0 0 0 3 6 (7006116209494) true = box12112_23_gram302_right := by decide +kernel

private def box12112_23_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram302_left.bind (run row12112Orientation.signs 12 0xb263b372b263b163b3727283b26372b6b3767683b2638632))).map Grid.toRows)
private def box12112_23_gram303_run0 : Option (Grid 12) := box12112_23_gram303_run0Rows.map Grid.ofRows
private theorem box12112_23_gram303_run0_eq : (box12112_23_gram302_left.bind (run row12112Orientation.signs 12 0xb263b372b263b163b3727283b26372b6b3767683b2638632)) = box12112_23_gram303_run0 := by decide +kernel

private theorem box12112_23_gram303_run : box12112_23_gram302_left.bind (run row12112Orientation.signs 12 0xb263b372b263b163b3727283b26372b6b3767683b2638632) = box12112_23_gram303_run0 :=
  box12112_23_gram303_run0_eq

private def box12112_23_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram303_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram303_left : Option (Grid 12) := box12112_23_gram303_leftRows.map Grid.ofRows
private theorem box12112_23_gram303_left_eq : splitChild? row12112Orientation.signs box12112_23_gram303_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram303_left := by decide +kernel

private def box12112_23_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram303_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram303_right : Option (Grid 12) := box12112_23_gram303_rightRows.map Grid.ofRows
private theorem box12112_23_gram303_right_eq : splitChild? row12112Orientation.signs box12112_23_gram303_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram303_right := by decide +kernel

private def box12112_23_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram303_left.bind (run row12112Orientation.signs 7 0xa285a8b5b873b563b37265327283))).map Grid.toRows)
private def box12112_23_gram304_run0 : Option (Grid 12) := box12112_23_gram304_run0Rows.map Grid.ofRows
private theorem box12112_23_gram304_run0_eq : (box12112_23_gram303_left.bind (run row12112Orientation.signs 7 0xa285a8b5b873b563b37265327283)) = box12112_23_gram304_run0 := by decide +kernel

private theorem box12112_23_gram304_run : box12112_23_gram303_left.bind (run row12112Orientation.signs 7 0xa285a8b5b873b563b37265327283) = box12112_23_gram304_run0 :=
  box12112_23_gram304_run0_eq

private def box12112_23_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram304_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram304_left : Option (Grid 12) := box12112_23_gram304_leftRows.map Grid.ofRows
private theorem box12112_23_gram304_left_eq : splitChild? row12112Orientation.signs box12112_23_gram304_run0 0 0 2 3 (45447229548904) false = box12112_23_gram304_left := by decide +kernel

private def box12112_23_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram304_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram304_right : Option (Grid 12) := box12112_23_gram304_rightRows.map Grid.ofRows
private theorem box12112_23_gram304_right_eq : splitChild? row12112Orientation.signs box12112_23_gram304_run0 0 0 2 3 (45447229548904) true = box12112_23_gram304_right := by decide +kernel

private def box12112_23_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram304_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram305_run0 : Option (Grid 12) := box12112_23_gram305_run0Rows.map Grid.ofRows
private theorem box12112_23_gram305_run0_eq : (box12112_23_gram304_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130)) = box12112_23_gram305_run0 := by decide +kernel

private theorem box12112_23_gram305_run : box12112_23_gram304_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130) = box12112_23_gram305_run0 :=
  box12112_23_gram305_run0_eq

def box12112_23_gram305 : Tree 12 := .close 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130
private theorem box12112_23_gram305_checked : box12112_23_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram305_run (by decide +kernel)

private def box12112_23_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram304_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram306_run0 : Option (Grid 12) := box12112_23_gram306_run0Rows.map Grid.ofRows
private theorem box12112_23_gram306_run0_eq : (box12112_23_gram304_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_23_gram306_run0 := by decide +kernel

private theorem box12112_23_gram306_run : box12112_23_gram304_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_23_gram306_run0 :=
  box12112_23_gram306_run0_eq

def box12112_23_gram306 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_23_gram306_checked : box12112_23_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram306_run (by decide +kernel)

def box12112_23_gram304 : Tree 12 := .split 7 0xa285a8b5b873b563b37265327283 2 3 (45447229548904) box12112_23_gram305 box12112_23_gram306
private theorem box12112_23_gram304_checked : box12112_23_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram303_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram304_run box12112_23_gram304_left_eq box12112_23_gram304_right_eq box12112_23_gram305_checked box12112_23_gram306_checked

private def box12112_23_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram303_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a1526532b13271325132a2b85386a8b57283b873b5635382b372b8328632))).map Grid.toRows)
private def box12112_23_gram307_run0 : Option (Grid 12) := box12112_23_gram307_run0Rows.map Grid.ofRows
private theorem box12112_23_gram307_run0_eq : (box12112_23_gram303_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a1526532b13271325132a2b85386a8b57283b873b5635382b372b8328632)) = box12112_23_gram307_run0 := by decide +kernel

private theorem box12112_23_gram307_run : box12112_23_gram303_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372a1526532b13271325132a2b85386a8b57283b873b5635382b372b8328632) = box12112_23_gram307_run0 :=
  box12112_23_gram307_run0_eq

def box12112_23_gram307 : Tree 12 := .close 20 0x21b7b1a5b563b263b372a1526532b13271325132a2b85386a8b57283b873b5635382b372b8328632
private theorem box12112_23_gram307_checked : box12112_23_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram303_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram307_run (by decide +kernel)

def box12112_23_gram303 : Tree 12 := .split 12 0xb263b372b263b163b3727283b26372b6b3767683b2638632 2 8 (-128517674419538) box12112_23_gram304 box12112_23_gram307
private theorem box12112_23_gram303_checked : box12112_23_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram302_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram303_run box12112_23_gram303_left_eq box12112_23_gram303_right_eq box12112_23_gram304_checked box12112_23_gram307_checked

private def box12112_23_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram302_right.bind (run row12112Orientation.signs 32 0xa3b6a8b5b563b2637263a653b372a28576b3b873b2637263b37276b3b2637263b37276b3b2637263b372513276b3b263b37265325386b263b37265325386b263b163b376768372837263816386327683865265326132))).map Grid.toRows)
private def box12112_23_gram308_run0 : Option (Grid 12) := box12112_23_gram308_run0Rows.map Grid.ofRows
private theorem box12112_23_gram308_run0_eq : (box12112_23_gram302_right.bind (run row12112Orientation.signs 32 0xa3b6a8b5b563b2637263a653b372a28576b3b873b2637263b37276b3b2637263b37276b3b2637263b372513276b3b263b37265325386b263b37265325386b263b163b376768372837263816386327683865265326132)) = box12112_23_gram308_run0 := by decide +kernel

private def box12112_23_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram308_run0.bind (run row12112Orientation.signs 11 0xa3b6a8b5b563b2637263a653b372a28576b3b873b263))).map Grid.toRows)
private def box12112_23_gram308_run32 : Option (Grid 12) := box12112_23_gram308_run32Rows.map Grid.ofRows
private theorem box12112_23_gram308_run32_eq : (box12112_23_gram308_run0.bind (run row12112Orientation.signs 11 0xa3b6a8b5b563b2637263a653b372a28576b3b873b263)) = box12112_23_gram308_run32 := by decide +kernel

private theorem box12112_23_gram308_run : box12112_23_gram302_right.bind (run row12112Orientation.signs 43 0xa3b6a8b5b563b2637263a653b372a28576b3b873b2637263b37276b3b2637263b37276b3b2637263b372513276b3b263b37265325386b263b37265325386b263b163b376768372837263816386327683865265326132) = box12112_23_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xa3b6a8b5b563b2637263a653b372a28576b3b873b2637263b37276b3b2637263b37276b3b2637263b372513276b3b263b37265325386b263b37265325386b263b163b376768372837263816386327683865265326132 box12112_23_gram308_run0_eq (box12112_23_gram308_run32_eq)

private def box12112_23_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram308_run32 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram308_left : Option (Grid 12) := box12112_23_gram308_leftRows.map Grid.ofRows
private theorem box12112_23_gram308_left_eq : splitChild? row12112Orientation.signs box12112_23_gram308_run32 0 0 2 8 (-128517674419538) false = box12112_23_gram308_left := by decide +kernel

private def box12112_23_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram308_run32 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram308_right : Option (Grid 12) := box12112_23_gram308_rightRows.map Grid.ofRows
private theorem box12112_23_gram308_right_eq : splitChild? row12112Orientation.signs box12112_23_gram308_run32 0 0 2 8 (-128517674419538) true = box12112_23_gram308_right := by decide +kernel

private def box12112_23_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram308_left.bind (run row12112Orientation.signs 21 0x81528132825151bab1a5b563b372a152b132a2b8a8b5b873b563b263b372b83265325132728353828132))).map Grid.toRows)
private def box12112_23_gram309_run0 : Option (Grid 12) := box12112_23_gram309_run0Rows.map Grid.ofRows
private theorem box12112_23_gram309_run0_eq : (box12112_23_gram308_left.bind (run row12112Orientation.signs 21 0x81528132825151bab1a5b563b372a152b132a2b8a8b5b873b563b263b372b83265325132728353828132)) = box12112_23_gram309_run0 := by decide +kernel

private theorem box12112_23_gram309_run : box12112_23_gram308_left.bind (run row12112Orientation.signs 21 0x81528132825151bab1a5b563b372a152b132a2b8a8b5b873b563b263b372b83265325132728353828132) = box12112_23_gram309_run0 :=
  box12112_23_gram309_run0_eq

def box12112_23_gram309 : Tree 12 := .close 21 0x81528132825151bab1a5b563b372a152b132a2b8a8b5b873b563b263b372b83265325132728353828132
private theorem box12112_23_gram309_checked : box12112_23_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram308_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram309_run (by decide +kernel)

private def box12112_23_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram308_right.bind (run row12112Orientation.signs 15 0x51baa186a8b5b1a5b873b563a6535382a1825182b372b8328632b1328132))).map Grid.toRows)
private def box12112_23_gram310_run0 : Option (Grid 12) := box12112_23_gram310_run0Rows.map Grid.ofRows
private theorem box12112_23_gram310_run0_eq : (box12112_23_gram308_right.bind (run row12112Orientation.signs 15 0x51baa186a8b5b1a5b873b563a6535382a1825182b372b8328632b1328132)) = box12112_23_gram310_run0 := by decide +kernel

private theorem box12112_23_gram310_run : box12112_23_gram308_right.bind (run row12112Orientation.signs 15 0x51baa186a8b5b1a5b873b563a6535382a1825182b372b8328632b1328132) = box12112_23_gram310_run0 :=
  box12112_23_gram310_run0_eq

def box12112_23_gram310 : Tree 12 := .close 15 0x51baa186a8b5b1a5b873b563a6535382a1825182b372b8328632b1328132
private theorem box12112_23_gram310_checked : box12112_23_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram308_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram310_run (by decide +kernel)

def box12112_23_gram308 : Tree 12 := .split 43 0xa3b6a8b5b563b2637263a653b372a28576b3b873b2637263b37276b3b2637263b37276b3b2637263b372513276b3b263b37265325386b263b37265325386b263b163b376768372837263816386327683865265326132 2 8 (-128517674419538) box12112_23_gram309 box12112_23_gram310
private theorem box12112_23_gram308_checked : box12112_23_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram308_run box12112_23_gram308_left_eq box12112_23_gram308_right_eq box12112_23_gram309_checked box12112_23_gram310_checked

def box12112_23_gram302 : Tree 12 := .split 1 0x2130 3 6 (7006116209494) box12112_23_gram303 box12112_23_gram308
private theorem box12112_23_gram302_checked : box12112_23_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram300_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram302_run box12112_23_gram302_left_eq box12112_23_gram302_right_eq box12112_23_gram303_checked box12112_23_gram308_checked

def box12112_23_gram300 : Tree 12 := .split 1 0x8652 2 3 (38978760866757) box12112_23_gram301 box12112_23_gram302
private theorem box12112_23_gram300_checked : box12112_23_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram274_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram300_run box12112_23_gram300_left_eq box12112_23_gram300_right_eq box12112_23_gram301_checked box12112_23_gram302_checked

def box12112_23_gram274 : Tree 12 := .split 4 0x5163516265326132 2 8 (-139903880076991) box12112_23_gram275 box12112_23_gram300
theorem box12112_23_gram274_checked : box12112_23_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram220_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram274_run box12112_23_gram274_left_eq box12112_23_gram274_right_eq box12112_23_gram275_checked box12112_23_gram300_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
