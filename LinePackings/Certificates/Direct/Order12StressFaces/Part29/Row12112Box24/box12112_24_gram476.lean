module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_24_gram476_run0 : Option (Grid 12) := box12112_24_gram476_run0Rows.map Grid.ofRows
private theorem box12112_24_gram476_run0_eq : (box12112_24_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_24_gram476_run0 := by decide +kernel

private theorem box12112_24_gram476_run : box12112_24_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_24_gram476_run0 :=
  box12112_24_gram476_run0_eq

private def box12112_24_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram476_run0 0 0 3 6 (-4380063903354) false).map Grid.toRows)
private def box12112_24_gram476_left : Option (Grid 12) := box12112_24_gram476_leftRows.map Grid.ofRows
private theorem box12112_24_gram476_left_eq : splitChild? row12112Orientation.signs box12112_24_gram476_run0 0 0 3 6 (-4380063903354) false = box12112_24_gram476_left := by decide +kernel

private def box12112_24_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram476_run0 0 0 3 6 (-4380063903354) true).map Grid.toRows)
private def box12112_24_gram476_right : Option (Grid 12) := box12112_24_gram476_rightRows.map Grid.ofRows
private theorem box12112_24_gram476_right_eq : splitChild? row12112Orientation.signs box12112_24_gram476_run0 0 0 3 6 (-4380063903354) true = box12112_24_gram476_right := by decide +kernel

private def box12112_24_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram476_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_24_gram477_run0 : Option (Grid 12) := box12112_24_gram477_run0Rows.map Grid.ofRows
private theorem box12112_24_gram477_run0_eq : (box12112_24_gram476_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_24_gram477_run0 := by decide +kernel

private theorem box12112_24_gram477_run : box12112_24_gram476_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_24_gram477_run0 :=
  box12112_24_gram477_run0_eq

private def box12112_24_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram477_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram477_left : Option (Grid 12) := box12112_24_gram477_leftRows.map Grid.ofRows
private theorem box12112_24_gram477_left_eq : splitChild? row12112Orientation.signs box12112_24_gram477_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram477_left := by decide +kernel

private def box12112_24_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram477_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram477_right : Option (Grid 12) := box12112_24_gram477_rightRows.map Grid.ofRows
private theorem box12112_24_gram477_right_eq : splitChild? row12112Orientation.signs box12112_24_gram477_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram477_right := by decide +kernel

private def box12112_24_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram477_left.bind (run row12112Orientation.signs 5 0x51838132768381638632))).map Grid.toRows)
private def box12112_24_gram478_run0 : Option (Grid 12) := box12112_24_gram478_run0Rows.map Grid.ofRows
private theorem box12112_24_gram478_run0_eq : (box12112_24_gram477_left.bind (run row12112Orientation.signs 5 0x51838132768381638632)) = box12112_24_gram478_run0 := by decide +kernel

private theorem box12112_24_gram478_run : box12112_24_gram477_left.bind (run row12112Orientation.signs 5 0x51838132768381638632) = box12112_24_gram478_run0 :=
  box12112_24_gram478_run0_eq

private def box12112_24_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram478_run0 0 0 2 3 (42535658908572) false).map Grid.toRows)
private def box12112_24_gram478_left : Option (Grid 12) := box12112_24_gram478_leftRows.map Grid.ofRows
private theorem box12112_24_gram478_left_eq : splitChild? row12112Orientation.signs box12112_24_gram478_run0 0 0 2 3 (42535658908572) false = box12112_24_gram478_left := by decide +kernel

private def box12112_24_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram478_run0 0 0 2 3 (42535658908572) true).map Grid.toRows)
private def box12112_24_gram478_right : Option (Grid 12) := box12112_24_gram478_rightRows.map Grid.ofRows
private theorem box12112_24_gram478_right_eq : splitChild? row12112Orientation.signs box12112_24_gram478_run0 0 0 2 3 (42535658908572) true = box12112_24_gram478_right := by decide +kernel

private def box12112_24_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram478_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13242514310b387549695865386a8b5a26576b3b873b273b563b263b832653251324031b387b873b173b863b2635163b37243815386b27676837283b2638632653281322130))).map Grid.toRows)
private def box12112_24_gram479_run0 : Option (Grid 12) := box12112_24_gram479_run0Rows.map Grid.ofRows
private theorem box12112_24_gram479_run0_eq : (box12112_24_gram478_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13242514310b387549695865386a8b5a26576b3b873b273b563b263b832653251324031b387b873b173b863b2635163b37243815386b27676837283b2638632653281322130)) = box12112_24_gram479_run0 := by decide +kernel

private def box12112_24_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram479_run0.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13242514310))).map Grid.toRows)
private def box12112_24_gram479_run32 : Option (Grid 12) := box12112_24_gram479_run32Rows.map Grid.ofRows
private theorem box12112_24_gram479_run32_eq : (box12112_24_gram479_run0.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13242514310)) = box12112_24_gram479_run32 := by decide +kernel

private theorem box12112_24_gram479_run : box12112_24_gram478_left.bind (run row12112Orientation.signs 50 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13242514310b387549695865386a8b5a26576b3b873b273b563b263b832653251324031b387b873b173b863b2635163b37243815386b27676837283b2638632653281322130) = box12112_24_gram479_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13242514310b387549695865386a8b5a26576b3b873b273b563b263b832653251324031b387b873b173b863b2635163b37243815386b27676837283b2638632653281322130 box12112_24_gram479_run0_eq (box12112_24_gram479_run32_eq)

def box12112_24_gram479 : Tree 12 := .close 50 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13242514310b387549695865386a8b5a26576b3b873b273b563b263b832653251324031b387b873b173b863b2635163b37243815386b27676837283b2638632653281322130
private theorem box12112_24_gram479_checked : box12112_24_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram478_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram479_run (by decide +kernel)

private def box12112_24_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram478_right.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b263b372b2767283b263b162813261322130))).map Grid.toRows)
private def box12112_24_gram480_run0 : Option (Grid 12) := box12112_24_gram480_run0Rows.map Grid.ofRows
private theorem box12112_24_gram480_run0_eq : (box12112_24_gram478_right.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b263b372b2767283b263b162813261322130)) = box12112_24_gram480_run0 := by decide +kernel

private def box12112_24_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram480_run0.bind (run row12112Orientation.signs 9 0xb387b873b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_24_gram480_run32 : Option (Grid 12) := box12112_24_gram480_run32Rows.map Grid.ofRows
private theorem box12112_24_gram480_run32_eq : (box12112_24_gram480_run0.bind (run row12112Orientation.signs 9 0xb387b873b832b387b873b263b832b387b873)) = box12112_24_gram480_run32 := by decide +kernel

private theorem box12112_24_gram480_run : box12112_24_gram478_right.bind (run row12112Orientation.signs 41 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b263b372b2767283b263b162813261322130) = box12112_24_gram480_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b263b372b2767283b263b162813261322130 box12112_24_gram480_run0_eq (box12112_24_gram480_run32_eq)

private def box12112_24_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram480_run32 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram480_left : Option (Grid 12) := box12112_24_gram480_leftRows.map Grid.ofRows
private theorem box12112_24_gram480_left_eq : splitChild? row12112Orientation.signs box12112_24_gram480_run32 0 0 3 6 (-16201502563272) false = box12112_24_gram480_left := by decide +kernel

private def box12112_24_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram480_run32 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram480_right : Option (Grid 12) := box12112_24_gram480_rightRows.map Grid.ofRows
private theorem box12112_24_gram480_right_eq : splitChild? row12112Orientation.signs box12112_24_gram480_run32 0 0 3 6 (-16201502563272) true = box12112_24_gram480_right := by decide +kernel

private def box12112_24_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram480_left.bind (run row12112Orientation.signs 1 0x76b3))).map Grid.toRows)
private def box12112_24_gram481_run0 : Option (Grid 12) := box12112_24_gram481_run0Rows.map Grid.ofRows
private theorem box12112_24_gram481_run0_eq : (box12112_24_gram480_left.bind (run row12112Orientation.signs 1 0x76b3)) = box12112_24_gram481_run0 := by decide +kernel

private theorem box12112_24_gram481_run : box12112_24_gram480_left.bind (run row12112Orientation.signs 1 0x76b3) = box12112_24_gram481_run0 :=
  box12112_24_gram481_run0_eq

private def box12112_24_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram481_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram481_left : Option (Grid 12) := box12112_24_gram481_leftRows.map Grid.ofRows
private theorem box12112_24_gram481_left_eq : splitChild? row12112Orientation.signs box12112_24_gram481_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram481_left := by decide +kernel

private def box12112_24_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram481_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram481_right : Option (Grid 12) := box12112_24_gram481_rightRows.map Grid.ofRows
private theorem box12112_24_gram481_right_eq : splitChild? row12112Orientation.signs box12112_24_gram481_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram481_right := by decide +kernel

private def box12112_24_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram481_left.bind (run row12112Orientation.signs 7 0xa285a8b5b5637263658253826532))).map Grid.toRows)
private def box12112_24_gram482_run0 : Option (Grid 12) := box12112_24_gram482_run0Rows.map Grid.ofRows
private theorem box12112_24_gram482_run0_eq : (box12112_24_gram481_left.bind (run row12112Orientation.signs 7 0xa285a8b5b5637263658253826532)) = box12112_24_gram482_run0 := by decide +kernel

private theorem box12112_24_gram482_run : box12112_24_gram481_left.bind (run row12112Orientation.signs 7 0xa285a8b5b5637263658253826532) = box12112_24_gram482_run0 :=
  box12112_24_gram482_run0_eq

private def box12112_24_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram482_run0 0 0 2 3 (50509407620629) false).map Grid.toRows)
private def box12112_24_gram482_left : Option (Grid 12) := box12112_24_gram482_leftRows.map Grid.ofRows
private theorem box12112_24_gram482_left_eq : splitChild? row12112Orientation.signs box12112_24_gram482_run0 0 0 2 3 (50509407620629) false = box12112_24_gram482_left := by decide +kernel

private def box12112_24_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram482_run0 0 0 2 3 (50509407620629) true).map Grid.toRows)
private def box12112_24_gram482_right : Option (Grid 12) := box12112_24_gram482_rightRows.map Grid.ofRows
private theorem box12112_24_gram482_right_eq : splitChild? row12112Orientation.signs box12112_24_gram482_run0 0 0 2 3 (50509407620629) true = box12112_24_gram482_right := by decide +kernel

private def box12112_24_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram482_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b26353825182a15265328132713251322130))).map Grid.toRows)
private def box12112_24_gram483_run0 : Option (Grid 12) := box12112_24_gram483_run0Rows.map Grid.ofRows
private theorem box12112_24_gram483_run0_eq : (box12112_24_gram482_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b26353825182a15265328132713251322130)) = box12112_24_gram483_run0 := by decide +kernel

private theorem box12112_24_gram483_run : box12112_24_gram482_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b26353825182a15265328132713251322130) = box12112_24_gram483_run0 :=
  box12112_24_gram483_run0_eq

def box12112_24_gram483 : Tree 12 := .close 13 0x21b7b1a57283b563b26353825182a15265328132713251322130
private theorem box12112_24_gram483_checked : box12112_24_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram483_run (by decide +kernel)

private def box12112_24_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram482_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563538291825182a15265328132713251322130))).map Grid.toRows)
private def box12112_24_gram484_run0 : Option (Grid 12) := box12112_24_gram484_run0Rows.map Grid.ofRows
private theorem box12112_24_gram484_run0_eq : (box12112_24_gram482_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563538291825182a15265328132713251322130)) = box12112_24_gram484_run0 := by decide +kernel

private theorem box12112_24_gram484_run : box12112_24_gram482_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563538291825182a15265328132713251322130) = box12112_24_gram484_run0 :=
  box12112_24_gram484_run0_eq

def box12112_24_gram484 : Tree 12 := .close 14 0x21b7b1a5a1947283b563538291825182a15265328132713251322130
private theorem box12112_24_gram484_checked : box12112_24_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram482_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram484_run (by decide +kernel)

def box12112_24_gram482 : Tree 12 := .split 7 0xa285a8b5b5637263658253826532 2 3 (50509407620629) box12112_24_gram483 box12112_24_gram484
private theorem box12112_24_gram482_checked : box12112_24_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram481_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram482_run box12112_24_gram482_left_eq box12112_24_gram482_right_eq box12112_24_gram483_checked box12112_24_gram484_checked

private def box12112_24_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram481_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b5637563a18275326532b13271325132b3875386a8b5a26572838673b5636582b832863265328132))).map Grid.toRows)
private def box12112_24_gram485_run0 : Option (Grid 12) := box12112_24_gram485_run0Rows.map Grid.ofRows
private theorem box12112_24_gram485_run0_eq : (box12112_24_gram481_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b5637563a18275326532b13271325132b3875386a8b5a26572838673b5636582b832863265328132)) = box12112_24_gram485_run0 := by decide +kernel

private theorem box12112_24_gram485_run : box12112_24_gram481_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b5637563a18275326532b13271325132b3875386a8b5a26572838673b5636582b832863265328132) = box12112_24_gram485_run0 :=
  box12112_24_gram485_run0_eq

def box12112_24_gram485 : Tree 12 := .close 27 0x51baa1b8a187a8b5a7b5b1a5b873b5637563a18275326532b13271325132b3875386a8b5a26572838673b5636582b832863265328132
private theorem box12112_24_gram485_checked : box12112_24_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram485_run (by decide +kernel)

def box12112_24_gram481 : Tree 12 := .split 1 0x76b3 2 8 (-106133392324147) box12112_24_gram482 box12112_24_gram485
private theorem box12112_24_gram481_checked : box12112_24_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram481_run box12112_24_gram481_left_eq box12112_24_gram481_right_eq box12112_24_gram482_checked box12112_24_gram485_checked

private def box12112_24_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram480_right.bind (run row12112Orientation.signs 32 0x523151baa1b85386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b873b863b26386326532))).map Grid.toRows)
private def box12112_24_gram486_run0 : Option (Grid 12) := box12112_24_gram486_run0Rows.map Grid.ofRows
private theorem box12112_24_gram486_run0_eq : (box12112_24_gram480_right.bind (run row12112Orientation.signs 32 0x523151baa1b85386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b873b863b26386326532)) = box12112_24_gram486_run0 := by decide +kernel

private def box12112_24_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram486_run0.bind (run row12112Orientation.signs 6 0x523151baa1b85386b1a58673))).map Grid.toRows)
private def box12112_24_gram486_run32 : Option (Grid 12) := box12112_24_gram486_run32Rows.map Grid.ofRows
private theorem box12112_24_gram486_run32_eq : (box12112_24_gram486_run0.bind (run row12112Orientation.signs 6 0x523151baa1b85386b1a58673)) = box12112_24_gram486_run32 := by decide +kernel

private theorem box12112_24_gram486_run : box12112_24_gram480_right.bind (run row12112Orientation.signs 38 0x523151baa1b85386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b873b863b26386326532) = box12112_24_gram486_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x523151baa1b85386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b873b863b26386326532 box12112_24_gram486_run0_eq (box12112_24_gram486_run32_eq)

def box12112_24_gram486 : Tree 12 := .close 38 0x523151baa1b85386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b8738673b563b263b8326532b387538676b3b8738673b263b8326532b387538676b3b873b863b26386326532
private theorem box12112_24_gram486_checked : box12112_24_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram480_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram486_run (by decide +kernel)

def box12112_24_gram480 : Tree 12 := .split 41 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b263b372b2767283b263b162813261322130 3 6 (-16201502563272) box12112_24_gram481 box12112_24_gram486
private theorem box12112_24_gram480_checked : box12112_24_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram480_run box12112_24_gram480_left_eq box12112_24_gram480_right_eq box12112_24_gram481_checked box12112_24_gram486_checked

def box12112_24_gram478 : Tree 12 := .split 5 0x51838132768381638632 2 3 (42535658908572) box12112_24_gram479 box12112_24_gram480
private theorem box12112_24_gram478_checked : box12112_24_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram478_run box12112_24_gram478_left_eq box12112_24_gram478_right_eq box12112_24_gram479_checked box12112_24_gram480_checked

private def box12112_24_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram477_right.bind (run row12112Orientation.signs 32 0x864184314321648061302130431086b763b732b7846576b376837283b873b863b2638163806360828632653281326132603242514031213063b7b38754969586538632867683b873b86386325132438163b7b3877683b873b86380636582608286328132213063b732865186b3764285768351838163806360828632))).map Grid.toRows)
private def box12112_24_gram487_run0 : Option (Grid 12) := box12112_24_gram487_run0Rows.map Grid.ofRows
private theorem box12112_24_gram487_run0_eq : (box12112_24_gram477_right.bind (run row12112Orientation.signs 32 0x864184314321648061302130431086b763b732b7846576b376837283b873b863b2638163806360828632653281326132603242514031213063b7b38754969586538632867683b873b86386325132438163b7b3877683b873b86380636582608286328132213063b732865186b3764285768351838163806360828632)) = box12112_24_gram487_run0 := by decide +kernel

private def box12112_24_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram487_run0.bind (run row12112Orientation.signs 30 0x864184314321648061302130431086b763b732b7846576b376837283b873b863b2638163806360828632653281326132603242514031213063b7b387))).map Grid.toRows)
private def box12112_24_gram487_run32 : Option (Grid 12) := box12112_24_gram487_run32Rows.map Grid.ofRows
private theorem box12112_24_gram487_run32_eq : (box12112_24_gram487_run0.bind (run row12112Orientation.signs 30 0x864184314321648061302130431086b763b732b7846576b376837283b873b863b2638163806360828632653281326132603242514031213063b7b387)) = box12112_24_gram487_run32 := by decide +kernel

private theorem box12112_24_gram487_run : box12112_24_gram477_right.bind (run row12112Orientation.signs 62 0x864184314321648061302130431086b763b732b7846576b376837283b873b863b2638163806360828632653281326132603242514031213063b7b38754969586538632867683b873b86386325132438163b7b3877683b873b86380636582608286328132213063b732865186b3764285768351838163806360828632) = box12112_24_gram487_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x864184314321648061302130431086b763b732b7846576b376837283b873b863b2638163806360828632653281326132603242514031213063b7b38754969586538632867683b873b86386325132438163b7b3877683b873b86380636582608286328132213063b732865186b3764285768351838163806360828632 box12112_24_gram487_run0_eq (box12112_24_gram487_run32_eq)

def box12112_24_gram487 : Tree 12 := .close 62 0x864184314321648061302130431086b763b732b7846576b376837283b873b863b2638163806360828632653281326132603242514031213063b7b38754969586538632867683b873b86386325132438163b7b3877683b873b86380636582608286328132213063b732865186b3764285768351838163806360828632
private theorem box12112_24_gram487_checked : box12112_24_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram487_run (by decide +kernel)

def box12112_24_gram477 : Tree 12 := .split 2 0x72636132 2 8 (-94769787918477) box12112_24_gram478 box12112_24_gram487
private theorem box12112_24_gram477_checked : box12112_24_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram477_run box12112_24_gram477_left_eq box12112_24_gram477_right_eq box12112_24_gram478_checked box12112_24_gram487_checked

private def box12112_24_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram476_right.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b5b873b563b263b8328632b38786b3b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b26386526532))).map Grid.toRows)
private def box12112_24_gram488_run0 : Option (Grid 12) := box12112_24_gram488_run0Rows.map Grid.ofRows
private theorem box12112_24_gram488_run0_eq : (box12112_24_gram476_right.bind (run row12112Orientation.signs 32 0xa2b8b3875386a8b5b873b563b263b8328632b38786b3b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b26386526532)) = box12112_24_gram488_run0 := by decide +kernel

private def box12112_24_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram488_run0.bind (run row12112Orientation.signs 19 0xa2b8b3875386a8b5b873b563b263b8328632b38786b3b873b263b832b387b873b26351b2b832))).map Grid.toRows)
private def box12112_24_gram488_run32 : Option (Grid 12) := box12112_24_gram488_run32Rows.map Grid.ofRows
private theorem box12112_24_gram488_run32_eq : (box12112_24_gram488_run0.bind (run row12112Orientation.signs 19 0xa2b8b3875386a8b5b873b563b263b8328632b38786b3b873b263b832b387b873b26351b2b832)) = box12112_24_gram488_run32 := by decide +kernel

private theorem box12112_24_gram488_run : box12112_24_gram476_right.bind (run row12112Orientation.signs 51 0xa2b8b3875386a8b5b873b563b263b8328632b38786b3b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b26386526532) = box12112_24_gram488_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa2b8b3875386a8b5b873b563b263b8328632b38786b3b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b26386526532 box12112_24_gram488_run0_eq (box12112_24_gram488_run32_eq)

private def box12112_24_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram488_run32 0 0 2 3 (42535658908572) false).map Grid.toRows)
private def box12112_24_gram488_left : Option (Grid 12) := box12112_24_gram488_leftRows.map Grid.ofRows
private theorem box12112_24_gram488_left_eq : splitChild? row12112Orientation.signs box12112_24_gram488_run32 0 0 2 3 (42535658908572) false = box12112_24_gram488_left := by decide +kernel

private def box12112_24_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram488_run32 0 0 2 3 (42535658908572) true).map Grid.toRows)
private def box12112_24_gram488_right : Option (Grid 12) := box12112_24_gram488_rightRows.map Grid.ofRows
private theorem box12112_24_gram488_right_eq : splitChild? row12112Orientation.signs box12112_24_gram488_run32 0 0 2 3 (42535658908572) true = box12112_24_gram488_right := by decide +kernel

private def box12112_24_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram488_left.bind (run row12112Orientation.signs 5 0x32b77283b263b3826382))).map Grid.toRows)
private def box12112_24_gram489_run0 : Option (Grid 12) := box12112_24_gram489_run0Rows.map Grid.ofRows
private theorem box12112_24_gram489_run0_eq : (box12112_24_gram488_left.bind (run row12112Orientation.signs 5 0x32b77283b263b3826382)) = box12112_24_gram489_run0 := by decide +kernel

private theorem box12112_24_gram489_run : box12112_24_gram488_left.bind (run row12112Orientation.signs 5 0x32b77283b263b3826382) = box12112_24_gram489_run0 :=
  box12112_24_gram489_run0_eq

def box12112_24_gram489 : Tree 12 := .close 5 0x32b77283b263b3826382
private theorem box12112_24_gram489_checked : box12112_24_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram489_run (by decide +kernel)

private def box12112_24_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram488_right.bind (run row12112Orientation.signs 18 0x8153815281325132532151ba5386b1a582b3b873b5638163a1526532b132613251322130))).map Grid.toRows)
private def box12112_24_gram490_run0 : Option (Grid 12) := box12112_24_gram490_run0Rows.map Grid.ofRows
private theorem box12112_24_gram490_run0_eq : (box12112_24_gram488_right.bind (run row12112Orientation.signs 18 0x8153815281325132532151ba5386b1a582b3b873b5638163a1526532b132613251322130)) = box12112_24_gram490_run0 := by decide +kernel

private theorem box12112_24_gram490_run : box12112_24_gram488_right.bind (run row12112Orientation.signs 18 0x8153815281325132532151ba5386b1a582b3b873b5638163a1526532b132613251322130) = box12112_24_gram490_run0 :=
  box12112_24_gram490_run0_eq

def box12112_24_gram490 : Tree 12 := .close 18 0x8153815281325132532151ba5386b1a582b3b873b5638163a1526532b132613251322130
private theorem box12112_24_gram490_checked : box12112_24_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram490_run (by decide +kernel)

def box12112_24_gram488 : Tree 12 := .split 51 0xa2b8b3875386a8b5b873b563b263b8328632b38786b3b873b263b832b387b873b26351b2b832b132b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b26386526532 2 3 (42535658908572) box12112_24_gram489 box12112_24_gram490
private theorem box12112_24_gram488_checked : box12112_24_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram488_run box12112_24_gram488_left_eq box12112_24_gram488_right_eq box12112_24_gram489_checked box12112_24_gram490_checked

def box12112_24_gram476 : Tree 12 := .split 3 0x865265322130 3 6 (-4380063903354) box12112_24_gram477 box12112_24_gram488
theorem box12112_24_gram476_checked : box12112_24_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram475_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram476_run box12112_24_gram476_left_eq box12112_24_gram476_right_eq box12112_24_gram477_checked box12112_24_gram488_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
