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
private def box12112_25_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_25_gram476_run0 : Option (Grid 12) := box12112_25_gram476_run0Rows.map Grid.ofRows
private theorem box12112_25_gram476_run0_eq : (box12112_25_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_25_gram476_run0 := by decide +kernel

private theorem box12112_25_gram476_run : box12112_25_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_25_gram476_run0 :=
  box12112_25_gram476_run0_eq

private def box12112_25_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram476_run0 0 0 3 6 (-3928857833464) false).map Grid.toRows)
private def box12112_25_gram476_left : Option (Grid 12) := box12112_25_gram476_leftRows.map Grid.ofRows
private theorem box12112_25_gram476_left_eq : splitChild? row12112Orientation.signs box12112_25_gram476_run0 0 0 3 6 (-3928857833464) false = box12112_25_gram476_left := by decide +kernel

private def box12112_25_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram476_run0 0 0 3 6 (-3928857833464) true).map Grid.toRows)
private def box12112_25_gram476_right : Option (Grid 12) := box12112_25_gram476_rightRows.map Grid.ofRows
private theorem box12112_25_gram476_right_eq : splitChild? row12112Orientation.signs box12112_25_gram476_run0 0 0 3 6 (-3928857833464) true = box12112_25_gram476_right := by decide +kernel

private def box12112_25_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram476_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_25_gram477_run0 : Option (Grid 12) := box12112_25_gram477_run0Rows.map Grid.ofRows
private theorem box12112_25_gram477_run0_eq : (box12112_25_gram476_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_25_gram477_run0 := by decide +kernel

private theorem box12112_25_gram477_run : box12112_25_gram476_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_25_gram477_run0 :=
  box12112_25_gram477_run0_eq

private def box12112_25_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram477_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram477_left : Option (Grid 12) := box12112_25_gram477_leftRows.map Grid.ofRows
private theorem box12112_25_gram477_left_eq : splitChild? row12112Orientation.signs box12112_25_gram477_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram477_left := by decide +kernel

private def box12112_25_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram477_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram477_right : Option (Grid 12) := box12112_25_gram477_rightRows.map Grid.ofRows
private theorem box12112_25_gram477_right_eq : splitChild? row12112Orientation.signs box12112_25_gram477_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram477_right := by decide +kernel

private def box12112_25_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram477_left.bind (run row12112Orientation.signs 4 0x9286768381638632))).map Grid.toRows)
private def box12112_25_gram478_run0 : Option (Grid 12) := box12112_25_gram478_run0Rows.map Grid.ofRows
private theorem box12112_25_gram478_run0_eq : (box12112_25_gram477_left.bind (run row12112Orientation.signs 4 0x9286768381638632)) = box12112_25_gram478_run0 := by decide +kernel

private theorem box12112_25_gram478_run : box12112_25_gram477_left.bind (run row12112Orientation.signs 4 0x9286768381638632) = box12112_25_gram478_run0 :=
  box12112_25_gram478_run0_eq

private def box12112_25_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram478_run0 0 0 2 3 (43048320462682) false).map Grid.toRows)
private def box12112_25_gram478_left : Option (Grid 12) := box12112_25_gram478_leftRows.map Grid.ofRows
private theorem box12112_25_gram478_left_eq : splitChild? row12112Orientation.signs box12112_25_gram478_run0 0 0 2 3 (43048320462682) false = box12112_25_gram478_left := by decide +kernel

private def box12112_25_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram478_run0 0 0 2 3 (43048320462682) true).map Grid.toRows)
private def box12112_25_gram478_right : Option (Grid 12) := box12112_25_gram478_rightRows.map Grid.ofRows
private theorem box12112_25_gram478_right_eq : splitChild? row12112Orientation.signs box12112_25_gram478_run0 0 0 2 3 (43048320462682) true = box12112_25_gram478_right := by decide +kernel

private def box12112_25_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram478_left.bind (run row12112Orientation.signs 32 0xb1a4b453b132a132a341431054baa2b8b387a187a8b5a7b5a3b5a385b873b5637563b263b83275326532b43240314310b3875386a8b5a26576b3b873b563b263b83265324031b3875386b873b173b863b263b3726532438153864286b27676837283863281322130))).map Grid.toRows)
private def box12112_25_gram479_run0 : Option (Grid 12) := box12112_25_gram479_run0Rows.map Grid.ofRows
private theorem box12112_25_gram479_run0_eq : (box12112_25_gram478_left.bind (run row12112Orientation.signs 32 0xb1a4b453b132a132a341431054baa2b8b387a187a8b5a7b5a3b5a385b873b5637563b263b83275326532b43240314310b3875386a8b5a26576b3b873b563b263b83265324031b3875386b873b173b863b263b3726532438153864286b27676837283863281322130)) = box12112_25_gram479_run0 := by decide +kernel

private def box12112_25_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram479_run0.bind (run row12112Orientation.signs 20 0xb1a4b453b132a132a341431054baa2b8b387a187a8b5a7b5a3b5a385b873b5637563b263b8327532))).map Grid.toRows)
private def box12112_25_gram479_run32 : Option (Grid 12) := box12112_25_gram479_run32Rows.map Grid.ofRows
private theorem box12112_25_gram479_run32_eq : (box12112_25_gram479_run0.bind (run row12112Orientation.signs 20 0xb1a4b453b132a132a341431054baa2b8b387a187a8b5a7b5a3b5a385b873b5637563b263b8327532)) = box12112_25_gram479_run32 := by decide +kernel

private theorem box12112_25_gram479_run : box12112_25_gram478_left.bind (run row12112Orientation.signs 52 0xb1a4b453b132a132a341431054baa2b8b387a187a8b5a7b5a3b5a385b873b5637563b263b83275326532b43240314310b3875386a8b5a26576b3b873b563b263b83265324031b3875386b873b173b863b263b3726532438153864286b27676837283863281322130) = box12112_25_gram479_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a4b453b132a132a341431054baa2b8b387a187a8b5a7b5a3b5a385b873b5637563b263b83275326532b43240314310b3875386a8b5a26576b3b873b563b263b83265324031b3875386b873b173b863b263b3726532438153864286b27676837283863281322130 box12112_25_gram479_run0_eq (box12112_25_gram479_run32_eq)

def box12112_25_gram479 : Tree 12 := .close 52 0xb1a4b453b132a132a341431054baa2b8b387a187a8b5a7b5a3b5a385b873b5637563b263b83275326532b43240314310b3875386a8b5a26576b3b873b563b263b83265324031b3875386b873b173b863b263b3726532438153864286b27676837283863281322130
private theorem box12112_25_gram479_checked : box12112_25_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram478_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram479_run (by decide +kernel)

private def box12112_25_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram478_right.bind (run row12112Orientation.signs 28 0xb38776b3b832b387b873b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276728353825162813261322130))).map Grid.toRows)
private def box12112_25_gram480_run0 : Option (Grid 12) := box12112_25_gram480_run0Rows.map Grid.ofRows
private theorem box12112_25_gram480_run0_eq : (box12112_25_gram478_right.bind (run row12112Orientation.signs 28 0xb38776b3b832b387b873b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276728353825162813261322130)) = box12112_25_gram480_run0 := by decide +kernel

private theorem box12112_25_gram480_run : box12112_25_gram478_right.bind (run row12112Orientation.signs 28 0xb38776b3b832b387b873b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276728353825162813261322130) = box12112_25_gram480_run0 :=
  box12112_25_gram480_run0_eq

private def box12112_25_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram480_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram480_left : Option (Grid 12) := box12112_25_gram480_leftRows.map Grid.ofRows
private theorem box12112_25_gram480_left_eq : splitChild? row12112Orientation.signs box12112_25_gram480_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram480_left := by decide +kernel

private def box12112_25_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram480_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram480_right : Option (Grid 12) := box12112_25_gram480_rightRows.map Grid.ofRows
private theorem box12112_25_gram480_right_eq : splitChild? row12112Orientation.signs box12112_25_gram480_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram480_right := by decide +kernel

private def box12112_25_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram480_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_25_gram481_run0 : Option (Grid 12) := box12112_25_gram481_run0Rows.map Grid.ofRows
private theorem box12112_25_gram481_run0_eq : (box12112_25_gram480_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_25_gram481_run0 := by decide +kernel

private theorem box12112_25_gram481_run : box12112_25_gram480_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_25_gram481_run0 :=
  box12112_25_gram481_run0_eq

private def box12112_25_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram481_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram481_left : Option (Grid 12) := box12112_25_gram481_leftRows.map Grid.ofRows
private theorem box12112_25_gram481_left_eq : splitChild? row12112Orientation.signs box12112_25_gram481_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram481_left := by decide +kernel

private def box12112_25_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram481_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram481_right : Option (Grid 12) := box12112_25_gram481_rightRows.map Grid.ofRows
private theorem box12112_25_gram481_right_eq : splitChild? row12112Orientation.signs box12112_25_gram481_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram481_right := by decide +kernel

private def box12112_25_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram481_left.bind (run row12112Orientation.signs 9 0xa285a8b5b563b263b3727283658253826532))).map Grid.toRows)
private def box12112_25_gram482_run0 : Option (Grid 12) := box12112_25_gram482_run0Rows.map Grid.ofRows
private theorem box12112_25_gram482_run0_eq : (box12112_25_gram481_left.bind (run row12112Orientation.signs 9 0xa285a8b5b563b263b3727283658253826532)) = box12112_25_gram482_run0 := by decide +kernel

private theorem box12112_25_gram482_run : box12112_25_gram481_left.bind (run row12112Orientation.signs 9 0xa285a8b5b563b263b3727283658253826532) = box12112_25_gram482_run0 :=
  box12112_25_gram482_run0_eq

private def box12112_25_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram482_run0 0 0 2 3 (51004988518484) false).map Grid.toRows)
private def box12112_25_gram482_left : Option (Grid 12) := box12112_25_gram482_leftRows.map Grid.ofRows
private theorem box12112_25_gram482_left_eq : splitChild? row12112Orientation.signs box12112_25_gram482_run0 0 0 2 3 (51004988518484) false = box12112_25_gram482_left := by decide +kernel

private def box12112_25_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram482_run0 0 0 2 3 (51004988518484) true).map Grid.toRows)
private def box12112_25_gram482_right : Option (Grid 12) := box12112_25_gram482_rightRows.map Grid.ofRows
private theorem box12112_25_gram482_right_eq : splitChild? row12112Orientation.signs box12112_25_gram482_run0 0 0 2 3 (51004988518484) true = box12112_25_gram482_right := by decide +kernel

private def box12112_25_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram482_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b2635182b372a15265328132713251322130))).map Grid.toRows)
private def box12112_25_gram483_run0 : Option (Grid 12) := box12112_25_gram483_run0Rows.map Grid.ofRows
private theorem box12112_25_gram483_run0_eq : (box12112_25_gram482_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b2635182b372a15265328132713251322130)) = box12112_25_gram483_run0 := by decide +kernel

private theorem box12112_25_gram483_run : box12112_25_gram482_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b2635182b372a15265328132713251322130) = box12112_25_gram483_run0 :=
  box12112_25_gram483_run0_eq

def box12112_25_gram483 : Tree 12 := .close 13 0x21b7b1a57283b563b2635182b372a15265328132713251322130
private theorem box12112_25_gram483_checked : box12112_25_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram483_run (by decide +kernel)

private def box12112_25_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram482_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130))).map Grid.toRows)
private def box12112_25_gram484_run0 : Option (Grid 12) := box12112_25_gram484_run0Rows.map Grid.ofRows
private theorem box12112_25_gram484_run0_eq : (box12112_25_gram482_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130)) = box12112_25_gram484_run0 := by decide +kernel

private theorem box12112_25_gram484_run : box12112_25_gram482_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130) = box12112_25_gram484_run0 :=
  box12112_25_gram484_run0_eq

def box12112_25_gram484 : Tree 12 := .close 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130
private theorem box12112_25_gram484_checked : box12112_25_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram482_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram484_run (by decide +kernel)

def box12112_25_gram482 : Tree 12 := .split 9 0xa285a8b5b563b263b3727283658253826532 2 3 (51004988518484) box12112_25_gram483 box12112_25_gram484
private theorem box12112_25_gram482_checked : box12112_25_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram481_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram482_run box12112_25_gram482_left_eq box12112_25_gram482_right_eq box12112_25_gram483_checked box12112_25_gram484_checked

private def box12112_25_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram481_right.bind (run row12112Orientation.signs 10 0x4321439842859362846142515182863281325132))).map Grid.toRows)
private def box12112_25_gram485_run0 : Option (Grid 12) := box12112_25_gram485_run0Rows.map Grid.ofRows
private theorem box12112_25_gram485_run0_eq : (box12112_25_gram481_right.bind (run row12112Orientation.signs 10 0x4321439842859362846142515182863281325132)) = box12112_25_gram485_run0 := by decide +kernel

private theorem box12112_25_gram485_run : box12112_25_gram481_right.bind (run row12112Orientation.signs 10 0x4321439842859362846142515182863281325132) = box12112_25_gram485_run0 :=
  box12112_25_gram485_run0_eq

def box12112_25_gram485 : Tree 12 := .close 10 0x4321439842859362846142515182863281325132
private theorem box12112_25_gram485_checked : box12112_25_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram485_run (by decide +kernel)

def box12112_25_gram481 : Tree 12 := .split 1 0x6132 2 8 (-106521794291262) box12112_25_gram482 box12112_25_gram485
private theorem box12112_25_gram481_checked : box12112_25_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram481_run box12112_25_gram481_left_eq box12112_25_gram481_right_eq box12112_25_gram482_checked box12112_25_gram485_checked

private def box12112_25_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram480_right.bind (run row12112Orientation.signs 32 0x8153815281328251532151bab1a5b563a1526532b1325132b3875386b1a5a265a6b3b8738673b263a253b372a152b83265325132b3875386a3b5a385a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b873b563b2637263b8326532b387538676b3b873b863b263b37265325386b263726386326532))).map Grid.toRows)
private def box12112_25_gram486_run0 : Option (Grid 12) := box12112_25_gram486_run0Rows.map Grid.ofRows
private theorem box12112_25_gram486_run0_eq : (box12112_25_gram480_right.bind (run row12112Orientation.signs 32 0x8153815281328251532151bab1a5b563a1526532b1325132b3875386b1a5a265a6b3b8738673b263a253b372a152b83265325132b3875386a3b5a385a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b873b563b2637263b8326532b387538676b3b873b863b263b37265325386b263726386326532)) = box12112_25_gram486_run0 := by decide +kernel

private def box12112_25_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram486_run0.bind (run row12112Orientation.signs 31 0x8153815281328251532151bab1a5b563a1526532b1325132b3875386b1a5a265a6b3b8738673b263a253b372a152b83265325132b3875386a3b5a385a285))).map Grid.toRows)
private def box12112_25_gram486_run32 : Option (Grid 12) := box12112_25_gram486_run32Rows.map Grid.ofRows
private theorem box12112_25_gram486_run32_eq : (box12112_25_gram486_run0.bind (run row12112Orientation.signs 31 0x8153815281328251532151bab1a5b563a1526532b1325132b3875386b1a5a265a6b3b8738673b263a253b372a152b83265325132b3875386a3b5a385a285)) = box12112_25_gram486_run32 := by decide +kernel

private theorem box12112_25_gram486_run : box12112_25_gram480_right.bind (run row12112Orientation.signs 63 0x8153815281328251532151bab1a5b563a1526532b1325132b3875386b1a5a265a6b3b8738673b263a253b372a152b83265325132b3875386a3b5a385a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b873b563b2637263b8326532b387538676b3b873b863b263b37265325386b263726386326532) = box12112_25_gram486_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x8153815281328251532151bab1a5b563a1526532b1325132b3875386b1a5a265a6b3b8738673b263a253b372a152b83265325132b3875386a3b5a385a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b873b563b2637263b8326532b387538676b3b873b863b263b37265325386b263726386326532 box12112_25_gram486_run0_eq (box12112_25_gram486_run32_eq)

def box12112_25_gram486 : Tree 12 := .close 63 0x8153815281328251532151bab1a5b563a1526532b1325132b3875386b1a5a265a6b3b8738673b263a253b372a152b83265325132b3875386a3b5a385a28576b3b8738673b563b2637263b372b8326532b3875386a8b576b3b873b563b2637263b8326532b387538676b3b873b863b263b37265325386b263726386326532
private theorem box12112_25_gram486_checked : box12112_25_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram480_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram486_run (by decide +kernel)

def box12112_25_gram480 : Tree 12 := .split 28 0xb38776b3b832b387b873b263b387b873b832b263b372b263b372b263b372b263b372b263b372b263b372b276728353825162813261322130 3 6 (-15735491598025) box12112_25_gram481 box12112_25_gram486
private theorem box12112_25_gram480_checked : box12112_25_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram480_run box12112_25_gram480_left_eq box12112_25_gram480_right_eq box12112_25_gram481_checked box12112_25_gram486_checked

def box12112_25_gram478 : Tree 12 := .split 4 0x9286768381638632 2 3 (43048320462682) box12112_25_gram479 box12112_25_gram480
private theorem box12112_25_gram478_checked : box12112_25_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram478_run box12112_25_gram478_left_eq box12112_25_gram478_right_eq box12112_25_gram479_checked box12112_25_gram480_checked

private def box12112_25_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram477_right.bind (run row12112Orientation.signs 18 0x82b682b3b283b873b263b387b873b863b387b873b863b3873286b873b863b37676838632))).map Grid.toRows)
private def box12112_25_gram487_run0 : Option (Grid 12) := box12112_25_gram487_run0Rows.map Grid.ofRows
private theorem box12112_25_gram487_run0_eq : (box12112_25_gram477_right.bind (run row12112Orientation.signs 18 0x82b682b3b283b873b263b387b873b863b387b873b863b3873286b873b863b37676838632)) = box12112_25_gram487_run0 := by decide +kernel

private theorem box12112_25_gram487_run : box12112_25_gram477_right.bind (run row12112Orientation.signs 18 0x82b682b3b283b873b263b387b873b863b387b873b863b3873286b873b863b37676838632) = box12112_25_gram487_run0 :=
  box12112_25_gram487_run0_eq

def box12112_25_gram487 : Tree 12 := .close 18 0x82b682b3b283b873b263b387b873b863b387b873b863b3873286b873b863b37676838632
private theorem box12112_25_gram487_checked : box12112_25_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram487_run (by decide +kernel)

def box12112_25_gram477 : Tree 12 := .split 2 0x72636132 2 8 (-95180821442664) box12112_25_gram478 box12112_25_gram487
private theorem box12112_25_gram477_checked : box12112_25_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram477_run box12112_25_gram477_left_eq box12112_25_gram477_right_eq box12112_25_gram478_checked box12112_25_gram487_checked

private def box12112_25_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram476_right.bind (run row12112Orientation.signs 32 0xb873b263b387b873b832b38751b2b832b132b873b563b263b387b873b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b263865265326132))).map Grid.toRows)
private def box12112_25_gram488_run0 : Option (Grid 12) := box12112_25_gram488_run0Rows.map Grid.ofRows
private theorem box12112_25_gram488_run0_eq : (box12112_25_gram476_right.bind (run row12112Orientation.signs 32 0xb873b263b387b873b832b38751b2b832b132b873b563b263b387b873b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b263865265326132)) = box12112_25_gram488_run0 := by decide +kernel

private def box12112_25_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram488_run0.bind (run row12112Orientation.signs 6 0xb873b263b387b873b832b387))).map Grid.toRows)
private def box12112_25_gram488_run32 : Option (Grid 12) := box12112_25_gram488_run32Rows.map Grid.ofRows
private theorem box12112_25_gram488_run32_eq : (box12112_25_gram488_run0.bind (run row12112Orientation.signs 6 0xb873b263b387b873b832b387)) = box12112_25_gram488_run32 := by decide +kernel

private theorem box12112_25_gram488_run : box12112_25_gram476_right.bind (run row12112Orientation.signs 38 0xb873b263b387b873b832b38751b2b832b132b873b563b263b387b873b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b263865265326132) = box12112_25_gram488_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb873b263b387b873b832b38751b2b832b132b873b563b263b387b873b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b263865265326132 box12112_25_gram488_run0_eq (box12112_25_gram488_run32_eq)

private def box12112_25_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram488_run32 0 0 2 8 (-99041730318052) false).map Grid.toRows)
private def box12112_25_gram488_left : Option (Grid 12) := box12112_25_gram488_leftRows.map Grid.ofRows
private theorem box12112_25_gram488_left_eq : splitChild? row12112Orientation.signs box12112_25_gram488_run32 0 0 2 8 (-99041730318052) false = box12112_25_gram488_left := by decide +kernel

private def box12112_25_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram488_run32 0 0 2 8 (-99041730318052) true).map Grid.toRows)
private def box12112_25_gram488_right : Option (Grid 12) := box12112_25_gram488_rightRows.map Grid.ofRows
private theorem box12112_25_gram488_right_eq : splitChild? row12112Orientation.signs box12112_25_gram488_run32 0 0 2 8 (-99041730318052) true = box12112_25_gram488_right := by decide +kernel

private def box12112_25_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram488_left.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b2635163b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b263b3878163b8328632))).map Grid.toRows)
private def box12112_25_gram489_run0 : Option (Grid 12) := box12112_25_gram489_run0Rows.map Grid.ofRows
private theorem box12112_25_gram489_run0_eq : (box12112_25_gram488_left.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b2635163b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b263b3878163b8328632)) = box12112_25_gram489_run0 := by decide +kernel

private def box12112_25_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram489_run0.bind (run row12112Orientation.signs 22 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873))).map Grid.toRows)
private def box12112_25_gram489_run32 : Option (Grid 12) := box12112_25_gram489_run32Rows.map Grid.ofRows
private theorem box12112_25_gram489_run32_eq : (box12112_25_gram489_run0.bind (run row12112Orientation.signs 22 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873)) = box12112_25_gram489_run32 := by decide +kernel

private theorem box12112_25_gram489_run : box12112_25_gram488_left.bind (run row12112Orientation.signs 54 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b2635163b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b263b3878163b8328632) = box12112_25_gram489_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b2635163b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b263b3878163b8328632 box12112_25_gram489_run0_eq (box12112_25_gram489_run32_eq)

private def box12112_25_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram489_run32 0 0 2 3 (43048320462682) false).map Grid.toRows)
private def box12112_25_gram489_left : Option (Grid 12) := box12112_25_gram489_leftRows.map Grid.ofRows
private theorem box12112_25_gram489_left_eq : splitChild? row12112Orientation.signs box12112_25_gram489_run32 0 0 2 3 (43048320462682) false = box12112_25_gram489_left := by decide +kernel

private def box12112_25_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram489_run32 0 0 2 3 (43048320462682) true).map Grid.toRows)
private def box12112_25_gram489_right : Option (Grid 12) := box12112_25_gram489_rightRows.map Grid.ofRows
private theorem box12112_25_gram489_right_eq : splitChild? row12112Orientation.signs box12112_25_gram489_run32 0 0 2 3 (43048320462682) true = box12112_25_gram489_right := by decide +kernel

private def box12112_25_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram489_left.bind (run row12112Orientation.signs 6 0x82b682b3b283b873b3828632))).map Grid.toRows)
private def box12112_25_gram490_run0 : Option (Grid 12) := box12112_25_gram490_run0Rows.map Grid.ofRows
private theorem box12112_25_gram490_run0_eq : (box12112_25_gram489_left.bind (run row12112Orientation.signs 6 0x82b682b3b283b873b3828632)) = box12112_25_gram490_run0 := by decide +kernel

private theorem box12112_25_gram490_run : box12112_25_gram489_left.bind (run row12112Orientation.signs 6 0x82b682b3b283b873b3828632) = box12112_25_gram490_run0 :=
  box12112_25_gram490_run0_eq

def box12112_25_gram490 : Tree 12 := .close 6 0x82b682b3b283b873b3828632
private theorem box12112_25_gram490_checked : box12112_25_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram489_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram490_run (by decide +kernel)

private def box12112_25_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram489_right.bind (run row12112Orientation.signs 13 0x825151baa1b5b1a5b5638163a1526532b1328132613251322130))).map Grid.toRows)
private def box12112_25_gram491_run0 : Option (Grid 12) := box12112_25_gram491_run0Rows.map Grid.ofRows
private theorem box12112_25_gram491_run0_eq : (box12112_25_gram489_right.bind (run row12112Orientation.signs 13 0x825151baa1b5b1a5b5638163a1526532b1328132613251322130)) = box12112_25_gram491_run0 := by decide +kernel

private theorem box12112_25_gram491_run : box12112_25_gram489_right.bind (run row12112Orientation.signs 13 0x825151baa1b5b1a5b5638163a1526532b1328132613251322130) = box12112_25_gram491_run0 :=
  box12112_25_gram491_run0_eq

def box12112_25_gram491 : Tree 12 := .close 13 0x825151baa1b5b1a5b5638163a1526532b1328132613251322130
private theorem box12112_25_gram491_checked : box12112_25_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram489_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram491_run (by decide +kernel)

def box12112_25_gram489 : Tree 12 := .split 54 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b2635163b8326532b3875386b873b263b8326532b387b873b263b832b3875386b873b263b3878163b8328632 2 3 (43048320462682) box12112_25_gram490 box12112_25_gram491
private theorem box12112_25_gram489_checked : box12112_25_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram488_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram489_run box12112_25_gram489_left_eq box12112_25_gram489_right_eq box12112_25_gram490_checked box12112_25_gram491_checked

private def box12112_25_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram488_right.bind (run row12112Orientation.signs 6 0x837676b37683b38263828632))).map Grid.toRows)
private def box12112_25_gram492_run0 : Option (Grid 12) := box12112_25_gram492_run0Rows.map Grid.ofRows
private theorem box12112_25_gram492_run0_eq : (box12112_25_gram488_right.bind (run row12112Orientation.signs 6 0x837676b37683b38263828632)) = box12112_25_gram492_run0 := by decide +kernel

private theorem box12112_25_gram492_run : box12112_25_gram488_right.bind (run row12112Orientation.signs 6 0x837676b37683b38263828632) = box12112_25_gram492_run0 :=
  box12112_25_gram492_run0_eq

def box12112_25_gram492 : Tree 12 := .close 6 0x837676b37683b38263828632
private theorem box12112_25_gram492_checked : box12112_25_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram492_run (by decide +kernel)

def box12112_25_gram488 : Tree 12 := .split 38 0xb873b263b387b873b832b38751b2b832b132b873b563b263b387b873b832b387b873b263b832b387b873b263b372b832b263b372b173b263b372b263b372728372637683b263865265326132 2 8 (-99041730318052) box12112_25_gram489 box12112_25_gram492
private theorem box12112_25_gram488_checked : box12112_25_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram488_run box12112_25_gram488_left_eq box12112_25_gram488_right_eq box12112_25_gram489_checked box12112_25_gram492_checked

def box12112_25_gram476 : Tree 12 := .split 3 0x865265322130 3 6 (-3928857833464) box12112_25_gram477 box12112_25_gram488
theorem box12112_25_gram476_checked : box12112_25_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram475_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram476_run box12112_25_gram476_left_eq box12112_25_gram476_right_eq box12112_25_gram477_checked box12112_25_gram488_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
