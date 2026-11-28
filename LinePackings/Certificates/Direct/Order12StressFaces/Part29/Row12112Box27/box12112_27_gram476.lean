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
private def box12112_27_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_27_gram476_run0 : Option (Grid 12) := box12112_27_gram476_run0Rows.map Grid.ofRows
private theorem box12112_27_gram476_run0_eq : (box12112_27_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_27_gram476_run0 := by decide +kernel

private theorem box12112_27_gram476_run : box12112_27_gram475_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_27_gram476_run0 :=
  box12112_27_gram476_run0_eq

private def box12112_27_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram476_run0 0 0 3 6 (-3022811876381) false).map Grid.toRows)
private def box12112_27_gram476_left : Option (Grid 12) := box12112_27_gram476_leftRows.map Grid.ofRows
private theorem box12112_27_gram476_left_eq : splitChild? row12112Orientation.signs box12112_27_gram476_run0 0 0 3 6 (-3022811876381) false = box12112_27_gram476_left := by decide +kernel

private def box12112_27_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram476_run0 0 0 3 6 (-3022811876381) true).map Grid.toRows)
private def box12112_27_gram476_right : Option (Grid 12) := box12112_27_gram476_rightRows.map Grid.ofRows
private theorem box12112_27_gram476_right_eq : splitChild? row12112Orientation.signs box12112_27_gram476_run0 0 0 3 6 (-3022811876381) true = box12112_27_gram476_right := by decide +kernel

private def box12112_27_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram476_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_27_gram477_run0 : Option (Grid 12) := box12112_27_gram477_run0Rows.map Grid.ofRows
private theorem box12112_27_gram477_run0_eq : (box12112_27_gram476_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_27_gram477_run0 := by decide +kernel

private theorem box12112_27_gram477_run : box12112_27_gram476_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_27_gram477_run0 :=
  box12112_27_gram477_run0_eq

private def box12112_27_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram477_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram477_left : Option (Grid 12) := box12112_27_gram477_leftRows.map Grid.ofRows
private theorem box12112_27_gram477_left_eq : splitChild? row12112Orientation.signs box12112_27_gram477_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram477_left := by decide +kernel

private def box12112_27_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram477_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram477_right : Option (Grid 12) := box12112_27_gram477_rightRows.map Grid.ofRows
private theorem box12112_27_gram477_right_eq : splitChild? row12112Orientation.signs box12112_27_gram477_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram477_right := by decide +kernel

private theorem box12112_27_gram478_run : box12112_27_gram477_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram477_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram477_left

private def box12112_27_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram477_left 0 0 2 3 (44075007308357) false).map Grid.toRows)
private def box12112_27_gram478_left : Option (Grid 12) := box12112_27_gram478_leftRows.map Grid.ofRows
private theorem box12112_27_gram478_left_eq : splitChild? row12112Orientation.signs box12112_27_gram477_left 0 0 2 3 (44075007308357) false = box12112_27_gram478_left := by decide +kernel

private def box12112_27_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram477_left 0 0 2 3 (44075007308357) true).map Grid.toRows)
private def box12112_27_gram478_right : Option (Grid 12) := box12112_27_gram478_rightRows.map Grid.ofRows
private theorem box12112_27_gram478_right_eq : splitChild? row12112Orientation.signs box12112_27_gram477_left 0 0 2 3 (44075007308357) true = box12112_27_gram478_right := by decide +kernel

private def box12112_27_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram478_left.bind (run row12112Orientation.signs 32 0xb1a4b45343b2a182b532b13281324251431054baa2b8b3875386a8b586b382b3b873b563b263b832b5326532b432425140314310b3875496b873b263b83251324031b38795865386b873b2635163b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130))).map Grid.toRows)
private def box12112_27_gram479_run0 : Option (Grid 12) := box12112_27_gram479_run0Rows.map Grid.ofRows
private theorem box12112_27_gram479_run0_eq : (box12112_27_gram478_left.bind (run row12112Orientation.signs 32 0xb1a4b45343b2a182b532b13281324251431054baa2b8b3875386a8b586b382b3b873b563b263b832b5326532b432425140314310b3875496b873b263b83251324031b38795865386b873b2635163b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130)) = box12112_27_gram479_run0 := by decide +kernel

private def box12112_27_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram479_run0.bind (run row12112Orientation.signs 26 0xb1a4b45343b2a182b532b13281324251431054baa2b8b3875386a8b586b382b3b873b563b263b832b5326532b432425140314310))).map Grid.toRows)
private def box12112_27_gram479_run32 : Option (Grid 12) := box12112_27_gram479_run32Rows.map Grid.ofRows
private theorem box12112_27_gram479_run32_eq : (box12112_27_gram479_run0.bind (run row12112Orientation.signs 26 0xb1a4b45343b2a182b532b13281324251431054baa2b8b3875386a8b586b382b3b873b563b263b832b5326532b432425140314310)) = box12112_27_gram479_run32 := by decide +kernel

private theorem box12112_27_gram479_run : box12112_27_gram478_left.bind (run row12112Orientation.signs 58 0xb1a4b45343b2a182b532b13281324251431054baa2b8b3875386a8b586b382b3b873b563b263b832b5326532b432425140314310b3875496b873b263b83251324031b38795865386b873b2635163b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130) = box12112_27_gram479_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb1a4b45343b2a182b532b13281324251431054baa2b8b3875386a8b586b382b3b873b563b263b832b5326532b432425140314310b3875496b873b263b83251324031b38795865386b873b2635163b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130 box12112_27_gram479_run0_eq (box12112_27_gram479_run32_eq)

def box12112_27_gram479 : Tree 12 := .close 58 0xb1a4b45343b2a182b532b13281324251431054baa2b8b3875386a8b586b382b3b873b563b263b832b5326532b432425140314310b3875496b873b263b83251324031b38795865386b873b2635163b8324381b387b873b173b863b263b37265328132b27676837283b26381635162863261322130
private theorem box12112_27_gram479_checked : box12112_27_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram478_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram479_run (by decide +kernel)

private def box12112_27_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram478_right.bind (run row12112Orientation.signs 9 0xb376b1657683728351628632613251322130))).map Grid.toRows)
private def box12112_27_gram480_run0 : Option (Grid 12) := box12112_27_gram480_run0Rows.map Grid.ofRows
private theorem box12112_27_gram480_run0_eq : (box12112_27_gram478_right.bind (run row12112Orientation.signs 9 0xb376b1657683728351628632613251322130)) = box12112_27_gram480_run0 := by decide +kernel

private theorem box12112_27_gram480_run : box12112_27_gram478_right.bind (run row12112Orientation.signs 9 0xb376b1657683728351628632613251322130) = box12112_27_gram480_run0 :=
  box12112_27_gram480_run0_eq

private def box12112_27_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram480_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram480_left : Option (Grid 12) := box12112_27_gram480_leftRows.map Grid.ofRows
private theorem box12112_27_gram480_left_eq : splitChild? row12112Orientation.signs box12112_27_gram480_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram480_left := by decide +kernel

private def box12112_27_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram480_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram480_right : Option (Grid 12) := box12112_27_gram480_rightRows.map Grid.ofRows
private theorem box12112_27_gram480_right_eq : splitChild? row12112Orientation.signs box12112_27_gram480_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram480_right := by decide +kernel

private def box12112_27_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram480_left.bind (run row12112Orientation.signs 12 0xb372b873b263b372b263b372b263b372b263b372b2638163))).map Grid.toRows)
private def box12112_27_gram481_run0 : Option (Grid 12) := box12112_27_gram481_run0Rows.map Grid.ofRows
private theorem box12112_27_gram481_run0_eq : (box12112_27_gram480_left.bind (run row12112Orientation.signs 12 0xb372b873b263b372b263b372b263b372b263b372b2638163)) = box12112_27_gram481_run0 := by decide +kernel

private theorem box12112_27_gram481_run : box12112_27_gram480_left.bind (run row12112Orientation.signs 12 0xb372b873b263b372b263b372b263b372b263b372b2638163) = box12112_27_gram481_run0 :=
  box12112_27_gram481_run0_eq

private def box12112_27_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram481_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram481_left : Option (Grid 12) := box12112_27_gram481_leftRows.map Grid.ofRows
private theorem box12112_27_gram481_left_eq : splitChild? row12112Orientation.signs box12112_27_gram481_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram481_left := by decide +kernel

private def box12112_27_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram481_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram481_right : Option (Grid 12) := box12112_27_gram481_rightRows.map Grid.ofRows
private theorem box12112_27_gram481_right_eq : splitChild? row12112Orientation.signs box12112_27_gram481_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram481_right := by decide +kernel

private def box12112_27_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram481_left.bind (run row12112Orientation.signs 10 0xa285b263a8b5b873b563b372653272835382b832))).map Grid.toRows)
private def box12112_27_gram482_run0 : Option (Grid 12) := box12112_27_gram482_run0Rows.map Grid.ofRows
private theorem box12112_27_gram482_run0_eq : (box12112_27_gram481_left.bind (run row12112Orientation.signs 10 0xa285b263a8b5b873b563b372653272835382b832)) = box12112_27_gram482_run0 := by decide +kernel

private theorem box12112_27_gram482_run : box12112_27_gram481_left.bind (run row12112Orientation.signs 10 0xa285b263a8b5b873b563b372653272835382b832) = box12112_27_gram482_run0 :=
  box12112_27_gram482_run0_eq

private def box12112_27_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram482_run0 0 0 2 3 (51997468593434) false).map Grid.toRows)
private def box12112_27_gram482_left : Option (Grid 12) := box12112_27_gram482_leftRows.map Grid.ofRows
private theorem box12112_27_gram482_left_eq : splitChild? row12112Orientation.signs box12112_27_gram482_run0 0 0 2 3 (51997468593434) false = box12112_27_gram482_left := by decide +kernel

private def box12112_27_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram482_run0 0 0 2 3 (51997468593434) true).map Grid.toRows)
private def box12112_27_gram482_right : Option (Grid 12) := box12112_27_gram482_rightRows.map Grid.ofRows
private theorem box12112_27_gram482_right_eq : splitChild? row12112Orientation.signs box12112_27_gram482_run0 0 0 2 3 (51997468593434) true = box12112_27_gram482_right := by decide +kernel

private def box12112_27_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram482_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b5635182b372a152b8326532b132813251322130))).map Grid.toRows)
private def box12112_27_gram483_run0 : Option (Grid 12) := box12112_27_gram483_run0Rows.map Grid.ofRows
private theorem box12112_27_gram483_run0_eq : (box12112_27_gram482_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b5635182b372a152b8326532b132813251322130)) = box12112_27_gram483_run0 := by decide +kernel

private theorem box12112_27_gram483_run : box12112_27_gram482_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b5635182b372a152b8326532b132813251322130) = box12112_27_gram483_run0 :=
  box12112_27_gram483_run0_eq

def box12112_27_gram483 : Tree 12 := .close 15 0x51baa1b8a8b5b1a5b873b5635182b372a152b8326532b132813251322130
private theorem box12112_27_gram483_checked : box12112_27_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram483_run (by decide +kernel)

private def box12112_27_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram482_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130))).map Grid.toRows)
private def box12112_27_gram484_run0 : Option (Grid 12) := box12112_27_gram484_run0Rows.map Grid.ofRows
private theorem box12112_27_gram484_run0_eq : (box12112_27_gram482_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130)) = box12112_27_gram484_run0 := by decide +kernel

private theorem box12112_27_gram484_run : box12112_27_gram482_right.bind (run row12112Orientation.signs 6 0x819491828461813261322130) = box12112_27_gram484_run0 :=
  box12112_27_gram484_run0_eq

def box12112_27_gram484 : Tree 12 := .close 6 0x819491828461813261322130
private theorem box12112_27_gram484_checked : box12112_27_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram482_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram484_run (by decide +kernel)

def box12112_27_gram482 : Tree 12 := .split 10 0xa285b263a8b5b873b563b372653272835382b832 2 3 (51997468593434) box12112_27_gram483 box12112_27_gram484
private theorem box12112_27_gram482_checked : box12112_27_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram481_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram482_run box12112_27_gram482_left_eq box12112_27_gram482_right_eq box12112_27_gram483_checked box12112_27_gram484_checked

private def box12112_27_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram481_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b13242b14251431054baa2b8b387a8b5b563b263b832b432b132425140314310b38754969586b873b263b8324031b387b873b863b26365324381b3874285b8635382518286328132))).map Grid.toRows)
private def box12112_27_gram485_run0 : Option (Grid 12) := box12112_27_gram485_run0Rows.map Grid.ofRows
private theorem box12112_27_gram485_run0_eq : (box12112_27_gram481_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b13242b14251431054baa2b8b387a8b5b563b263b832b432b132425140314310b38754969586b873b263b8324031b387b873b863b26365324381b3874285b8635382518286328132)) = box12112_27_gram485_run0 := by decide +kernel

private def box12112_27_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram485_run0.bind (run row12112Orientation.signs 7 0xb1a4a152b432b13242b142514310))).map Grid.toRows)
private def box12112_27_gram485_run32 : Option (Grid 12) := box12112_27_gram485_run32Rows.map Grid.ofRows
private theorem box12112_27_gram485_run32_eq : (box12112_27_gram485_run0.bind (run row12112Orientation.signs 7 0xb1a4a152b432b13242b142514310)) = box12112_27_gram485_run32 := by decide +kernel

private theorem box12112_27_gram485_run : box12112_27_gram481_right.bind (run row12112Orientation.signs 39 0xb1a4a152b432b13242b14251431054baa2b8b387a8b5b563b263b832b432b132425140314310b38754969586b873b263b8324031b387b873b863b26365324381b3874285b8635382518286328132) = box12112_27_gram485_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a152b432b13242b14251431054baa2b8b387a8b5b563b263b832b432b132425140314310b38754969586b873b263b8324031b387b873b863b26365324381b3874285b8635382518286328132 box12112_27_gram485_run0_eq (box12112_27_gram485_run32_eq)

def box12112_27_gram485 : Tree 12 := .close 39 0xb1a4a152b432b13242b14251431054baa2b8b387a8b5b563b263b832b432b132425140314310b38754969586b873b263b8324031b387b873b863b26365324381b3874285b8635382518286328132
private theorem box12112_27_gram485_checked : box12112_27_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram485_run (by decide +kernel)

def box12112_27_gram481 : Tree 12 := .split 12 0xb372b873b263b372b263b372b263b372b263b372b2638163 2 8 (-107299416468304) box12112_27_gram482 box12112_27_gram485
private theorem box12112_27_gram481_checked : box12112_27_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram481_run box12112_27_gram481_left_eq box12112_27_gram481_right_eq box12112_27_gram482_checked box12112_27_gram485_checked

private def box12112_27_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram480_right.bind (run row12112Orientation.signs 23 0xa8b5b873b563b26372638163b372b8326532538676b3b263b37265325386b263b37265325386b263b3726532b263))).map Grid.toRows)
private def box12112_27_gram486_run0 : Option (Grid 12) := box12112_27_gram486_run0Rows.map Grid.ofRows
private theorem box12112_27_gram486_run0_eq : (box12112_27_gram480_right.bind (run row12112Orientation.signs 23 0xa8b5b873b563b26372638163b372b8326532538676b3b263b37265325386b263b37265325386b263b3726532b263)) = box12112_27_gram486_run0 := by decide +kernel

private theorem box12112_27_gram486_run : box12112_27_gram480_right.bind (run row12112Orientation.signs 23 0xa8b5b873b563b26372638163b372b8326532538676b3b263b37265325386b263b37265325386b263b3726532b263) = box12112_27_gram486_run0 :=
  box12112_27_gram486_run0_eq

private def box12112_27_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram486_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram486_left : Option (Grid 12) := box12112_27_gram486_leftRows.map Grid.ofRows
private theorem box12112_27_gram486_left_eq : splitChild? row12112Orientation.signs box12112_27_gram486_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram486_left := by decide +kernel

private def box12112_27_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram486_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram486_right : Option (Grid 12) := box12112_27_gram486_rightRows.map Grid.ofRows
private theorem box12112_27_gram486_right_eq : splitChild? row12112Orientation.signs box12112_27_gram486_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram486_right := by decide +kernel

private def box12112_27_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram486_left.bind (run row12112Orientation.signs 5 0xb263b372a28572835382))).map Grid.toRows)
private def box12112_27_gram487_run0 : Option (Grid 12) := box12112_27_gram487_run0Rows.map Grid.ofRows
private theorem box12112_27_gram487_run0_eq : (box12112_27_gram486_left.bind (run row12112Orientation.signs 5 0xb263b372a28572835382)) = box12112_27_gram487_run0 := by decide +kernel

private theorem box12112_27_gram487_run : box12112_27_gram486_left.bind (run row12112Orientation.signs 5 0xb263b372a28572835382) = box12112_27_gram487_run0 :=
  box12112_27_gram487_run0_eq

private def box12112_27_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram487_run0 0 0 2 3 (51997468593434) false).map Grid.toRows)
private def box12112_27_gram487_left : Option (Grid 12) := box12112_27_gram487_leftRows.map Grid.ofRows
private theorem box12112_27_gram487_left_eq : splitChild? row12112Orientation.signs box12112_27_gram487_run0 0 0 2 3 (51997468593434) false = box12112_27_gram487_left := by decide +kernel

private def box12112_27_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram487_run0 0 0 2 3 (51997468593434) true).map Grid.toRows)
private def box12112_27_gram487_right : Option (Grid 12) := box12112_27_gram487_rightRows.map Grid.ofRows
private theorem box12112_27_gram487_right_eq : splitChild? row12112Orientation.signs box12112_27_gram487_run0 0 0 2 3 (51997468593434) true = box12112_27_gram487_right := by decide +kernel

private def box12112_27_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram487_left.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b26353825182b372a1526532b1328132713251322130))).map Grid.toRows)
private def box12112_27_gram488_run0 : Option (Grid 12) := box12112_27_gram488_run0Rows.map Grid.ofRows
private theorem box12112_27_gram488_run0_eq : (box12112_27_gram487_left.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b26353825182b372a1526532b1328132713251322130)) = box12112_27_gram488_run0 := by decide +kernel

private theorem box12112_27_gram488_run : box12112_27_gram487_left.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b26353825182b372a1526532b1328132713251322130) = box12112_27_gram488_run0 :=
  box12112_27_gram488_run0_eq

def box12112_27_gram488 : Tree 12 := .close 15 0x21b7b1a57283b563b26353825182b372a1526532b1328132713251322130
private theorem box12112_27_gram488_checked : box12112_27_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram487_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram488_run (by decide +kernel)

private def box12112_27_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram487_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563538291825182b37265328132713251322130))).map Grid.toRows)
private def box12112_27_gram489_run0 : Option (Grid 12) := box12112_27_gram489_run0Rows.map Grid.ofRows
private theorem box12112_27_gram489_run0_eq : (box12112_27_gram487_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563538291825182b37265328132713251322130)) = box12112_27_gram489_run0 := by decide +kernel

private theorem box12112_27_gram489_run : box12112_27_gram487_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1947283b563538291825182b37265328132713251322130) = box12112_27_gram489_run0 :=
  box12112_27_gram489_run0_eq

def box12112_27_gram489 : Tree 12 := .close 14 0x21b7b1a5a1947283b563538291825182b37265328132713251322130
private theorem box12112_27_gram489_checked : box12112_27_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram487_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram489_run (by decide +kernel)

def box12112_27_gram487 : Tree 12 := .split 5 0xb263b372a28572835382 2 3 (51997468593434) box12112_27_gram488 box12112_27_gram489
private theorem box12112_27_gram487_checked : box12112_27_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram486_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram487_run box12112_27_gram487_left_eq box12112_27_gram487_right_eq box12112_27_gram488_checked box12112_27_gram489_checked

private def box12112_27_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram486_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b26365825382b372b83286328132))).map Grid.toRows)
private def box12112_27_gram490_run0 : Option (Grid 12) := box12112_27_gram490_run0Rows.map Grid.ofRows
private theorem box12112_27_gram490_run0_eq : (box12112_27_gram486_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b26365825382b372b83286328132)) = box12112_27_gram490_run0 := by decide +kernel

private theorem box12112_27_gram490_run : box12112_27_gram486_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b26365825382b372b83286328132) = box12112_27_gram490_run0 :=
  box12112_27_gram490_run0_eq

def box12112_27_gram490 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5b873b563a1526532b1325132a2b8b3875386a8b5b873b563b26365825382b372b83286328132
private theorem box12112_27_gram490_checked : box12112_27_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram486_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram490_run (by decide +kernel)

def box12112_27_gram486 : Tree 12 := .split 23 0xa8b5b873b563b26372638163b372b8326532538676b3b263b37265325386b263b37265325386b263b3726532b263 2 8 (-107299416468304) box12112_27_gram487 box12112_27_gram490
private theorem box12112_27_gram486_checked : box12112_27_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram486_run box12112_27_gram486_left_eq box12112_27_gram486_right_eq box12112_27_gram487_checked box12112_27_gram490_checked

def box12112_27_gram480 : Tree 12 := .split 9 0xb376b1657683728351628632613251322130 3 6 (-14799633971490) box12112_27_gram481 box12112_27_gram486
private theorem box12112_27_gram480_checked : box12112_27_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram480_run box12112_27_gram480_left_eq box12112_27_gram480_right_eq box12112_27_gram481_checked box12112_27_gram486_checked

def box12112_27_gram478 : Tree 12 := .split 0 0x0 2 3 (44075007308357) box12112_27_gram479 box12112_27_gram480
private theorem box12112_27_gram478_checked : box12112_27_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram478_run box12112_27_gram478_left_eq box12112_27_gram478_right_eq box12112_27_gram479_checked box12112_27_gram480_checked

private def box12112_27_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram477_right.bind (run row12112Orientation.signs 32 0x614343b26482b4328432613242814251843143212130431054ba32b886b7b38776b382b3b283b873b263b832b432425140314310b387b873b273b863b563b26351324031b3875496958653867283b873b8634381b387b873b8638632653281322130538632865186b376428576835183816365828632))).map Grid.toRows)
private def box12112_27_gram491_run0 : Option (Grid 12) := box12112_27_gram491_run0Rows.map Grid.ofRows
private theorem box12112_27_gram491_run0_eq : (box12112_27_gram477_right.bind (run row12112Orientation.signs 32 0x614343b26482b4328432613242814251843143212130431054ba32b886b7b38776b382b3b283b873b263b832b432425140314310b387b873b273b863b563b26351324031b3875496958653867283b873b8634381b387b873b8638632653281322130538632865186b376428576835183816365828632)) = box12112_27_gram491_run0 := by decide +kernel

private def box12112_27_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram491_run0.bind (run row12112Orientation.signs 27 0x614343b26482b4328432613242814251843143212130431054ba32b886b7b38776b382b3b283b873b263b832b432425140314310b387))).map Grid.toRows)
private def box12112_27_gram491_run32 : Option (Grid 12) := box12112_27_gram491_run32Rows.map Grid.ofRows
private theorem box12112_27_gram491_run32_eq : (box12112_27_gram491_run0.bind (run row12112Orientation.signs 27 0x614343b26482b4328432613242814251843143212130431054ba32b886b7b38776b382b3b283b873b263b832b432425140314310b387)) = box12112_27_gram491_run32 := by decide +kernel

private theorem box12112_27_gram491_run : box12112_27_gram477_right.bind (run row12112Orientation.signs 59 0x614343b26482b4328432613242814251843143212130431054ba32b886b7b38776b382b3b283b873b263b832b432425140314310b387b873b273b863b563b26351324031b3875496958653867283b873b8634381b387b873b8638632653281322130538632865186b376428576835183816365828632) = box12112_27_gram491_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x614343b26482b4328432613242814251843143212130431054ba32b886b7b38776b382b3b283b873b263b832b432425140314310b387b873b273b863b563b26351324031b3875496958653867283b873b8634381b387b873b8638632653281322130538632865186b376428576835183816365828632 box12112_27_gram491_run0_eq (box12112_27_gram491_run32_eq)

def box12112_27_gram491 : Tree 12 := .close 59 0x614343b26482b4328432613242814251843143212130431054ba32b886b7b38776b382b3b283b873b263b832b432425140314310b387b873b273b863b563b26351324031b3875496958653867283b873b8634381b387b873b8638632653281322130538632865186b376428576835183816365828632
private theorem box12112_27_gram491_checked : box12112_27_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram491_run (by decide +kernel)

def box12112_27_gram477 : Tree 12 := .split 2 0x72636132 2 8 (-96003797649718) box12112_27_gram478 box12112_27_gram491
private theorem box12112_27_gram477_checked : box12112_27_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram477_run box12112_27_gram477_left_eq box12112_27_gram477_right_eq box12112_27_gram478_checked box12112_27_gram491_checked

private def box12112_27_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram476_right.bind (run row12112Orientation.signs 5 0x72637683865265326132))).map Grid.toRows)
private def box12112_27_gram492_run0 : Option (Grid 12) := box12112_27_gram492_run0Rows.map Grid.ofRows
private theorem box12112_27_gram492_run0_eq : (box12112_27_gram476_right.bind (run row12112Orientation.signs 5 0x72637683865265326132)) = box12112_27_gram492_run0 := by decide +kernel

private theorem box12112_27_gram492_run : box12112_27_gram476_right.bind (run row12112Orientation.signs 5 0x72637683865265326132) = box12112_27_gram492_run0 :=
  box12112_27_gram492_run0_eq

private def box12112_27_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram492_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram492_left : Option (Grid 12) := box12112_27_gram492_leftRows.map Grid.ofRows
private theorem box12112_27_gram492_left_eq : splitChild? row12112Orientation.signs box12112_27_gram492_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram492_left := by decide +kernel

private def box12112_27_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram492_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram492_right : Option (Grid 12) := box12112_27_gram492_rightRows.map Grid.ofRows
private theorem box12112_27_gram492_right_eq : splitChild? row12112Orientation.signs box12112_27_gram492_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram492_right := by decide +kernel

private def box12112_27_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram492_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b873b2635163b832b3875386b873b263b832b387b873b863b263b372b173b263b372b263516265325386b3767683728381638632))).map Grid.toRows)
private def box12112_27_gram493_run0 : Option (Grid 12) := box12112_27_gram493_run0Rows.map Grid.ofRows
private theorem box12112_27_gram493_run0_eq : (box12112_27_gram492_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b873b2635163b832b3875386b873b263b832b387b873b863b263b372b173b263b372b263516265325386b3767683728381638632)) = box12112_27_gram493_run0 := by decide +kernel

private def box12112_27_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram493_run0.bind (run row12112Orientation.signs 21 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b832))).map Grid.toRows)
private def box12112_27_gram493_run32 : Option (Grid 12) := box12112_27_gram493_run32Rows.map Grid.ofRows
private theorem box12112_27_gram493_run32_eq : (box12112_27_gram493_run0.bind (run row12112Orientation.signs 21 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b832)) = box12112_27_gram493_run32 := by decide +kernel

private theorem box12112_27_gram493_run : box12112_27_gram492_left.bind (run row12112Orientation.signs 53 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b873b2635163b832b3875386b873b263b832b387b873b863b263b372b173b263b372b263516265325386b3767683728381638632) = box12112_27_gram493_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b873b2635163b832b3875386b873b263b832b387b873b863b263b372b173b263b372b263516265325386b3767683728381638632 box12112_27_gram493_run0_eq (box12112_27_gram493_run32_eq)

private def box12112_27_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram493_run32 0 0 2 3 (44075007308357) false).map Grid.toRows)
private def box12112_27_gram493_left : Option (Grid 12) := box12112_27_gram493_leftRows.map Grid.ofRows
private theorem box12112_27_gram493_left_eq : splitChild? row12112Orientation.signs box12112_27_gram493_run32 0 0 2 3 (44075007308357) false = box12112_27_gram493_left := by decide +kernel

private def box12112_27_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram493_run32 0 0 2 3 (44075007308357) true).map Grid.toRows)
private def box12112_27_gram493_right : Option (Grid 12) := box12112_27_gram493_rightRows.map Grid.ofRows
private theorem box12112_27_gram493_right_eq : splitChild? row12112Orientation.signs box12112_27_gram493_run32 0 0 2 3 (44075007308357) true = box12112_27_gram493_right := by decide +kernel

private def box12112_27_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram493_left.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563a152b8326532b132813251322130a2b8b3875386a8b5b263b8328632b532))).map Grid.toRows)
private def box12112_27_gram494_run0 : Option (Grid 12) := box12112_27_gram494_run0Rows.map Grid.ofRows
private theorem box12112_27_gram494_run0_eq : (box12112_27_gram493_left.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563a152b8326532b132813251322130a2b8b3875386a8b5b263b8328632b532)) = box12112_27_gram494_run0 := by decide +kernel

private theorem box12112_27_gram494_run : box12112_27_gram493_left.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563a152b8326532b132813251322130a2b8b3875386a8b5b263b8328632b532) = box12112_27_gram494_run0 :=
  box12112_27_gram494_run0_eq

def box12112_27_gram494 : Tree 12 := .close 20 0x51baa1b8b1a5b873b563a152b8326532b132813251322130a2b8b3875386a8b5b263b8328632b532
private theorem box12112_27_gram494_checked : box12112_27_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram493_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram494_run (by decide +kernel)

private def box12112_27_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram493_right.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b26343b2b83240314310b38770b3b873b26343b2b832b032425140314310b38754969586b873b26343b2b8326532513242514031b38754965386b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b263b83265327081b3875386b873b2638163b063b832863265328132613260322130))).map Grid.toRows)
private def box12112_27_gram495_run0 : Option (Grid 12) := box12112_27_gram495_run0Rows.map Grid.ofRows
private theorem box12112_27_gram495_run0_eq : (box12112_27_gram493_right.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b26343b2b83240314310b38770b3b873b26343b2b832b032425140314310b38754969586b873b26343b2b8326532513242514031b38754965386b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b263b83265327081b3875386b873b2638163b063b832863265328132613260322130)) = box12112_27_gram495_run0 := by decide +kernel

private def box12112_27_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram495_run0.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b26343b2b83240314310b38770b3b873b26343b2b832b032425140314310b38754969586b873b26343b2b8326532513242514031b38754965386b873b26343b2b832))).map Grid.toRows)
private def box12112_27_gram495_run32 : Option (Grid 12) := box12112_27_gram495_run32Rows.map Grid.ofRows
private theorem box12112_27_gram495_run32_eq : (box12112_27_gram495_run0.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b26343b2b83240314310b38770b3b873b26343b2b832b032425140314310b38754969586b873b26343b2b8326532513242514031b38754965386b873b26343b2b832)) = box12112_27_gram495_run32 := by decide +kernel

private def box12112_27_gram495_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram495_run32.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b263))).map Grid.toRows)
private def box12112_27_gram495_run64 : Option (Grid 12) := box12112_27_gram495_run64Rows.map Grid.ofRows
private theorem box12112_27_gram495_run64_eq : (box12112_27_gram495_run32.bind (run row12112Orientation.signs 32 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b263)) = box12112_27_gram495_run64 := by decide +kernel

private def box12112_27_gram495_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram495_run64.bind (run row12112Orientation.signs 3 0x543154ba51ba))).map Grid.toRows)
private def box12112_27_gram495_run96 : Option (Grid 12) := box12112_27_gram495_run96Rows.map Grid.ofRows
private theorem box12112_27_gram495_run96_eq : (box12112_27_gram495_run64.bind (run row12112Orientation.signs 3 0x543154ba51ba)) = box12112_27_gram495_run96 := by decide +kernel

private theorem box12112_27_gram495_run : box12112_27_gram493_right.bind (run row12112Orientation.signs 99 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b26343b2b83240314310b38770b3b873b26343b2b832b032425140314310b38754969586b873b26343b2b8326532513242514031b38754965386b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b263b83265327081b3875386b873b2638163b063b832863265328132613260322130) = box12112_27_gram495_run96 :=
  run_from_eq row12112Orientation.signs 32 67 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b26343b2b83240314310b38770b3b873b26343b2b832b032425140314310b38754969586b873b26343b2b8326532513242514031b38754965386b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b263b83265327081b3875386b873b2638163b063b832863265328132613260322130 box12112_27_gram495_run0_eq (run_from_eq row12112Orientation.signs 32 35 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b26343b2b83240314310b38770b3b873b26343b2b832b032425140314310b38754969586b873b26343b2b8326532513242514031b38754965386b873b26343b2b832 box12112_27_gram495_run32_eq (run_from_eq row12112Orientation.signs 32 3 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b263 box12112_27_gram495_run64_eq (box12112_27_gram495_run96_eq)))

def box12112_27_gram495 : Tree 12 := .close 99 0x543154ba51baa1b8b1a443b2a152b43242b14251431054bab563b263b432b132425140314310b387549642a5b873b263b832403164804310a2b8b387a8b5b8738073b563b26343b2b83240314310b38770b3b873b26343b2b832b032425140314310b38754969586b873b26343b2b8326532513242514031b38754965386b873b26343b2b832653251324251b387549695865386b873b263b83265325132b3875386b873b263b83265327081b3875386b873b2638163b063b832863265328132613260322130
private theorem box12112_27_gram495_checked : box12112_27_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram493_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram495_run (by decide +kernel)

def box12112_27_gram493 : Tree 12 := .split 53 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b387b873b263b832b387b873b2635163b832b3875386b873b263b832b387b873b863b263b372b173b263b372b263516265325386b3767683728381638632 2 3 (44075007308357) box12112_27_gram494 box12112_27_gram495
private theorem box12112_27_gram493_checked : box12112_27_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram492_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram493_run box12112_27_gram493_left_eq box12112_27_gram493_right_eq box12112_27_gram494_checked box12112_27_gram495_checked

private def box12112_27_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram492_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_27_gram496_run0 : Option (Grid 12) := box12112_27_gram496_run0Rows.map Grid.ofRows
private theorem box12112_27_gram496_run0_eq : (box12112_27_gram492_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_27_gram496_run0 := by decide +kernel

private theorem box12112_27_gram496_run : box12112_27_gram492_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_27_gram496_run0 :=
  box12112_27_gram496_run0_eq

def box12112_27_gram496 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_27_gram496_checked : box12112_27_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram492_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram496_run (by decide +kernel)

def box12112_27_gram492 : Tree 12 := .split 5 0x72637683865265326132 2 8 (-96003797649718) box12112_27_gram493 box12112_27_gram496
private theorem box12112_27_gram492_checked : box12112_27_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram492_run box12112_27_gram492_left_eq box12112_27_gram492_right_eq box12112_27_gram493_checked box12112_27_gram496_checked

def box12112_27_gram476 : Tree 12 := .split 3 0x865265322130 3 6 (-3022811876381) box12112_27_gram477 box12112_27_gram492
theorem box12112_27_gram476_checked : box12112_27_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram475_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram476_run box12112_27_gram476_left_eq box12112_27_gram476_right_eq box12112_27_gram477_checked box12112_27_gram492_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
