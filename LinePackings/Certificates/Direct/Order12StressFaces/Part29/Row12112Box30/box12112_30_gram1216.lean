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
private theorem box12112_30_gram1216_run : box12112_30_gram1192_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1192_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1192_right

private def box12112_30_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1192_right 0 0 2 3 (93016673321898) false).map Grid.toRows)
private def box12112_30_gram1216_left : Option (Grid 12) := box12112_30_gram1216_leftRows.map Grid.ofRows
private theorem box12112_30_gram1216_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1192_right 0 0 2 3 (93016673321898) false = box12112_30_gram1216_left := by decide +kernel

private def box12112_30_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1192_right 0 0 2 3 (93016673321898) true).map Grid.toRows)
private def box12112_30_gram1216_right : Option (Grid 12) := box12112_30_gram1216_rightRows.map Grid.ofRows
private theorem box12112_30_gram1216_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1192_right 0 0 2 3 (93016673321898) true = box12112_30_gram1216_right := by decide +kernel

private def box12112_30_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1216_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_30_gram1217_run0 : Option (Grid 12) := box12112_30_gram1217_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1217_run0_eq : (box12112_30_gram1216_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_30_gram1217_run0 := by decide +kernel

private theorem box12112_30_gram1217_run : box12112_30_gram1216_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_30_gram1217_run0 :=
  box12112_30_gram1217_run0_eq

private def box12112_30_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1217_run0 0 0 3 6 (162587743698586) false).map Grid.toRows)
private def box12112_30_gram1217_left : Option (Grid 12) := box12112_30_gram1217_leftRows.map Grid.ofRows
private theorem box12112_30_gram1217_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1217_run0 0 0 3 6 (162587743698586) false = box12112_30_gram1217_left := by decide +kernel

private def box12112_30_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1217_run0 0 0 3 6 (162587743698586) true).map Grid.toRows)
private def box12112_30_gram1217_right : Option (Grid 12) := box12112_30_gram1217_rightRows.map Grid.ofRows
private theorem box12112_30_gram1217_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1217_run0 0 0 3 6 (162587743698586) true = box12112_30_gram1217_right := by decide +kernel

private def box12112_30_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1217_left.bind (run row12112Orientation.signs 3 0xb38686736130))).map Grid.toRows)
private def box12112_30_gram1218_run0 : Option (Grid 12) := box12112_30_gram1218_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1218_run0_eq : (box12112_30_gram1217_left.bind (run row12112Orientation.signs 3 0xb38686736130)) = box12112_30_gram1218_run0 := by decide +kernel

private theorem box12112_30_gram1218_run : box12112_30_gram1217_left.bind (run row12112Orientation.signs 3 0xb38686736130) = box12112_30_gram1218_run0 :=
  box12112_30_gram1218_run0_eq

private def box12112_30_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1218_run0 0 0 2 8 (-74785813889195) false).map Grid.toRows)
private def box12112_30_gram1218_left : Option (Grid 12) := box12112_30_gram1218_leftRows.map Grid.ofRows
private theorem box12112_30_gram1218_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1218_run0 0 0 2 8 (-74785813889195) false = box12112_30_gram1218_left := by decide +kernel

private def box12112_30_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1218_run0 0 0 2 8 (-74785813889195) true).map Grid.toRows)
private def box12112_30_gram1218_right : Option (Grid 12) := box12112_30_gram1218_rightRows.map Grid.ofRows
private theorem box12112_30_gram1218_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1218_run0 0 0 2 8 (-74785813889195) true = box12112_30_gram1218_right := by decide +kernel

private def box12112_30_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1218_left.bind (run row12112Orientation.signs 4 0xb263b387b8736582))).map Grid.toRows)
private def box12112_30_gram1219_run0 : Option (Grid 12) := box12112_30_gram1219_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1219_run0_eq : (box12112_30_gram1218_left.bind (run row12112Orientation.signs 4 0xb263b387b8736582)) = box12112_30_gram1219_run0 := by decide +kernel

private theorem box12112_30_gram1219_run : box12112_30_gram1218_left.bind (run row12112Orientation.signs 4 0xb263b387b8736582) = box12112_30_gram1219_run0 :=
  box12112_30_gram1219_run0_eq

private def box12112_30_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1219_run0 0 0 2 3 (61446522637750) false).map Grid.toRows)
private def box12112_30_gram1219_left : Option (Grid 12) := box12112_30_gram1219_leftRows.map Grid.ofRows
private theorem box12112_30_gram1219_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1219_run0 0 0 2 3 (61446522637750) false = box12112_30_gram1219_left := by decide +kernel

private def box12112_30_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1219_run0 0 0 2 3 (61446522637750) true).map Grid.toRows)
private def box12112_30_gram1219_right : Option (Grid 12) := box12112_30_gram1219_rightRows.map Grid.ofRows
private theorem box12112_30_gram1219_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1219_run0 0 0 2 3 (61446522637750) true = box12112_30_gram1219_right := by decide +kernel

private def box12112_30_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1219_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_30_gram1220_run0 : Option (Grid 12) := box12112_30_gram1220_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1220_run0_eq : (box12112_30_gram1219_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362)) = box12112_30_gram1220_run0 := by decide +kernel

private theorem box12112_30_gram1220_run : box12112_30_gram1219_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362) = box12112_30_gram1220_run0 :=
  box12112_30_gram1220_run0_eq

def box12112_30_gram1220 : Tree 12 := .close 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362
private theorem box12112_30_gram1220_checked : box12112_30_gram1220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1219_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1220_run (by decide +kernel)

private def box12112_30_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1219_right.bind (run row12112Orientation.signs 22 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b3629271b26372638162613272302130))).map Grid.toRows)
private def box12112_30_gram1221_run0 : Option (Grid 12) := box12112_30_gram1221_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1221_run0_eq : (box12112_30_gram1219_right.bind (run row12112Orientation.signs 22 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b3629271b26372638162613272302130)) = box12112_30_gram1221_run0 := by decide +kernel

private theorem box12112_30_gram1221_run : box12112_30_gram1219_right.bind (run row12112Orientation.signs 22 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b3629271b26372638162613272302130) = box12112_30_gram1221_run0 :=
  box12112_30_gram1221_run0_eq

private def box12112_30_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1221_run0 0 0 3 6 (139124545699893) false).map Grid.toRows)
private def box12112_30_gram1221_left : Option (Grid 12) := box12112_30_gram1221_leftRows.map Grid.ofRows
private theorem box12112_30_gram1221_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1221_run0 0 0 3 6 (139124545699893) false = box12112_30_gram1221_left := by decide +kernel

private def box12112_30_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1221_run0 0 0 3 6 (139124545699893) true).map Grid.toRows)
private def box12112_30_gram1221_right : Option (Grid 12) := box12112_30_gram1221_rightRows.map Grid.ofRows
private theorem box12112_30_gram1221_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1221_run0 0 0 3 6 (139124545699893) true = box12112_30_gram1221_right := by decide +kernel

private def box12112_30_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1221_left.bind (run row12112Orientation.signs 8 0x756372637683b1735162653261326032))).map Grid.toRows)
private def box12112_30_gram1222_run0 : Option (Grid 12) := box12112_30_gram1222_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1222_run0_eq : (box12112_30_gram1221_left.bind (run row12112Orientation.signs 8 0x756372637683b1735162653261326032)) = box12112_30_gram1222_run0 := by decide +kernel

private theorem box12112_30_gram1222_run : box12112_30_gram1221_left.bind (run row12112Orientation.signs 8 0x756372637683b1735162653261326032) = box12112_30_gram1222_run0 :=
  box12112_30_gram1222_run0_eq

private def box12112_30_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1222_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram1222_left : Option (Grid 12) := box12112_30_gram1222_leftRows.map Grid.ofRows
private theorem box12112_30_gram1222_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1222_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram1222_left := by decide +kernel

private def box12112_30_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1222_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram1222_right : Option (Grid 12) := box12112_30_gram1222_rightRows.map Grid.ofRows
private theorem box12112_30_gram1222_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1222_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram1222_right := by decide +kernel

private def box12112_30_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1222_left.bind (run row12112Orientation.signs 12 0xb263b387b873b362b3875186b8738673b263b3627285b263))).map Grid.toRows)
private def box12112_30_gram1223_run0 : Option (Grid 12) := box12112_30_gram1223_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1223_run0_eq : (box12112_30_gram1222_left.bind (run row12112Orientation.signs 12 0xb263b387b873b362b3875186b8738673b263b3627285b263)) = box12112_30_gram1223_run0 := by decide +kernel

private theorem box12112_30_gram1223_run : box12112_30_gram1222_left.bind (run row12112Orientation.signs 12 0xb263b387b873b362b3875186b8738673b263b3627285b263) = box12112_30_gram1223_run0 :=
  box12112_30_gram1223_run0_eq

private def box12112_30_gram1223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1223_run0 0 0 2 3 (77231597979824) false).map Grid.toRows)
private def box12112_30_gram1223_left : Option (Grid 12) := box12112_30_gram1223_leftRows.map Grid.ofRows
private theorem box12112_30_gram1223_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1223_run0 0 0 2 3 (77231597979824) false = box12112_30_gram1223_left := by decide +kernel

private def box12112_30_gram1223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1223_run0 0 0 2 3 (77231597979824) true).map Grid.toRows)
private def box12112_30_gram1223_right : Option (Grid 12) := box12112_30_gram1223_rightRows.map Grid.ofRows
private theorem box12112_30_gram1223_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1223_run0 0 0 2 3 (77231597979824) true = box12112_30_gram1223_right := by decide +kernel

private def box12112_30_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1223_left.bind (run row12112Orientation.signs 19 0x728582b3b28372838273b372b36272b3b283b873b263b372b36272857563b263b372b3626532))).map Grid.toRows)
private def box12112_30_gram1224_run0 : Option (Grid 12) := box12112_30_gram1224_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1224_run0_eq : (box12112_30_gram1223_left.bind (run row12112Orientation.signs 19 0x728582b3b28372838273b372b36272b3b283b873b263b372b36272857563b263b372b3626532)) = box12112_30_gram1224_run0 := by decide +kernel

private theorem box12112_30_gram1224_run : box12112_30_gram1223_left.bind (run row12112Orientation.signs 19 0x728582b3b28372838273b372b36272b3b283b873b263b372b36272857563b263b372b3626532) = box12112_30_gram1224_run0 :=
  box12112_30_gram1224_run0_eq

def box12112_30_gram1224 : Tree 12 := .close 19 0x728582b3b28372838273b372b36272b3b283b873b263b372b36272857563b263b372b3626532
private theorem box12112_30_gram1224_checked : box12112_30_gram1224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1223_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1224_run (by decide +kernel)

private def box12112_30_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1223_right.bind (run row12112Orientation.signs 32 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b3724031432143916521421072857563b2634253b36293629162b062653261325132603292712130))).map Grid.toRows)
private def box12112_30_gram1225_run0 : Option (Grid 12) := box12112_30_gram1225_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1225_run0_eq : (box12112_30_gram1223_right.bind (run row12112Orientation.signs 32 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b3724031432143916521421072857563b2634253b36293629162b062653261325132603292712130)) = box12112_30_gram1225_run0 := by decide +kernel

private def box12112_30_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1225_run0.bind (run row12112Orientation.signs 7 0xb263b372b362403143214230b263))).map Grid.toRows)
private def box12112_30_gram1225_run32 : Option (Grid 12) := box12112_30_gram1225_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1225_run32_eq : (box12112_30_gram1225_run0.bind (run row12112Orientation.signs 7 0xb263b372b362403143214230b263)) = box12112_30_gram1225_run32 := by decide +kernel

private theorem box12112_30_gram1225_run : box12112_30_gram1223_right.bind (run row12112Orientation.signs 39 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b3724031432143916521421072857563b2634253b36293629162b062653261325132603292712130) = box12112_30_gram1225_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b3724031432143916521421072857563b2634253b36293629162b062653261325132603292712130 box12112_30_gram1225_run0_eq (box12112_30_gram1225_run32_eq)

private def box12112_30_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1225_run32 0 0 3 6 (127392946700546) false).map Grid.toRows)
private def box12112_30_gram1225_left : Option (Grid 12) := box12112_30_gram1225_leftRows.map Grid.ofRows
private theorem box12112_30_gram1225_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1225_run32 0 0 3 6 (127392946700546) false = box12112_30_gram1225_left := by decide +kernel

private def box12112_30_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1225_run32 0 0 3 6 (127392946700546) true).map Grid.toRows)
private def box12112_30_gram1225_right : Option (Grid 12) := box12112_30_gram1225_rightRows.map Grid.ofRows
private theorem box12112_30_gram1225_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1225_run32 0 0 3 6 (127392946700546) true = box12112_30_gram1225_right := by decide +kernel

private def box12112_30_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1225_left.bind (run row12112Orientation.signs 32 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b582b372b172b362513264514031b4214321b980b970423054ba429653868673b563b263b0637063b372b172b3627632b432b1325132907140314321643042305386a19476837183b8738673b263726381637063b372b36291629062763261326032403143214230))).map Grid.toRows)
private def box12112_30_gram1226_run0 : Option (Grid 12) := box12112_30_gram1226_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1226_run0_eq : (box12112_30_gram1225_left.bind (run row12112Orientation.signs 32 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b582b372b172b362513264514031b4214321b980b970423054ba429653868673b563b263b0637063b372b172b3627632b432b1325132907140314321643042305386a19476837183b8738673b263726381637063b372b36291629062763261326032403143214230)) = box12112_30_gram1226_run0 := by decide +kernel

private def box12112_30_gram1226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1226_run0.bind (run row12112Orientation.signs 32 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b582b372b172b362513264514031b4214321b980b970423054ba429653868673b563b263b0637063))).map Grid.toRows)
private def box12112_30_gram1226_run32 : Option (Grid 12) := box12112_30_gram1226_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1226_run32_eq : (box12112_30_gram1226_run0.bind (run row12112Orientation.signs 32 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b582b372b172b362513264514031b4214321b980b970423054ba429653868673b563b263b0637063)) = box12112_30_gram1226_run32 := by decide +kernel

private def box12112_30_gram1226_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1226_run32.bind (run row12112Orientation.signs 22 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172))).map Grid.toRows)
private def box12112_30_gram1226_run64 : Option (Grid 12) := box12112_30_gram1226_run64Rows.map Grid.ofRows
private theorem box12112_30_gram1226_run64_eq : (box12112_30_gram1226_run32.bind (run row12112Orientation.signs 22 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172)) = box12112_30_gram1226_run64 := by decide +kernel

private theorem box12112_30_gram1226_run : box12112_30_gram1225_left.bind (run row12112Orientation.signs 86 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b582b372b172b362513264514031b4214321b980b970423054ba429653868673b563b263b0637063b372b172b3627632b432b1325132907140314321643042305386a19476837183b8738673b263726381637063b372b36291629062763261326032403143214230) = box12112_30_gram1226_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b582b372b172b362513264514031b4214321b980b970423054ba429653868673b563b263b0637063b372b172b3627632b432b1325132907140314321643042305386a19476837183b8738673b263726381637063b372b36291629062763261326032403143214230 box12112_30_gram1226_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b582b372b172b362513264514031b4214321b980b970423054ba429653868673b563b263b0637063 box12112_30_gram1226_run32_eq (box12112_30_gram1226_run64_eq))

def box12112_30_gram1226 : Tree 12 := .close 86 0xb274b4837483b8738473b26374b243b2b3728452743272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b563b263b582b372b172b362513264514031b4214321b980b970423054ba429653868673b563b263b0637063b372b172b3627632b432b1325132907140314321643042305386a19476837183b8738673b263726381637063b372b36291629062763261326032403143214230
private theorem box12112_30_gram1226_checked : box12112_30_gram1226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1225_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1226_run (by decide +kernel)

private def box12112_30_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1225_right.bind (run row12112Orientation.signs 32 0xb194917474b2b17242b1b4217421b9807483b873b2637263b06384534253b372b172b362b1325386768371838673b263b372b36291628162b062906280627632b432613260324230))).map Grid.toRows)
private def box12112_30_gram1227_run0 : Option (Grid 12) := box12112_30_gram1227_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1227_run0_eq : (box12112_30_gram1225_right.bind (run row12112Orientation.signs 32 0xb194917474b2b17242b1b4217421b9807483b873b2637263b06384534253b372b172b362b1325386768371838673b263b372b36291628162b062906280627632b432613260324230)) = box12112_30_gram1227_run0 := by decide +kernel

private def box12112_30_gram1227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1227_run0.bind (run row12112Orientation.signs 4 0xb194917474b2b172))).map Grid.toRows)
private def box12112_30_gram1227_run32 : Option (Grid 12) := box12112_30_gram1227_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1227_run32_eq : (box12112_30_gram1227_run0.bind (run row12112Orientation.signs 4 0xb194917474b2b172)) = box12112_30_gram1227_run32 := by decide +kernel

private theorem box12112_30_gram1227_run : box12112_30_gram1225_right.bind (run row12112Orientation.signs 36 0xb194917474b2b17242b1b4217421b9807483b873b2637263b06384534253b372b172b362b1325386768371838673b263b372b36291628162b062906280627632b432613260324230) = box12112_30_gram1227_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb194917474b2b17242b1b4217421b9807483b873b2637263b06384534253b372b172b362b1325386768371838673b263b372b36291628162b062906280627632b432613260324230 box12112_30_gram1227_run0_eq (box12112_30_gram1227_run32_eq)

def box12112_30_gram1227 : Tree 12 := .close 36 0xb194917474b2b17242b1b4217421b9807483b873b2637263b06384534253b372b172b362b1325386768371838673b263b372b36291628162b062906280627632b432613260324230
private theorem box12112_30_gram1227_checked : box12112_30_gram1227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1225_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1227_run (by decide +kernel)

def box12112_30_gram1225 : Tree 12 := .split 39 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b3724031432143916521421072857563b2634253b36293629162b062653261325132603292712130 3 6 (127392946700546) box12112_30_gram1226 box12112_30_gram1227
private theorem box12112_30_gram1225_checked : box12112_30_gram1225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1223_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1225_run box12112_30_gram1225_left_eq box12112_30_gram1225_right_eq box12112_30_gram1226_checked box12112_30_gram1227_checked

def box12112_30_gram1223 : Tree 12 := .split 12 0xb263b387b873b362b3875186b8738673b263b3627285b263 2 3 (77231597979824) box12112_30_gram1224 box12112_30_gram1225
private theorem box12112_30_gram1223_checked : box12112_30_gram1223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1222_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1223_run box12112_30_gram1223_left_eq box12112_30_gram1223_right_eq box12112_30_gram1224_checked box12112_30_gram1225_checked

private def box12112_30_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1222_right.bind (run row12112Orientation.signs 9 0x873272803280326072307083706360828062))).map Grid.toRows)
private def box12112_30_gram1228_run0 : Option (Grid 12) := box12112_30_gram1228_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1228_run0_eq : (box12112_30_gram1222_right.bind (run row12112Orientation.signs 9 0x873272803280326072307083706360828062)) = box12112_30_gram1228_run0 := by decide +kernel

private theorem box12112_30_gram1228_run : box12112_30_gram1222_right.bind (run row12112Orientation.signs 9 0x873272803280326072307083706360828062) = box12112_30_gram1228_run0 :=
  box12112_30_gram1228_run0_eq

def box12112_30_gram1228 : Tree 12 := .close 9 0x873272803280326072307083706360828062
private theorem box12112_30_gram1228_checked : box12112_30_gram1228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1222_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1228_run (by decide +kernel)

def box12112_30_gram1222 : Tree 12 := .split 8 0x756372637683b1735162653261326032 2 8 (-97240534856991) box12112_30_gram1223 box12112_30_gram1228
private theorem box12112_30_gram1222_checked : box12112_30_gram1222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1221_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1222_run box12112_30_gram1222_left_eq box12112_30_gram1222_right_eq box12112_30_gram1223_checked box12112_30_gram1228_checked

private def box12112_30_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1221_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b5639562b362536251626352b432b13261325132435142516521432121304210b38793b632b6b28682b3549395836583b973b87386734253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375636182917251626532726176212130b38732b6b38672857593768395836583b87386737263b36293626132))).map Grid.toRows)
private def box12112_30_gram1229_run0 : Option (Grid 12) := box12112_30_gram1229_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1229_run0_eq : (box12112_30_gram1221_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b5639562b362536251626352b432b13261325132435142516521432121304210b38793b632b6b28682b3549395836583b973b87386734253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375636182917251626532726176212130b38732b6b38672857593768395836583b87386737263b36293626132)) = box12112_30_gram1229_run0 := by decide +kernel

private def box12112_30_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1229_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b5639562b362536251626352b432b13261325132435142516521432121304210b38793b632b6b28682b3549395836583b973b87386734253b36253625162635265326132513243917621))).map Grid.toRows)
private def box12112_30_gram1229_run32 : Option (Grid 12) := box12112_30_gram1229_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1229_run32_eq : (box12112_30_gram1229_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b5639562b362536251626352b432b13261325132435142516521432121304210b38793b632b6b28682b3549395836583b973b87386734253b36253625162635265326132513243917621)) = box12112_30_gram1229_run32 := by decide +kernel

private def box12112_30_gram1229_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1229_run32.bind (run row12112Orientation.signs 10 0xb1545493b5839583b873b5639562b36253625162))).map Grid.toRows)
private def box12112_30_gram1229_run64 : Option (Grid 12) := box12112_30_gram1229_run64Rows.map Grid.ofRows
private theorem box12112_30_gram1229_run64_eq : (box12112_30_gram1229_run32.bind (run row12112Orientation.signs 10 0xb1545493b5839583b873b5639562b36253625162)) = box12112_30_gram1229_run64 := by decide +kernel

private theorem box12112_30_gram1229_run : box12112_30_gram1221_right.bind (run row12112Orientation.signs 74 0xb1545493b5839583b873b5639562b362536251626352b432b13261325132435142516521432121304210b38793b632b6b28682b3549395836583b973b87386734253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375636182917251626532726176212130b38732b6b38672857593768395836583b87386737263b36293626132) = box12112_30_gram1229_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0xb1545493b5839583b873b5639562b362536251626352b432b13261325132435142516521432121304210b38793b632b6b28682b3549395836583b973b87386734253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375636182917251626532726176212130b38732b6b38672857593768395836583b87386737263b36293626132 box12112_30_gram1229_run0_eq (run_from_eq row12112Orientation.signs 32 10 0xb1545493b5839583b873b5639562b362536251626352b432b13261325132435142516521432121304210b38793b632b6b28682b3549395836583b973b87386734253b36253625162635265326132513243917621 box12112_30_gram1229_run32_eq (box12112_30_gram1229_run64_eq))

def box12112_30_gram1229 : Tree 12 := .close 74 0xb1545493b5839583b873b5639562b362536251626352b432b13261325132435142516521432121304210b38793b632b6b28682b3549395836583b973b87386734253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375636182917251626532726176212130b38732b6b38672857593768395836583b87386737263b36293626132
private theorem box12112_30_gram1229_checked : box12112_30_gram1229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1221_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1229_run (by decide +kernel)

def box12112_30_gram1221 : Tree 12 := .split 22 0xb387b873b362b387b873b263b362b387b873b263b362b387b873b263b3629271b26372638162613272302130 3 6 (139124545699893) box12112_30_gram1222 box12112_30_gram1229
private theorem box12112_30_gram1221_checked : box12112_30_gram1221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1219_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1221_run box12112_30_gram1221_left_eq box12112_30_gram1221_right_eq box12112_30_gram1222_checked box12112_30_gram1229_checked

def box12112_30_gram1219 : Tree 12 := .split 4 0xb263b387b8736582 2 3 (61446522637750) box12112_30_gram1220 box12112_30_gram1221
private theorem box12112_30_gram1219_checked : box12112_30_gram1219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1218_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1219_run box12112_30_gram1219_left_eq box12112_30_gram1219_right_eq box12112_30_gram1220_checked box12112_30_gram1221_checked

private def box12112_30_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1218_right.bind (run row12112Orientation.signs 5 0xb387b386b86386208062))).map Grid.toRows)
private def box12112_30_gram1230_run0 : Option (Grid 12) := box12112_30_gram1230_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1230_run0_eq : (box12112_30_gram1218_right.bind (run row12112Orientation.signs 5 0xb387b386b86386208062)) = box12112_30_gram1230_run0 := by decide +kernel

private theorem box12112_30_gram1230_run : box12112_30_gram1218_right.bind (run row12112Orientation.signs 5 0xb387b386b86386208062) = box12112_30_gram1230_run0 :=
  box12112_30_gram1230_run0_eq

def box12112_30_gram1230 : Tree 12 := .close 5 0xb387b386b86386208062
private theorem box12112_30_gram1230_checked : box12112_30_gram1230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1218_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1230_run (by decide +kernel)

def box12112_30_gram1218 : Tree 12 := .split 3 0xb38686736130 2 8 (-74785813889195) box12112_30_gram1219 box12112_30_gram1230
private theorem box12112_30_gram1218_checked : box12112_30_gram1218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1217_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1218_run box12112_30_gram1218_left_eq box12112_30_gram1218_right_eq box12112_30_gram1219_checked box12112_30_gram1230_checked

private def box12112_30_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1217_right.bind (run row12112Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12112_30_gram1231_run0 : Option (Grid 12) := box12112_30_gram1231_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1231_run0_eq : (box12112_30_gram1217_right.bind (run row12112Orientation.signs 1 0x9063)) = box12112_30_gram1231_run0 := by decide +kernel

private theorem box12112_30_gram1231_run : box12112_30_gram1217_right.bind (run row12112Orientation.signs 1 0x9063) = box12112_30_gram1231_run0 :=
  box12112_30_gram1231_run0_eq

def box12112_30_gram1231 : Tree 12 := .close 1 0x9063
private theorem box12112_30_gram1231_checked : box12112_30_gram1231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1217_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1231_run (by decide +kernel)

def box12112_30_gram1217 : Tree 12 := .split 1 0x6032 3 6 (162587743698586) box12112_30_gram1218 box12112_30_gram1231
private theorem box12112_30_gram1217_checked : box12112_30_gram1217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1216_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1217_run box12112_30_gram1217_left_eq box12112_30_gram1217_right_eq box12112_30_gram1218_checked box12112_30_gram1231_checked

private def box12112_30_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1216_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021306120321021303210425372302130))).map Grid.toRows)
private def box12112_30_gram1232_run0 : Option (Grid 12) := box12112_30_gram1232_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1232_run0_eq : (box12112_30_gram1216_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021306120321021303210425372302130)) = box12112_30_gram1232_run0 := by decide +kernel

private theorem box12112_30_gram1232_run : box12112_30_gram1216_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021306120321021303210425372302130) = box12112_30_gram1232_run0 :=
  box12112_30_gram1232_run0_eq

private def box12112_30_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1232_run0 0 0 3 6 (162587743698586) false).map Grid.toRows)
private def box12112_30_gram1232_left : Option (Grid 12) := box12112_30_gram1232_leftRows.map Grid.ofRows
private theorem box12112_30_gram1232_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1232_run0 0 0 3 6 (162587743698586) false = box12112_30_gram1232_left := by decide +kernel

private def box12112_30_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1232_run0 0 0 3 6 (162587743698586) true).map Grid.toRows)
private def box12112_30_gram1232_right : Option (Grid 12) := box12112_30_gram1232_rightRows.map Grid.ofRows
private theorem box12112_30_gram1232_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1232_run0 0 0 3 6 (162587743698586) true = box12112_30_gram1232_right := by decide +kernel

private def box12112_30_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1232_left.bind (run row12112Orientation.signs 32 0xb432b13242514321b387b873b362513251424230b387b873b2634031432142304210b387b873b36240314321b3874391b873b263726393629162927172617621b120b387b3867683b87386737263b06361326032))).map Grid.toRows)
private def box12112_30_gram1233_run0 : Option (Grid 12) := box12112_30_gram1233_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1233_run0_eq : (box12112_30_gram1232_left.bind (run row12112Orientation.signs 32 0xb432b13242514321b387b873b362513251424230b387b873b2634031432142304210b387b873b36240314321b3874391b873b263726393629162927172617621b120b387b3867683b87386737263b06361326032)) = box12112_30_gram1233_run0 := by decide +kernel

private def box12112_30_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1233_run0.bind (run row12112Orientation.signs 10 0xb432b13242514321b387b873b362513251424230))).map Grid.toRows)
private def box12112_30_gram1233_run32 : Option (Grid 12) := box12112_30_gram1233_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1233_run32_eq : (box12112_30_gram1233_run0.bind (run row12112Orientation.signs 10 0xb432b13242514321b387b873b362513251424230)) = box12112_30_gram1233_run32 := by decide +kernel

private theorem box12112_30_gram1233_run : box12112_30_gram1232_left.bind (run row12112Orientation.signs 42 0xb432b13242514321b387b873b362513251424230b387b873b2634031432142304210b387b873b36240314321b3874391b873b263726393629162927172617621b120b387b3867683b87386737263b06361326032) = box12112_30_gram1233_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb432b13242514321b387b873b362513251424230b387b873b2634031432142304210b387b873b36240314321b3874391b873b263726393629162927172617621b120b387b3867683b87386737263b06361326032 box12112_30_gram1233_run0_eq (box12112_30_gram1233_run32_eq)

private def box12112_30_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1233_run32 0 0 2 8 (-85727987773200) false).map Grid.toRows)
private def box12112_30_gram1233_left : Option (Grid 12) := box12112_30_gram1233_leftRows.map Grid.ofRows
private theorem box12112_30_gram1233_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1233_run32 0 0 2 8 (-85727987773200) false = box12112_30_gram1233_left := by decide +kernel

private def box12112_30_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1233_run32 0 0 2 8 (-85727987773200) true).map Grid.toRows)
private def box12112_30_gram1233_right : Option (Grid 12) := box12112_30_gram1233_rightRows.map Grid.ofRows
private theorem box12112_30_gram1233_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1233_run32 0 0 2 8 (-85727987773200) true = box12112_30_gram1233_right := by decide +kernel

private def box12112_30_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1233_left.bind (run row12112Orientation.signs 32 0xb387b1a4b873b172b362b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873a142b261b42143214230b1a4a154b172b362a1425432b261403143214230b1a4a154a142543240314321423040314321))).map Grid.toRows)
private def box12112_30_gram1234_run0 : Option (Grid 12) := box12112_30_gram1234_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1234_run0_eq : (box12112_30_gram1233_left.bind (run row12112Orientation.signs 32 0xb387b1a4b873b172b362b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873a142b261b42143214230b1a4a154b172b362a1425432b261403143214230b1a4a154a142543240314321423040314321)) = box12112_30_gram1234_run0 := by decide +kernel

private def box12112_30_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1234_run0.bind (run row12112Orientation.signs 22 0xb387b1a4b873b172b362b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b387b1a4))).map Grid.toRows)
private def box12112_30_gram1234_run32 : Option (Grid 12) := box12112_30_gram1234_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1234_run32_eq : (box12112_30_gram1234_run0.bind (run row12112Orientation.signs 22 0xb387b1a4b873b172b362b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b387b1a4)) = box12112_30_gram1234_run32 := by decide +kernel

private theorem box12112_30_gram1234_run : box12112_30_gram1233_left.bind (run row12112Orientation.signs 54 0xb387b1a4b873b172b362b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873a142b261b42143214230b1a4a154b172b362a1425432b261403143214230b1a4a154a142543240314321423040314321) = box12112_30_gram1234_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb387b1a4b873b172b362b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873a142b261b42143214230b1a4a154b172b362a1425432b261403143214230b1a4a154a142543240314321423040314321 box12112_30_gram1234_run0_eq (box12112_30_gram1234_run32_eq)

private def box12112_30_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1234_run32 0 0 3 6 (139124545699893) false).map Grid.toRows)
private def box12112_30_gram1234_left : Option (Grid 12) := box12112_30_gram1234_leftRows.map Grid.ofRows
private theorem box12112_30_gram1234_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1234_run32 0 0 3 6 (139124545699893) false = box12112_30_gram1234_left := by decide +kernel

private def box12112_30_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1234_run32 0 0 3 6 (139124545699893) true).map Grid.toRows)
private def box12112_30_gram1234_right : Option (Grid 12) := box12112_30_gram1234_rightRows.map Grid.ofRows
private theorem box12112_30_gram1234_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1234_run32 0 0 3 6 (139124545699893) true = box12112_30_gram1234_right := by decide +kernel

private def box12112_30_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1234_left.bind (run row12112Orientation.signs 30 0xb1a4b172a142a2b142b1b241b4214296b172b14272b1b261b172b142b2617261b42164214296b1a4a1947683b263b172b362916264326132b261b421))).map Grid.toRows)
private def box12112_30_gram1235_run0 : Option (Grid 12) := box12112_30_gram1235_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1235_run0_eq : (box12112_30_gram1234_left.bind (run row12112Orientation.signs 30 0xb1a4b172a142a2b142b1b241b4214296b172b14272b1b261b172b142b2617261b42164214296b1a4a1947683b263b172b362916264326132b261b421)) = box12112_30_gram1235_run0 := by decide +kernel

private theorem box12112_30_gram1235_run : box12112_30_gram1234_left.bind (run row12112Orientation.signs 30 0xb1a4b172a142a2b142b1b241b4214296b172b14272b1b261b172b142b2617261b42164214296b1a4a1947683b263b172b362916264326132b261b421) = box12112_30_gram1235_run0 :=
  box12112_30_gram1235_run0_eq

def box12112_30_gram1235 : Tree 12 := .close 30 0xb1a4b172a142a2b142b1b241b4214296b172b14272b1b261b172b142b2617261b42164214296b1a4a1947683b263b172b362916264326132b261b421
private theorem box12112_30_gram1235_checked : box12112_30_gram1235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1234_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1235_run (by decide +kernel)

private def box12112_30_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1234_right.bind (run row12112Orientation.signs 30 0xb172b14242b14251b421b286b1a4a154b87386734253b172b362516272617621b3875386b28676836583b87386737263b3626132b261762165216130))).map Grid.toRows)
private def box12112_30_gram1236_run0 : Option (Grid 12) := box12112_30_gram1236_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1236_run0_eq : (box12112_30_gram1234_right.bind (run row12112Orientation.signs 30 0xb172b14242b14251b421b286b1a4a154b87386734253b172b362516272617621b3875386b28676836583b87386737263b3626132b261762165216130)) = box12112_30_gram1236_run0 := by decide +kernel

private theorem box12112_30_gram1236_run : box12112_30_gram1234_right.bind (run row12112Orientation.signs 30 0xb172b14242b14251b421b286b1a4a154b87386734253b172b362516272617621b3875386b28676836583b87386737263b3626132b261762165216130) = box12112_30_gram1236_run0 :=
  box12112_30_gram1236_run0_eq

def box12112_30_gram1236 : Tree 12 := .close 30 0xb172b14242b14251b421b286b1a4a154b87386734253b172b362516272617621b3875386b28676836583b87386737263b3626132b261762165216130
private theorem box12112_30_gram1236_checked : box12112_30_gram1236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1234_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1236_run (by decide +kernel)

def box12112_30_gram1234 : Tree 12 := .split 54 0xb387b1a4b873b172b362b261b421b387b1a4b873b172b362b261b421b387b1a4b873b172b261b421b387b1a4b873b172b362b261b421b387b1a4b873a142b261b42143214230b1a4a154b172b362a1425432b261403143214230b1a4a154a142543240314321423040314321 3 6 (139124545699893) box12112_30_gram1235 box12112_30_gram1236
private theorem box12112_30_gram1234_checked : box12112_30_gram1234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1233_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1234_run box12112_30_gram1234_left_eq box12112_30_gram1234_right_eq box12112_30_gram1235_checked box12112_30_gram1236_checked

private def box12112_30_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1233_right.bind (run row12112Orientation.signs 2 0x21838162))).map Grid.toRows)
private def box12112_30_gram1237_run0 : Option (Grid 12) := box12112_30_gram1237_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1237_run0_eq : (box12112_30_gram1233_right.bind (run row12112Orientation.signs 2 0x21838162)) = box12112_30_gram1237_run0 := by decide +kernel

private theorem box12112_30_gram1237_run : box12112_30_gram1233_right.bind (run row12112Orientation.signs 2 0x21838162) = box12112_30_gram1237_run0 :=
  box12112_30_gram1237_run0_eq

def box12112_30_gram1237 : Tree 12 := .close 2 0x21838162
private theorem box12112_30_gram1237_checked : box12112_30_gram1237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1233_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1237_run (by decide +kernel)

def box12112_30_gram1233 : Tree 12 := .split 42 0xb432b13242514321b387b873b362513251424230b387b873b2634031432142304210b387b873b36240314321b3874391b873b263726393629162927172617621b120b387b3867683b87386737263b06361326032 2 8 (-85727987773200) box12112_30_gram1234 box12112_30_gram1237
private theorem box12112_30_gram1233_checked : box12112_30_gram1233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1232_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1233_run box12112_30_gram1233_left_eq box12112_30_gram1233_right_eq box12112_30_gram1234_checked box12112_30_gram1237_checked

private def box12112_30_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1232_right.bind (run row12112Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12112_30_gram1238_run0 : Option (Grid 12) := box12112_30_gram1238_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1238_run0_eq : (box12112_30_gram1232_right.bind (run row12112Orientation.signs 1 0x9063)) = box12112_30_gram1238_run0 := by decide +kernel

private theorem box12112_30_gram1238_run : box12112_30_gram1232_right.bind (run row12112Orientation.signs 1 0x9063) = box12112_30_gram1238_run0 :=
  box12112_30_gram1238_run0_eq

def box12112_30_gram1238 : Tree 12 := .close 1 0x9063
private theorem box12112_30_gram1238_checked : box12112_30_gram1238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1232_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1238_run (by decide +kernel)

def box12112_30_gram1232 : Tree 12 := .split 15 0x213042103210213032102130321021306120321021303210425372302130 3 6 (162587743698586) box12112_30_gram1233 box12112_30_gram1238
private theorem box12112_30_gram1232_checked : box12112_30_gram1232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1216_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1232_run box12112_30_gram1232_left_eq box12112_30_gram1232_right_eq box12112_30_gram1233_checked box12112_30_gram1238_checked

def box12112_30_gram1216 : Tree 12 := .split 0 0x0 2 3 (93016673321898) box12112_30_gram1217 box12112_30_gram1232
theorem box12112_30_gram1216_checked : box12112_30_gram1216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1192_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1216_run box12112_30_gram1216_left_eq box12112_30_gram1216_right_eq box12112_30_gram1217_checked box12112_30_gram1232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
