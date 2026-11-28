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
private def box12112_30_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1192_left.bind (run row12112Orientation.signs 4 0xb387b873b387b873))).map Grid.toRows)
private def box12112_30_gram1193_run0 : Option (Grid 12) := box12112_30_gram1193_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1193_run0_eq : (box12112_30_gram1192_left.bind (run row12112Orientation.signs 4 0xb387b873b387b873)) = box12112_30_gram1193_run0 := by decide +kernel

private theorem box12112_30_gram1193_run : box12112_30_gram1192_left.bind (run row12112Orientation.signs 4 0xb387b873b387b873) = box12112_30_gram1193_run0 :=
  box12112_30_gram1193_run0_eq

private def box12112_30_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1193_run0 0 0 2 3 (77696806742608) false).map Grid.toRows)
private def box12112_30_gram1193_left : Option (Grid 12) := box12112_30_gram1193_leftRows.map Grid.ofRows
private theorem box12112_30_gram1193_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1193_run0 0 0 2 3 (77696806742608) false = box12112_30_gram1193_left := by decide +kernel

private def box12112_30_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1193_run0 0 0 2 3 (77696806742608) true).map Grid.toRows)
private def box12112_30_gram1193_right : Option (Grid 12) := box12112_30_gram1193_rightRows.map Grid.ofRows
private theorem box12112_30_gram1193_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1193_run0 0 0 2 3 (77696806742608) true = box12112_30_gram1193_right := by decide +kernel

private theorem box12112_30_gram1194_run : box12112_30_gram1193_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1193_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1193_left

private def box12112_30_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1193_left 0 0 3 6 (162587743698586) false).map Grid.toRows)
private def box12112_30_gram1194_left : Option (Grid 12) := box12112_30_gram1194_leftRows.map Grid.ofRows
private theorem box12112_30_gram1194_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1193_left 0 0 3 6 (162587743698586) false = box12112_30_gram1194_left := by decide +kernel

private def box12112_30_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1193_left 0 0 3 6 (162587743698586) true).map Grid.toRows)
private def box12112_30_gram1194_right : Option (Grid 12) := box12112_30_gram1194_rightRows.map Grid.ofRows
private theorem box12112_30_gram1194_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1193_left 0 0 3 6 (162587743698586) true = box12112_30_gram1194_right := by decide +kernel

private def box12112_30_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1194_left.bind (run row12112Orientation.signs 32 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_30_gram1195_run0 : Option (Grid 12) := box12112_30_gram1195_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1195_run0_eq : (box12112_30_gram1194_left.bind (run row12112Orientation.signs 32 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263)) = box12112_30_gram1195_run0 := by decide +kernel

private def box12112_30_gram1195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1195_run0.bind (run row12112Orientation.signs 11 0x32b6b387b873b362b38732b6b873b263b362b38732b6))).map Grid.toRows)
private def box12112_30_gram1195_run32 : Option (Grid 12) := box12112_30_gram1195_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1195_run32_eq : (box12112_30_gram1195_run0.bind (run row12112Orientation.signs 11 0x32b6b387b873b362b38732b6b873b263b362b38732b6)) = box12112_30_gram1195_run32 := by decide +kernel

private theorem box12112_30_gram1195_run : box12112_30_gram1194_left.bind (run row12112Orientation.signs 43 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263) = box12112_30_gram1195_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263 box12112_30_gram1195_run0_eq (box12112_30_gram1195_run32_eq)

private def box12112_30_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1195_run32 0 0 2 8 (-164604697760380) false).map Grid.toRows)
private def box12112_30_gram1195_left : Option (Grid 12) := box12112_30_gram1195_leftRows.map Grid.ofRows
private theorem box12112_30_gram1195_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1195_run32 0 0 2 8 (-164604697760380) false = box12112_30_gram1195_left := by decide +kernel

private def box12112_30_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1195_run32 0 0 2 8 (-164604697760380) true).map Grid.toRows)
private def box12112_30_gram1195_right : Option (Grid 12) := box12112_30_gram1195_rightRows.map Grid.ofRows
private theorem box12112_30_gram1195_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1195_run32 0 0 2 8 (-164604697760380) true = box12112_30_gram1195_right := by decide +kernel

private def box12112_30_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1195_left.bind (run row12112Orientation.signs 2 0x52833280))).map Grid.toRows)
private def box12112_30_gram1196_run0 : Option (Grid 12) := box12112_30_gram1196_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1196_run0_eq : (box12112_30_gram1195_left.bind (run row12112Orientation.signs 2 0x52833280)) = box12112_30_gram1196_run0 := by decide +kernel

private theorem box12112_30_gram1196_run : box12112_30_gram1195_left.bind (run row12112Orientation.signs 2 0x52833280) = box12112_30_gram1196_run0 :=
  box12112_30_gram1196_run0_eq

def box12112_30_gram1196 : Tree 12 := .close 2 0x52833280
private theorem box12112_30_gram1196_checked : box12112_30_gram1196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1195_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1196_run (by decide +kernel)

private def box12112_30_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1195_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_30_gram1197_run0 : Option (Grid 12) := box12112_30_gram1197_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1197_run0_eq : (box12112_30_gram1195_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_30_gram1197_run0 := by decide +kernel

private theorem box12112_30_gram1197_run : box12112_30_gram1195_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_30_gram1197_run0 :=
  box12112_30_gram1197_run0_eq

private def box12112_30_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1197_run0 0 0 3 6 (139124545699893) false).map Grid.toRows)
private def box12112_30_gram1197_left : Option (Grid 12) := box12112_30_gram1197_leftRows.map Grid.ofRows
private theorem box12112_30_gram1197_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1197_run0 0 0 3 6 (139124545699893) false = box12112_30_gram1197_left := by decide +kernel

private def box12112_30_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1197_run0 0 0 3 6 (139124545699893) true).map Grid.toRows)
private def box12112_30_gram1197_right : Option (Grid 12) := box12112_30_gram1197_rightRows.map Grid.ofRows
private theorem box12112_30_gram1197_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1197_run0 0 0 3 6 (139124545699893) true = box12112_30_gram1197_right := by decide +kernel

private def box12112_30_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1197_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362763261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b38732b67285b8737563b263b3626532b38732b6b873b263b3626130b387b873b263b3627683b263))).map Grid.toRows)
private def box12112_30_gram1198_run0 : Option (Grid 12) := box12112_30_gram1198_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1198_run0_eq : (box12112_30_gram1197_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362763261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b38732b67285b8737563b263b3626532b38732b6b873b263b3626130b387b873b263b3627683b263)) = box12112_30_gram1198_run0 := by decide +kernel

private def box12112_30_gram1198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1198_run0.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362763261322130b38732b6))).map Grid.toRows)
private def box12112_30_gram1198_run32 : Option (Grid 12) := box12112_30_gram1198_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1198_run32_eq : (box12112_30_gram1198_run0.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362763261322130b38732b6)) = box12112_30_gram1198_run32 := by decide +kernel

private def box12112_30_gram1198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1198_run32.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_30_gram1198_run64 : Option (Grid 12) := box12112_30_gram1198_run64Rows.map Grid.ofRows
private theorem box12112_30_gram1198_run64_eq : (box12112_30_gram1198_run32.bind (run row12112Orientation.signs 1 0xb387)) = box12112_30_gram1198_run64 := by decide +kernel

private theorem box12112_30_gram1198_run : box12112_30_gram1197_left.bind (run row12112Orientation.signs 65 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362763261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b38732b67285b8737563b263b3626532b38732b6b873b263b3626130b387b873b263b3627683b263) = box12112_30_gram1198_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362763261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b38732b67285b8737563b263b3626532b38732b6b873b263b3626130b387b873b263b3627683b263 box12112_30_gram1198_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362763261322130b38732b6 box12112_30_gram1198_run32_eq (box12112_30_gram1198_run64_eq))

private def box12112_30_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1198_run64 0 0 2 8 (-142149976792584) false).map Grid.toRows)
private def box12112_30_gram1198_left : Option (Grid 12) := box12112_30_gram1198_leftRows.map Grid.ofRows
private theorem box12112_30_gram1198_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1198_run64 0 0 2 8 (-142149976792584) false = box12112_30_gram1198_left := by decide +kernel

private def box12112_30_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1198_run64 0 0 2 8 (-142149976792584) true).map Grid.toRows)
private def box12112_30_gram1198_right : Option (Grid 12) := box12112_30_gram1198_rightRows.map Grid.ofRows
private theorem box12112_30_gram1198_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1198_run64 0 0 2 8 (-142149976792584) true = box12112_30_gram1198_right := by decide +kernel

private def box12112_30_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1198_left.bind (run row12112Orientation.signs 32 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362752153b8b38732b6518672837183b8738673b263b3627632b5328132613251322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67285b873b263b362))).map Grid.toRows)
private def box12112_30_gram1199_run0 : Option (Grid 12) := box12112_30_gram1199_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1199_run0_eq : (box12112_30_gram1198_left.bind (run row12112Orientation.signs 32 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362752153b8b38732b6518672837183b8738673b263b3627632b5328132613251322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67285b873b263b362)) = box12112_30_gram1199_run0 := by decide +kernel

private def box12112_30_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1199_run0.bind (run row12112Orientation.signs 32 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362752153b8b38732b6518672837183b8738673b263b3627632b5328132613251322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_30_gram1199_run32 : Option (Grid 12) := box12112_30_gram1199_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1199_run32_eq : (box12112_30_gram1199_run0.bind (run row12112Orientation.signs 32 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362752153b8b38732b6518672837183b8738673b263b3627632b5328132613251322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_30_gram1199_run32 := by decide +kernel

private def box12112_30_gram1199_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1199_run32.bind (run row12112Orientation.signs 13 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263))).map Grid.toRows)
private def box12112_30_gram1199_run64 : Option (Grid 12) := box12112_30_gram1199_run64Rows.map Grid.ofRows
private theorem box12112_30_gram1199_run64_eq : (box12112_30_gram1199_run32.bind (run row12112Orientation.signs 13 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263)) = box12112_30_gram1199_run64 := by decide +kernel

private theorem box12112_30_gram1199_run : box12112_30_gram1198_left.bind (run row12112Orientation.signs 77 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362752153b8b38732b6518672837183b8738673b263b3627632b5328132613251322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67285b873b263b362) = box12112_30_gram1199_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362752153b8b38732b6518672837183b8738673b263b3627632b5328132613251322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67285b873b263b362 box12112_30_gram1199_run0_eq (run_from_eq row12112Orientation.signs 32 13 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362752153b8b38732b6518672837183b8738673b263b3627632b5328132613251322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263 box12112_30_gram1199_run32_eq (box12112_30_gram1199_run64_eq))

private def box12112_30_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1199_run64 0 0 3 6 (127392946700546) false).map Grid.toRows)
private def box12112_30_gram1199_left : Option (Grid 12) := box12112_30_gram1199_leftRows.map Grid.ofRows
private theorem box12112_30_gram1199_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1199_run64 0 0 3 6 (127392946700546) false = box12112_30_gram1199_left := by decide +kernel

private def box12112_30_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1199_run64 0 0 3 6 (127392946700546) true).map Grid.toRows)
private def box12112_30_gram1199_right : Option (Grid 12) := box12112_30_gram1199_rightRows.map Grid.ofRows
private theorem box12112_30_gram1199_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1199_run64 0 0 3 6 (127392946700546) true = box12112_30_gram1199_right := by decide +kernel

private def box12112_30_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1199_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532))).map Grid.toRows)
private def box12112_30_gram1200_run0 : Option (Grid 12) := box12112_30_gram1200_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1200_run0_eq : (box12112_30_gram1199_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532)) = box12112_30_gram1200_run0 := by decide +kernel

private theorem box12112_30_gram1200_run : box12112_30_gram1199_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532) = box12112_30_gram1200_run0 :=
  box12112_30_gram1200_run0_eq

def box12112_30_gram1200 : Tree 12 := .close 9 0x803232b6b37272857563b26376b2b3626532
private theorem box12112_30_gram1200_checked : box12112_30_gram1200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1199_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1200_run (by decide +kernel)

private def box12112_30_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1199_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_30_gram1201_run0 : Option (Grid 12) := box12112_30_gram1201_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1201_run0_eq : (box12112_30_gram1199_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_30_gram1201_run0 := by decide +kernel

private theorem box12112_30_gram1201_run : box12112_30_gram1199_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_30_gram1201_run0 :=
  box12112_30_gram1201_run0_eq

def box12112_30_gram1201 : Tree 12 := .close 2 0x803232b6
private theorem box12112_30_gram1201_checked : box12112_30_gram1201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1199_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1201_run (by decide +kernel)

def box12112_30_gram1199 : Tree 12 := .split 77 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362752153b8b38732b6518672837183b8738673b263b3627632b5328132613251322130b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b67285b873b263b362 3 6 (127392946700546) box12112_30_gram1200 box12112_30_gram1201
private theorem box12112_30_gram1199_checked : box12112_30_gram1199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1198_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1199_run box12112_30_gram1199_left_eq box12112_30_gram1199_right_eq box12112_30_gram1200_checked box12112_30_gram1201_checked

private def box12112_30_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1198_right.bind (run row12112Orientation.signs 32 0xb1a4a194b421b4802130421084ba32b642a5a865a165b873b263b372b1729172b362b132713261325132b03240312130a6b8a2b832b6a8b572b3b583b8738673b263a653b372b362b0627632b53265326032439153b8a3b793b632b6b873b263b982b3729172b362b5322130a7b832b69286a8b572b3b583b873b263b063b372b362728572b3))).map Grid.toRows)
private def box12112_30_gram1202_run0 : Option (Grid 12) := box12112_30_gram1202_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1202_run0_eq : (box12112_30_gram1198_right.bind (run row12112Orientation.signs 32 0xb1a4a194b421b4802130421084ba32b642a5a865a165b873b263b372b1729172b362b132713261325132b03240312130a6b8a2b832b6a8b572b3b583b8738673b263a653b372b362b0627632b53265326032439153b8a3b793b632b6b873b263b982b3729172b362b5322130a7b832b69286a8b572b3b583b873b263b063b372b362728572b3)) = box12112_30_gram1202_run0 := by decide +kernel

private def box12112_30_gram1202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1202_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b421b4802130421084ba32b642a5a865a165b873b263b372b1729172b362b132713261325132b03240312130a6b8a2b832b6a8b572b3b583b8738673b263a653b372))).map Grid.toRows)
private def box12112_30_gram1202_run32 : Option (Grid 12) := box12112_30_gram1202_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1202_run32_eq : (box12112_30_gram1202_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b421b4802130421084ba32b642a5a865a165b873b263b372b1729172b362b132713261325132b03240312130a6b8a2b832b6a8b572b3b583b8738673b263a653b372)) = box12112_30_gram1202_run32 := by decide +kernel

private def box12112_30_gram1202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1202_run32.bind (run row12112Orientation.signs 3 0xb1a4a194b421))).map Grid.toRows)
private def box12112_30_gram1202_run64 : Option (Grid 12) := box12112_30_gram1202_run64Rows.map Grid.ofRows
private theorem box12112_30_gram1202_run64_eq : (box12112_30_gram1202_run32.bind (run row12112Orientation.signs 3 0xb1a4a194b421)) = box12112_30_gram1202_run64 := by decide +kernel

private theorem box12112_30_gram1202_run : box12112_30_gram1198_right.bind (run row12112Orientation.signs 67 0xb1a4a194b421b4802130421084ba32b642a5a865a165b873b263b372b1729172b362b132713261325132b03240312130a6b8a2b832b6a8b572b3b583b8738673b263a653b372b362b0627632b53265326032439153b8a3b793b632b6b873b263b982b3729172b362b5322130a7b832b69286a8b572b3b583b873b263b063b372b362728572b3) = box12112_30_gram1202_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xb1a4a194b421b4802130421084ba32b642a5a865a165b873b263b372b1729172b362b132713261325132b03240312130a6b8a2b832b6a8b572b3b583b8738673b263a653b372b362b0627632b53265326032439153b8a3b793b632b6b873b263b982b3729172b362b5322130a7b832b69286a8b572b3b583b873b263b063b372b362728572b3 box12112_30_gram1202_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xb1a4a194b421b4802130421084ba32b642a5a865a165b873b263b372b1729172b362b132713261325132b03240312130a6b8a2b832b6a8b572b3b583b8738673b263a653b372 box12112_30_gram1202_run32_eq (box12112_30_gram1202_run64_eq))

def box12112_30_gram1202 : Tree 12 := .close 67 0xb1a4a194b421b4802130421084ba32b642a5a865a165b873b263b372b1729172b362b132713261325132b03240312130a6b8a2b832b6a8b572b3b583b8738673b263a653b372b362b0627632b53265326032439153b8a3b793b632b6b873b263b982b3729172b362b5322130a7b832b69286a8b572b3b583b873b263b063b372b362728572b3
private theorem box12112_30_gram1202_checked : box12112_30_gram1202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1198_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1202_run (by decide +kernel)

def box12112_30_gram1198 : Tree 12 := .split 65 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362763261322130b38732b6b873b263b3625162653261322130b38732b6b873b263b362b38732b67285b8737563b263b3626532b38732b6b873b263b3626130b387b873b263b3627683b263 2 8 (-142149976792584) box12112_30_gram1199 box12112_30_gram1202
private theorem box12112_30_gram1198_checked : box12112_30_gram1198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1197_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1198_run box12112_30_gram1198_left_eq box12112_30_gram1198_right_eq box12112_30_gram1199_checked box12112_30_gram1202_checked

private def box12112_30_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1197_right.bind (run row12112Orientation.signs 5 0x53626352653232b66583))).map Grid.toRows)
private def box12112_30_gram1203_run0 : Option (Grid 12) := box12112_30_gram1203_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1203_run0_eq : (box12112_30_gram1197_right.bind (run row12112Orientation.signs 5 0x53626352653232b66583)) = box12112_30_gram1203_run0 := by decide +kernel

private theorem box12112_30_gram1203_run : box12112_30_gram1197_right.bind (run row12112Orientation.signs 5 0x53626352653232b66583) = box12112_30_gram1203_run0 :=
  box12112_30_gram1203_run0_eq

def box12112_30_gram1203 : Tree 12 := .close 5 0x53626352653232b66583
private theorem box12112_30_gram1203_checked : box12112_30_gram1203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1197_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1203_run (by decide +kernel)

def box12112_30_gram1197 : Tree 12 := .split 1 0x6582 3 6 (139124545699893) box12112_30_gram1198 box12112_30_gram1203
private theorem box12112_30_gram1197_checked : box12112_30_gram1197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1195_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1197_run box12112_30_gram1197_left_eq box12112_30_gram1197_right_eq box12112_30_gram1198_checked box12112_30_gram1203_checked

def box12112_30_gram1195 : Tree 12 := .split 43 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263 2 8 (-164604697760380) box12112_30_gram1196 box12112_30_gram1197
private theorem box12112_30_gram1195_checked : box12112_30_gram1195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1194_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1195_run box12112_30_gram1195_left_eq box12112_30_gram1195_right_eq box12112_30_gram1196_checked box12112_30_gram1197_checked

private def box12112_30_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1194_right.bind (run row12112Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12112_30_gram1204_run0 : Option (Grid 12) := box12112_30_gram1204_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1204_run0_eq : (box12112_30_gram1194_right.bind (run row12112Orientation.signs 1 0x9063)) = box12112_30_gram1204_run0 := by decide +kernel

private theorem box12112_30_gram1204_run : box12112_30_gram1194_right.bind (run row12112Orientation.signs 1 0x9063) = box12112_30_gram1204_run0 :=
  box12112_30_gram1204_run0_eq

def box12112_30_gram1204 : Tree 12 := .close 1 0x9063
private theorem box12112_30_gram1204_checked : box12112_30_gram1204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1194_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1204_run (by decide +kernel)

def box12112_30_gram1194 : Tree 12 := .split 0 0x0 3 6 (162587743698586) box12112_30_gram1195 box12112_30_gram1204
private theorem box12112_30_gram1194_checked : box12112_30_gram1194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1193_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1194_run box12112_30_gram1194_left_eq box12112_30_gram1194_right_eq box12112_30_gram1195_checked box12112_30_gram1204_checked

private def box12112_30_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1193_right.bind (run row12112Orientation.signs 15 0x823121303210728365828632813282312130612032104253813282312130))).map Grid.toRows)
private def box12112_30_gram1205_run0 : Option (Grid 12) := box12112_30_gram1205_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1205_run0_eq : (box12112_30_gram1193_right.bind (run row12112Orientation.signs 15 0x823121303210728365828632813282312130612032104253813282312130)) = box12112_30_gram1205_run0 := by decide +kernel

private theorem box12112_30_gram1205_run : box12112_30_gram1193_right.bind (run row12112Orientation.signs 15 0x823121303210728365828632813282312130612032104253813282312130) = box12112_30_gram1205_run0 :=
  box12112_30_gram1205_run0_eq

private def box12112_30_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1205_run0 0 0 3 6 (162587743698586) false).map Grid.toRows)
private def box12112_30_gram1205_left : Option (Grid 12) := box12112_30_gram1205_leftRows.map Grid.ofRows
private theorem box12112_30_gram1205_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1205_run0 0 0 3 6 (162587743698586) false = box12112_30_gram1205_left := by decide +kernel

private def box12112_30_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1205_run0 0 0 3 6 (162587743698586) true).map Grid.toRows)
private def box12112_30_gram1205_right : Option (Grid 12) := box12112_30_gram1205_rightRows.map Grid.ofRows
private theorem box12112_30_gram1205_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1205_run0 0 0 3 6 (162587743698586) true = box12112_30_gram1205_right := by decide +kernel

private theorem box12112_30_gram1206_run : box12112_30_gram1205_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1205_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1205_left

private def box12112_30_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1205_left 0 0 3 6 (139124545699893) false).map Grid.toRows)
private def box12112_30_gram1206_left : Option (Grid 12) := box12112_30_gram1206_leftRows.map Grid.ofRows
private theorem box12112_30_gram1206_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1205_left 0 0 3 6 (139124545699893) false = box12112_30_gram1206_left := by decide +kernel

private def box12112_30_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1205_left 0 0 3 6 (139124545699893) true).map Grid.toRows)
private def box12112_30_gram1206_right : Option (Grid 12) := box12112_30_gram1206_rightRows.map Grid.ofRows
private theorem box12112_30_gram1206_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1205_left 0 0 3 6 (139124545699893) true = box12112_30_gram1206_right := by decide +kernel

private def box12112_30_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1206_left.bind (run row12112Orientation.signs 21 0x51868673658276217285867375636582762172858673756365827630b12076838673b063516261326032))).map Grid.toRows)
private def box12112_30_gram1207_run0 : Option (Grid 12) := box12112_30_gram1207_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1207_run0_eq : (box12112_30_gram1206_left.bind (run row12112Orientation.signs 21 0x51868673658276217285867375636582762172858673756365827630b12076838673b063516261326032)) = box12112_30_gram1207_run0 := by decide +kernel

private theorem box12112_30_gram1207_run : box12112_30_gram1206_left.bind (run row12112Orientation.signs 21 0x51868673658276217285867375636582762172858673756365827630b12076838673b063516261326032) = box12112_30_gram1207_run0 :=
  box12112_30_gram1207_run0_eq

private def box12112_30_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1207_run0 0 0 2 3 (94034668054352) false).map Grid.toRows)
private def box12112_30_gram1207_left : Option (Grid 12) := box12112_30_gram1207_leftRows.map Grid.ofRows
private theorem box12112_30_gram1207_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1207_run0 0 0 2 3 (94034668054352) false = box12112_30_gram1207_left := by decide +kernel

private def box12112_30_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1207_run0 0 0 2 3 (94034668054352) true).map Grid.toRows)
private def box12112_30_gram1207_right : Option (Grid 12) := box12112_30_gram1207_rightRows.map Grid.ofRows
private theorem box12112_30_gram1207_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1207_run0 0 0 2 3 (94034668054352) true = box12112_30_gram1207_right := by decide +kernel

private def box12112_30_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1207_left.bind (run row12112Orientation.signs 14 0x75214210403143214210439193629271728391626132513292712130))).map Grid.toRows)
private def box12112_30_gram1208_run0 : Option (Grid 12) := box12112_30_gram1208_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1208_run0_eq : (box12112_30_gram1207_left.bind (run row12112Orientation.signs 14 0x75214210403143214210439193629271728391626132513292712130)) = box12112_30_gram1208_run0 := by decide +kernel

private theorem box12112_30_gram1208_run : box12112_30_gram1207_left.bind (run row12112Orientation.signs 14 0x75214210403143214210439193629271728391626132513292712130) = box12112_30_gram1208_run0 :=
  box12112_30_gram1208_run0_eq

private def box12112_30_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1208_run0 0 0 2 8 (-132868341409671) false).map Grid.toRows)
private def box12112_30_gram1208_left : Option (Grid 12) := box12112_30_gram1208_leftRows.map Grid.ofRows
private theorem box12112_30_gram1208_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1208_run0 0 0 2 8 (-132868341409671) false = box12112_30_gram1208_left := by decide +kernel

private def box12112_30_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1208_run0 0 0 2 8 (-132868341409671) true).map Grid.toRows)
private def box12112_30_gram1208_right : Option (Grid 12) := box12112_30_gram1208_rightRows.map Grid.ofRows
private theorem box12112_30_gram1208_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1208_run0 0 0 2 8 (-132868341409671) true = box12112_30_gram1208_right := by decide +kernel

private def box12112_30_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1208_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram1209_run0 : Option (Grid 12) := box12112_30_gram1209_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1209_run0_eq : (box12112_30_gram1208_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram1209_run0 := by decide +kernel

private theorem box12112_30_gram1209_run : box12112_30_gram1208_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram1209_run0 :=
  box12112_30_gram1209_run0_eq

def box12112_30_gram1209 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram1209_checked : box12112_30_gram1209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1208_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1209_run (by decide +kernel)

private def box12112_30_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1208_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b36243214230b263b372b362403143214230b2636582b3724031432142308673b263b372b36240317621432142307285b26340314321))).map Grid.toRows)
private def box12112_30_gram1210_run0 : Option (Grid 12) := box12112_30_gram1210_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1210_run0_eq : (box12112_30_gram1208_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b36243214230b263b372b362403143214230b2636582b3724031432142308673b263b372b36240317621432142307285b26340314321)) = box12112_30_gram1210_run0 := by decide +kernel

private def box12112_30_gram1210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1210_run0.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b362b263b372b362))).map Grid.toRows)
private def box12112_30_gram1210_run32 : Option (Grid 12) := box12112_30_gram1210_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1210_run32_eq : (box12112_30_gram1210_run0.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b362b263b372b362)) = box12112_30_gram1210_run32 := by decide +kernel

private theorem box12112_30_gram1210_run : box12112_30_gram1208_right.bind (run row12112Orientation.signs 41 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b36243214230b263b372b362403143214230b2636582b3724031432142308673b263b372b36240317621432142307285b26340314321) = box12112_30_gram1210_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b36243214230b263b372b362403143214230b2636582b3724031432142308673b263b372b36240317621432142307285b26340314321 box12112_30_gram1210_run0_eq (box12112_30_gram1210_run32_eq)

private def box12112_30_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1210_run32 0 0 3 6 (127392946700546) false).map Grid.toRows)
private def box12112_30_gram1210_left : Option (Grid 12) := box12112_30_gram1210_leftRows.map Grid.ofRows
private theorem box12112_30_gram1210_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1210_run32 0 0 3 6 (127392946700546) false = box12112_30_gram1210_left := by decide +kernel

private def box12112_30_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1210_run32 0 0 3 6 (127392946700546) true).map Grid.toRows)
private def box12112_30_gram1210_right : Option (Grid 12) := box12112_30_gram1210_rightRows.map Grid.ofRows
private theorem box12112_30_gram1210_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1210_run32 0 0 3 6 (127392946700546) true = box12112_30_gram1210_right := by decide +kernel

private def box12112_30_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1210_left.bind (run row12112Orientation.signs 32 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b421432142304296b194b263b982b372b172b36264514031b421432154ba4296b873b263b5826582b372b172b362b432b13251326430b98653869286a194b8738673b263b372b3629162763261326032))).map Grid.toRows)
private def box12112_30_gram1211_run0 : Option (Grid 12) := box12112_30_gram1211_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1211_run0_eq : (box12112_30_gram1210_left.bind (run row12112Orientation.signs 32 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b421432142304296b194b263b982b372b172b36264514031b421432154ba4296b873b263b5826582b372b172b362b432b13251326430b98653869286a194b8738673b263b372b3629162763261326032)) = box12112_30_gram1211_run0 := by decide +kernel

private def box12112_30_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1211_run0.bind (run row12112Orientation.signs 19 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b421432142304296b194b263b982b372))).map Grid.toRows)
private def box12112_30_gram1211_run32 : Option (Grid 12) := box12112_30_gram1211_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1211_run32_eq : (box12112_30_gram1211_run0.bind (run row12112Orientation.signs 19 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b421432142304296b194b263b982b372)) = box12112_30_gram1211_run32 := by decide +kernel

private theorem box12112_30_gram1211_run : box12112_30_gram1210_left.bind (run row12112Orientation.signs 51 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b421432142304296b194b263b982b372b172b36264514031b421432154ba4296b873b263b5826582b372b172b362b432b13251326430b98653869286a194b8738673b263b372b3629162763261326032) = box12112_30_gram1211_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b421432142304296b194b263b982b372b172b36264514031b421432154ba4296b873b263b5826582b372b172b362b432b13251326430b98653869286a194b8738673b263b372b3629162763261326032 box12112_30_gram1211_run0_eq (box12112_30_gram1211_run32_eq)

def box12112_30_gram1211 : Tree 12 := .close 51 0xb271b2414296b1a471b2b172b142a1426432a2b142b1b421432142304296b194b263b982b372b172b36264514031b421432154ba4296b873b263b5826582b372b172b362b432b13251326430b98653869286a194b8738673b263b372b3629162763261326032
private theorem box12112_30_gram1211_checked : box12112_30_gram1211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1210_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1211_run (by decide +kernel)

private def box12112_30_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1210_right.bind (run row12112Orientation.signs 26 0xb194917474b2b98242b1b421742174baa7b8b9867483b873b26384534253b372b172b362b132538692868673b263b3627632b432))).map Grid.toRows)
private def box12112_30_gram1212_run0 : Option (Grid 12) := box12112_30_gram1212_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1212_run0_eq : (box12112_30_gram1210_right.bind (run row12112Orientation.signs 26 0xb194917474b2b98242b1b421742174baa7b8b9867483b873b26384534253b372b172b362b132538692868673b263b3627632b432)) = box12112_30_gram1212_run0 := by decide +kernel

private theorem box12112_30_gram1212_run : box12112_30_gram1210_right.bind (run row12112Orientation.signs 26 0xb194917474b2b98242b1b421742174baa7b8b9867483b873b26384534253b372b172b362b132538692868673b263b3627632b432) = box12112_30_gram1212_run0 :=
  box12112_30_gram1212_run0_eq

def box12112_30_gram1212 : Tree 12 := .close 26 0xb194917474b2b98242b1b421742174baa7b8b9867483b873b26384534253b372b172b362b132538692868673b263b3627632b432
private theorem box12112_30_gram1212_checked : box12112_30_gram1212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1210_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1212_run (by decide +kernel)

def box12112_30_gram1210 : Tree 12 := .split 41 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b36243214230b263b372b362403143214230b2636582b3724031432142308673b263b372b36240317621432142307285b26340314321 3 6 (127392946700546) box12112_30_gram1211 box12112_30_gram1212
private theorem box12112_30_gram1210_checked : box12112_30_gram1210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1208_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1210_run box12112_30_gram1210_left_eq box12112_30_gram1210_right_eq box12112_30_gram1211_checked box12112_30_gram1212_checked

def box12112_30_gram1208 : Tree 12 := .split 14 0x75214210403143214210439193629271728391626132513292712130 2 8 (-132868341409671) box12112_30_gram1209 box12112_30_gram1210
private theorem box12112_30_gram1208_checked : box12112_30_gram1208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1207_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1208_run box12112_30_gram1208_left_eq box12112_30_gram1208_right_eq box12112_30_gram1209_checked box12112_30_gram1210_checked

private def box12112_30_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1207_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram1213_run0 : Option (Grid 12) := box12112_30_gram1213_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1213_run0_eq : (box12112_30_gram1207_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram1213_run0 := by decide +kernel

private theorem box12112_30_gram1213_run : box12112_30_gram1207_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram1213_run0 :=
  box12112_30_gram1213_run0_eq

def box12112_30_gram1213 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram1213_checked : box12112_30_gram1213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1207_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1213_run (by decide +kernel)

def box12112_30_gram1207 : Tree 12 := .split 21 0x51868673658276217285867375636582762172858673756365827630b12076838673b063516261326032 2 3 (94034668054352) box12112_30_gram1208 box12112_30_gram1213
private theorem box12112_30_gram1207_checked : box12112_30_gram1207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1206_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1207_run box12112_30_gram1207_left_eq box12112_30_gram1207_right_eq box12112_30_gram1208_checked box12112_30_gram1213_checked

private def box12112_30_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1206_right.bind (run row12112Orientation.signs 3 0x628386526583))).map Grid.toRows)
private def box12112_30_gram1214_run0 : Option (Grid 12) := box12112_30_gram1214_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1214_run0_eq : (box12112_30_gram1206_right.bind (run row12112Orientation.signs 3 0x628386526583)) = box12112_30_gram1214_run0 := by decide +kernel

private theorem box12112_30_gram1214_run : box12112_30_gram1206_right.bind (run row12112Orientation.signs 3 0x628386526583) = box12112_30_gram1214_run0 :=
  box12112_30_gram1214_run0_eq

def box12112_30_gram1214 : Tree 12 := .close 3 0x628386526583
private theorem box12112_30_gram1214_checked : box12112_30_gram1214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1206_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1214_run (by decide +kernel)

def box12112_30_gram1206 : Tree 12 := .split 0 0x0 3 6 (139124545699893) box12112_30_gram1207 box12112_30_gram1214
private theorem box12112_30_gram1206_checked : box12112_30_gram1206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1205_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1206_run box12112_30_gram1206_left_eq box12112_30_gram1206_right_eq box12112_30_gram1207_checked box12112_30_gram1214_checked

private def box12112_30_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1205_right.bind (run row12112Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12112_30_gram1215_run0 : Option (Grid 12) := box12112_30_gram1215_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1215_run0_eq : (box12112_30_gram1205_right.bind (run row12112Orientation.signs 1 0x9063)) = box12112_30_gram1215_run0 := by decide +kernel

private theorem box12112_30_gram1215_run : box12112_30_gram1205_right.bind (run row12112Orientation.signs 1 0x9063) = box12112_30_gram1215_run0 :=
  box12112_30_gram1215_run0_eq

def box12112_30_gram1215 : Tree 12 := .close 1 0x9063
private theorem box12112_30_gram1215_checked : box12112_30_gram1215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1205_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1215_run (by decide +kernel)

def box12112_30_gram1205 : Tree 12 := .split 15 0x823121303210728365828632813282312130612032104253813282312130 3 6 (162587743698586) box12112_30_gram1206 box12112_30_gram1215
private theorem box12112_30_gram1205_checked : box12112_30_gram1205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1193_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1205_run box12112_30_gram1205_left_eq box12112_30_gram1205_right_eq box12112_30_gram1206_checked box12112_30_gram1215_checked

def box12112_30_gram1193 : Tree 12 := .split 4 0xb387b873b387b873 2 3 (77696806742608) box12112_30_gram1194 box12112_30_gram1205
theorem box12112_30_gram1193_checked : box12112_30_gram1193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1192_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1193_run box12112_30_gram1193_left_eq box12112_30_gram1193_right_eq box12112_30_gram1194_checked box12112_30_gram1205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
