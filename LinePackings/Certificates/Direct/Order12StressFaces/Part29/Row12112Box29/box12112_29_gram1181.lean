module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1180_left.bind (run row12112Orientation.signs 6 0xb387b873b387b873b387b873))).map Grid.toRows)
private def box12112_29_gram1181_run0 : Option (Grid 12) := box12112_29_gram1181_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1181_run0_eq : (box12112_29_gram1180_left.bind (run row12112Orientation.signs 6 0xb387b873b387b873b387b873)) = box12112_29_gram1181_run0 := by decide +kernel

private theorem box12112_29_gram1181_run : box12112_29_gram1180_left.bind (run row12112Orientation.signs 6 0xb387b873b387b873b387b873) = box12112_29_gram1181_run0 :=
  box12112_29_gram1181_run0_eq

private def box12112_29_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1181_run0 0 0 2 3 (77719877655891) false).map Grid.toRows)
private def box12112_29_gram1181_left : Option (Grid 12) := box12112_29_gram1181_leftRows.map Grid.ofRows
private theorem box12112_29_gram1181_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1181_run0 0 0 2 3 (77719877655891) false = box12112_29_gram1181_left := by decide +kernel

private def box12112_29_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1181_run0 0 0 2 3 (77719877655891) true).map Grid.toRows)
private def box12112_29_gram1181_right : Option (Grid 12) := box12112_29_gram1181_rightRows.map Grid.ofRows
private theorem box12112_29_gram1181_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1181_run0 0 0 2 3 (77719877655891) true = box12112_29_gram1181_right := by decide +kernel

private theorem box12112_29_gram1182_run : box12112_29_gram1181_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1181_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1181_left

private def box12112_29_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1181_left 0 0 3 6 (162342458317132) false).map Grid.toRows)
private def box12112_29_gram1182_left : Option (Grid 12) := box12112_29_gram1182_leftRows.map Grid.ofRows
private theorem box12112_29_gram1182_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1181_left 0 0 3 6 (162342458317132) false = box12112_29_gram1182_left := by decide +kernel

private def box12112_29_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1181_left 0 0 3 6 (162342458317132) true).map Grid.toRows)
private def box12112_29_gram1182_right : Option (Grid 12) := box12112_29_gram1182_rightRows.map Grid.ofRows
private theorem box12112_29_gram1182_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1181_left 0 0 3 6 (162342458317132) true = box12112_29_gram1182_right := by decide +kernel

private def box12112_29_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1182_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_29_gram1183_run0 : Option (Grid 12) := box12112_29_gram1183_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1183_run0_eq : (box12112_29_gram1182_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263)) = box12112_29_gram1183_run0 := by decide +kernel

private theorem box12112_29_gram1183_run : box12112_29_gram1182_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263) = box12112_29_gram1183_run0 :=
  box12112_29_gram1183_run0_eq

private def box12112_29_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1183_run0 0 0 2 8 (-164328847472840) false).map Grid.toRows)
private def box12112_29_gram1183_left : Option (Grid 12) := box12112_29_gram1183_leftRows.map Grid.ofRows
private theorem box12112_29_gram1183_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1183_run0 0 0 2 8 (-164328847472840) false = box12112_29_gram1183_left := by decide +kernel

private def box12112_29_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1183_run0 0 0 2 8 (-164328847472840) true).map Grid.toRows)
private def box12112_29_gram1183_right : Option (Grid 12) := box12112_29_gram1183_rightRows.map Grid.ofRows
private theorem box12112_29_gram1183_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1183_run0 0 0 2 8 (-164328847472840) true = box12112_29_gram1183_right := by decide +kernel

private def box12112_29_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1183_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280))).map Grid.toRows)
private def box12112_29_gram1184_run0 : Option (Grid 12) := box12112_29_gram1184_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1184_run0_eq : (box12112_29_gram1183_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280)) = box12112_29_gram1184_run0 := by decide +kernel

private theorem box12112_29_gram1184_run : box12112_29_gram1183_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280) = box12112_29_gram1184_run0 :=
  box12112_29_gram1184_run0_eq

def box12112_29_gram1184 : Tree 12 := .close 6 0x803232b6b387b873b3623280
private theorem box12112_29_gram1184_checked : box12112_29_gram1184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1183_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1184_run (by decide +kernel)

private def box12112_29_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1183_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_29_gram1185_run0 : Option (Grid 12) := box12112_29_gram1185_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1185_run0_eq : (box12112_29_gram1183_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_29_gram1185_run0 := by decide +kernel

private def box12112_29_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1185_run0.bind (run row12112Orientation.signs 28 0xb38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_29_gram1185_run32 : Option (Grid 12) := box12112_29_gram1185_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1185_run32_eq : (box12112_29_gram1185_run0.bind (run row12112Orientation.signs 28 0xb38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_29_gram1185_run32 := by decide +kernel

private theorem box12112_29_gram1185_run : box12112_29_gram1183_right.bind (run row12112Orientation.signs 60 0xb38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_29_gram1185_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_29_gram1185_run0_eq (box12112_29_gram1185_run32_eq)

private def box12112_29_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1185_run32 0 0 3 6 (138848976604445) false).map Grid.toRows)
private def box12112_29_gram1185_left : Option (Grid 12) := box12112_29_gram1185_leftRows.map Grid.ofRows
private theorem box12112_29_gram1185_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1185_run32 0 0 3 6 (138848976604445) false = box12112_29_gram1185_left := by decide +kernel

private def box12112_29_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1185_run32 0 0 3 6 (138848976604445) true).map Grid.toRows)
private def box12112_29_gram1185_right : Option (Grid 12) := box12112_29_gram1185_rightRows.map Grid.ofRows
private theorem box12112_29_gram1185_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1185_run32 0 0 3 6 (138848976604445) true = box12112_29_gram1185_right := by decide +kernel

private def box12112_29_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1185_left.bind (run row12112Orientation.signs 32 0x32b6b38772b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632b38732b6b873b263b362b38732b67285b8737563b2637263b3625162653261322130b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b38732b67683b873b263))).map Grid.toRows)
private def box12112_29_gram1186_run0 : Option (Grid 12) := box12112_29_gram1186_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1186_run0_eq : (box12112_29_gram1185_left.bind (run row12112Orientation.signs 32 0x32b6b38772b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632b38732b6b873b263b362b38732b67285b8737563b2637263b3625162653261322130b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b38732b67683b873b263)) = box12112_29_gram1186_run0 := by decide +kernel

private def box12112_29_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1186_run0.bind (run row12112Orientation.signs 32 0x32b6b38772b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632b38732b6b873b263b362b38732b67285b8737563))).map Grid.toRows)
private def box12112_29_gram1186_run32 : Option (Grid 12) := box12112_29_gram1186_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1186_run32_eq : (box12112_29_gram1186_run0.bind (run row12112Orientation.signs 32 0x32b6b38772b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632b38732b6b873b263b362b38732b67285b8737563)) = box12112_29_gram1186_run32 := by decide +kernel

private def box12112_29_gram1186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1186_run32.bind (run row12112Orientation.signs 3 0x32b6b38772b3))).map Grid.toRows)
private def box12112_29_gram1186_run64 : Option (Grid 12) := box12112_29_gram1186_run64Rows.map Grid.ofRows
private theorem box12112_29_gram1186_run64_eq : (box12112_29_gram1186_run32.bind (run row12112Orientation.signs 3 0x32b6b38772b3)) = box12112_29_gram1186_run64 := by decide +kernel

private theorem box12112_29_gram1186_run : box12112_29_gram1185_left.bind (run row12112Orientation.signs 67 0x32b6b38772b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632b38732b6b873b263b362b38732b67285b8737563b2637263b3625162653261322130b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b38732b67683b873b263) = box12112_29_gram1186_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x32b6b38772b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632b38732b6b873b263b362b38732b67285b8737563b2637263b3625162653261322130b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b38732b67683b873b263 box12112_29_gram1186_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x32b6b38772b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632b38732b6b873b263b362b38732b67285b8737563 box12112_29_gram1186_run32_eq (box12112_29_gram1186_run64_eq))

private def box12112_29_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1186_run64 0 0 2 8 (-141828560338007) false).map Grid.toRows)
private def box12112_29_gram1186_left : Option (Grid 12) := box12112_29_gram1186_leftRows.map Grid.ofRows
private theorem box12112_29_gram1186_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1186_run64 0 0 2 8 (-141828560338007) false = box12112_29_gram1186_left := by decide +kernel

private def box12112_29_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1186_run64 0 0 2 8 (-141828560338007) true).map Grid.toRows)
private def box12112_29_gram1186_right : Option (Grid 12) := box12112_29_gram1186_rightRows.map Grid.ofRows
private theorem box12112_29_gram1186_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1186_run64 0 0 2 8 (-141828560338007) true = box12112_29_gram1186_right := by decide +kernel

private def box12112_29_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1186_left.bind (run row12112Orientation.signs 32 0x53b8b38732b672857283b873b263b362b38732b6b873b263b362b532b38732b6b873b263b362752153b8b38732b6b873b263b362b53251322130b38732b67283b873b263b362b38732b6b873b263b387b873b362))).map Grid.toRows)
private def box12112_29_gram1187_run0 : Option (Grid 12) := box12112_29_gram1187_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1187_run0_eq : (box12112_29_gram1186_left.bind (run row12112Orientation.signs 32 0x53b8b38732b672857283b873b263b362b38732b6b873b263b362b532b38732b6b873b263b362752153b8b38732b6b873b263b362b53251322130b38732b67283b873b263b362b38732b6b873b263b387b873b362)) = box12112_29_gram1187_run0 := by decide +kernel

private def box12112_29_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1187_run0.bind (run row12112Orientation.signs 10 0x53b8b38732b672857283b873b263b362b38732b6))).map Grid.toRows)
private def box12112_29_gram1187_run32 : Option (Grid 12) := box12112_29_gram1187_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1187_run32_eq : (box12112_29_gram1187_run0.bind (run row12112Orientation.signs 10 0x53b8b38732b672857283b873b263b362b38732b6)) = box12112_29_gram1187_run32 := by decide +kernel

private theorem box12112_29_gram1187_run : box12112_29_gram1186_left.bind (run row12112Orientation.signs 42 0x53b8b38732b672857283b873b263b362b38732b6b873b263b362b532b38732b6b873b263b362752153b8b38732b6b873b263b362b53251322130b38732b67283b873b263b362b38732b6b873b263b387b873b362) = box12112_29_gram1187_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x53b8b38732b672857283b873b263b362b38732b6b873b263b362b532b38732b6b873b263b362752153b8b38732b6b873b263b362b53251322130b38732b67283b873b263b362b38732b6b873b263b387b873b362 box12112_29_gram1187_run0_eq (box12112_29_gram1187_run32_eq)

private def box12112_29_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1187_run32 0 0 3 6 (127102235748101) false).map Grid.toRows)
private def box12112_29_gram1187_left : Option (Grid 12) := box12112_29_gram1187_leftRows.map Grid.ofRows
private theorem box12112_29_gram1187_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1187_run32 0 0 3 6 (127102235748101) false = box12112_29_gram1187_left := by decide +kernel

private def box12112_29_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1187_run32 0 0 3 6 (127102235748101) true).map Grid.toRows)
private def box12112_29_gram1187_right : Option (Grid 12) := box12112_29_gram1187_rightRows.map Grid.ofRows
private theorem box12112_29_gram1187_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1187_run32 0 0 3 6 (127102235748101) true = box12112_29_gram1187_right := by decide +kernel

private def box12112_29_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1187_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532))).map Grid.toRows)
private def box12112_29_gram1188_run0 : Option (Grid 12) := box12112_29_gram1188_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1188_run0_eq : (box12112_29_gram1187_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532)) = box12112_29_gram1188_run0 := by decide +kernel

private theorem box12112_29_gram1188_run : box12112_29_gram1187_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532) = box12112_29_gram1188_run0 :=
  box12112_29_gram1188_run0_eq

def box12112_29_gram1188 : Tree 12 := .close 9 0x803232b6b37272857563b26376b2b3626532
private theorem box12112_29_gram1188_checked : box12112_29_gram1188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1187_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1188_run (by decide +kernel)

private def box12112_29_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1187_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_29_gram1189_run0 : Option (Grid 12) := box12112_29_gram1189_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1189_run0_eq : (box12112_29_gram1187_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_29_gram1189_run0 := by decide +kernel

private theorem box12112_29_gram1189_run : box12112_29_gram1187_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_29_gram1189_run0 :=
  box12112_29_gram1189_run0_eq

def box12112_29_gram1189 : Tree 12 := .close 2 0x803232b6
private theorem box12112_29_gram1189_checked : box12112_29_gram1189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1187_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1189_run (by decide +kernel)

def box12112_29_gram1187 : Tree 12 := .split 42 0x53b8b38732b672857283b873b263b362b38732b6b873b263b362b532b38732b6b873b263b362752153b8b38732b6b873b263b362b53251322130b38732b67283b873b263b362b38732b6b873b263b387b873b362 3 6 (127102235748101) box12112_29_gram1188 box12112_29_gram1189
private theorem box12112_29_gram1187_checked : box12112_29_gram1187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1186_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1187_run box12112_29_gram1187_left_eq box12112_29_gram1187_right_eq box12112_29_gram1188_checked box12112_29_gram1189_checked

private def box12112_29_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1186_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b1327132513243212130421053b8a2b832b6a8b542a572b3b583b8739273b263b372b362b53243914031213053b8a2b893b632b6a8b5b583b873b263b982b3729172b362b5324391213053b893b632b6b5869286b8738673b263b982b3729172b36276326532713221309286728572b3b8738673b263b3627632))).map Grid.toRows)
private def box12112_29_gram1190_run0 : Option (Grid 12) := box12112_29_gram1190_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1190_run0_eq : (box12112_29_gram1186_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b1327132513243212130421053b8a2b832b6a8b542a572b3b583b8739273b263b372b362b53243914031213053b8a2b893b632b6a8b5b583b873b263b982b3729172b362b5324391213053b893b632b6b5869286b8738673b263b982b3729172b36276326532713221309286728572b3b8738673b263b3627632)) = box12112_29_gram1190_run0 := by decide +kernel

private def box12112_29_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1190_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b1327132513243212130421053b8a2b832b6a8b542a572b3b583b8739273b263b372b362b53243914031213053b8a2b893b632b6a8b5b583b873))).map Grid.toRows)
private def box12112_29_gram1190_run32 : Option (Grid 12) := box12112_29_gram1190_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1190_run32_eq : (box12112_29_gram1190_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b1327132513243212130421053b8a2b832b6a8b542a572b3b583b8739273b263b372b362b53243914031213053b8a2b893b632b6a8b5b583b873)) = box12112_29_gram1190_run32 := by decide +kernel

private def box12112_29_gram1190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1190_run32.bind (run row12112Orientation.signs 3 0xb1a4a194b172))).map Grid.toRows)
private def box12112_29_gram1190_run64 : Option (Grid 12) := box12112_29_gram1190_run64Rows.map Grid.ofRows
private theorem box12112_29_gram1190_run64_eq : (box12112_29_gram1190_run32.bind (run row12112Orientation.signs 3 0xb1a4a194b172)) = box12112_29_gram1190_run64 := by decide +kernel

private theorem box12112_29_gram1190_run : box12112_29_gram1186_right.bind (run row12112Orientation.signs 67 0xb1a4a194b1729172a152b432b1327132513243212130421053b8a2b832b6a8b542a572b3b583b8739273b263b372b362b53243914031213053b8a2b893b632b6a8b5b583b873b263b982b3729172b362b5324391213053b893b632b6b5869286b8738673b263b982b3729172b36276326532713221309286728572b3b8738673b263b3627632) = box12112_29_gram1190_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xb1a4a194b1729172a152b432b1327132513243212130421053b8a2b832b6a8b542a572b3b583b8739273b263b372b362b53243914031213053b8a2b893b632b6a8b5b583b873b263b982b3729172b362b5324391213053b893b632b6b5869286b8738673b263b982b3729172b36276326532713221309286728572b3b8738673b263b3627632 box12112_29_gram1190_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xb1a4a194b1729172a152b432b1327132513243212130421053b8a2b832b6a8b542a572b3b583b8739273b263b372b362b53243914031213053b8a2b893b632b6a8b5b583b873 box12112_29_gram1190_run32_eq (box12112_29_gram1190_run64_eq))

def box12112_29_gram1190 : Tree 12 := .close 67 0xb1a4a194b1729172a152b432b1327132513243212130421053b8a2b832b6a8b542a572b3b583b8739273b263b372b362b53243914031213053b8a2b893b632b6a8b5b583b873b263b982b3729172b362b5324391213053b893b632b6b5869286b8738673b263b982b3729172b36276326532713221309286728572b3b8738673b263b3627632
private theorem box12112_29_gram1190_checked : box12112_29_gram1190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1186_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1190_run (by decide +kernel)

def box12112_29_gram1186 : Tree 12 := .split 67 0x32b6b38772b3b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b3627632b38732b6b873b263b362b38732b67285b8737563b2637263b3625162653261322130b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b38732b67683b873b263 2 8 (-141828560338007) box12112_29_gram1187 box12112_29_gram1190
private theorem box12112_29_gram1186_checked : box12112_29_gram1186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1185_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1186_run box12112_29_gram1186_left_eq box12112_29_gram1186_right_eq box12112_29_gram1187_checked box12112_29_gram1190_checked

private def box12112_29_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1185_right.bind (run row12112Orientation.signs 8 0x53626352653232b65386658386736532))).map Grid.toRows)
private def box12112_29_gram1191_run0 : Option (Grid 12) := box12112_29_gram1191_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1191_run0_eq : (box12112_29_gram1185_right.bind (run row12112Orientation.signs 8 0x53626352653232b65386658386736532)) = box12112_29_gram1191_run0 := by decide +kernel

private theorem box12112_29_gram1191_run : box12112_29_gram1185_right.bind (run row12112Orientation.signs 8 0x53626352653232b65386658386736532) = box12112_29_gram1191_run0 :=
  box12112_29_gram1191_run0_eq

def box12112_29_gram1191 : Tree 12 := .close 8 0x53626352653232b65386658386736532
private theorem box12112_29_gram1191_checked : box12112_29_gram1191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1185_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1191_run (by decide +kernel)

def box12112_29_gram1185 : Tree 12 := .split 60 0xb38732b6b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (138848976604445) box12112_29_gram1186 box12112_29_gram1191
private theorem box12112_29_gram1185_checked : box12112_29_gram1185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1183_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1185_run box12112_29_gram1185_left_eq box12112_29_gram1185_right_eq box12112_29_gram1186_checked box12112_29_gram1191_checked

def box12112_29_gram1183 : Tree 12 := .split 32 0xb38732b6b873b263b362b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263 2 8 (-164328847472840) box12112_29_gram1184 box12112_29_gram1185
private theorem box12112_29_gram1183_checked : box12112_29_gram1183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1182_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1183_run box12112_29_gram1183_left_eq box12112_29_gram1183_right_eq box12112_29_gram1184_checked box12112_29_gram1185_checked

private def box12112_29_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1182_right.bind (run row12112Orientation.signs 2 0x32b6b386))).map Grid.toRows)
private def box12112_29_gram1192_run0 : Option (Grid 12) := box12112_29_gram1192_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1192_run0_eq : (box12112_29_gram1182_right.bind (run row12112Orientation.signs 2 0x32b6b386)) = box12112_29_gram1192_run0 := by decide +kernel

private theorem box12112_29_gram1192_run : box12112_29_gram1182_right.bind (run row12112Orientation.signs 2 0x32b6b386) = box12112_29_gram1192_run0 :=
  box12112_29_gram1192_run0_eq

def box12112_29_gram1192 : Tree 12 := .close 2 0x32b6b386
private theorem box12112_29_gram1192_checked : box12112_29_gram1192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1182_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1192_run (by decide +kernel)

def box12112_29_gram1182 : Tree 12 := .split 0 0x0 3 6 (162342458317132) box12112_29_gram1183 box12112_29_gram1192
private theorem box12112_29_gram1182_checked : box12112_29_gram1182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1181_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1182_run box12112_29_gram1182_left_eq box12112_29_gram1182_right_eq box12112_29_gram1183_checked box12112_29_gram1192_checked

private def box12112_29_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1181_right.bind (run row12112Orientation.signs 12 0x612032107283813221303210823121303210425381322130))).map Grid.toRows)
private def box12112_29_gram1193_run0 : Option (Grid 12) := box12112_29_gram1193_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1193_run0_eq : (box12112_29_gram1181_right.bind (run row12112Orientation.signs 12 0x612032107283813221303210823121303210425381322130)) = box12112_29_gram1193_run0 := by decide +kernel

private theorem box12112_29_gram1193_run : box12112_29_gram1181_right.bind (run row12112Orientation.signs 12 0x612032107283813221303210823121303210425381322130) = box12112_29_gram1193_run0 :=
  box12112_29_gram1193_run0_eq

private def box12112_29_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1193_run0 0 0 3 6 (162342458317132) false).map Grid.toRows)
private def box12112_29_gram1193_left : Option (Grid 12) := box12112_29_gram1193_leftRows.map Grid.ofRows
private theorem box12112_29_gram1193_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1193_run0 0 0 3 6 (162342458317132) false = box12112_29_gram1193_left := by decide +kernel

private def box12112_29_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1193_run0 0 0 3 6 (162342458317132) true).map Grid.toRows)
private def box12112_29_gram1193_right : Option (Grid 12) := box12112_29_gram1193_rightRows.map Grid.ofRows
private theorem box12112_29_gram1193_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1193_run0 0 0 3 6 (162342458317132) true = box12112_29_gram1193_right := by decide +kernel

private def box12112_29_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1193_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_29_gram1194_run0 : Option (Grid 12) := box12112_29_gram1194_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1194_run0_eq : (box12112_29_gram1193_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_29_gram1194_run0 := by decide +kernel

private theorem box12112_29_gram1194_run : box12112_29_gram1193_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_29_gram1194_run0 :=
  box12112_29_gram1194_run0_eq

private def box12112_29_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1194_run0 0 0 3 6 (138848976604445) false).map Grid.toRows)
private def box12112_29_gram1194_left : Option (Grid 12) := box12112_29_gram1194_leftRows.map Grid.ofRows
private theorem box12112_29_gram1194_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1194_run0 0 0 3 6 (138848976604445) false = box12112_29_gram1194_left := by decide +kernel

private def box12112_29_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1194_run0 0 0 3 6 (138848976604445) true).map Grid.toRows)
private def box12112_29_gram1194_right : Option (Grid 12) := box12112_29_gram1194_rightRows.map Grid.ofRows
private theorem box12112_29_gram1194_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1194_run0 0 0 3 6 (138848976604445) true = box12112_29_gram1194_right := by decide +kernel

private def box12112_29_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1194_left.bind (run row12112Orientation.signs 13 0x518686739172762172857563b1207683b0635162653261326032))).map Grid.toRows)
private def box12112_29_gram1195_run0 : Option (Grid 12) := box12112_29_gram1195_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1195_run0_eq : (box12112_29_gram1194_left.bind (run row12112Orientation.signs 13 0x518686739172762172857563b1207683b0635162653261326032)) = box12112_29_gram1195_run0 := by decide +kernel

private theorem box12112_29_gram1195_run : box12112_29_gram1194_left.bind (run row12112Orientation.signs 13 0x518686739172762172857563b1207683b0635162653261326032) = box12112_29_gram1195_run0 :=
  box12112_29_gram1195_run0_eq

private def box12112_29_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1195_run0 0 0 2 3 (93785122201050) false).map Grid.toRows)
private def box12112_29_gram1195_left : Option (Grid 12) := box12112_29_gram1195_leftRows.map Grid.ofRows
private theorem box12112_29_gram1195_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1195_run0 0 0 2 3 (93785122201050) false = box12112_29_gram1195_left := by decide +kernel

private def box12112_29_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1195_run0 0 0 2 3 (93785122201050) true).map Grid.toRows)
private def box12112_29_gram1195_right : Option (Grid 12) := box12112_29_gram1195_rightRows.map Grid.ofRows
private theorem box12112_29_gram1195_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1195_run0 0 0 2 3 (93785122201050) true = box12112_29_gram1195_right := by decide +kernel

private def box12112_29_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1195_left.bind (run row12112Orientation.signs 16 0x4321421040314321421043917521652172839362916261325132603292712130))).map Grid.toRows)
private def box12112_29_gram1196_run0 : Option (Grid 12) := box12112_29_gram1196_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1196_run0_eq : (box12112_29_gram1195_left.bind (run row12112Orientation.signs 16 0x4321421040314321421043917521652172839362916261325132603292712130)) = box12112_29_gram1196_run0 := by decide +kernel

private theorem box12112_29_gram1196_run : box12112_29_gram1195_left.bind (run row12112Orientation.signs 16 0x4321421040314321421043917521652172839362916261325132603292712130) = box12112_29_gram1196_run0 :=
  box12112_29_gram1196_run0_eq

private def box12112_29_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1196_run0 0 0 2 8 (-132840422114006) false).map Grid.toRows)
private def box12112_29_gram1196_left : Option (Grid 12) := box12112_29_gram1196_leftRows.map Grid.ofRows
private theorem box12112_29_gram1196_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1196_run0 0 0 2 8 (-132840422114006) false = box12112_29_gram1196_left := by decide +kernel

private def box12112_29_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1196_run0 0 0 2 8 (-132840422114006) true).map Grid.toRows)
private def box12112_29_gram1196_right : Option (Grid 12) := box12112_29_gram1196_rightRows.map Grid.ofRows
private theorem box12112_29_gram1196_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1196_run0 0 0 2 8 (-132840422114006) true = box12112_29_gram1196_right := by decide +kernel

private def box12112_29_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1196_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram1197_run0 : Option (Grid 12) := box12112_29_gram1197_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1197_run0_eq : (box12112_29_gram1196_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram1197_run0 := by decide +kernel

private theorem box12112_29_gram1197_run : box12112_29_gram1196_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram1197_run0 :=
  box12112_29_gram1197_run0_eq

def box12112_29_gram1197 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram1197_checked : box12112_29_gram1197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1196_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1197_run (by decide +kernel)

private def box12112_29_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1196_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624230b263b372b362403143214230b263b372403143214230b263b372b3624031432142307285b263403143214230))).map Grid.toRows)
private def box12112_29_gram1198_run0 : Option (Grid 12) := box12112_29_gram1198_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1198_run0_eq : (box12112_29_gram1196_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624230b263b372b362403143214230b263b372403143214230b263b372b3624031432142307285b263403143214230)) = box12112_29_gram1198_run0 := by decide +kernel

private def box12112_29_gram1198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1198_run0.bind (run row12112Orientation.signs 12 0xb263b372b362b263b372b362b263b372b362b263b372b362))).map Grid.toRows)
private def box12112_29_gram1198_run32 : Option (Grid 12) := box12112_29_gram1198_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1198_run32_eq : (box12112_29_gram1198_run0.bind (run row12112Orientation.signs 12 0xb263b372b362b263b372b362b263b372b362b263b372b362)) = box12112_29_gram1198_run32 := by decide +kernel

private theorem box12112_29_gram1198_run : box12112_29_gram1196_right.bind (run row12112Orientation.signs 44 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624230b263b372b362403143214230b263b372403143214230b263b372b3624031432142307285b263403143214230) = box12112_29_gram1198_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624230b263b372b362403143214230b263b372403143214230b263b372b3624031432142307285b263403143214230 box12112_29_gram1198_run0_eq (box12112_29_gram1198_run32_eq)

private def box12112_29_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1198_run32 0 0 3 6 (127102235748101) false).map Grid.toRows)
private def box12112_29_gram1198_left : Option (Grid 12) := box12112_29_gram1198_leftRows.map Grid.ofRows
private theorem box12112_29_gram1198_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1198_run32 0 0 3 6 (127102235748101) false = box12112_29_gram1198_left := by decide +kernel

private def box12112_29_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1198_run32 0 0 3 6 (127102235748101) true).map Grid.toRows)
private def box12112_29_gram1198_right : Option (Grid 12) := box12112_29_gram1198_rightRows.map Grid.ofRows
private theorem box12112_29_gram1198_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1198_run32 0 0 3 6 (127102235748101) true = box12112_29_gram1198_right := by decide +kernel

private def box12112_29_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1198_left.bind (run row12112Orientation.signs 32 0x874374b243b2b482b872b372845272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b263b982b5826582b372b172b362513264514031b421432154ba4296b98653869286a194b8738673b563b263b372b172b36291627632b432b13261326430))).map Grid.toRows)
private def box12112_29_gram1199_run0 : Option (Grid 12) := box12112_29_gram1199_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1199_run0_eq : (box12112_29_gram1198_left.bind (run row12112Orientation.signs 32 0x874374b243b2b482b872b372845272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b263b982b5826582b372b172b362513264514031b421432154ba4296b98653869286a194b8738673b563b263b372b172b36291627632b432b13261326430)) = box12112_29_gram1199_run0 := by decide +kernel

private def box12112_29_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1199_run0.bind (run row12112Orientation.signs 27 0x874374b243b2b482b872b372845272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296))).map Grid.toRows)
private def box12112_29_gram1199_run32 : Option (Grid 12) := box12112_29_gram1199_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1199_run32_eq : (box12112_29_gram1199_run0.bind (run row12112Orientation.signs 27 0x874374b243b2b482b872b372845272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296)) = box12112_29_gram1199_run32 := by decide +kernel

private theorem box12112_29_gram1199_run : box12112_29_gram1198_left.bind (run row12112Orientation.signs 59 0x874374b243b2b482b872b372845272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b263b982b5826582b372b172b362513264514031b421432154ba4296b98653869286a194b8738673b563b263b372b172b36291627632b432b13261326430) = box12112_29_gram1199_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x874374b243b2b482b872b372845272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b263b982b5826582b372b172b362513264514031b421432154ba4296b98653869286a194b8738673b563b263b372b172b36291627632b432b13261326430 box12112_29_gram1199_run0_eq (box12112_29_gram1199_run32_eq)

def box12112_29_gram1199 : Tree 12 := .close 59 0x874374b243b2b482b872b372845272b142b1b241b421b32143214296b1a4b263b372b172b362a142a2b142b16451b421423054ba4296b194b263b982b5826582b372b172b362513264514031b421432154ba4296b98653869286a194b8738673b563b263b372b172b36291627632b432b13261326430
private theorem box12112_29_gram1199_checked : box12112_29_gram1199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1198_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1199_run (by decide +kernel)

private def box12112_29_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1198_right.bind (run row12112Orientation.signs 32 0xb15454b3b5835183b873817371b2b372b172b362b142514242b1b45143514251213054ba51ba32b65386b194b583b873b263b982b582b372b172b3626521b421b9869286a194b183b8738673b263b172b36291627632b4326132))).map Grid.toRows)
private def box12112_29_gram1200_run0 : Option (Grid 12) := box12112_29_gram1200_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1200_run0_eq : (box12112_29_gram1198_right.bind (run row12112Orientation.signs 32 0xb15454b3b5835183b873817371b2b372b172b362b142514242b1b45143514251213054ba51ba32b65386b194b583b873b263b982b582b372b172b3626521b421b9869286a194b183b8738673b263b172b36291627632b4326132)) = box12112_29_gram1200_run0 := by decide +kernel

private def box12112_29_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1200_run0.bind (run row12112Orientation.signs 13 0xb15454b3b5835183b873817371b2b372b172b362b142514242b1))).map Grid.toRows)
private def box12112_29_gram1200_run32 : Option (Grid 12) := box12112_29_gram1200_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1200_run32_eq : (box12112_29_gram1200_run0.bind (run row12112Orientation.signs 13 0xb15454b3b5835183b873817371b2b372b172b362b142514242b1)) = box12112_29_gram1200_run32 := by decide +kernel

private theorem box12112_29_gram1200_run : box12112_29_gram1198_right.bind (run row12112Orientation.signs 45 0xb15454b3b5835183b873817371b2b372b172b362b142514242b1b45143514251213054ba51ba32b65386b194b583b873b263b982b582b372b172b3626521b421b9869286a194b183b8738673b263b172b36291627632b4326132) = box12112_29_gram1200_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb15454b3b5835183b873817371b2b372b172b362b142514242b1b45143514251213054ba51ba32b65386b194b583b873b263b982b582b372b172b3626521b421b9869286a194b183b8738673b263b172b36291627632b4326132 box12112_29_gram1200_run0_eq (box12112_29_gram1200_run32_eq)

def box12112_29_gram1200 : Tree 12 := .close 45 0xb15454b3b5835183b873817371b2b372b172b362b142514242b1b45143514251213054ba51ba32b65386b194b583b873b263b982b582b372b172b3626521b421b9869286a194b183b8738673b263b172b36291627632b4326132
private theorem box12112_29_gram1200_checked : box12112_29_gram1200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1198_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1200_run (by decide +kernel)

def box12112_29_gram1198 : Tree 12 := .split 44 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3624230b263b372b362403143214230b263b372403143214230b263b372b3624031432142307285b263403143214230 3 6 (127102235748101) box12112_29_gram1199 box12112_29_gram1200
private theorem box12112_29_gram1198_checked : box12112_29_gram1198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1196_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1198_run box12112_29_gram1198_left_eq box12112_29_gram1198_right_eq box12112_29_gram1199_checked box12112_29_gram1200_checked

def box12112_29_gram1196 : Tree 12 := .split 16 0x4321421040314321421043917521652172839362916261325132603292712130 2 8 (-132840422114006) box12112_29_gram1197 box12112_29_gram1198
private theorem box12112_29_gram1196_checked : box12112_29_gram1196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1195_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1196_run box12112_29_gram1196_left_eq box12112_29_gram1196_right_eq box12112_29_gram1197_checked box12112_29_gram1198_checked

private def box12112_29_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1195_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram1201_run0 : Option (Grid 12) := box12112_29_gram1201_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1201_run0_eq : (box12112_29_gram1195_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram1201_run0 := by decide +kernel

private theorem box12112_29_gram1201_run : box12112_29_gram1195_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram1201_run0 :=
  box12112_29_gram1201_run0_eq

def box12112_29_gram1201 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram1201_checked : box12112_29_gram1201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1195_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1201_run (by decide +kernel)

def box12112_29_gram1195 : Tree 12 := .split 13 0x518686739172762172857563b1207683b0635162653261326032 2 3 (93785122201050) box12112_29_gram1196 box12112_29_gram1201
private theorem box12112_29_gram1195_checked : box12112_29_gram1195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1194_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1195_run box12112_29_gram1195_left_eq box12112_29_gram1195_right_eq box12112_29_gram1196_checked box12112_29_gram1201_checked

private def box12112_29_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1194_right.bind (run row12112Orientation.signs 5 0x62838652658386526583))).map Grid.toRows)
private def box12112_29_gram1202_run0 : Option (Grid 12) := box12112_29_gram1202_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1202_run0_eq : (box12112_29_gram1194_right.bind (run row12112Orientation.signs 5 0x62838652658386526583)) = box12112_29_gram1202_run0 := by decide +kernel

private theorem box12112_29_gram1202_run : box12112_29_gram1194_right.bind (run row12112Orientation.signs 5 0x62838652658386526583) = box12112_29_gram1202_run0 :=
  box12112_29_gram1202_run0_eq

def box12112_29_gram1202 : Tree 12 := .close 5 0x62838652658386526583
private theorem box12112_29_gram1202_checked : box12112_29_gram1202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1194_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1202_run (by decide +kernel)

def box12112_29_gram1194 : Tree 12 := .split 1 0x6582 3 6 (138848976604445) box12112_29_gram1195 box12112_29_gram1202
private theorem box12112_29_gram1194_checked : box12112_29_gram1194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1193_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1194_run box12112_29_gram1194_left_eq box12112_29_gram1194_right_eq box12112_29_gram1195_checked box12112_29_gram1202_checked

private def box12112_29_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1193_right.bind (run row12112Orientation.signs 1 0x6283))).map Grid.toRows)
private def box12112_29_gram1203_run0 : Option (Grid 12) := box12112_29_gram1203_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1203_run0_eq : (box12112_29_gram1193_right.bind (run row12112Orientation.signs 1 0x6283)) = box12112_29_gram1203_run0 := by decide +kernel

private theorem box12112_29_gram1203_run : box12112_29_gram1193_right.bind (run row12112Orientation.signs 1 0x6283) = box12112_29_gram1203_run0 :=
  box12112_29_gram1203_run0_eq

def box12112_29_gram1203 : Tree 12 := .close 1 0x6283
private theorem box12112_29_gram1203_checked : box12112_29_gram1203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1193_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1203_run (by decide +kernel)

def box12112_29_gram1193 : Tree 12 := .split 12 0x612032107283813221303210823121303210425381322130 3 6 (162342458317132) box12112_29_gram1194 box12112_29_gram1203
private theorem box12112_29_gram1193_checked : box12112_29_gram1193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1181_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1193_run box12112_29_gram1193_left_eq box12112_29_gram1193_right_eq box12112_29_gram1194_checked box12112_29_gram1203_checked

def box12112_29_gram1181 : Tree 12 := .split 6 0xb387b873b387b873b387b873 2 3 (77719877655891) box12112_29_gram1182 box12112_29_gram1193
theorem box12112_29_gram1181_checked : box12112_29_gram1181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1180_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1181_run box12112_29_gram1181_left_eq box12112_29_gram1181_right_eq box12112_29_gram1182_checked box12112_29_gram1193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
