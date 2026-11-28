module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1155_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_15_gram1189_run0 : Option (Grid 12) := box27686_15_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1189_run0_eq : (box27686_15_gram1155_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_15_gram1189_run0 := by decide +kernel

private theorem box27686_15_gram1189_run : box27686_15_gram1155_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_15_gram1189_run0 :=
  box27686_15_gram1189_run0_eq

private def box27686_15_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1189_run0 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram1189_left : Option (Grid 12) := box27686_15_gram1189_leftRows.map Grid.ofRows
private theorem box27686_15_gram1189_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1189_run0 0 0 1 7 (-91084123580941) false = box27686_15_gram1189_left := by decide +kernel

private def box27686_15_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1189_run0 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram1189_right : Option (Grid 12) := box27686_15_gram1189_rightRows.map Grid.ofRows
private theorem box27686_15_gram1189_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1189_run0 0 0 1 7 (-91084123580941) true = box27686_15_gram1189_right := by decide +kernel

private def box27686_15_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1189_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_15_gram1190_run0 : Option (Grid 12) := box27686_15_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1190_run0_eq : (box27686_15_gram1189_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_15_gram1190_run0 := by decide +kernel

private theorem box27686_15_gram1190_run : box27686_15_gram1189_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_15_gram1190_run0 :=
  box27686_15_gram1190_run0_eq

def box27686_15_gram1190 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_15_gram1190_checked : box27686_15_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1189_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1190_run (by decide +kernel)

private def box27686_15_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1189_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_15_gram1191_run0 : Option (Grid 12) := box27686_15_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1191_run0_eq : (box27686_15_gram1189_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_15_gram1191_run0 := by decide +kernel

private theorem box27686_15_gram1191_run : box27686_15_gram1189_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_15_gram1191_run0 :=
  box27686_15_gram1191_run0_eq

private def box27686_15_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1191_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram1191_left : Option (Grid 12) := box27686_15_gram1191_leftRows.map Grid.ofRows
private theorem box27686_15_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1191_run0 0 0 1 10 (137347822306155) false = box27686_15_gram1191_left := by decide +kernel

private def box27686_15_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1191_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram1191_right : Option (Grid 12) := box27686_15_gram1191_rightRows.map Grid.ofRows
private theorem box27686_15_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1191_run0 0 0 1 10 (137347822306155) true = box27686_15_gram1191_right := by decide +kernel

private def box27686_15_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1191_left.bind (run row27686Orientation.signs 10 0xa0514031507343517051534184a775a154a1a471))).map Grid.toRows)
private def box27686_15_gram1192_run0 : Option (Grid 12) := box27686_15_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1192_run0_eq : (box27686_15_gram1191_left.bind (run row27686Orientation.signs 10 0xa0514031507343517051534184a775a154a1a471)) = box27686_15_gram1192_run0 := by decide +kernel

private theorem box27686_15_gram1192_run : box27686_15_gram1191_left.bind (run row27686Orientation.signs 10 0xa0514031507343517051534184a775a154a1a471) = box27686_15_gram1192_run0 :=
  box27686_15_gram1192_run0_eq

private def box27686_15_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1192_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram1192_left : Option (Grid 12) := box27686_15_gram1192_leftRows.map Grid.ofRows
private theorem box27686_15_gram1192_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1192_run0 0 0 3 7 (99178382928233) false = box27686_15_gram1192_left := by decide +kernel

private def box27686_15_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1192_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram1192_right : Option (Grid 12) := box27686_15_gram1192_rightRows.map Grid.ofRows
private theorem box27686_15_gram1192_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1192_run0 0 0 3 7 (99178382928233) true = box27686_15_gram1192_right := by decide +kernel

private def box27686_15_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1192_left.bind (run row27686Orientation.signs 18 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_15_gram1193_run0 : Option (Grid 12) := box27686_15_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1193_run0_eq : (box27686_15_gram1192_left.bind (run row27686Orientation.signs 18 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_15_gram1193_run0 := by decide +kernel

private theorem box27686_15_gram1193_run : box27686_15_gram1192_left.bind (run row27686Orientation.signs 18 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_15_gram1193_run0 :=
  box27686_15_gram1193_run0_eq

private def box27686_15_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1193_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1193_left : Option (Grid 12) := box27686_15_gram1193_leftRows.map Grid.ofRows
private theorem box27686_15_gram1193_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1193_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram1193_left := by decide +kernel

private def box27686_15_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1193_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1193_right : Option (Grid 12) := box27686_15_gram1193_rightRows.map Grid.ofRows
private theorem box27686_15_gram1193_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1193_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram1193_right := by decide +kernel

private def box27686_15_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1193_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_15_gram1194_run0 : Option (Grid 12) := box27686_15_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1194_run0_eq : (box27686_15_gram1193_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_15_gram1194_run0 := by decide +kernel

private theorem box27686_15_gram1194_run : box27686_15_gram1193_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_15_gram1194_run0 :=
  box27686_15_gram1194_run0_eq

def box27686_15_gram1194 : Tree 12 := .close 2 0x71a57531
private theorem box27686_15_gram1194_checked : box27686_15_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1193_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1194_run (by decide +kernel)

private def box27686_15_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1193_right.bind (run row27686Orientation.signs 20 0x6372213084938193765391436372327098405371705184a0a073807375a1a471a3714371703187a0))).map Grid.toRows)
private def box27686_15_gram1195_run0 : Option (Grid 12) := box27686_15_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1195_run0_eq : (box27686_15_gram1193_right.bind (run row27686Orientation.signs 20 0x6372213084938193765391436372327098405371705184a0a073807375a1a471a3714371703187a0)) = box27686_15_gram1195_run0 := by decide +kernel

private theorem box27686_15_gram1195_run : box27686_15_gram1193_right.bind (run row27686Orientation.signs 20 0x6372213084938193765391436372327098405371705184a0a073807375a1a471a3714371703187a0) = box27686_15_gram1195_run0 :=
  box27686_15_gram1195_run0_eq

private def box27686_15_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1195_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1195_left : Option (Grid 12) := box27686_15_gram1195_leftRows.map Grid.ofRows
private theorem box27686_15_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1195_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1195_left := by decide +kernel

private def box27686_15_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1195_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1195_right : Option (Grid 12) := box27686_15_gram1195_rightRows.map Grid.ofRows
private theorem box27686_15_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1195_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1195_right := by decide +kernel

private def box27686_15_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1195_left.bind (run row27686Orientation.signs 9 0xa980a94040a880a4a084807387a1a471a051))).map Grid.toRows)
private def box27686_15_gram1196_run0 : Option (Grid 12) := box27686_15_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1196_run0_eq : (box27686_15_gram1195_left.bind (run row27686Orientation.signs 9 0xa980a94040a880a4a084807387a1a471a051)) = box27686_15_gram1196_run0 := by decide +kernel

private theorem box27686_15_gram1196_run : box27686_15_gram1195_left.bind (run row27686Orientation.signs 9 0xa980a94040a880a4a084807387a1a471a051) = box27686_15_gram1196_run0 :=
  box27686_15_gram1196_run0_eq

def box27686_15_gram1196 : Tree 12 := .close 9 0xa980a94040a880a4a084807387a1a471a051
private theorem box27686_15_gram1196_checked : box27686_15_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1195_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1196_run (by decide +kernel)

private def box27686_15_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1195_right.bind (run row27686Orientation.signs 32 0x98b6967598a395a3a9839783954387a196719571a35143518621762182a0a94061a5a37581939783a273a0738073a65376539843914363525471537143518741403187a084a0a3755273807375a154a1a471a351a05187a0))).map Grid.toRows)
private def box27686_15_gram1197_run0 : Option (Grid 12) := box27686_15_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1197_run0_eq : (box27686_15_gram1195_right.bind (run row27686Orientation.signs 32 0x98b6967598a395a3a9839783954387a196719571a35143518621762182a0a94061a5a37581939783a273a0738073a65376539843914363525471537143518741403187a084a0a3755273807375a154a1a471a351a05187a0)) = box27686_15_gram1197_run0 := by decide +kernel

private def box27686_15_gram1197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1197_run0.bind (run row27686Orientation.signs 12 0x98b6967598a395a3a9839783954387a196719571a3514351))).map Grid.toRows)
private def box27686_15_gram1197_run32 : Option (Grid 12) := box27686_15_gram1197_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1197_run32_eq : (box27686_15_gram1197_run0.bind (run row27686Orientation.signs 12 0x98b6967598a395a3a9839783954387a196719571a3514351)) = box27686_15_gram1197_run32 := by decide +kernel

private theorem box27686_15_gram1197_run : box27686_15_gram1195_right.bind (run row27686Orientation.signs 44 0x98b6967598a395a3a9839783954387a196719571a35143518621762182a0a94061a5a37581939783a273a0738073a65376539843914363525471537143518741403187a084a0a3755273807375a154a1a471a351a05187a0) = box27686_15_gram1197_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967598a395a3a9839783954387a196719571a35143518621762182a0a94061a5a37581939783a273a0738073a65376539843914363525471537143518741403187a084a0a3755273807375a154a1a471a351a05187a0 box27686_15_gram1197_run0_eq (box27686_15_gram1197_run32_eq)

def box27686_15_gram1197 : Tree 12 := .close 44 0x98b6967598a395a3a9839783954387a196719571a35143518621762182a0a94061a5a37581939783a273a0738073a65376539843914363525471537143518741403187a084a0a3755273807375a154a1a471a351a05187a0
private theorem box27686_15_gram1197_checked : box27686_15_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1195_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1197_run (by decide +kernel)

def box27686_15_gram1195 : Tree 12 := .split 20 0x6372213084938193765391436372327098405371705184a0a073807375a1a471a3714371703187a0 1 10 (125781897624851) box27686_15_gram1196 box27686_15_gram1197
private theorem box27686_15_gram1195_checked : box27686_15_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1193_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1195_run box27686_15_gram1195_left_eq box27686_15_gram1195_right_eq box27686_15_gram1196_checked box27686_15_gram1197_checked

def box27686_15_gram1193 : Tree 12 := .split 18 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-79518198899638) box27686_15_gram1194 box27686_15_gram1195
private theorem box27686_15_gram1193_checked : box27686_15_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1192_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1193_run box27686_15_gram1193_left_eq box27686_15_gram1193_right_eq box27686_15_gram1194_checked box27686_15_gram1195_checked

private def box27686_15_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1192_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_15_gram1198_run0 : Option (Grid 12) := box27686_15_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1198_run0_eq : (box27686_15_gram1192_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_15_gram1198_run0 := by decide +kernel

private theorem box27686_15_gram1198_run : box27686_15_gram1192_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_15_gram1198_run0 :=
  box27686_15_gram1198_run0_eq

def box27686_15_gram1198 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_15_gram1198_checked : box27686_15_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1192_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1198_run (by decide +kernel)

def box27686_15_gram1192 : Tree 12 := .split 10 0xa0514031507343517051534184a775a154a1a471 3 7 (99178382928233) box27686_15_gram1193 box27686_15_gram1198
private theorem box27686_15_gram1192_checked : box27686_15_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1191_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1192_run box27686_15_gram1192_left_eq box27686_15_gram1192_right_eq box27686_15_gram1193_checked box27686_15_gram1198_checked

private def box27686_15_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1191_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1))).map Grid.toRows)
private def box27686_15_gram1199_run0 : Option (Grid 12) := box27686_15_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1199_run0_eq : (box27686_15_gram1191_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1)) = box27686_15_gram1199_run0 := by decide +kernel

private theorem box27686_15_gram1199_run : box27686_15_gram1191_right.bind (run row27686Orientation.signs 4 0xa751753171a575a1) = box27686_15_gram1199_run0 :=
  box27686_15_gram1199_run0_eq

def box27686_15_gram1199 : Tree 12 := .close 4 0xa751753171a575a1
private theorem box27686_15_gram1199_checked : box27686_15_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1191_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1199_run (by decide +kernel)

def box27686_15_gram1191 : Tree 12 := .split 1 0x4371 1 10 (137347822306155) box27686_15_gram1192 box27686_15_gram1199
private theorem box27686_15_gram1191_checked : box27686_15_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1189_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1191_run box27686_15_gram1191_left_eq box27686_15_gram1191_right_eq box27686_15_gram1192_checked box27686_15_gram1199_checked

def box27686_15_gram1189 : Tree 12 := .split 2 0x32717531 1 7 (-91084123580941) box27686_15_gram1190 box27686_15_gram1191
theorem box27686_15_gram1189_checked : box27686_15_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1155_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1189_run box27686_15_gram1189_left_eq box27686_15_gram1189_right_eq box27686_15_gram1190_checked box27686_15_gram1191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
