module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_31_gram1289_run : box12112_31_gram1288_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1288_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1288_left

private def box12112_31_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1288_left 0 0 2 3 (77670137520468) false).map Grid.toRows)
private def box12112_31_gram1289_left : Option (Grid 12) := box12112_31_gram1289_leftRows.map Grid.ofRows
private theorem box12112_31_gram1289_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1288_left 0 0 2 3 (77670137520468) false = box12112_31_gram1289_left := by decide +kernel

private def box12112_31_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1288_left 0 0 2 3 (77670137520468) true).map Grid.toRows)
private def box12112_31_gram1289_right : Option (Grid 12) := box12112_31_gram1289_rightRows.map Grid.ofRows
private theorem box12112_31_gram1289_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1288_left 0 0 2 3 (77670137520468) true = box12112_31_gram1289_right := by decide +kernel

private theorem box12112_31_gram1290_run : box12112_31_gram1289_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1289_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1289_left

private def box12112_31_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1289_left 0 0 3 6 (162833299365137) false).map Grid.toRows)
private def box12112_31_gram1290_left : Option (Grid 12) := box12112_31_gram1290_leftRows.map Grid.ofRows
private theorem box12112_31_gram1290_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1289_left 0 0 3 6 (162833299365137) false = box12112_31_gram1290_left := by decide +kernel

private def box12112_31_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1289_left 0 0 3 6 (162833299365137) true).map Grid.toRows)
private def box12112_31_gram1290_right : Option (Grid 12) := box12112_31_gram1290_rightRows.map Grid.ofRows
private theorem box12112_31_gram1290_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1289_left 0 0 3 6 (162833299365137) true = box12112_31_gram1290_right := by decide +kernel

private def box12112_31_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1290_left.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_31_gram1291_run0 : Option (Grid 12) := box12112_31_gram1291_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1291_run0_eq : (box12112_31_gram1290_left.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_31_gram1291_run0 := by decide +kernel

private theorem box12112_31_gram1291_run : box12112_31_gram1290_left.bind (run row12112Orientation.signs 2 0x86736130) = box12112_31_gram1291_run0 :=
  box12112_31_gram1291_run0_eq

private def box12112_31_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1291_run0 0 0 2 8 (-164880669269077) false).map Grid.toRows)
private def box12112_31_gram1291_left : Option (Grid 12) := box12112_31_gram1291_leftRows.map Grid.ofRows
private theorem box12112_31_gram1291_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1291_run0 0 0 2 8 (-164880669269077) false = box12112_31_gram1291_left := by decide +kernel

private def box12112_31_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1291_run0 0 0 2 8 (-164880669269077) true).map Grid.toRows)
private def box12112_31_gram1291_right : Option (Grid 12) := box12112_31_gram1291_rightRows.map Grid.ofRows
private theorem box12112_31_gram1291_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1291_run0 0 0 2 8 (-164880669269077) true = box12112_31_gram1291_right := by decide +kernel

private def box12112_31_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1291_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_31_gram1292_run0 : Option (Grid 12) := box12112_31_gram1292_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1292_run0_eq : (box12112_31_gram1291_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_31_gram1292_run0 := by decide +kernel

private theorem box12112_31_gram1292_run : box12112_31_gram1291_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_31_gram1292_run0 :=
  box12112_31_gram1292_run0_eq

def box12112_31_gram1292 : Tree 12 := .close 1 0x8120
private theorem box12112_31_gram1292_checked : box12112_31_gram1292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1291_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1292_run (by decide +kernel)

private def box12112_31_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1291_right.bind (run row12112Orientation.signs 8 0xb263b387b873b387b873b362b2636582))).map Grid.toRows)
private def box12112_31_gram1293_run0 : Option (Grid 12) := box12112_31_gram1293_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1293_run0_eq : (box12112_31_gram1291_right.bind (run row12112Orientation.signs 8 0xb263b387b873b387b873b362b2636582)) = box12112_31_gram1293_run0 := by decide +kernel

private theorem box12112_31_gram1293_run : box12112_31_gram1291_right.bind (run row12112Orientation.signs 8 0xb263b387b873b387b873b362b2636582) = box12112_31_gram1293_run0 :=
  box12112_31_gram1293_run0_eq

private def box12112_31_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1293_run0 0 0 2 3 (54048120824229) false).map Grid.toRows)
private def box12112_31_gram1293_left : Option (Grid 12) := box12112_31_gram1293_leftRows.map Grid.ofRows
private theorem box12112_31_gram1293_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1293_run0 0 0 2 3 (54048120824229) false = box12112_31_gram1293_left := by decide +kernel

private def box12112_31_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1293_run0 0 0 2 3 (54048120824229) true).map Grid.toRows)
private def box12112_31_gram1293_right : Option (Grid 12) := box12112_31_gram1293_rightRows.map Grid.ofRows
private theorem box12112_31_gram1293_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1293_run0 0 0 2 3 (54048120824229) true = box12112_31_gram1293_right := by decide +kernel

private def box12112_31_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1293_left.bind (run row12112Orientation.signs 18 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_31_gram1294_run0 : Option (Grid 12) := box12112_31_gram1294_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1294_run0_eq : (box12112_31_gram1293_left.bind (run row12112Orientation.signs 18 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362)) = box12112_31_gram1294_run0 := by decide +kernel

private theorem box12112_31_gram1294_run : box12112_31_gram1293_left.bind (run row12112Orientation.signs 18 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362) = box12112_31_gram1294_run0 :=
  box12112_31_gram1294_run0_eq

def box12112_31_gram1294 : Tree 12 := .close 18 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362
private theorem box12112_31_gram1294_checked : box12112_31_gram1294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1293_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1294_run (by decide +kernel)

private def box12112_31_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1293_right.bind (run row12112Orientation.signs 22 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2632130))).map Grid.toRows)
private def box12112_31_gram1295_run0 : Option (Grid 12) := box12112_31_gram1295_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1295_run0_eq : (box12112_31_gram1293_right.bind (run row12112Orientation.signs 22 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2632130)) = box12112_31_gram1295_run0 := by decide +kernel

private theorem box12112_31_gram1295_run : box12112_31_gram1293_right.bind (run row12112Orientation.signs 22 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2632130) = box12112_31_gram1295_run0 :=
  box12112_31_gram1295_run0_eq

private def box12112_31_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1295_run0 0 0 3 6 (139400520222986) false).map Grid.toRows)
private def box12112_31_gram1295_left : Option (Grid 12) := box12112_31_gram1295_leftRows.map Grid.ofRows
private theorem box12112_31_gram1295_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1295_run0 0 0 3 6 (139400520222986) false = box12112_31_gram1295_left := by decide +kernel

private def box12112_31_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1295_run0 0 0 3 6 (139400520222986) true).map Grid.toRows)
private def box12112_31_gram1295_right : Option (Grid 12) := box12112_31_gram1295_rightRows.map Grid.ofRows
private theorem box12112_31_gram1295_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1295_run0 0 0 3 6 (139400520222986) true = box12112_31_gram1295_right := by decide +kernel

private def box12112_31_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1295_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b8737563b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2637263b362b38751867683b873b2638163b362516265326132))).map Grid.toRows)
private def box12112_31_gram1296_run0 : Option (Grid 12) := box12112_31_gram1296_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1296_run0_eq : (box12112_31_gram1295_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b8737563b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2637263b362b38751867683b873b2638163b362516265326132)) = box12112_31_gram1296_run0 := by decide +kernel

private def box12112_31_gram1296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1296_run0.bind (run row12112Orientation.signs 31 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b8737563b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_31_gram1296_run32 : Option (Grid 12) := box12112_31_gram1296_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1296_run32_eq : (box12112_31_gram1296_run0.bind (run row12112Orientation.signs 31 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b8737563b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_31_gram1296_run32 := by decide +kernel

private theorem box12112_31_gram1296_run : box12112_31_gram1295_left.bind (run row12112Orientation.signs 63 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b8737563b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2637263b362b38751867683b873b2638163b362516265326132) = box12112_31_gram1296_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b8737563b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2637263b362b38751867683b873b2638163b362516265326132 box12112_31_gram1296_run0_eq (box12112_31_gram1296_run32_eq)

private def box12112_31_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1296_run32 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram1296_left : Option (Grid 12) := box12112_31_gram1296_leftRows.map Grid.ofRows
private theorem box12112_31_gram1296_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1296_run32 0 0 2 8 (-142471575078896) false = box12112_31_gram1296_left := by decide +kernel

private def box12112_31_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1296_run32 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram1296_right : Option (Grid 12) := box12112_31_gram1296_rightRows.map Grid.ofRows
private theorem box12112_31_gram1296_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1296_run32 0 0 2 8 (-142471575078896) true = box12112_31_gram1296_right := by decide +kernel

private def box12112_31_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1296_left.bind (run row12112Orientation.signs 7 0x32b681322130b387b873b263b362))).map Grid.toRows)
private def box12112_31_gram1297_run0 : Option (Grid 12) := box12112_31_gram1297_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1297_run0_eq : (box12112_31_gram1296_left.bind (run row12112Orientation.signs 7 0x32b681322130b387b873b263b362)) = box12112_31_gram1297_run0 := by decide +kernel

private theorem box12112_31_gram1297_run : box12112_31_gram1296_left.bind (run row12112Orientation.signs 7 0x32b681322130b387b873b263b362) = box12112_31_gram1297_run0 :=
  box12112_31_gram1297_run0_eq

private def box12112_31_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1297_run0 0 0 3 6 (127684130651910) false).map Grid.toRows)
private def box12112_31_gram1297_left : Option (Grid 12) := box12112_31_gram1297_leftRows.map Grid.ofRows
private theorem box12112_31_gram1297_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1297_run0 0 0 3 6 (127684130651910) false = box12112_31_gram1297_left := by decide +kernel

private def box12112_31_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1297_run0 0 0 3 6 (127684130651910) true).map Grid.toRows)
private def box12112_31_gram1297_right : Option (Grid 12) := box12112_31_gram1297_rightRows.map Grid.ofRows
private theorem box12112_31_gram1297_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1297_run0 0 0 3 6 (127684130651910) true = box12112_31_gram1297_right := by decide +kernel

private def box12112_31_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1297_left.bind (run row12112Orientation.signs 7 0x803232b6b3727285b26382312130))).map Grid.toRows)
private def box12112_31_gram1298_run0 : Option (Grid 12) := box12112_31_gram1298_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1298_run0_eq : (box12112_31_gram1297_left.bind (run row12112Orientation.signs 7 0x803232b6b3727285b26382312130)) = box12112_31_gram1298_run0 := by decide +kernel

private theorem box12112_31_gram1298_run : box12112_31_gram1297_left.bind (run row12112Orientation.signs 7 0x803232b6b3727285b26382312130) = box12112_31_gram1298_run0 :=
  box12112_31_gram1298_run0_eq

def box12112_31_gram1298 : Tree 12 := .close 7 0x803232b6b3727285b26382312130
private theorem box12112_31_gram1298_checked : box12112_31_gram1298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1297_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1298_run (by decide +kernel)

private def box12112_31_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1297_right.bind (run row12112Orientation.signs 4 0x32b6b283b873b362))).map Grid.toRows)
private def box12112_31_gram1299_run0 : Option (Grid 12) := box12112_31_gram1299_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1299_run0_eq : (box12112_31_gram1297_right.bind (run row12112Orientation.signs 4 0x32b6b283b873b362)) = box12112_31_gram1299_run0 := by decide +kernel

private theorem box12112_31_gram1299_run : box12112_31_gram1297_right.bind (run row12112Orientation.signs 4 0x32b6b283b873b362) = box12112_31_gram1299_run0 :=
  box12112_31_gram1299_run0_eq

def box12112_31_gram1299 : Tree 12 := .close 4 0x32b6b283b873b362
private theorem box12112_31_gram1299_checked : box12112_31_gram1299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1297_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1299_run (by decide +kernel)

def box12112_31_gram1297 : Tree 12 := .split 7 0x32b681322130b387b873b263b362 3 6 (127684130651910) box12112_31_gram1298 box12112_31_gram1299
private theorem box12112_31_gram1297_checked : box12112_31_gram1297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1296_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1297_run box12112_31_gram1297_left_eq box12112_31_gram1297_right_eq box12112_31_gram1298_checked box12112_31_gram1299_checked

private def box12112_31_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1296_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132432121304210a2b832b642a5a86572b3b8739273b263b372b362653240312130a6b853b8a2b893b632b6a8b5b583b8738673b263a653b372b3627632b532439153b8a3b793b632b6b58672b3b8738673b263b982b3729172b362763265327132a7b853b832b6b5869286a8b572b3b583b8738673b263b372b3627632b532653232b67285b263b362))).map Grid.toRows)
private def box12112_31_gram1300_run0 : Option (Grid 12) := box12112_31_gram1300_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1300_run0_eq : (box12112_31_gram1296_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132432121304210a2b832b642a5a86572b3b8739273b263b372b362653240312130a6b853b8a2b893b632b6a8b5b583b8738673b263a653b372b3627632b532439153b8a3b793b632b6b58672b3b8738673b263b982b3729172b362763265327132a7b853b832b6b5869286a8b572b3b583b8738673b263b372b3627632b532653232b67285b263b362)) = box12112_31_gram1300_run0 := by decide +kernel

private def box12112_31_gram1300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1300_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132432121304210a2b832b642a5a86572b3b8739273b263b372b362653240312130a6b853b8a2b893b632b6a8b5b583b8738673b263a653b372b3627632b532439153b8a3b793b632b6))).map Grid.toRows)
private def box12112_31_gram1300_run32 : Option (Grid 12) := box12112_31_gram1300_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1300_run32_eq : (box12112_31_gram1300_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132432121304210a2b832b642a5a86572b3b8739273b263b372b362653240312130a6b853b8a2b893b632b6a8b5b583b8738673b263a653b372b3627632b532439153b8a3b793b632b6)) = box12112_31_gram1300_run32 := by decide +kernel

private def box12112_31_gram1300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1300_run32.bind (run row12112Orientation.signs 13 0xb1a4a194b1729172a152b432b13271325132432121304210a2b8))).map Grid.toRows)
private def box12112_31_gram1300_run64 : Option (Grid 12) := box12112_31_gram1300_run64Rows.map Grid.ofRows
private theorem box12112_31_gram1300_run64_eq : (box12112_31_gram1300_run32.bind (run row12112Orientation.signs 13 0xb1a4a194b1729172a152b432b13271325132432121304210a2b8)) = box12112_31_gram1300_run64 := by decide +kernel

private theorem box12112_31_gram1300_run : box12112_31_gram1296_right.bind (run row12112Orientation.signs 77 0xb1a4a194b1729172a152b432b13271325132432121304210a2b832b642a5a86572b3b8739273b263b372b362653240312130a6b853b8a2b893b632b6a8b5b583b8738673b263a653b372b3627632b532439153b8a3b793b632b6b58672b3b8738673b263b982b3729172b362763265327132a7b853b832b6b5869286a8b572b3b583b8738673b263b372b3627632b532653232b67285b263b362) = box12112_31_gram1300_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0xb1a4a194b1729172a152b432b13271325132432121304210a2b832b642a5a86572b3b8739273b263b372b362653240312130a6b853b8a2b893b632b6a8b5b583b8738673b263a653b372b3627632b532439153b8a3b793b632b6b58672b3b8738673b263b982b3729172b362763265327132a7b853b832b6b5869286a8b572b3b583b8738673b263b372b3627632b532653232b67285b263b362 box12112_31_gram1300_run0_eq (run_from_eq row12112Orientation.signs 32 13 0xb1a4a194b1729172a152b432b13271325132432121304210a2b832b642a5a86572b3b8739273b263b372b362653240312130a6b853b8a2b893b632b6a8b5b583b8738673b263a653b372b3627632b532439153b8a3b793b632b6 box12112_31_gram1300_run32_eq (box12112_31_gram1300_run64_eq))

def box12112_31_gram1300 : Tree 12 := .close 77 0xb1a4a194b1729172a152b432b13271325132432121304210a2b832b642a5a86572b3b8739273b263b372b362653240312130a6b853b8a2b893b632b6a8b5b583b8738673b263a653b372b3627632b532439153b8a3b793b632b6b58672b3b8738673b263b982b3729172b362763265327132a7b853b832b6b5869286a8b572b3b583b8738673b263b372b3627632b532653232b67285b263b362
private theorem box12112_31_gram1300_checked : box12112_31_gram1300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1296_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1300_run (by decide +kernel)

def box12112_31_gram1296 : Tree 12 := .split 63 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b8737563b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b2637263b362b38751867683b873b2638163b362516265326132 2 8 (-142471575078896) box12112_31_gram1297 box12112_31_gram1300
private theorem box12112_31_gram1296_checked : box12112_31_gram1296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1295_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1296_run box12112_31_gram1296_left_eq box12112_31_gram1296_right_eq box12112_31_gram1297_checked box12112_31_gram1300_checked

private def box12112_31_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1295_right.bind (run row12112Orientation.signs 1 0x32b6))).map Grid.toRows)
private def box12112_31_gram1301_run0 : Option (Grid 12) := box12112_31_gram1301_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1301_run0_eq : (box12112_31_gram1295_right.bind (run row12112Orientation.signs 1 0x32b6)) = box12112_31_gram1301_run0 := by decide +kernel

private theorem box12112_31_gram1301_run : box12112_31_gram1295_right.bind (run row12112Orientation.signs 1 0x32b6) = box12112_31_gram1301_run0 :=
  box12112_31_gram1301_run0_eq

def box12112_31_gram1301 : Tree 12 := .close 1 0x32b6
private theorem box12112_31_gram1301_checked : box12112_31_gram1301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1295_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1301_run (by decide +kernel)

def box12112_31_gram1295 : Tree 12 := .split 22 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2632130 3 6 (139400520222986) box12112_31_gram1296 box12112_31_gram1301
private theorem box12112_31_gram1295_checked : box12112_31_gram1295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1293_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1295_run box12112_31_gram1295_left_eq box12112_31_gram1295_right_eq box12112_31_gram1296_checked box12112_31_gram1301_checked

def box12112_31_gram1293 : Tree 12 := .split 8 0xb263b387b873b387b873b362b2636582 2 3 (54048120824229) box12112_31_gram1294 box12112_31_gram1295
private theorem box12112_31_gram1293_checked : box12112_31_gram1293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1291_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1293_run box12112_31_gram1293_left_eq box12112_31_gram1293_right_eq box12112_31_gram1294_checked box12112_31_gram1295_checked

def box12112_31_gram1291 : Tree 12 := .split 2 0x86736130 2 8 (-164880669269077) box12112_31_gram1292 box12112_31_gram1293
private theorem box12112_31_gram1291_checked : box12112_31_gram1291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1290_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1291_run box12112_31_gram1291_left_eq box12112_31_gram1291_right_eq box12112_31_gram1292_checked box12112_31_gram1293_checked

private def box12112_31_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1290_right.bind (run row12112Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12112_31_gram1302_run0 : Option (Grid 12) := box12112_31_gram1302_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1302_run0_eq : (box12112_31_gram1290_right.bind (run row12112Orientation.signs 1 0x9063)) = box12112_31_gram1302_run0 := by decide +kernel

private theorem box12112_31_gram1302_run : box12112_31_gram1290_right.bind (run row12112Orientation.signs 1 0x9063) = box12112_31_gram1302_run0 :=
  box12112_31_gram1302_run0_eq

def box12112_31_gram1302 : Tree 12 := .close 1 0x9063
private theorem box12112_31_gram1302_checked : box12112_31_gram1302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1290_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1302_run (by decide +kernel)

def box12112_31_gram1290 : Tree 12 := .split 0 0x0 3 6 (162833299365137) box12112_31_gram1291 box12112_31_gram1302
private theorem box12112_31_gram1290_checked : box12112_31_gram1290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1289_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1290_run box12112_31_gram1290_left_eq box12112_31_gram1290_right_eq box12112_31_gram1291_checked box12112_31_gram1302_checked

private def box12112_31_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1289_right.bind (run row12112Orientation.signs 5 0x72836120321042532130))).map Grid.toRows)
private def box12112_31_gram1303_run0 : Option (Grid 12) := box12112_31_gram1303_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1303_run0_eq : (box12112_31_gram1289_right.bind (run row12112Orientation.signs 5 0x72836120321042532130)) = box12112_31_gram1303_run0 := by decide +kernel

private theorem box12112_31_gram1303_run : box12112_31_gram1289_right.bind (run row12112Orientation.signs 5 0x72836120321042532130) = box12112_31_gram1303_run0 :=
  box12112_31_gram1303_run0_eq

private def box12112_31_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1303_run0 0 0 3 6 (162257142102196) false).map Grid.toRows)
private def box12112_31_gram1303_left : Option (Grid 12) := box12112_31_gram1303_leftRows.map Grid.ofRows
private theorem box12112_31_gram1303_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1303_run0 0 0 3 6 (162257142102196) false = box12112_31_gram1303_left := by decide +kernel

private def box12112_31_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1303_run0 0 0 3 6 (162257142102196) true).map Grid.toRows)
private def box12112_31_gram1303_right : Option (Grid 12) := box12112_31_gram1303_rightRows.map Grid.ofRows
private theorem box12112_31_gram1303_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1303_run0 0 0 3 6 (162257142102196) true = box12112_31_gram1303_right := by decide +kernel

private theorem box12112_31_gram1304_run : box12112_31_gram1303_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1303_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1303_left

private def box12112_31_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1303_left 0 0 3 6 (139112441591515) false).map Grid.toRows)
private def box12112_31_gram1304_left : Option (Grid 12) := box12112_31_gram1304_leftRows.map Grid.ofRows
private theorem box12112_31_gram1304_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1303_left 0 0 3 6 (139112441591515) false = box12112_31_gram1304_left := by decide +kernel

private def box12112_31_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1303_left 0 0 3 6 (139112441591515) true).map Grid.toRows)
private def box12112_31_gram1304_right : Option (Grid 12) := box12112_31_gram1304_rightRows.map Grid.ofRows
private theorem box12112_31_gram1304_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1303_left 0 0 3 6 (139112441591515) true = box12112_31_gram1304_right := by decide +kernel

private def box12112_31_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1304_left.bind (run row12112Orientation.signs 7 0x91726582b12076838673b0636032))).map Grid.toRows)
private def box12112_31_gram1305_run0 : Option (Grid 12) := box12112_31_gram1305_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1305_run0_eq : (box12112_31_gram1304_left.bind (run row12112Orientation.signs 7 0x91726582b12076838673b0636032)) = box12112_31_gram1305_run0 := by decide +kernel

private theorem box12112_31_gram1305_run : box12112_31_gram1304_left.bind (run row12112Orientation.signs 7 0x91726582b12076838673b0636032) = box12112_31_gram1305_run0 :=
  box12112_31_gram1305_run0_eq

private def box12112_31_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1305_run0 0 0 2 3 (94284358141832) false).map Grid.toRows)
private def box12112_31_gram1305_left : Option (Grid 12) := box12112_31_gram1305_leftRows.map Grid.ofRows
private theorem box12112_31_gram1305_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1305_run0 0 0 2 3 (94284358141832) false = box12112_31_gram1305_left := by decide +kernel

private def box12112_31_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1305_run0 0 0 2 3 (94284358141832) true).map Grid.toRows)
private def box12112_31_gram1305_right : Option (Grid 12) := box12112_31_gram1305_rightRows.map Grid.ofRows
private theorem box12112_31_gram1305_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1305_run0 0 0 2 3 (94284358141832) true = box12112_31_gram1305_right := by decide +kernel

private def box12112_31_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1305_left.bind (run row12112Orientation.signs 8 0x42107283756391626532613292712130))).map Grid.toRows)
private def box12112_31_gram1306_run0 : Option (Grid 12) := box12112_31_gram1306_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1306_run0_eq : (box12112_31_gram1305_left.bind (run row12112Orientation.signs 8 0x42107283756391626532613292712130)) = box12112_31_gram1306_run0 := by decide +kernel

private theorem box12112_31_gram1306_run : box12112_31_gram1305_left.bind (run row12112Orientation.signs 8 0x42107283756391626532613292712130) = box12112_31_gram1306_run0 :=
  box12112_31_gram1306_run0_eq

private def box12112_31_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1306_run0 0 0 2 8 (-132884738952890) false).map Grid.toRows)
private def box12112_31_gram1306_left : Option (Grid 12) := box12112_31_gram1306_leftRows.map Grid.ofRows
private theorem box12112_31_gram1306_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1306_run0 0 0 2 8 (-132884738952890) false = box12112_31_gram1306_left := by decide +kernel

private def box12112_31_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1306_run0 0 0 2 8 (-132884738952890) true).map Grid.toRows)
private def box12112_31_gram1306_right : Option (Grid 12) := box12112_31_gram1306_rightRows.map Grid.ofRows
private theorem box12112_31_gram1306_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1306_run0 0 0 2 8 (-132884738952890) true = box12112_31_gram1306_right := by decide +kernel

private def box12112_31_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1306_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1307_run0 : Option (Grid 12) := box12112_31_gram1307_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1307_run0_eq : (box12112_31_gram1306_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1307_run0 := by decide +kernel

private theorem box12112_31_gram1307_run : box12112_31_gram1306_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1307_run0 :=
  box12112_31_gram1307_run0_eq

def box12112_31_gram1307 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1307_checked : box12112_31_gram1307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1306_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1307_run (by decide +kernel)

private def box12112_31_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1306_right.bind (run row12112Orientation.signs 30 0xb263b372b3624321b263b372b362b263b3724210b263b372b36240314321b2636582b37243918673b263b372b36293627632927172857183b2638132))).map Grid.toRows)
private def box12112_31_gram1308_run0 : Option (Grid 12) := box12112_31_gram1308_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1308_run0_eq : (box12112_31_gram1306_right.bind (run row12112Orientation.signs 30 0xb263b372b3624321b263b372b362b263b3724210b263b372b36240314321b2636582b37243918673b263b372b36293627632927172857183b2638132)) = box12112_31_gram1308_run0 := by decide +kernel

private theorem box12112_31_gram1308_run : box12112_31_gram1306_right.bind (run row12112Orientation.signs 30 0xb263b372b3624321b263b372b362b263b3724210b263b372b36240314321b2636582b37243918673b263b372b36293627632927172857183b2638132) = box12112_31_gram1308_run0 :=
  box12112_31_gram1308_run0_eq

private def box12112_31_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1308_run0 0 0 3 6 (127540091336175) false).map Grid.toRows)
private def box12112_31_gram1308_left : Option (Grid 12) := box12112_31_gram1308_leftRows.map Grid.ofRows
private theorem box12112_31_gram1308_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1308_run0 0 0 3 6 (127540091336175) false = box12112_31_gram1308_left := by decide +kernel

private def box12112_31_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1308_run0 0 0 3 6 (127540091336175) true).map Grid.toRows)
private def box12112_31_gram1308_right : Option (Grid 12) := box12112_31_gram1308_rightRows.map Grid.ofRows
private theorem box12112_31_gram1308_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1308_run0 0 0 3 6 (127540091336175) true = box12112_31_gram1308_right := by decide +kernel

private def box12112_31_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1308_left.bind (run row12112Orientation.signs 32 0xb1a4b172a142a2b142b1b4214296b1a4b263b372b172b362a142a2b142b1b42164304230b194b2634253b982b372b172b3624031b421432142305386b873b26342536582b372b172b362b432b132403143214230b98653869286a1948673b263b372b3629162763261326032403143214230))).map Grid.toRows)
private def box12112_31_gram1309_run0 : Option (Grid 12) := box12112_31_gram1309_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1309_run0_eq : (box12112_31_gram1308_left.bind (run row12112Orientation.signs 32 0xb1a4b172a142a2b142b1b4214296b1a4b263b372b172b362a142a2b142b1b42164304230b194b2634253b982b372b172b3624031b421432142305386b873b26342536582b372b172b362b432b132403143214230b98653869286a1948673b263b372b3629162763261326032403143214230)) = box12112_31_gram1309_run0 := by decide +kernel

private def box12112_31_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1309_run0.bind (run row12112Orientation.signs 25 0xb1a4b172a142a2b142b1b4214296b1a4b263b372b172b362a142a2b142b1b42164304230b194b2634253b982b372b172b362))).map Grid.toRows)
private def box12112_31_gram1309_run32 : Option (Grid 12) := box12112_31_gram1309_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1309_run32_eq : (box12112_31_gram1309_run0.bind (run row12112Orientation.signs 25 0xb1a4b172a142a2b142b1b4214296b1a4b263b372b172b362a142a2b142b1b42164304230b194b2634253b982b372b172b362)) = box12112_31_gram1309_run32 := by decide +kernel

private theorem box12112_31_gram1309_run : box12112_31_gram1308_left.bind (run row12112Orientation.signs 57 0xb1a4b172a142a2b142b1b4214296b1a4b263b372b172b362a142a2b142b1b42164304230b194b2634253b982b372b172b3624031b421432142305386b873b26342536582b372b172b362b432b132403143214230b98653869286a1948673b263b372b3629162763261326032403143214230) = box12112_31_gram1309_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb1a4b172a142a2b142b1b4214296b1a4b263b372b172b362a142a2b142b1b42164304230b194b2634253b982b372b172b3624031b421432142305386b873b26342536582b372b172b362b432b132403143214230b98653869286a1948673b263b372b3629162763261326032403143214230 box12112_31_gram1309_run0_eq (box12112_31_gram1309_run32_eq)

def box12112_31_gram1309 : Tree 12 := .close 57 0xb1a4b172a142a2b142b1b4214296b1a4b263b372b172b362a142a2b142b1b42164304230b194b2634253b982b372b172b3624031b421432142305386b873b26342536582b372b172b362b432b132403143214230b98653869286a1948673b263b372b3629162763261326032403143214230
private theorem box12112_31_gram1309_checked : box12112_31_gram1309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1308_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1309_run (by decide +kernel)

private def box12112_31_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1308_right.bind (run row12112Orientation.signs 32 0xb194917474b2b982b172b42174214230b98692867483b873b263726384534253b372b172b362b1325386768371838673b26381636582b372b362916286327632b4326132403143214230))).map Grid.toRows)
private def box12112_31_gram1310_run0 : Option (Grid 12) := box12112_31_gram1310_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1310_run0_eq : (box12112_31_gram1308_right.bind (run row12112Orientation.signs 32 0xb194917474b2b982b172b42174214230b98692867483b873b263726384534253b372b172b362b1325386768371838673b26381636582b372b362916286327632b4326132403143214230)) = box12112_31_gram1310_run0 := by decide +kernel

private def box12112_31_gram1310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1310_run0.bind (run row12112Orientation.signs 5 0xb194917474b2b982b172))).map Grid.toRows)
private def box12112_31_gram1310_run32 : Option (Grid 12) := box12112_31_gram1310_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1310_run32_eq : (box12112_31_gram1310_run0.bind (run row12112Orientation.signs 5 0xb194917474b2b982b172)) = box12112_31_gram1310_run32 := by decide +kernel

private theorem box12112_31_gram1310_run : box12112_31_gram1308_right.bind (run row12112Orientation.signs 37 0xb194917474b2b982b172b42174214230b98692867483b873b263726384534253b372b172b362b1325386768371838673b26381636582b372b362916286327632b4326132403143214230) = box12112_31_gram1310_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb194917474b2b982b172b42174214230b98692867483b873b263726384534253b372b172b362b1325386768371838673b26381636582b372b362916286327632b4326132403143214230 box12112_31_gram1310_run0_eq (box12112_31_gram1310_run32_eq)

def box12112_31_gram1310 : Tree 12 := .close 37 0xb194917474b2b982b172b42174214230b98692867483b873b263726384534253b372b172b362b1325386768371838673b26381636582b372b362916286327632b4326132403143214230
private theorem box12112_31_gram1310_checked : box12112_31_gram1310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1308_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1310_run (by decide +kernel)

def box12112_31_gram1308 : Tree 12 := .split 30 0xb263b372b3624321b263b372b362b263b3724210b263b372b36240314321b2636582b37243918673b263b372b36293627632927172857183b2638132 3 6 (127540091336175) box12112_31_gram1309 box12112_31_gram1310
private theorem box12112_31_gram1308_checked : box12112_31_gram1308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1306_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1308_run box12112_31_gram1308_left_eq box12112_31_gram1308_right_eq box12112_31_gram1309_checked box12112_31_gram1310_checked

def box12112_31_gram1306 : Tree 12 := .split 8 0x42107283756391626532613292712130 2 8 (-132884738952890) box12112_31_gram1307 box12112_31_gram1308
private theorem box12112_31_gram1306_checked : box12112_31_gram1306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1305_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1306_run box12112_31_gram1306_left_eq box12112_31_gram1306_right_eq box12112_31_gram1307_checked box12112_31_gram1308_checked

private def box12112_31_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1305_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram1311_run0 : Option (Grid 12) := box12112_31_gram1311_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1311_run0_eq : (box12112_31_gram1305_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram1311_run0 := by decide +kernel

private theorem box12112_31_gram1311_run : box12112_31_gram1305_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram1311_run0 :=
  box12112_31_gram1311_run0_eq

def box12112_31_gram1311 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram1311_checked : box12112_31_gram1311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1305_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1311_run (by decide +kernel)

def box12112_31_gram1305 : Tree 12 := .split 7 0x91726582b12076838673b0636032 2 3 (94284358141832) box12112_31_gram1306 box12112_31_gram1311
private theorem box12112_31_gram1305_checked : box12112_31_gram1305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1304_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1305_run box12112_31_gram1305_left_eq box12112_31_gram1305_right_eq box12112_31_gram1306_checked box12112_31_gram1311_checked

private def box12112_31_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1304_right.bind (run row12112Orientation.signs 3 0x628386526583))).map Grid.toRows)
private def box12112_31_gram1312_run0 : Option (Grid 12) := box12112_31_gram1312_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1312_run0_eq : (box12112_31_gram1304_right.bind (run row12112Orientation.signs 3 0x628386526583)) = box12112_31_gram1312_run0 := by decide +kernel

private theorem box12112_31_gram1312_run : box12112_31_gram1304_right.bind (run row12112Orientation.signs 3 0x628386526583) = box12112_31_gram1312_run0 :=
  box12112_31_gram1312_run0_eq

def box12112_31_gram1312 : Tree 12 := .close 3 0x628386526583
private theorem box12112_31_gram1312_checked : box12112_31_gram1312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1304_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1312_run (by decide +kernel)

def box12112_31_gram1304 : Tree 12 := .split 0 0x0 3 6 (139112441591515) box12112_31_gram1305 box12112_31_gram1312
private theorem box12112_31_gram1304_checked : box12112_31_gram1304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1303_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1304_run box12112_31_gram1304_left_eq box12112_31_gram1304_right_eq box12112_31_gram1305_checked box12112_31_gram1312_checked

private def box12112_31_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1303_right.bind (run row12112Orientation.signs 1 0x9063))).map Grid.toRows)
private def box12112_31_gram1313_run0 : Option (Grid 12) := box12112_31_gram1313_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1313_run0_eq : (box12112_31_gram1303_right.bind (run row12112Orientation.signs 1 0x9063)) = box12112_31_gram1313_run0 := by decide +kernel

private theorem box12112_31_gram1313_run : box12112_31_gram1303_right.bind (run row12112Orientation.signs 1 0x9063) = box12112_31_gram1313_run0 :=
  box12112_31_gram1313_run0_eq

def box12112_31_gram1313 : Tree 12 := .close 1 0x9063
private theorem box12112_31_gram1313_checked : box12112_31_gram1313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1303_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1313_run (by decide +kernel)

def box12112_31_gram1303 : Tree 12 := .split 5 0x72836120321042532130 3 6 (162257142102196) box12112_31_gram1304 box12112_31_gram1313
private theorem box12112_31_gram1303_checked : box12112_31_gram1303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1289_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1303_run box12112_31_gram1303_left_eq box12112_31_gram1303_right_eq box12112_31_gram1304_checked box12112_31_gram1313_checked

def box12112_31_gram1289 : Tree 12 := .split 0 0x0 2 3 (77670137520468) box12112_31_gram1290 box12112_31_gram1303
theorem box12112_31_gram1289_checked : box12112_31_gram1289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1288_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1289_run box12112_31_gram1289_left_eq box12112_31_gram1289_right_eq box12112_31_gram1290_checked box12112_31_gram1303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
