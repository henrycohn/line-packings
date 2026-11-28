module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram327_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_15_gram328_run0 : Option (Grid 12) := box12112_15_gram328_run0Rows.map Grid.ofRows
private theorem box12112_15_gram328_run0_eq : (box12112_15_gram327_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_15_gram328_run0 := by decide +kernel

private theorem box12112_15_gram328_run : box12112_15_gram327_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_15_gram328_run0 :=
  box12112_15_gram328_run0_eq

private def box12112_15_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram328_run0 0 0 3 6 (-8386604537509) false).map Grid.toRows)
private def box12112_15_gram328_left : Option (Grid 12) := box12112_15_gram328_leftRows.map Grid.ofRows
private theorem box12112_15_gram328_left_eq : splitChild? row12112Orientation.signs box12112_15_gram328_run0 0 0 3 6 (-8386604537509) false = box12112_15_gram328_left := by decide +kernel

private def box12112_15_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram328_run0 0 0 3 6 (-8386604537509) true).map Grid.toRows)
private def box12112_15_gram328_right : Option (Grid 12) := box12112_15_gram328_rightRows.map Grid.ofRows
private theorem box12112_15_gram328_right_eq : splitChild? row12112Orientation.signs box12112_15_gram328_run0 0 0 3 6 (-8386604537509) true = box12112_15_gram328_right := by decide +kernel

private def box12112_15_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram328_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132))).map Grid.toRows)
private def box12112_15_gram329_run0 : Option (Grid 12) := box12112_15_gram329_run0Rows.map Grid.ofRows
private theorem box12112_15_gram329_run0_eq : (box12112_15_gram328_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132)) = box12112_15_gram329_run0 := by decide +kernel

private theorem box12112_15_gram329_run : box12112_15_gram328_left.bind (run row12112Orientation.signs 7 0x5183813276837263816386326132) = box12112_15_gram329_run0 :=
  box12112_15_gram329_run0_eq

private def box12112_15_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram329_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram329_left : Option (Grid 12) := box12112_15_gram329_leftRows.map Grid.ofRows
private theorem box12112_15_gram329_left_eq : splitChild? row12112Orientation.signs box12112_15_gram329_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram329_left := by decide +kernel

private def box12112_15_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram329_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram329_right : Option (Grid 12) := box12112_15_gram329_rightRows.map Grid.ofRows
private theorem box12112_15_gram329_right_eq : splitChild? row12112Orientation.signs box12112_15_gram329_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram329_right := by decide +kernel

private def box12112_15_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram329_left.bind (run row12112Orientation.signs 32 0xb1a5a1949182a152b532b132813251322130a2b832b8b38753869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283))).map Grid.toRows)
private def box12112_15_gram330_run0 : Option (Grid 12) := box12112_15_gram330_run0Rows.map Grid.ofRows
private theorem box12112_15_gram330_run0_eq : (box12112_15_gram329_left.bind (run row12112Orientation.signs 32 0xb1a5a1949182a152b532b132813251322130a2b832b8b38753869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283)) = box12112_15_gram330_run0 := by decide +kernel

private def box12112_15_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram330_run0.bind (run row12112Orientation.signs 17 0xb1a5a1949182a152b532b132813251322130a2b832b8b38753869286a8b586b382b3))).map Grid.toRows)
private def box12112_15_gram330_run32 : Option (Grid 12) := box12112_15_gram330_run32Rows.map Grid.ofRows
private theorem box12112_15_gram330_run32_eq : (box12112_15_gram330_run0.bind (run row12112Orientation.signs 17 0xb1a5a1949182a152b532b132813251322130a2b832b8b38753869286a8b586b382b3)) = box12112_15_gram330_run32 := by decide +kernel

private theorem box12112_15_gram330_run : box12112_15_gram329_left.bind (run row12112Orientation.signs 49 0xb1a5a1949182a152b532b132813251322130a2b832b8b38753869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283) = box12112_15_gram330_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb1a5a1949182a152b532b132813251322130a2b832b8b38753869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283 box12112_15_gram330_run0_eq (box12112_15_gram330_run32_eq)

def box12112_15_gram330 : Tree 12 := .close 49 0xb1a5a1949182a152b532b132813251322130a2b832b8b38753869286a8b586b382b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283
private theorem box12112_15_gram330_checked : box12112_15_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram330_run (by decide +kernel)

private def box12112_15_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram329_right.bind (run row12112Orientation.signs 10 0x32b7b376b27676837283863263b7328676838632))).map Grid.toRows)
private def box12112_15_gram331_run0 : Option (Grid 12) := box12112_15_gram331_run0Rows.map Grid.ofRows
private theorem box12112_15_gram331_run0_eq : (box12112_15_gram329_right.bind (run row12112Orientation.signs 10 0x32b7b376b27676837283863263b7328676838632)) = box12112_15_gram331_run0 := by decide +kernel

private theorem box12112_15_gram331_run : box12112_15_gram329_right.bind (run row12112Orientation.signs 10 0x32b7b376b27676837283863263b7328676838632) = box12112_15_gram331_run0 :=
  box12112_15_gram331_run0_eq

def box12112_15_gram331 : Tree 12 := .close 10 0x32b7b376b27676837283863263b7328676838632
private theorem box12112_15_gram331_checked : box12112_15_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram329_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram331_run (by decide +kernel)

def box12112_15_gram329 : Tree 12 := .split 7 0x5183813276837263816386326132 2 8 (-91084123580941) box12112_15_gram330 box12112_15_gram331
private theorem box12112_15_gram329_checked : box12112_15_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram328_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram329_run box12112_15_gram329_left_eq box12112_15_gram329_right_eq box12112_15_gram330_checked box12112_15_gram331_checked

private def box12112_15_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram328_right.bind (run row12112Orientation.signs 32 0xa0525032a2312130a3b8a2b832b8a1b8b387a187a8b5a3b5b1a5b283b873b563b2635163a182b8326532b132813251326130a7b8a2b8b3875386a8b5a26582b3b873b563b26351636082b83265322130a3b7b38753863286b873b863b26380635063608286326532b38753863286b873b173b86380636082b376768382638163863251628652653261326032))).map Grid.toRows)
private def box12112_15_gram332_run0 : Option (Grid 12) := box12112_15_gram332_run0Rows.map Grid.ofRows
private theorem box12112_15_gram332_run0_eq : (box12112_15_gram328_right.bind (run row12112Orientation.signs 32 0xa0525032a2312130a3b8a2b832b8a1b8b387a187a8b5a3b5b1a5b283b873b563b2635163a182b8326532b132813251326130a7b8a2b8b3875386a8b5a26582b3b873b563b26351636082b83265322130a3b7b38753863286b873b863b26380635063608286326532b38753863286b873b173b86380636082b376768382638163863251628652653261326032)) = box12112_15_gram332_run0 := by decide +kernel

private def box12112_15_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram332_run0.bind (run row12112Orientation.signs 32 0xa0525032a2312130a3b8a2b832b8a1b8b387a187a8b5a3b5b1a5b283b873b563b2635163a182b8326532b132813251326130a7b8a2b8b3875386a8b5a26582b3b873b563b26351636082b832))).map Grid.toRows)
private def box12112_15_gram332_run32 : Option (Grid 12) := box12112_15_gram332_run32Rows.map Grid.ofRows
private theorem box12112_15_gram332_run32_eq : (box12112_15_gram332_run0.bind (run row12112Orientation.signs 32 0xa0525032a2312130a3b8a2b832b8a1b8b387a187a8b5a3b5b1a5b283b873b563b2635163a182b8326532b132813251326130a7b8a2b8b3875386a8b5a26582b3b873b563b26351636082b832)) = box12112_15_gram332_run32 := by decide +kernel

private def box12112_15_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram332_run32.bind (run row12112Orientation.signs 6 0xa0525032a2312130a3b8a2b8))).map Grid.toRows)
private def box12112_15_gram332_run64 : Option (Grid 12) := box12112_15_gram332_run64Rows.map Grid.ofRows
private theorem box12112_15_gram332_run64_eq : (box12112_15_gram332_run32.bind (run row12112Orientation.signs 6 0xa0525032a2312130a3b8a2b8)) = box12112_15_gram332_run64 := by decide +kernel

private theorem box12112_15_gram332_run : box12112_15_gram328_right.bind (run row12112Orientation.signs 70 0xa0525032a2312130a3b8a2b832b8a1b8b387a187a8b5a3b5b1a5b283b873b563b2635163a182b8326532b132813251326130a7b8a2b8b3875386a8b5a26582b3b873b563b26351636082b83265322130a3b7b38753863286b873b863b26380635063608286326532b38753863286b873b173b86380636082b376768382638163863251628652653261326032) = box12112_15_gram332_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0xa0525032a2312130a3b8a2b832b8a1b8b387a187a8b5a3b5b1a5b283b873b563b2635163a182b8326532b132813251326130a7b8a2b8b3875386a8b5a26582b3b873b563b26351636082b83265322130a3b7b38753863286b873b863b26380635063608286326532b38753863286b873b173b86380636082b376768382638163863251628652653261326032 box12112_15_gram332_run0_eq (run_from_eq row12112Orientation.signs 32 6 0xa0525032a2312130a3b8a2b832b8a1b8b387a187a8b5a3b5b1a5b283b873b563b2635163a182b8326532b132813251326130a7b8a2b8b3875386a8b5a26582b3b873b563b26351636082b832 box12112_15_gram332_run32_eq (box12112_15_gram332_run64_eq))

def box12112_15_gram332 : Tree 12 := .close 70 0xa0525032a2312130a3b8a2b832b8a1b8b387a187a8b5a3b5b1a5b283b873b563b2635163a182b8326532b132813251326130a7b8a2b8b3875386a8b5a26582b3b873b563b26351636082b83265322130a3b7b38753863286b873b863b26380635063608286326532b38753863286b873b173b86380636082b376768382638163863251628652653261326032
private theorem box12112_15_gram332_checked : box12112_15_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram332_run (by decide +kernel)

def box12112_15_gram328 : Tree 12 := .split 3 0x865265322130 3 6 (-8386604537509) box12112_15_gram329 box12112_15_gram332
theorem box12112_15_gram328_checked : box12112_15_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram328_run box12112_15_gram328_left_eq box12112_15_gram328_right_eq box12112_15_gram329_checked box12112_15_gram332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
