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
private theorem box12112_25_gram263_run : box12112_25_gram223_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram223_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram223_right

private def box12112_25_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram223_right 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram263_left : Option (Grid 12) := box12112_25_gram263_leftRows.map Grid.ofRows
private theorem box12112_25_gram263_left_eq : splitChild? row12112Orientation.signs box12112_25_gram223_right 0 0 2 3 (39795909543796) false = box12112_25_gram263_left := by decide +kernel

private def box12112_25_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram223_right 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram263_right : Option (Grid 12) := box12112_25_gram263_rightRows.map Grid.ofRows
private theorem box12112_25_gram263_right_eq : splitChild? row12112Orientation.signs box12112_25_gram223_right 0 0 2 3 (39795909543796) true = box12112_25_gram263_right := by decide +kernel

private def box12112_25_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram263_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b276b1657683816386327283865265322130))).map Grid.toRows)
private def box12112_25_gram264_run0 : Option (Grid 12) := box12112_25_gram264_run0Rows.map Grid.ofRows
private theorem box12112_25_gram264_run0_eq : (box12112_25_gram263_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b276b1657683816386327283865265322130)) = box12112_25_gram264_run0 := by decide +kernel

private theorem box12112_25_gram264_run : box12112_25_gram263_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b276b1657683816386327283865265322130) = box12112_25_gram264_run0 :=
  box12112_25_gram264_run0_eq

private def box12112_25_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram264_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram264_left : Option (Grid 12) := box12112_25_gram264_leftRows.map Grid.ofRows
private theorem box12112_25_gram264_left_eq : splitChild? row12112Orientation.signs box12112_25_gram264_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram264_left := by decide +kernel

private def box12112_25_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram264_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram264_right : Option (Grid 12) := box12112_25_gram264_rightRows.map Grid.ofRows
private theorem box12112_25_gram264_right_eq : splitChild? row12112Orientation.signs box12112_25_gram264_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram264_right := by decide +kernel

private def box12112_25_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram264_left.bind (run row12112Orientation.signs 10 0xa8b576b3b873b563b372b83265325386b263b372))).map Grid.toRows)
private def box12112_25_gram265_run0 : Option (Grid 12) := box12112_25_gram265_run0Rows.map Grid.ofRows
private theorem box12112_25_gram265_run0_eq : (box12112_25_gram264_left.bind (run row12112Orientation.signs 10 0xa8b576b3b873b563b372b83265325386b263b372)) = box12112_25_gram265_run0 := by decide +kernel

private theorem box12112_25_gram265_run : box12112_25_gram264_left.bind (run row12112Orientation.signs 10 0xa8b576b3b873b563b372b83265325386b263b372) = box12112_25_gram265_run0 :=
  box12112_25_gram265_run0_eq

private def box12112_25_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram265_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram265_left : Option (Grid 12) := box12112_25_gram265_leftRows.map Grid.ofRows
private theorem box12112_25_gram265_left_eq : splitChild? row12112Orientation.signs box12112_25_gram265_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram265_left := by decide +kernel

private def box12112_25_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram265_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram265_right : Option (Grid 12) := box12112_25_gram265_rightRows.map Grid.ofRows
private theorem box12112_25_gram265_right_eq : splitChild? row12112Orientation.signs box12112_25_gram265_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram265_right := by decide +kernel

private def box12112_25_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram265_left.bind (run row12112Orientation.signs 9 0xa253a3b5b532b372b263b372a38572835382))).map Grid.toRows)
private def box12112_25_gram266_run0 : Option (Grid 12) := box12112_25_gram266_run0Rows.map Grid.ofRows
private theorem box12112_25_gram266_run0_eq : (box12112_25_gram265_left.bind (run row12112Orientation.signs 9 0xa253a3b5b532b372b263b372a38572835382)) = box12112_25_gram266_run0 := by decide +kernel

private theorem box12112_25_gram266_run : box12112_25_gram265_left.bind (run row12112Orientation.signs 9 0xa253a3b5b532b372b263b372a38572835382) = box12112_25_gram266_run0 :=
  box12112_25_gram266_run0_eq

private def box12112_25_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram266_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram266_left : Option (Grid 12) := box12112_25_gram266_leftRows.map Grid.ofRows
private theorem box12112_25_gram266_left_eq : splitChild? row12112Orientation.signs box12112_25_gram266_run0 0 0 2 3 (33465446947437) false = box12112_25_gram266_left := by decide +kernel

private def box12112_25_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram266_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram266_right : Option (Grid 12) := box12112_25_gram266_rightRows.map Grid.ofRows
private theorem box12112_25_gram266_right_eq : splitChild? row12112Orientation.signs box12112_25_gram266_run0 0 0 2 3 (33465446947437) true = box12112_25_gram266_right := by decide +kernel

private def box12112_25_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram266_left.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5a152b832b132813251322130))).map Grid.toRows)
private def box12112_25_gram267_run0 : Option (Grid 12) := box12112_25_gram267_run0Rows.map Grid.ofRows
private theorem box12112_25_gram267_run0_eq : (box12112_25_gram266_left.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5a152b832b132813251322130)) = box12112_25_gram267_run0 := by decide +kernel

private theorem box12112_25_gram267_run : box12112_25_gram266_left.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5a152b832b132813251322130) = box12112_25_gram267_run0 :=
  box12112_25_gram267_run0_eq

def box12112_25_gram267 : Tree 12 := .close 9 0x51baa1b8a8b5a152b832b132813251322130
private theorem box12112_25_gram267_checked : box12112_25_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram266_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram267_run (by decide +kernel)

private def box12112_25_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram266_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_25_gram268_run0 : Option (Grid 12) := box12112_25_gram268_run0Rows.map Grid.ofRows
private theorem box12112_25_gram268_run0_eq : (box12112_25_gram266_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_25_gram268_run0 := by decide +kernel

private theorem box12112_25_gram268_run : box12112_25_gram266_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_25_gram268_run0 :=
  box12112_25_gram268_run0_eq

def box12112_25_gram268 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_25_gram268_checked : box12112_25_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram268_run (by decide +kernel)

def box12112_25_gram266 : Tree 12 := .split 9 0xa253a3b5b532b372b263b372a38572835382 2 3 (33465446947437) box12112_25_gram267 box12112_25_gram268
private theorem box12112_25_gram266_checked : box12112_25_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram266_run box12112_25_gram266_left_eq box12112_25_gram266_right_eq box12112_25_gram267_checked box12112_25_gram268_checked

private def box12112_25_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram265_right.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b56375326532b1325132b387538672838673b2635163b83286328132))).map Grid.toRows)
private def box12112_25_gram269_run0 : Option (Grid 12) := box12112_25_gram269_run0Rows.map Grid.ofRows
private theorem box12112_25_gram269_run0_eq : (box12112_25_gram265_right.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b56375326532b1325132b387538672838673b2635163b83286328132)) = box12112_25_gram269_run0 := by decide +kernel

private theorem box12112_25_gram269_run : box12112_25_gram265_right.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b56375326532b1325132b387538672838673b2635163b83286328132) = box12112_25_gram269_run0 :=
  box12112_25_gram269_run0_eq

def box12112_25_gram269 : Tree 12 := .close 20 0x51baa1b8a187a8b5a7b5b873b56375326532b1325132b387538672838673b2635163b83286328132
private theorem box12112_25_gram269_checked : box12112_25_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram265_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram269_run (by decide +kernel)

def box12112_25_gram265 : Tree 12 := .split 10 0xa8b576b3b873b563b372b83265325386b263b372 2 8 (-129203739988457) box12112_25_gram266 box12112_25_gram269
private theorem box12112_25_gram265_checked : box12112_25_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram265_run box12112_25_gram265_left_eq box12112_25_gram265_right_eq box12112_25_gram266_checked box12112_25_gram269_checked

private def box12112_25_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram264_right.bind (run row12112Orientation.signs 32 0xa265a6b3b26372638163b3726532a2b85386a8b5a3b576b3b8738673b563b2637263b372b8326532538676b3b263b372653253868673b263726376b3b3726532a3b65386b263b37286326132))).map Grid.toRows)
private def box12112_25_gram270_run0 : Option (Grid 12) := box12112_25_gram270_run0Rows.map Grid.ofRows
private theorem box12112_25_gram270_run0_eq : (box12112_25_gram264_right.bind (run row12112Orientation.signs 32 0xa265a6b3b26372638163b3726532a2b85386a8b5a3b576b3b8738673b563b2637263b372b8326532538676b3b263b372653253868673b263726376b3b3726532a3b65386b263b37286326132)) = box12112_25_gram270_run0 := by decide +kernel

private def box12112_25_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram270_run0.bind (run row12112Orientation.signs 6 0xa265a6b3b26372638163b372))).map Grid.toRows)
private def box12112_25_gram270_run32 : Option (Grid 12) := box12112_25_gram270_run32Rows.map Grid.ofRows
private theorem box12112_25_gram270_run32_eq : (box12112_25_gram270_run0.bind (run row12112Orientation.signs 6 0xa265a6b3b26372638163b372)) = box12112_25_gram270_run32 := by decide +kernel

private theorem box12112_25_gram270_run : box12112_25_gram264_right.bind (run row12112Orientation.signs 38 0xa265a6b3b26372638163b3726532a2b85386a8b5a3b576b3b8738673b563b2637263b372b8326532538676b3b263b372653253868673b263726376b3b3726532a3b65386b263b37286326132) = box12112_25_gram270_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa265a6b3b26372638163b3726532a2b85386a8b5a3b576b3b8738673b563b2637263b372b8326532538676b3b263b372653253868673b263726376b3b3726532a3b65386b263b37286326132 box12112_25_gram270_run0_eq (box12112_25_gram270_run32_eq)

private def box12112_25_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram270_run32 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram270_left : Option (Grid 12) := box12112_25_gram270_leftRows.map Grid.ofRows
private theorem box12112_25_gram270_left_eq : splitChild? row12112Orientation.signs box12112_25_gram270_run32 0 0 2 8 (-129203739988457) false = box12112_25_gram270_left := by decide +kernel

private def box12112_25_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram270_run32 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram270_right : Option (Grid 12) := box12112_25_gram270_rightRows.map Grid.ofRows
private theorem box12112_25_gram270_right_eq : splitChild? row12112Orientation.signs box12112_25_gram270_run32 0 0 2 8 (-129203739988457) true = box12112_25_gram270_right := by decide +kernel

private def box12112_25_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram270_left.bind (run row12112Orientation.signs 13 0x51baa1b8b1a5b873b56381635163a182b3728632b13281325132))).map Grid.toRows)
private def box12112_25_gram271_run0 : Option (Grid 12) := box12112_25_gram271_run0Rows.map Grid.ofRows
private theorem box12112_25_gram271_run0_eq : (box12112_25_gram270_left.bind (run row12112Orientation.signs 13 0x51baa1b8b1a5b873b56381635163a182b3728632b13281325132)) = box12112_25_gram271_run0 := by decide +kernel

private theorem box12112_25_gram271_run : box12112_25_gram270_left.bind (run row12112Orientation.signs 13 0x51baa1b8b1a5b873b56381635163a182b3728632b13281325132) = box12112_25_gram271_run0 :=
  box12112_25_gram271_run0_eq

def box12112_25_gram271 : Tree 12 := .close 13 0x51baa1b8b1a5b873b56381635163a182b3728632b13281325132
private theorem box12112_25_gram271_checked : box12112_25_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram271_run (by decide +kernel)

private def box12112_25_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram270_right.bind (run row12112Orientation.signs 6 0x51baa1b8a182b13281325132))).map Grid.toRows)
private def box12112_25_gram272_run0 : Option (Grid 12) := box12112_25_gram272_run0Rows.map Grid.ofRows
private theorem box12112_25_gram272_run0_eq : (box12112_25_gram270_right.bind (run row12112Orientation.signs 6 0x51baa1b8a182b13281325132)) = box12112_25_gram272_run0 := by decide +kernel

private theorem box12112_25_gram272_run : box12112_25_gram270_right.bind (run row12112Orientation.signs 6 0x51baa1b8a182b13281325132) = box12112_25_gram272_run0 :=
  box12112_25_gram272_run0_eq

def box12112_25_gram272 : Tree 12 := .close 6 0x51baa1b8a182b13281325132
private theorem box12112_25_gram272_checked : box12112_25_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram272_run (by decide +kernel)

def box12112_25_gram270 : Tree 12 := .split 38 0xa265a6b3b26372638163b3726532a2b85386a8b5a3b576b3b8738673b563b2637263b372b8326532538676b3b263b372653253868673b263726376b3b3726532a3b65386b263b37286326132 2 8 (-129203739988457) box12112_25_gram271 box12112_25_gram272
private theorem box12112_25_gram270_checked : box12112_25_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram270_run box12112_25_gram270_left_eq box12112_25_gram270_right_eq box12112_25_gram271_checked box12112_25_gram272_checked

def box12112_25_gram264 : Tree 12 := .split 13 0xb263b372b263b372b276b1657683816386327283865265322130 3 6 (-15735491598025) box12112_25_gram265 box12112_25_gram270
private theorem box12112_25_gram264_checked : box12112_25_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram264_run box12112_25_gram264_left_eq box12112_25_gram264_right_eq box12112_25_gram265_checked box12112_25_gram270_checked

private def box12112_25_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram263_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_25_gram273_run0 : Option (Grid 12) := box12112_25_gram273_run0Rows.map Grid.ofRows
private theorem box12112_25_gram273_run0_eq : (box12112_25_gram263_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_25_gram273_run0 := by decide +kernel

private theorem box12112_25_gram273_run : box12112_25_gram263_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_25_gram273_run0 :=
  box12112_25_gram273_run0_eq

private def box12112_25_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram273_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram273_left : Option (Grid 12) := box12112_25_gram273_leftRows.map Grid.ofRows
private theorem box12112_25_gram273_left_eq : splitChild? row12112Orientation.signs box12112_25_gram273_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram273_left := by decide +kernel

private def box12112_25_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram273_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram273_right : Option (Grid 12) := box12112_25_gram273_rightRows.map Grid.ofRows
private theorem box12112_25_gram273_right_eq : splitChild? row12112Orientation.signs box12112_25_gram273_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram273_right := by decide +kernel

private def box12112_25_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram273_left.bind (run row12112Orientation.signs 6 0x816386737632b16572837263))).map Grid.toRows)
private def box12112_25_gram274_run0 : Option (Grid 12) := box12112_25_gram274_run0Rows.map Grid.ofRows
private theorem box12112_25_gram274_run0_eq : (box12112_25_gram273_left.bind (run row12112Orientation.signs 6 0x816386737632b16572837263)) = box12112_25_gram274_run0 := by decide +kernel

private theorem box12112_25_gram274_run : box12112_25_gram273_left.bind (run row12112Orientation.signs 6 0x816386737632b16572837263) = box12112_25_gram274_run0 :=
  box12112_25_gram274_run0_eq

private def box12112_25_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram274_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram274_left : Option (Grid 12) := box12112_25_gram274_leftRows.map Grid.ofRows
private theorem box12112_25_gram274_left_eq : splitChild? row12112Orientation.signs box12112_25_gram274_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram274_left := by decide +kernel

private def box12112_25_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram274_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram274_right : Option (Grid 12) := box12112_25_gram274_rightRows.map Grid.ofRows
private theorem box12112_25_gram274_right_eq : splitChild? row12112Orientation.signs box12112_25_gram274_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram274_right := by decide +kernel

private def box12112_25_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram274_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37271329286b2767683728353828632))).map Grid.toRows)
private def box12112_25_gram275_run0 : Option (Grid 12) := box12112_25_gram275_run0Rows.map Grid.ofRows
private theorem box12112_25_gram275_run0_eq : (box12112_25_gram274_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37271329286b2767683728353828632)) = box12112_25_gram275_run0 := by decide +kernel

private theorem box12112_25_gram275_run : box12112_25_gram274_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37271329286b2767683728353828632) = box12112_25_gram275_run0 :=
  box12112_25_gram275_run0_eq

private def box12112_25_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram275_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram275_left : Option (Grid 12) := box12112_25_gram275_leftRows.map Grid.ofRows
private theorem box12112_25_gram275_left_eq : splitChild? row12112Orientation.signs box12112_25_gram275_run0 0 0 2 3 (46126372140155) false = box12112_25_gram275_left := by decide +kernel

private def box12112_25_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram275_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram275_right : Option (Grid 12) := box12112_25_gram275_rightRows.map Grid.ofRows
private theorem box12112_25_gram275_right_eq : splitChild? row12112Orientation.signs box12112_25_gram275_run0 0 0 2 3 (46126372140155) true = box12112_25_gram275_right := by decide +kernel

private def box12112_25_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram275_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram276_run0 : Option (Grid 12) := box12112_25_gram276_run0Rows.map Grid.ofRows
private theorem box12112_25_gram276_run0_eq : (box12112_25_gram275_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_25_gram276_run0 := by decide +kernel

private theorem box12112_25_gram276_run : box12112_25_gram275_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_25_gram276_run0 :=
  box12112_25_gram276_run0_eq

def box12112_25_gram276 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_25_gram276_checked : box12112_25_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram276_run (by decide +kernel)

private def box12112_25_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram275_right.bind (run row12112Orientation.signs 20 0xb73272b1b32121b7b1a5a19472839183b56353825182b37293626532b13281327132513292712130))).map Grid.toRows)
private def box12112_25_gram277_run0 : Option (Grid 12) := box12112_25_gram277_run0Rows.map Grid.ofRows
private theorem box12112_25_gram277_run0_eq : (box12112_25_gram275_right.bind (run row12112Orientation.signs 20 0xb73272b1b32121b7b1a5a19472839183b56353825182b37293626532b13281327132513292712130)) = box12112_25_gram277_run0 := by decide +kernel

private theorem box12112_25_gram277_run : box12112_25_gram275_right.bind (run row12112Orientation.signs 20 0xb73272b1b32121b7b1a5a19472839183b56353825182b37293626532b13281327132513292712130) = box12112_25_gram277_run0 :=
  box12112_25_gram277_run0_eq

def box12112_25_gram277 : Tree 12 := .close 20 0xb73272b1b32121b7b1a5a19472839183b56353825182b37293626532b13281327132513292712130
private theorem box12112_25_gram277_checked : box12112_25_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram277_run (by decide +kernel)

def box12112_25_gram275 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b37271329286b2767683728353828632 2 3 (46126372140155) box12112_25_gram276 box12112_25_gram277
private theorem box12112_25_gram275_checked : box12112_25_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram275_run box12112_25_gram275_left_eq box12112_25_gram275_right_eq box12112_25_gram276_checked box12112_25_gram277_checked

private def box12112_25_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram274_right.bind (run row12112Orientation.signs 17 0xa285b372a8b5b873b863b563b263b372b263b3729286b27676837283658253828632))).map Grid.toRows)
private def box12112_25_gram278_run0 : Option (Grid 12) := box12112_25_gram278_run0Rows.map Grid.ofRows
private theorem box12112_25_gram278_run0_eq : (box12112_25_gram274_right.bind (run row12112Orientation.signs 17 0xa285b372a8b5b873b863b563b263b372b263b3729286b27676837283658253828632)) = box12112_25_gram278_run0 := by decide +kernel

private theorem box12112_25_gram278_run : box12112_25_gram274_right.bind (run row12112Orientation.signs 17 0xa285b372a8b5b873b863b563b263b372b263b3729286b27676837283658253828632) = box12112_25_gram278_run0 :=
  box12112_25_gram278_run0_eq

private def box12112_25_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram278_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram278_left : Option (Grid 12) := box12112_25_gram278_leftRows.map Grid.ofRows
private theorem box12112_25_gram278_left_eq : splitChild? row12112Orientation.signs box12112_25_gram278_run0 0 0 2 3 (46126372140155) false = box12112_25_gram278_left := by decide +kernel

private def box12112_25_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram278_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram278_right : Option (Grid 12) := box12112_25_gram278_rightRows.map Grid.ofRows
private theorem box12112_25_gram278_right_eq : splitChild? row12112Orientation.signs box12112_25_gram278_run0 0 0 2 3 (46126372140155) true = box12112_25_gram278_right := by decide +kernel

private def box12112_25_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram278_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182a1526532b132813251322130))).map Grid.toRows)
private def box12112_25_gram279_run0 : Option (Grid 12) := box12112_25_gram279_run0Rows.map Grid.ofRows
private theorem box12112_25_gram279_run0_eq : (box12112_25_gram278_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182a1526532b132813251322130)) = box12112_25_gram279_run0 := by decide +kernel

private theorem box12112_25_gram279_run : box12112_25_gram278_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182a1526532b132813251322130) = box12112_25_gram279_run0 :=
  box12112_25_gram279_run0_eq

def box12112_25_gram279 : Tree 12 := .close 11 0xb1a5a194b56353829182a1526532b132813251322130
private theorem box12112_25_gram279_checked : box12112_25_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram279_run (by decide +kernel)

private def box12112_25_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram278_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182b532b132813251322130))).map Grid.toRows)
private def box12112_25_gram280_run0 : Option (Grid 12) := box12112_25_gram280_run0Rows.map Grid.ofRows
private theorem box12112_25_gram280_run0_eq : (box12112_25_gram278_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182b532b132813251322130)) = box12112_25_gram280_run0 := by decide +kernel

private theorem box12112_25_gram280_run : box12112_25_gram278_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182b532b132813251322130) = box12112_25_gram280_run0 :=
  box12112_25_gram280_run0_eq

def box12112_25_gram280 : Tree 12 := .close 8 0xb1a5a1949182b532b132813251322130
private theorem box12112_25_gram280_checked : box12112_25_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram280_run (by decide +kernel)

def box12112_25_gram278 : Tree 12 := .split 17 0xa285b372a8b5b873b863b563b263b372b263b3729286b27676837283658253828632 2 3 (46126372140155) box12112_25_gram279 box12112_25_gram280
private theorem box12112_25_gram278_checked : box12112_25_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram274_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram278_run box12112_25_gram278_left_eq box12112_25_gram278_right_eq box12112_25_gram279_checked box12112_25_gram280_checked

def box12112_25_gram274 : Tree 12 := .split 6 0x816386737632b16572837263 2 8 (-129203739988457) box12112_25_gram275 box12112_25_gram278
private theorem box12112_25_gram274_checked : box12112_25_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram274_run box12112_25_gram274_left_eq box12112_25_gram274_right_eq box12112_25_gram275_checked box12112_25_gram278_checked

private def box12112_25_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram273_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3767683816386328673763272837263b165768386526532))).map Grid.toRows)
private def box12112_25_gram281_run0 : Option (Grid 12) := box12112_25_gram281_run0Rows.map Grid.ofRows
private theorem box12112_25_gram281_run0_eq : (box12112_25_gram273_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3767683816386328673763272837263b165768386526532)) = box12112_25_gram281_run0 := by decide +kernel

private theorem box12112_25_gram281_run : box12112_25_gram273_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3767683816386328673763272837263b165768386526532) = box12112_25_gram281_run0 :=
  box12112_25_gram281_run0_eq

private def box12112_25_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram281_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram281_left : Option (Grid 12) := box12112_25_gram281_leftRows.map Grid.ofRows
private theorem box12112_25_gram281_left_eq : splitChild? row12112Orientation.signs box12112_25_gram281_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram281_left := by decide +kernel

private def box12112_25_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram281_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram281_right : Option (Grid 12) := box12112_25_gram281_rightRows.map Grid.ofRows
private theorem box12112_25_gram281_right_eq : splitChild? row12112Orientation.signs box12112_25_gram281_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram281_right := by decide +kernel

private def box12112_25_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram281_left.bind (run row12112Orientation.signs 18 0xb263a8b5a285b873b563b372b263b372b263b3726532713292867283b2635382b3728632))).map Grid.toRows)
private def box12112_25_gram282_run0 : Option (Grid 12) := box12112_25_gram282_run0Rows.map Grid.ofRows
private theorem box12112_25_gram282_run0_eq : (box12112_25_gram281_left.bind (run row12112Orientation.signs 18 0xb263a8b5a285b873b563b372b263b372b263b3726532713292867283b2635382b3728632)) = box12112_25_gram282_run0 := by decide +kernel

private theorem box12112_25_gram282_run : box12112_25_gram281_left.bind (run row12112Orientation.signs 18 0xb263a8b5a285b873b563b372b263b372b263b3726532713292867283b2635382b3728632) = box12112_25_gram282_run0 :=
  box12112_25_gram282_run0_eq

private def box12112_25_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram282_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram282_left : Option (Grid 12) := box12112_25_gram282_leftRows.map Grid.ofRows
private theorem box12112_25_gram282_left_eq : splitChild? row12112Orientation.signs box12112_25_gram282_run0 0 0 2 3 (46126372140155) false = box12112_25_gram282_left := by decide +kernel

private def box12112_25_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram282_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram282_right : Option (Grid 12) := box12112_25_gram282_rightRows.map Grid.ofRows
private theorem box12112_25_gram282_right_eq : splitChild? row12112Orientation.signs box12112_25_gram282_run0 0 0 2 3 (46126372140155) true = box12112_25_gram282_right := by decide +kernel

private def box12112_25_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram282_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram283_run0 : Option (Grid 12) := box12112_25_gram283_run0Rows.map Grid.ofRows
private theorem box12112_25_gram283_run0_eq : (box12112_25_gram282_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130)) = box12112_25_gram283_run0 := by decide +kernel

private theorem box12112_25_gram283_run : box12112_25_gram282_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130) = box12112_25_gram283_run0 :=
  box12112_25_gram283_run0_eq

def box12112_25_gram283 : Tree 12 := .close 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130
private theorem box12112_25_gram283_checked : box12112_25_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram283_run (by decide +kernel)

private def box12112_25_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram282_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram284_run0 : Option (Grid 12) := box12112_25_gram284_run0Rows.map Grid.ofRows
private theorem box12112_25_gram284_run0_eq : (box12112_25_gram282_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_25_gram284_run0 := by decide +kernel

private theorem box12112_25_gram284_run : box12112_25_gram282_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_25_gram284_run0 :=
  box12112_25_gram284_run0_eq

def box12112_25_gram284 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_25_gram284_checked : box12112_25_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram284_run (by decide +kernel)

def box12112_25_gram282 : Tree 12 := .split 18 0xb263a8b5a285b873b563b372b263b372b263b3726532713292867283b2635382b3728632 2 3 (46126372140155) box12112_25_gram283 box12112_25_gram284
private theorem box12112_25_gram282_checked : box12112_25_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram282_run box12112_25_gram282_left_eq box12112_25_gram282_right_eq box12112_25_gram283_checked box12112_25_gram284_checked

private def box12112_25_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram281_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563a182b372b132a8b5a285b873b863b563b263b372653251327283b2635382b37286328132))).map Grid.toRows)
private def box12112_25_gram285_run0 : Option (Grid 12) := box12112_25_gram285_run0Rows.map Grid.ofRows
private theorem box12112_25_gram285_run0_eq : (box12112_25_gram281_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563a182b372b132a8b5a285b873b863b563b263b372653251327283b2635382b37286328132)) = box12112_25_gram285_run0 := by decide +kernel

private theorem box12112_25_gram285_run : box12112_25_gram281_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563a182b372b132a8b5a285b873b863b563b263b372653251327283b2635382b37286328132) = box12112_25_gram285_run0 :=
  box12112_25_gram285_run0_eq

def box12112_25_gram285 : Tree 12 := .close 21 0x51bab1a5b563a182b372b132a8b5a285b873b863b563b263b372653251327283b2635382b37286328132
private theorem box12112_25_gram285_checked : box12112_25_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram285_run (by decide +kernel)

def box12112_25_gram281 : Tree 12 := .split 17 0xb263b372b263b372b263b3767683816386328673763272837263b165768386526532 2 8 (-129203739988457) box12112_25_gram282 box12112_25_gram285
private theorem box12112_25_gram281_checked : box12112_25_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram281_run box12112_25_gram281_left_eq box12112_25_gram281_right_eq box12112_25_gram282_checked box12112_25_gram285_checked

def box12112_25_gram273 : Tree 12 := .split 1 0x2130 3 6 (-15735491598025) box12112_25_gram274 box12112_25_gram281
private theorem box12112_25_gram273_checked : box12112_25_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram263_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram273_run box12112_25_gram273_left_eq box12112_25_gram273_right_eq box12112_25_gram274_checked box12112_25_gram281_checked

def box12112_25_gram263 : Tree 12 := .split 0 0x0 2 3 (39795909543796) box12112_25_gram264 box12112_25_gram273
theorem box12112_25_gram263_checked : box12112_25_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram223_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram263_run box12112_25_gram263_left_eq box12112_25_gram263_right_eq box12112_25_gram264_checked box12112_25_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
