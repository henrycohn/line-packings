module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram263_run : box12112_26_gram221_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram221_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram221_right

private def box12112_26_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram221_right 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram263_left : Option (Grid 12) := box12112_26_gram263_leftRows.map Grid.ofRows
private theorem box12112_26_gram263_left_eq : splitChild? row12112Orientation.signs box12112_26_gram221_right 0 0 2 3 (40203911896087) false = box12112_26_gram263_left := by decide +kernel

private def box12112_26_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram221_right 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram263_right : Option (Grid 12) := box12112_26_gram263_rightRows.map Grid.ofRows
private theorem box12112_26_gram263_right_eq : splitChild? row12112Orientation.signs box12112_26_gram221_right 0 0 2 3 (40203911896087) true = box12112_26_gram263_right := by decide +kernel

private def box12112_26_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram263_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b276b16576327683728381638652653261322130))).map Grid.toRows)
private def box12112_26_gram264_run0 : Option (Grid 12) := box12112_26_gram264_run0Rows.map Grid.ofRows
private theorem box12112_26_gram264_run0_eq : (box12112_26_gram263_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b276b16576327683728381638652653261322130)) = box12112_26_gram264_run0 := by decide +kernel

private theorem box12112_26_gram264_run : box12112_26_gram263_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b276b16576327683728381638652653261322130) = box12112_26_gram264_run0 :=
  box12112_26_gram264_run0_eq

private def box12112_26_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram264_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram264_left : Option (Grid 12) := box12112_26_gram264_leftRows.map Grid.ofRows
private theorem box12112_26_gram264_left_eq : splitChild? row12112Orientation.signs box12112_26_gram264_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram264_left := by decide +kernel

private def box12112_26_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram264_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram264_right : Option (Grid 12) := box12112_26_gram264_rightRows.map Grid.ofRows
private theorem box12112_26_gram264_right_eq : splitChild? row12112Orientation.signs box12112_26_gram264_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram264_right := by decide +kernel

private def box12112_26_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram264_left.bind (run row12112Orientation.signs 20 0x53868673b2637263b3726532538676b38673b263b3726532538676b3b263b372b263b37286326132))).map Grid.toRows)
private def box12112_26_gram265_run0 : Option (Grid 12) := box12112_26_gram265_run0Rows.map Grid.ofRows
private theorem box12112_26_gram265_run0_eq : (box12112_26_gram264_left.bind (run row12112Orientation.signs 20 0x53868673b2637263b3726532538676b38673b263b3726532538676b3b263b372b263b37286326132)) = box12112_26_gram265_run0 := by decide +kernel

private theorem box12112_26_gram265_run : box12112_26_gram264_left.bind (run row12112Orientation.signs 20 0x53868673b2637263b3726532538676b38673b263b3726532538676b3b263b372b263b37286326132) = box12112_26_gram265_run0 :=
  box12112_26_gram265_run0_eq

private def box12112_26_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram265_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram265_left : Option (Grid 12) := box12112_26_gram265_leftRows.map Grid.ofRows
private theorem box12112_26_gram265_left_eq : splitChild? row12112Orientation.signs box12112_26_gram265_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram265_left := by decide +kernel

private def box12112_26_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram265_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram265_right : Option (Grid 12) := box12112_26_gram265_rightRows.map Grid.ofRows
private theorem box12112_26_gram265_right_eq : splitChild? row12112Orientation.signs box12112_26_gram265_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram265_right := by decide +kernel

private def box12112_26_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram265_left.bind (run row12112Orientation.signs 12 0xa253a3b5a385b563b3726532a8b57283b873b5635382b832))).map Grid.toRows)
private def box12112_26_gram266_run0 : Option (Grid 12) := box12112_26_gram266_run0Rows.map Grid.ofRows
private theorem box12112_26_gram266_run0_eq : (box12112_26_gram265_left.bind (run row12112Orientation.signs 12 0xa253a3b5a385b563b3726532a8b57283b873b5635382b832)) = box12112_26_gram266_run0 := by decide +kernel

private theorem box12112_26_gram266_run : box12112_26_gram265_left.bind (run row12112Orientation.signs 12 0xa253a3b5a385b563b3726532a8b57283b873b5635382b832) = box12112_26_gram266_run0 :=
  box12112_26_gram266_run0_eq

private def box12112_26_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram266_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram266_left : Option (Grid 12) := box12112_26_gram266_leftRows.map Grid.ofRows
private theorem box12112_26_gram266_left_eq : splitChild? row12112Orientation.signs box12112_26_gram266_run0 0 0 2 3 (33943101999207) false = box12112_26_gram266_left := by decide +kernel

private def box12112_26_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram266_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram266_right : Option (Grid 12) := box12112_26_gram266_rightRows.map Grid.ofRows
private theorem box12112_26_gram266_right_eq : splitChild? row12112Orientation.signs box12112_26_gram266_run0 0 0 2 3 (33943101999207) true = box12112_26_gram266_right := by decide +kernel

private def box12112_26_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram266_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5b873a152b832b132813251322130))).map Grid.toRows)
private def box12112_26_gram267_run0 : Option (Grid 12) := box12112_26_gram267_run0Rows.map Grid.ofRows
private theorem box12112_26_gram267_run0_eq : (box12112_26_gram266_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5b873a152b832b132813251322130)) = box12112_26_gram267_run0 := by decide +kernel

private theorem box12112_26_gram267_run : box12112_26_gram266_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5b873a152b832b132813251322130) = box12112_26_gram267_run0 :=
  box12112_26_gram267_run0_eq

def box12112_26_gram267 : Tree 12 := .close 10 0x51baa1b8a8b5b873a152b832b132813251322130
private theorem box12112_26_gram267_checked : box12112_26_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram266_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram267_run (by decide +kernel)

private def box12112_26_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram266_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130))).map Grid.toRows)
private def box12112_26_gram268_run0 : Option (Grid 12) := box12112_26_gram268_run0Rows.map Grid.ofRows
private theorem box12112_26_gram268_run0_eq : (box12112_26_gram266_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130)) = box12112_26_gram268_run0 := by decide +kernel

private theorem box12112_26_gram268_run : box12112_26_gram266_right.bind (run row12112Orientation.signs 8 0xb1a5b5635382a1526532b13251322130) = box12112_26_gram268_run0 :=
  box12112_26_gram268_run0_eq

def box12112_26_gram268 : Tree 12 := .close 8 0xb1a5b5635382a1526532b13251322130
private theorem box12112_26_gram268_checked : box12112_26_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram268_run (by decide +kernel)

def box12112_26_gram266 : Tree 12 := .split 12 0xa253a3b5a385b563b3726532a8b57283b873b5635382b832 2 3 (33943101999207) box12112_26_gram267 box12112_26_gram268
private theorem box12112_26_gram266_checked : box12112_26_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram266_run box12112_26_gram266_left_eq box12112_26_gram266_right_eq box12112_26_gram267_checked box12112_26_gram268_checked

private def box12112_26_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram265_right.bind (run row12112Orientation.signs 24 0x5031502151baa1b8a187a8b5a7b5b873b5635163b83275326532b132b38753867283b873b263b372b832863265328132))).map Grid.toRows)
private def box12112_26_gram269_run0 : Option (Grid 12) := box12112_26_gram269_run0Rows.map Grid.ofRows
private theorem box12112_26_gram269_run0_eq : (box12112_26_gram265_right.bind (run row12112Orientation.signs 24 0x5031502151baa1b8a187a8b5a7b5b873b5635163b83275326532b132b38753867283b873b263b372b832863265328132)) = box12112_26_gram269_run0 := by decide +kernel

private theorem box12112_26_gram269_run : box12112_26_gram265_right.bind (run row12112Orientation.signs 24 0x5031502151baa1b8a187a8b5a7b5b873b5635163b83275326532b132b38753867283b873b263b372b832863265328132) = box12112_26_gram269_run0 :=
  box12112_26_gram269_run0_eq

def box12112_26_gram269 : Tree 12 := .close 24 0x5031502151baa1b8a187a8b5a7b5b873b5635163b83275326532b132b38753867283b873b263b372b832863265328132
private theorem box12112_26_gram269_checked : box12112_26_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram265_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram269_run (by decide +kernel)

def box12112_26_gram265 : Tree 12 := .split 20 0x53868673b2637263b3726532538676b38673b263b3726532538676b3b263b372b263b37286326132 2 8 (-129547090978454) box12112_26_gram266 box12112_26_gram269
private theorem box12112_26_gram265_checked : box12112_26_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram264_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram265_run box12112_26_gram265_left_eq box12112_26_gram265_right_eq box12112_26_gram266_checked box12112_26_gram269_checked

private def box12112_26_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram264_right.bind (run row12112Orientation.signs 25 0x5386a36576b38673b26372638163b3726532538676b38673b2637263a653b372a3b65386a36576b3b263b372863265326132))).map Grid.toRows)
private def box12112_26_gram270_run0 : Option (Grid 12) := box12112_26_gram270_run0Rows.map Grid.ofRows
private theorem box12112_26_gram270_run0_eq : (box12112_26_gram264_right.bind (run row12112Orientation.signs 25 0x5386a36576b38673b26372638163b3726532538676b38673b2637263a653b372a3b65386a36576b3b263b372863265326132)) = box12112_26_gram270_run0 := by decide +kernel

private theorem box12112_26_gram270_run : box12112_26_gram264_right.bind (run row12112Orientation.signs 25 0x5386a36576b38673b26372638163b3726532538676b38673b2637263a653b372a3b65386a36576b3b263b372863265326132) = box12112_26_gram270_run0 :=
  box12112_26_gram270_run0_eq

private def box12112_26_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram270_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram270_left : Option (Grid 12) := box12112_26_gram270_leftRows.map Grid.ofRows
private theorem box12112_26_gram270_left_eq : splitChild? row12112Orientation.signs box12112_26_gram270_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram270_left := by decide +kernel

private def box12112_26_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram270_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram270_right : Option (Grid 12) := box12112_26_gram270_rightRows.map Grid.ofRows
private theorem box12112_26_gram270_right_eq : splitChild? row12112Orientation.signs box12112_26_gram270_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram270_right := by decide +kernel

private def box12112_26_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram270_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b5635163a182b3726532b1325132a2b85386a8b5a265a6b3b873b563b263b372b83265325386a3b57283b563b2638163b372863265328132))).map Grid.toRows)
private def box12112_26_gram271_run0 : Option (Grid 12) := box12112_26_gram271_run0Rows.map Grid.ofRows
private theorem box12112_26_gram271_run0_eq : (box12112_26_gram270_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b5635163a182b3726532b1325132a2b85386a8b5a265a6b3b873b563b263b372b83265325386a3b57283b563b2638163b372863265328132)) = box12112_26_gram271_run0 := by decide +kernel

private theorem box12112_26_gram271_run : box12112_26_gram270_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b5635163a182b3726532b1325132a2b85386a8b5a265a6b3b873b563b263b372b83265325386a3b57283b563b2638163b372863265328132) = box12112_26_gram271_run0 :=
  box12112_26_gram271_run0_eq

def box12112_26_gram271 : Tree 12 := .close 32 0x51baa1b8b1a5b873b5635163a182b3726532b1325132a2b85386a8b5a265a6b3b873b563b263b372b83265325386a3b57283b563b2638163b372863265328132
private theorem box12112_26_gram271_checked : box12112_26_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram271_run (by decide +kernel)

private def box12112_26_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram270_right.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b8738673b56381635163a6535382b372b83286326532b1328132))).map Grid.toRows)
private def box12112_26_gram272_run0 : Option (Grid 12) := box12112_26_gram272_run0Rows.map Grid.ofRows
private theorem box12112_26_gram272_run0_eq : (box12112_26_gram270_right.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b8738673b56381635163a6535382b372b83286326532b1328132)) = box12112_26_gram272_run0 := by decide +kernel

private theorem box12112_26_gram272_run : box12112_26_gram270_right.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b8738673b56381635163a6535382b372b83286326532b1328132) = box12112_26_gram272_run0 :=
  box12112_26_gram272_run0_eq

def box12112_26_gram272 : Tree 12 := .close 17 0x51baa1b8a186a8b5b8738673b56381635163a6535382b372b83286326532b1328132
private theorem box12112_26_gram272_checked : box12112_26_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram272_run (by decide +kernel)

def box12112_26_gram270 : Tree 12 := .split 25 0x5386a36576b38673b26372638163b3726532538676b38673b2637263a653b372a3b65386a36576b3b263b372863265326132 2 8 (-129547090978454) box12112_26_gram271 box12112_26_gram272
private theorem box12112_26_gram270_checked : box12112_26_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram264_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram270_run box12112_26_gram270_left_eq box12112_26_gram270_right_eq box12112_26_gram271_checked box12112_26_gram272_checked

def box12112_26_gram264 : Tree 12 := .split 14 0xb263b372b263b372b276b16576327683728381638652653261322130 3 6 (-15268202445207) box12112_26_gram265 box12112_26_gram270
private theorem box12112_26_gram264_checked : box12112_26_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram264_run box12112_26_gram264_left_eq box12112_26_gram264_right_eq box12112_26_gram265_checked box12112_26_gram270_checked

private def box12112_26_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram263_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_26_gram273_run0 : Option (Grid 12) := box12112_26_gram273_run0Rows.map Grid.ofRows
private theorem box12112_26_gram273_run0_eq : (box12112_26_gram263_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram273_run0 := by decide +kernel

private theorem box12112_26_gram273_run : box12112_26_gram263_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram273_run0 :=
  box12112_26_gram273_run0_eq

private def box12112_26_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram273_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram273_left : Option (Grid 12) := box12112_26_gram273_leftRows.map Grid.ofRows
private theorem box12112_26_gram273_left_eq : splitChild? row12112Orientation.signs box12112_26_gram273_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram273_left := by decide +kernel

private def box12112_26_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram273_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram273_right : Option (Grid 12) := box12112_26_gram273_rightRows.map Grid.ofRows
private theorem box12112_26_gram273_right_eq : splitChild? row12112Orientation.signs box12112_26_gram273_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram273_right := by decide +kernel

private def box12112_26_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram273_left.bind (run row12112Orientation.signs 7 0x8163863286737632b16572837263))).map Grid.toRows)
private def box12112_26_gram274_run0 : Option (Grid 12) := box12112_26_gram274_run0Rows.map Grid.ofRows
private theorem box12112_26_gram274_run0_eq : (box12112_26_gram273_left.bind (run row12112Orientation.signs 7 0x8163863286737632b16572837263)) = box12112_26_gram274_run0 := by decide +kernel

private theorem box12112_26_gram274_run : box12112_26_gram273_left.bind (run row12112Orientation.signs 7 0x8163863286737632b16572837263) = box12112_26_gram274_run0 :=
  box12112_26_gram274_run0_eq

private def box12112_26_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram274_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram274_left : Option (Grid 12) := box12112_26_gram274_leftRows.map Grid.ofRows
private theorem box12112_26_gram274_left_eq : splitChild? row12112Orientation.signs box12112_26_gram274_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram274_left := by decide +kernel

private def box12112_26_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram274_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram274_right : Option (Grid 12) := box12112_26_gram274_rightRows.map Grid.ofRows
private theorem box12112_26_gram274_right_eq : splitChild? row12112Orientation.signs box12112_26_gram274_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram274_right := by decide +kernel

private def box12112_26_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram274_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b26391729286b3767683728353828632))).map Grid.toRows)
private def box12112_26_gram275_run0 : Option (Grid 12) := box12112_26_gram275_run0Rows.map Grid.ofRows
private theorem box12112_26_gram275_run0_eq : (box12112_26_gram274_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b26391729286b3767683728353828632)) = box12112_26_gram275_run0 := by decide +kernel

private theorem box12112_26_gram275_run : box12112_26_gram274_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b26391729286b3767683728353828632) = box12112_26_gram275_run0 :=
  box12112_26_gram275_run0_eq

private def box12112_26_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram275_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram275_left : Option (Grid 12) := box12112_26_gram275_leftRows.map Grid.ofRows
private theorem box12112_26_gram275_left_eq : splitChild? row12112Orientation.signs box12112_26_gram275_run0 0 0 2 3 (46464721792967) false = box12112_26_gram275_left := by decide +kernel

private def box12112_26_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram275_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram275_right : Option (Grid 12) := box12112_26_gram275_rightRows.map Grid.ofRows
private theorem box12112_26_gram275_right_eq : splitChild? row12112Orientation.signs box12112_26_gram275_run0 0 0 2 3 (46464721792967) true = box12112_26_gram275_right := by decide +kernel

private def box12112_26_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram275_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_26_gram276_run0 : Option (Grid 12) := box12112_26_gram276_run0Rows.map Grid.ofRows
private theorem box12112_26_gram276_run0_eq : (box12112_26_gram275_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130)) = box12112_26_gram276_run0 := by decide +kernel

private theorem box12112_26_gram276_run : box12112_26_gram275_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130) = box12112_26_gram276_run0 :=
  box12112_26_gram276_run0_eq

def box12112_26_gram276 : Tree 12 := .close 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130
private theorem box12112_26_gram276_checked : box12112_26_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram276_run (by decide +kernel)

private def box12112_26_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram275_right.bind (run row12112Orientation.signs 26 0xb194b983b873b372b17272b1b961b321b1a5a19472839183b56353825182b372b96293626532b132813271326132513292712130))).map Grid.toRows)
private def box12112_26_gram277_run0 : Option (Grid 12) := box12112_26_gram277_run0Rows.map Grid.ofRows
private theorem box12112_26_gram277_run0_eq : (box12112_26_gram275_right.bind (run row12112Orientation.signs 26 0xb194b983b873b372b17272b1b961b321b1a5a19472839183b56353825182b372b96293626532b132813271326132513292712130)) = box12112_26_gram277_run0 := by decide +kernel

private theorem box12112_26_gram277_run : box12112_26_gram275_right.bind (run row12112Orientation.signs 26 0xb194b983b873b372b17272b1b961b321b1a5a19472839183b56353825182b372b96293626532b132813271326132513292712130) = box12112_26_gram277_run0 :=
  box12112_26_gram277_run0_eq

def box12112_26_gram277 : Tree 12 := .close 26 0xb194b983b873b372b17272b1b961b321b1a5a19472839183b56353825182b372b96293626532b132813271326132513292712130
private theorem box12112_26_gram277_checked : box12112_26_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram277_run (by decide +kernel)

def box12112_26_gram275 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b26391729286b3767683728353828632 2 3 (46464721792967) box12112_26_gram276 box12112_26_gram277
private theorem box12112_26_gram275_checked : box12112_26_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram275_run box12112_26_gram275_left_eq box12112_26_gram275_right_eq box12112_26_gram276_checked box12112_26_gram277_checked

private def box12112_26_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram274_right.bind (run row12112Orientation.signs 15 0xb263a285a8b5b873b563b372b263b37265329286b2767683728353828632))).map Grid.toRows)
private def box12112_26_gram278_run0 : Option (Grid 12) := box12112_26_gram278_run0Rows.map Grid.ofRows
private theorem box12112_26_gram278_run0_eq : (box12112_26_gram274_right.bind (run row12112Orientation.signs 15 0xb263a285a8b5b873b563b372b263b37265329286b2767683728353828632)) = box12112_26_gram278_run0 := by decide +kernel

private theorem box12112_26_gram278_run : box12112_26_gram274_right.bind (run row12112Orientation.signs 15 0xb263a285a8b5b873b563b372b263b37265329286b2767683728353828632) = box12112_26_gram278_run0 :=
  box12112_26_gram278_run0_eq

private def box12112_26_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram278_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram278_left : Option (Grid 12) := box12112_26_gram278_leftRows.map Grid.ofRows
private theorem box12112_26_gram278_left_eq : splitChild? row12112Orientation.signs box12112_26_gram278_run0 0 0 2 3 (46464721792967) false = box12112_26_gram278_left := by decide +kernel

private def box12112_26_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram278_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram278_right : Option (Grid 12) := box12112_26_gram278_rightRows.map Grid.ofRows
private theorem box12112_26_gram278_right_eq : splitChild? row12112Orientation.signs box12112_26_gram278_run0 0 0 2 3 (46464721792967) true = box12112_26_gram278_right := by decide +kernel

private def box12112_26_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram278_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_26_gram279_run0 : Option (Grid 12) := box12112_26_gram279_run0Rows.map Grid.ofRows
private theorem box12112_26_gram279_run0_eq : (box12112_26_gram278_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_26_gram279_run0 := by decide +kernel

private theorem box12112_26_gram279_run : box12112_26_gram278_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372a1526532b132813251322130) = box12112_26_gram279_run0 :=
  box12112_26_gram279_run0_eq

def box12112_26_gram279 : Tree 12 := .close 13 0xb1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_26_gram279_checked : box12112_26_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram279_run (by decide +kernel)

private def box12112_26_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram278_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130))).map Grid.toRows)
private def box12112_26_gram280_run0 : Option (Grid 12) := box12112_26_gram280_run0Rows.map Grid.ofRows
private theorem box12112_26_gram280_run0_eq : (box12112_26_gram278_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130)) = box12112_26_gram280_run0 := by decide +kernel

private theorem box12112_26_gram280_run : box12112_26_gram278_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130) = box12112_26_gram280_run0 :=
  box12112_26_gram280_run0_eq

def box12112_26_gram280 : Tree 12 := .close 8 0xb1a5a1949182a152b132813251322130
private theorem box12112_26_gram280_checked : box12112_26_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram280_run (by decide +kernel)

def box12112_26_gram278 : Tree 12 := .split 15 0xb263a285a8b5b873b563b372b263b37265329286b2767683728353828632 2 3 (46464721792967) box12112_26_gram279 box12112_26_gram280
private theorem box12112_26_gram278_checked : box12112_26_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram274_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram278_run box12112_26_gram278_left_eq box12112_26_gram278_right_eq box12112_26_gram279_checked box12112_26_gram280_checked

def box12112_26_gram274 : Tree 12 := .split 7 0x8163863286737632b16572837263 2 8 (-129547090978454) box12112_26_gram275 box12112_26_gram278
private theorem box12112_26_gram274_checked : box12112_26_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram274_run box12112_26_gram274_left_eq box12112_26_gram274_right_eq box12112_26_gram275_checked box12112_26_gram278_checked

private def box12112_26_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram273_right.bind (run row12112Orientation.signs 5 0x7263b165768386526532))).map Grid.toRows)
private def box12112_26_gram281_run0 : Option (Grid 12) := box12112_26_gram281_run0Rows.map Grid.ofRows
private theorem box12112_26_gram281_run0_eq : (box12112_26_gram273_right.bind (run row12112Orientation.signs 5 0x7263b165768386526532)) = box12112_26_gram281_run0 := by decide +kernel

private theorem box12112_26_gram281_run : box12112_26_gram273_right.bind (run row12112Orientation.signs 5 0x7263b165768386526532) = box12112_26_gram281_run0 :=
  box12112_26_gram281_run0_eq

private def box12112_26_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram281_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram281_left : Option (Grid 12) := box12112_26_gram281_leftRows.map Grid.ofRows
private theorem box12112_26_gram281_left_eq : splitChild? row12112Orientation.signs box12112_26_gram281_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram281_left := by decide +kernel

private def box12112_26_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram281_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram281_right : Option (Grid 12) := box12112_26_gram281_rightRows.map Grid.ofRows
private theorem box12112_26_gram281_right_eq : splitChild? row12112Orientation.signs box12112_26_gram281_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram281_right := by decide +kernel

private def box12112_26_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram281_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b2639183b3729362813271329286b27676837283816353828632))).map Grid.toRows)
private def box12112_26_gram282_run0 : Option (Grid 12) := box12112_26_gram282_run0Rows.map Grid.ofRows
private theorem box12112_26_gram282_run0_eq : (box12112_26_gram281_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b2639183b3729362813271329286b27676837283816353828632)) = box12112_26_gram282_run0 := by decide +kernel

private theorem box12112_26_gram282_run : box12112_26_gram281_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b2639183b3729362813271329286b27676837283816353828632) = box12112_26_gram282_run0 :=
  box12112_26_gram282_run0_eq

private def box12112_26_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram282_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram282_left : Option (Grid 12) := box12112_26_gram282_leftRows.map Grid.ofRows
private theorem box12112_26_gram282_left_eq : splitChild? row12112Orientation.signs box12112_26_gram282_run0 0 0 2 3 (46464721792967) false = box12112_26_gram282_left := by decide +kernel

private def box12112_26_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram282_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram282_right : Option (Grid 12) := box12112_26_gram282_rightRows.map Grid.ofRows
private theorem box12112_26_gram282_right_eq : splitChild? row12112Orientation.signs box12112_26_gram282_run0 0 0 2 3 (46464721792967) true = box12112_26_gram282_right := by decide +kernel

private def box12112_26_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram282_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_26_gram283_run0 : Option (Grid 12) := box12112_26_gram283_run0Rows.map Grid.ofRows
private theorem box12112_26_gram283_run0_eq : (box12112_26_gram282_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130)) = box12112_26_gram283_run0 := by decide +kernel

private theorem box12112_26_gram283_run : box12112_26_gram282_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130) = box12112_26_gram283_run0 :=
  box12112_26_gram283_run0_eq

def box12112_26_gram283 : Tree 12 := .close 17 0x21b7b1a5a19472839183b563b26353825182b3729362653281327132513292712130
private theorem box12112_26_gram283_checked : box12112_26_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram283_run (by decide +kernel)

private def box12112_26_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram282_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram284_run0 : Option (Grid 12) := box12112_26_gram284_run0Rows.map Grid.ofRows
private theorem box12112_26_gram284_run0_eq : (box12112_26_gram282_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130)) = box12112_26_gram284_run0 := by decide +kernel

private theorem box12112_26_gram284_run : box12112_26_gram282_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130) = box12112_26_gram284_run0 :=
  box12112_26_gram284_run0_eq

def box12112_26_gram284 : Tree 12 := .close 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130
private theorem box12112_26_gram284_checked : box12112_26_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram284_run (by decide +kernel)

def box12112_26_gram282 : Tree 12 := .split 17 0xb263b372b263b372b2639183b3729362813271329286b27676837283816353828632 2 3 (46464721792967) box12112_26_gram283 box12112_26_gram284
private theorem box12112_26_gram282_checked : box12112_26_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram282_run box12112_26_gram282_left_eq box12112_26_gram282_right_eq box12112_26_gram283_checked box12112_26_gram284_checked

private def box12112_26_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram281_right.bind (run row12112Orientation.signs 21 0x51bab1a5a152b132a2b8a8b5b873b563b372b832b263b372b263b37265325132b2767683728353828632))).map Grid.toRows)
private def box12112_26_gram285_run0 : Option (Grid 12) := box12112_26_gram285_run0Rows.map Grid.ofRows
private theorem box12112_26_gram285_run0_eq : (box12112_26_gram281_right.bind (run row12112Orientation.signs 21 0x51bab1a5a152b132a2b8a8b5b873b563b372b832b263b372b263b37265325132b2767683728353828632)) = box12112_26_gram285_run0 := by decide +kernel

private theorem box12112_26_gram285_run : box12112_26_gram281_right.bind (run row12112Orientation.signs 21 0x51bab1a5a152b132a2b8a8b5b873b563b372b832b263b372b263b37265325132b2767683728353828632) = box12112_26_gram285_run0 :=
  box12112_26_gram285_run0_eq

def box12112_26_gram285 : Tree 12 := .close 21 0x51bab1a5a152b132a2b8a8b5b873b563b372b832b263b372b263b37265325132b2767683728353828632
private theorem box12112_26_gram285_checked : box12112_26_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram281_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram285_run (by decide +kernel)

def box12112_26_gram281 : Tree 12 := .split 5 0x7263b165768386526532 2 8 (-129547090978454) box12112_26_gram282 box12112_26_gram285
private theorem box12112_26_gram281_checked : box12112_26_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram281_run box12112_26_gram281_left_eq box12112_26_gram281_right_eq box12112_26_gram282_checked box12112_26_gram285_checked

def box12112_26_gram273 : Tree 12 := .split 1 0x2130 3 6 (-15268202445207) box12112_26_gram274 box12112_26_gram281
private theorem box12112_26_gram273_checked : box12112_26_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram263_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram273_run box12112_26_gram273_left_eq box12112_26_gram273_right_eq box12112_26_gram274_checked box12112_26_gram281_checked

def box12112_26_gram263 : Tree 12 := .split 0 0x0 2 3 (40203911896087) box12112_26_gram264 box12112_26_gram273
theorem box12112_26_gram263_checked : box12112_26_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram263_run box12112_26_gram263_left_eq box12112_26_gram263_right_eq box12112_26_gram264_checked box12112_26_gram273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
