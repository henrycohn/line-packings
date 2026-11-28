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
private theorem box12112_31_gram265_run : box12112_31_gram199_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram199_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram199_right

private def box12112_31_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram199_right 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram265_left : Option (Grid 12) := box12112_31_gram265_leftRows.map Grid.ofRows
private theorem box12112_31_gram265_left_eq : splitChild? row12112Orientation.signs box12112_31_gram199_right 0 0 2 3 (42237112476109) false = box12112_31_gram265_left := by decide +kernel

private def box12112_31_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram199_right 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram265_right : Option (Grid 12) := box12112_31_gram265_rightRows.map Grid.ofRows
private theorem box12112_31_gram265_right_eq : splitChild? row12112Orientation.signs box12112_31_gram199_right 0 0 2 3 (42237112476109) true = box12112_31_gram265_right := by decide +kernel

private def box12112_31_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram265_left.bind (run row12112Orientation.signs 10 0xb276b16581638632763242107283865265322130))).map Grid.toRows)
private def box12112_31_gram266_run0 : Option (Grid 12) := box12112_31_gram266_run0Rows.map Grid.ofRows
private theorem box12112_31_gram266_run0_eq : (box12112_31_gram265_left.bind (run row12112Orientation.signs 10 0xb276b16581638632763242107283865265322130)) = box12112_31_gram266_run0 := by decide +kernel

private theorem box12112_31_gram266_run : box12112_31_gram265_left.bind (run row12112Orientation.signs 10 0xb276b16581638632763242107283865265322130) = box12112_31_gram266_run0 :=
  box12112_31_gram266_run0_eq

private def box12112_31_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram266_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram266_left : Option (Grid 12) := box12112_31_gram266_leftRows.map Grid.ofRows
private theorem box12112_31_gram266_left_eq : splitChild? row12112Orientation.signs box12112_31_gram266_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram266_left := by decide +kernel

private def box12112_31_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram266_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram266_right : Option (Grid 12) := box12112_31_gram266_rightRows.map Grid.ofRows
private theorem box12112_31_gram266_right_eq : splitChild? row12112Orientation.signs box12112_31_gram266_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram266_right := by decide +kernel

private def box12112_31_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram266_left.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_31_gram267_run0 : Option (Grid 12) := box12112_31_gram267_run0Rows.map Grid.ofRows
private theorem box12112_31_gram267_run0_eq : (box12112_31_gram266_left.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b263b372b263b372)) = box12112_31_gram267_run0 := by decide +kernel

private theorem box12112_31_gram267_run : box12112_31_gram266_left.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b263b372b263b372) = box12112_31_gram267_run0 :=
  box12112_31_gram267_run0_eq

private def box12112_31_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram267_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram267_left : Option (Grid 12) := box12112_31_gram267_leftRows.map Grid.ofRows
private theorem box12112_31_gram267_left_eq : splitChild? row12112Orientation.signs box12112_31_gram267_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram267_left := by decide +kernel

private def box12112_31_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram267_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram267_right : Option (Grid 12) := box12112_31_gram267_rightRows.map Grid.ofRows
private theorem box12112_31_gram267_right_eq : splitChild? row12112Orientation.signs box12112_31_gram267_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram267_right := by decide +kernel

private def box12112_31_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram267_left.bind (run row12112Orientation.signs 7 0xb263b3729286a285728353828632))).map Grid.toRows)
private def box12112_31_gram268_run0 : Option (Grid 12) := box12112_31_gram268_run0Rows.map Grid.ofRows
private theorem box12112_31_gram268_run0_eq : (box12112_31_gram267_left.bind (run row12112Orientation.signs 7 0xb263b3729286a285728353828632)) = box12112_31_gram268_run0 := by decide +kernel

private theorem box12112_31_gram268_run : box12112_31_gram267_left.bind (run row12112Orientation.signs 7 0xb263b3729286a285728353828632) = box12112_31_gram268_run0 :=
  box12112_31_gram268_run0_eq

private def box12112_31_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram268_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram268_left : Option (Grid 12) := box12112_31_gram268_leftRows.map Grid.ofRows
private theorem box12112_31_gram268_left_eq : splitChild? row12112Orientation.signs box12112_31_gram268_run0 0 0 2 3 (36331608302049) false = box12112_31_gram268_left := by decide +kernel

private def box12112_31_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram268_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram268_right : Option (Grid 12) := box12112_31_gram268_rightRows.map Grid.ofRows
private theorem box12112_31_gram268_right_eq : splitChild? row12112Orientation.signs box12112_31_gram268_run0 0 0 2 3 (36331608302049) true = box12112_31_gram268_right := by decide +kernel

private def box12112_31_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram268_left.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b26381635382b37261322130))).map Grid.toRows)
private def box12112_31_gram269_run0 : Option (Grid 12) := box12112_31_gram269_run0Rows.map Grid.ofRows
private theorem box12112_31_gram269_run0_eq : (box12112_31_gram268_left.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b26381635382b37261322130)) = box12112_31_gram269_run0 := by decide +kernel

private theorem box12112_31_gram269_run : box12112_31_gram268_left.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b26381635382b37261322130) = box12112_31_gram269_run0 :=
  box12112_31_gram269_run0_eq

def box12112_31_gram269 : Tree 12 := .close 21 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b26381635382b37261322130
private theorem box12112_31_gram269_checked : box12112_31_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram269_run (by decide +kernel)

private def box12112_31_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram268_right.bind (run row12112Orientation.signs 22 0xb1a5a194b563a182b3726532b13251329186a8b57283b563b26353829182b372b83286326532813261322130))).map Grid.toRows)
private def box12112_31_gram270_run0 : Option (Grid 12) := box12112_31_gram270_run0Rows.map Grid.ofRows
private theorem box12112_31_gram270_run0_eq : (box12112_31_gram268_right.bind (run row12112Orientation.signs 22 0xb1a5a194b563a182b3726532b13251329186a8b57283b563b26353829182b372b83286326532813261322130)) = box12112_31_gram270_run0 := by decide +kernel

private theorem box12112_31_gram270_run : box12112_31_gram268_right.bind (run row12112Orientation.signs 22 0xb1a5a194b563a182b3726532b13251329186a8b57283b563b26353829182b372b83286326532813261322130) = box12112_31_gram270_run0 :=
  box12112_31_gram270_run0_eq

def box12112_31_gram270 : Tree 12 := .close 22 0xb1a5a194b563a182b3726532b13251329186a8b57283b563b26353829182b372b83286326532813261322130
private theorem box12112_31_gram270_checked : box12112_31_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram268_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram270_run (by decide +kernel)

def box12112_31_gram268 : Tree 12 := .split 7 0xb263b3729286a285728353828632 2 3 (36331608302049) box12112_31_gram269 box12112_31_gram270
private theorem box12112_31_gram268_checked : box12112_31_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram268_run box12112_31_gram268_left_eq box12112_31_gram268_right_eq box12112_31_gram269_checked box12112_31_gram270_checked

private def box12112_31_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram267_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265b873b563b372b832b43240314310b263b3724251403154969586a285b2635163b372653251324381a8b57283b56365825382b83286328132))).map Grid.toRows)
private def box12112_31_gram271_run0 : Option (Grid 12) := box12112_31_gram271_run0Rows.map Grid.ofRows
private theorem box12112_31_gram271_run0_eq : (box12112_31_gram267_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265b873b563b372b832b43240314310b263b3724251403154969586a285b2635163b372653251324381a8b57283b56365825382b83286328132)) = box12112_31_gram271_run0 := by decide +kernel

private def box12112_31_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram271_run0.bind (run row12112Orientation.signs 9 0x51baa1b8b1a4b45343b2a182b432b1324251))).map Grid.toRows)
private def box12112_31_gram271_run32 : Option (Grid 12) := box12112_31_gram271_run32Rows.map Grid.ofRows
private theorem box12112_31_gram271_run32_eq : (box12112_31_gram271_run0.bind (run row12112Orientation.signs 9 0x51baa1b8b1a4b45343b2a182b432b1324251)) = box12112_31_gram271_run32 := by decide +kernel

private theorem box12112_31_gram271_run : box12112_31_gram267_right.bind (run row12112Orientation.signs 41 0x51baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265b873b563b372b832b43240314310b263b3724251403154969586a285b2635163b372653251324381a8b57283b56365825382b83286328132) = box12112_31_gram271_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265b873b563b372b832b43240314310b263b3724251403154969586a285b2635163b372653251324381a8b57283b56365825382b83286328132 box12112_31_gram271_run0_eq (box12112_31_gram271_run32_eq)

def box12112_31_gram271 : Tree 12 := .close 41 0x51baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265b873b563b372b832b43240314310b263b3724251403154969586a285b2635163b372653251324381a8b57283b56365825382b83286328132
private theorem box12112_31_gram271_checked : box12112_31_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram271_run (by decide +kernel)

def box12112_31_gram267 : Tree 12 := .split 9 0xb873b263b372b263b372b263b372b263b372 2 8 (-131267027983806) box12112_31_gram268 box12112_31_gram271
private theorem box12112_31_gram267_checked : box12112_31_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram267_run box12112_31_gram267_left_eq box12112_31_gram267_right_eq box12112_31_gram268_checked box12112_31_gram271_checked

private def box12112_31_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram266_right.bind (run row12112Orientation.signs 15 0x65325386b873b263b372b263b372b263b372b2638163b372863265326132))).map Grid.toRows)
private def box12112_31_gram272_run0 : Option (Grid 12) := box12112_31_gram272_run0Rows.map Grid.ofRows
private theorem box12112_31_gram272_run0_eq : (box12112_31_gram266_right.bind (run row12112Orientation.signs 15 0x65325386b873b263b372b263b372b263b372b2638163b372863265326132)) = box12112_31_gram272_run0 := by decide +kernel

private theorem box12112_31_gram272_run : box12112_31_gram266_right.bind (run row12112Orientation.signs 15 0x65325386b873b263b372b263b372b263b372b2638163b372863265326132) = box12112_31_gram272_run0 :=
  box12112_31_gram272_run0_eq

private def box12112_31_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram272_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram272_left : Option (Grid 12) := box12112_31_gram272_leftRows.map Grid.ofRows
private theorem box12112_31_gram272_left_eq : splitChild? row12112Orientation.signs box12112_31_gram272_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram272_left := by decide +kernel

private def box12112_31_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram272_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram272_right : Option (Grid 12) := box12112_31_gram272_rightRows.map Grid.ofRows
private theorem box12112_31_gram272_right_eq : splitChild? row12112Orientation.signs box12112_31_gram272_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram272_right := by decide +kernel

private def box12112_31_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram272_left.bind (run row12112Orientation.signs 7 0xa253a3b5a3b6b563b37272835382))).map Grid.toRows)
private def box12112_31_gram273_run0 : Option (Grid 12) := box12112_31_gram273_run0Rows.map Grid.ofRows
private theorem box12112_31_gram273_run0_eq : (box12112_31_gram272_left.bind (run row12112Orientation.signs 7 0xa253a3b5a3b6b563b37272835382)) = box12112_31_gram273_run0 := by decide +kernel

private theorem box12112_31_gram273_run : box12112_31_gram272_left.bind (run row12112Orientation.signs 7 0xa253a3b5a3b6b563b37272835382) = box12112_31_gram273_run0 :=
  box12112_31_gram273_run0_eq

private def box12112_31_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram273_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram273_left : Option (Grid 12) := box12112_31_gram273_leftRows.map Grid.ofRows
private theorem box12112_31_gram273_left_eq : splitChild? row12112Orientation.signs box12112_31_gram273_run0 0 0 2 3 (36331608302049) false = box12112_31_gram273_left := by decide +kernel

private def box12112_31_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram273_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram273_right : Option (Grid 12) := box12112_31_gram273_rightRows.map Grid.ofRows
private theorem box12112_31_gram273_right_eq : splitChild? row12112Orientation.signs box12112_31_gram273_run0 0 0 2 3 (36331608302049) true = box12112_31_gram273_right := by decide +kernel

private def box12112_31_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram273_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b873b563a152b8326532b132813251322130))).map Grid.toRows)
private def box12112_31_gram274_run0 : Option (Grid 12) := box12112_31_gram274_run0Rows.map Grid.ofRows
private theorem box12112_31_gram274_run0_eq : (box12112_31_gram273_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b873b563a152b8326532b132813251322130)) = box12112_31_gram274_run0 := by decide +kernel

private theorem box12112_31_gram274_run : box12112_31_gram273_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b873b563a152b8326532b132813251322130) = box12112_31_gram274_run0 :=
  box12112_31_gram274_run0_eq

def box12112_31_gram274 : Tree 12 := .close 12 0x51baa1b8a8b5b873b563a152b8326532b132813251322130
private theorem box12112_31_gram274_checked : box12112_31_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram274_run (by decide +kernel)

private def box12112_31_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram273_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_31_gram275_run0 : Option (Grid 12) := box12112_31_gram275_run0Rows.map Grid.ofRows
private theorem box12112_31_gram275_run0_eq : (box12112_31_gram273_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_31_gram275_run0 := by decide +kernel

private theorem box12112_31_gram275_run : box12112_31_gram273_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_31_gram275_run0 :=
  box12112_31_gram275_run0_eq

def box12112_31_gram275 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_31_gram275_checked : box12112_31_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram275_run (by decide +kernel)

def box12112_31_gram273 : Tree 12 := .split 7 0xa253a3b5a3b6b563b37272835382 2 3 (36331608302049) box12112_31_gram274 box12112_31_gram275
private theorem box12112_31_gram273_checked : box12112_31_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram272_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram273_run box12112_31_gram273_left_eq box12112_31_gram273_right_eq box12112_31_gram274_checked box12112_31_gram275_checked

private def box12112_31_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram272_right.bind (run row12112Orientation.signs 20 0x325151baa1b8a187a8b5a7b5b873b5635163b372b83275326532b132b38753867283b83286328132))).map Grid.toRows)
private def box12112_31_gram276_run0 : Option (Grid 12) := box12112_31_gram276_run0Rows.map Grid.ofRows
private theorem box12112_31_gram276_run0_eq : (box12112_31_gram272_right.bind (run row12112Orientation.signs 20 0x325151baa1b8a187a8b5a7b5b873b5635163b372b83275326532b132b38753867283b83286328132)) = box12112_31_gram276_run0 := by decide +kernel

private theorem box12112_31_gram276_run : box12112_31_gram272_right.bind (run row12112Orientation.signs 20 0x325151baa1b8a187a8b5a7b5b873b5635163b372b83275326532b132b38753867283b83286328132) = box12112_31_gram276_run0 :=
  box12112_31_gram276_run0_eq

def box12112_31_gram276 : Tree 12 := .close 20 0x325151baa1b8a187a8b5a7b5b873b5635163b372b83275326532b132b38753867283b83286328132
private theorem box12112_31_gram276_checked : box12112_31_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram272_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram276_run (by decide +kernel)

def box12112_31_gram272 : Tree 12 := .split 15 0x65325386b873b263b372b263b372b263b372b2638163b372863265326132 2 8 (-131267027983806) box12112_31_gram273 box12112_31_gram276
private theorem box12112_31_gram272_checked : box12112_31_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram272_run box12112_31_gram272_left_eq box12112_31_gram272_right_eq box12112_31_gram273_checked box12112_31_gram276_checked

def box12112_31_gram266 : Tree 12 := .split 10 0xb276b16581638632763242107283865265322130 3 6 (-12912544200996) box12112_31_gram267 box12112_31_gram272
private theorem box12112_31_gram266_checked : box12112_31_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram266_run box12112_31_gram266_left_eq box12112_31_gram266_right_eq box12112_31_gram267_checked box12112_31_gram272_checked

private def box12112_31_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram265_right.bind (run row12112Orientation.signs 3 0x865251322130))).map Grid.toRows)
private def box12112_31_gram277_run0 : Option (Grid 12) := box12112_31_gram277_run0Rows.map Grid.ofRows
private theorem box12112_31_gram277_run0_eq : (box12112_31_gram265_right.bind (run row12112Orientation.signs 3 0x865251322130)) = box12112_31_gram277_run0 := by decide +kernel

private theorem box12112_31_gram277_run : box12112_31_gram265_right.bind (run row12112Orientation.signs 3 0x865251322130) = box12112_31_gram277_run0 :=
  box12112_31_gram277_run0_eq

private def box12112_31_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram277_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram277_left : Option (Grid 12) := box12112_31_gram277_leftRows.map Grid.ofRows
private theorem box12112_31_gram277_left_eq : splitChild? row12112Orientation.signs box12112_31_gram277_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram277_left := by decide +kernel

private def box12112_31_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram277_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram277_right : Option (Grid 12) := box12112_31_gram277_rightRows.map Grid.ofRows
private theorem box12112_31_gram277_right_eq : splitChild? row12112Orientation.signs box12112_31_gram277_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram277_right := by decide +kernel

private def box12112_31_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram277_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_31_gram278_run0 : Option (Grid 12) := box12112_31_gram278_run0Rows.map Grid.ofRows
private theorem box12112_31_gram278_run0_eq : (box12112_31_gram277_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_31_gram278_run0 := by decide +kernel

private theorem box12112_31_gram278_run : box12112_31_gram277_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_31_gram278_run0 :=
  box12112_31_gram278_run0_eq

private def box12112_31_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram278_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram278_left : Option (Grid 12) := box12112_31_gram278_leftRows.map Grid.ofRows
private theorem box12112_31_gram278_left_eq : splitChild? row12112Orientation.signs box12112_31_gram278_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram278_left := by decide +kernel

private def box12112_31_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram278_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram278_right : Option (Grid 12) := box12112_31_gram278_rightRows.map Grid.ofRows
private theorem box12112_31_gram278_right_eq : splitChild? row12112Orientation.signs box12112_31_gram278_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram278_right := by decide +kernel

private def box12112_31_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram278_left.bind (run row12112Orientation.signs 4 0x7285753275217283))).map Grid.toRows)
private def box12112_31_gram279_run0 : Option (Grid 12) := box12112_31_gram279_run0Rows.map Grid.ofRows
private theorem box12112_31_gram279_run0_eq : (box12112_31_gram278_left.bind (run row12112Orientation.signs 4 0x7285753275217283)) = box12112_31_gram279_run0 := by decide +kernel

private theorem box12112_31_gram279_run : box12112_31_gram278_left.bind (run row12112Orientation.signs 4 0x7285753275217283) = box12112_31_gram279_run0 :=
  box12112_31_gram279_run0_eq

private def box12112_31_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram279_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram279_left : Option (Grid 12) := box12112_31_gram279_leftRows.map Grid.ofRows
private theorem box12112_31_gram279_left_eq : splitChild? row12112Orientation.signs box12112_31_gram279_run0 0 0 2 3 (48142616650169) false = box12112_31_gram279_left := by decide +kernel

private def box12112_31_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram279_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram279_right : Option (Grid 12) := box12112_31_gram279_rightRows.map Grid.ofRows
private theorem box12112_31_gram279_right_eq : splitChild? row12112Orientation.signs box12112_31_gram279_run0 0 0 2 3 (48142616650169) true = box12112_31_gram279_right := by decide +kernel

private def box12112_31_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram279_left.bind (run row12112Orientation.signs 26 0xb1a5b563b372b32151bab1a5b563b263b372b172a194b263b163b37291726532713251329286b276768372835382863261322130))).map Grid.toRows)
private def box12112_31_gram280_run0 : Option (Grid 12) := box12112_31_gram280_run0Rows.map Grid.ofRows
private theorem box12112_31_gram280_run0_eq : (box12112_31_gram279_left.bind (run row12112Orientation.signs 26 0xb1a5b563b372b32151bab1a5b563b263b372b172a194b263b163b37291726532713251329286b276768372835382863261322130)) = box12112_31_gram280_run0 := by decide +kernel

private theorem box12112_31_gram280_run : box12112_31_gram279_left.bind (run row12112Orientation.signs 26 0xb1a5b563b372b32151bab1a5b563b263b372b172a194b263b163b37291726532713251329286b276768372835382863261322130) = box12112_31_gram280_run0 :=
  box12112_31_gram280_run0_eq

def box12112_31_gram280 : Tree 12 := .close 26 0xb1a5b563b372b32151bab1a5b563b263b372b172a194b263b163b37291726532713251329286b276768372835382863261322130
private theorem box12112_31_gram280_checked : box12112_31_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram279_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram280_run (by decide +kernel)

private def box12112_31_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram279_right.bind (run row12112Orientation.signs 28 0x6194648186906480849190718196918393629062703292719286728391839362815280528632813271326132513260325032927150212130))).map Grid.toRows)
private def box12112_31_gram281_run0 : Option (Grid 12) := box12112_31_gram281_run0Rows.map Grid.ofRows
private theorem box12112_31_gram281_run0_eq : (box12112_31_gram279_right.bind (run row12112Orientation.signs 28 0x6194648186906480849190718196918393629062703292719286728391839362815280528632813271326132513260325032927150212130)) = box12112_31_gram281_run0 := by decide +kernel

private theorem box12112_31_gram281_run : box12112_31_gram279_right.bind (run row12112Orientation.signs 28 0x6194648186906480849190718196918393629062703292719286728391839362815280528632813271326132513260325032927150212130) = box12112_31_gram281_run0 :=
  box12112_31_gram281_run0_eq

def box12112_31_gram281 : Tree 12 := .close 28 0x6194648186906480849190718196918393629062703292719286728391839362815280528632813271326132513260325032927150212130
private theorem box12112_31_gram281_checked : box12112_31_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram279_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram281_run (by decide +kernel)

def box12112_31_gram279 : Tree 12 := .split 4 0x7285753275217283 2 3 (48142616650169) box12112_31_gram280 box12112_31_gram281
private theorem box12112_31_gram279_checked : box12112_31_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram279_run box12112_31_gram279_left_eq box12112_31_gram279_right_eq box12112_31_gram280_checked box12112_31_gram281_checked

private def box12112_31_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram278_right.bind (run row12112Orientation.signs 29 0xa285a8b5b873b563b263b372b832b263b372b263b372b263b372b263b372b2639182b3726532813271329286b276b16576837283816353828632))).map Grid.toRows)
private def box12112_31_gram282_run0 : Option (Grid 12) := box12112_31_gram282_run0Rows.map Grid.ofRows
private theorem box12112_31_gram282_run0_eq : (box12112_31_gram278_right.bind (run row12112Orientation.signs 29 0xa285a8b5b873b563b263b372b832b263b372b263b372b263b372b263b372b2639182b3726532813271329286b276b16576837283816353828632)) = box12112_31_gram282_run0 := by decide +kernel

private theorem box12112_31_gram282_run : box12112_31_gram278_right.bind (run row12112Orientation.signs 29 0xa285a8b5b873b563b263b372b832b263b372b263b372b263b372b263b372b2639182b3726532813271329286b276b16576837283816353828632) = box12112_31_gram282_run0 :=
  box12112_31_gram282_run0_eq

private def box12112_31_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram282_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram282_left : Option (Grid 12) := box12112_31_gram282_leftRows.map Grid.ofRows
private theorem box12112_31_gram282_left_eq : splitChild? row12112Orientation.signs box12112_31_gram282_run0 0 0 2 3 (48142616650169) false = box12112_31_gram282_left := by decide +kernel

private def box12112_31_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram282_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram282_right : Option (Grid 12) := box12112_31_gram282_rightRows.map Grid.ofRows
private theorem box12112_31_gram282_right_eq : splitChild? row12112Orientation.signs box12112_31_gram282_run0 0 0 2 3 (48142616650169) true = box12112_31_gram282_right := by decide +kernel

private def box12112_31_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram282_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b873b563538291825182b372a152b8326532b132813251322130))).map Grid.toRows)
private def box12112_31_gram283_run0 : Option (Grid 12) := box12112_31_gram283_run0Rows.map Grid.ofRows
private theorem box12112_31_gram283_run0_eq : (box12112_31_gram282_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b873b563538291825182b372a152b8326532b132813251322130)) = box12112_31_gram283_run0 := by decide +kernel

private theorem box12112_31_gram283_run : box12112_31_gram282_left.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a194b873b563538291825182b372a152b8326532b132813251322130) = box12112_31_gram283_run0 :=
  box12112_31_gram283_run0_eq

def box12112_31_gram283 : Tree 12 := .close 18 0x51baa1b8a8b5b1a5a194b873b563538291825182b372a152b8326532b132813251322130
private theorem box12112_31_gram283_checked : box12112_31_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram283_run (by decide +kernel)

private def box12112_31_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram282_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b563538251829362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_31_gram284_run0 : Option (Grid 12) := box12112_31_gram284_run0Rows.map Grid.ofRows
private theorem box12112_31_gram284_run0_eq : (box12112_31_gram282_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b563538251829362a1526532b1328132513292712130)) = box12112_31_gram284_run0 := by decide +kernel

private theorem box12112_31_gram284_run : box12112_31_gram282_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b563538251829362a1526532b1328132513292712130) = box12112_31_gram284_run0 :=
  box12112_31_gram284_run0_eq

def box12112_31_gram284 : Tree 12 := .close 14 0xb1a5a1949183b563538251829362a1526532b1328132513292712130
private theorem box12112_31_gram284_checked : box12112_31_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram284_run (by decide +kernel)

def box12112_31_gram282 : Tree 12 := .split 29 0xa285a8b5b873b563b263b372b832b263b372b263b372b263b372b263b372b2639182b3726532813271329286b276b16576837283816353828632 2 3 (48142616650169) box12112_31_gram283 box12112_31_gram284
private theorem box12112_31_gram282_checked : box12112_31_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram282_run box12112_31_gram282_left_eq box12112_31_gram282_right_eq box12112_31_gram283_checked box12112_31_gram284_checked

def box12112_31_gram278 : Tree 12 := .split 1 0x7263 2 8 (-131267027983806) box12112_31_gram279 box12112_31_gram282
private theorem box12112_31_gram278_checked : box12112_31_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram278_run box12112_31_gram278_left_eq box12112_31_gram278_right_eq box12112_31_gram279_checked box12112_31_gram282_checked

private theorem box12112_31_gram285_run : box12112_31_gram277_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram277_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram277_right

private def box12112_31_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram277_right 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram285_left : Option (Grid 12) := box12112_31_gram285_leftRows.map Grid.ofRows
private theorem box12112_31_gram285_left_eq : splitChild? row12112Orientation.signs box12112_31_gram277_right 0 0 2 8 (-131267027983806) false = box12112_31_gram285_left := by decide +kernel

private def box12112_31_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram277_right 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram285_right : Option (Grid 12) := box12112_31_gram285_rightRows.map Grid.ofRows
private theorem box12112_31_gram285_right_eq : splitChild? row12112Orientation.signs box12112_31_gram277_right 0 0 2 8 (-131267027983806) true = box12112_31_gram285_right := by decide +kernel

private def box12112_31_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram285_left.bind (run row12112Orientation.signs 8 0x86737632728372857532728575217283))).map Grid.toRows)
private def box12112_31_gram286_run0 : Option (Grid 12) := box12112_31_gram286_run0Rows.map Grid.ofRows
private theorem box12112_31_gram286_run0_eq : (box12112_31_gram285_left.bind (run row12112Orientation.signs 8 0x86737632728372857532728575217283)) = box12112_31_gram286_run0 := by decide +kernel

private theorem box12112_31_gram286_run : box12112_31_gram285_left.bind (run row12112Orientation.signs 8 0x86737632728372857532728575217283) = box12112_31_gram286_run0 :=
  box12112_31_gram286_run0_eq

private def box12112_31_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram286_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram286_left : Option (Grid 12) := box12112_31_gram286_leftRows.map Grid.ofRows
private theorem box12112_31_gram286_left_eq : splitChild? row12112Orientation.signs box12112_31_gram286_run0 0 0 2 3 (48142616650169) false = box12112_31_gram286_left := by decide +kernel

private def box12112_31_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram286_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram286_right : Option (Grid 12) := box12112_31_gram286_rightRows.map Grid.ofRows
private theorem box12112_31_gram286_right_eq : splitChild? row12112Orientation.signs box12112_31_gram286_run0 0 0 2 3 (48142616650169) true = box12112_31_gram286_right := by decide +kernel

private def box12112_31_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram286_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a1949183b563b263b37293629271b263b163b37265328132713251329286b27676837283538286322130))).map Grid.toRows)
private def box12112_31_gram287_run0 : Option (Grid 12) := box12112_31_gram287_run0Rows.map Grid.ofRows
private theorem box12112_31_gram287_run0_eq : (box12112_31_gram286_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a1949183b563b263b37293629271b263b163b37265328132713251329286b27676837283538286322130)) = box12112_31_gram287_run0 := by decide +kernel

private theorem box12112_31_gram287_run : box12112_31_gram286_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a1949183b563b263b37293629271b263b163b37265328132713251329286b27676837283538286322130) = box12112_31_gram287_run0 :=
  box12112_31_gram287_run0_eq

def box12112_31_gram287 : Tree 12 := .close 23 0x21b7b1a5a1949183b563b263b37293629271b263b163b37265328132713251329286b27676837283538286322130
private theorem box12112_31_gram287_checked : box12112_31_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram286_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram287_run (by decide +kernel)

private def box12112_31_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram286_right.bind (run row12112Orientation.signs 31 0x6194648184904081819681638632849186909183936290629271907192869183867393629062763271327032728381528632813261325132603292712130))).map Grid.toRows)
private def box12112_31_gram288_run0 : Option (Grid 12) := box12112_31_gram288_run0Rows.map Grid.ofRows
private theorem box12112_31_gram288_run0_eq : (box12112_31_gram286_right.bind (run row12112Orientation.signs 31 0x6194648184904081819681638632849186909183936290629271907192869183867393629062763271327032728381528632813261325132603292712130)) = box12112_31_gram288_run0 := by decide +kernel

private theorem box12112_31_gram288_run : box12112_31_gram286_right.bind (run row12112Orientation.signs 31 0x6194648184904081819681638632849186909183936290629271907192869183867393629062763271327032728381528632813261325132603292712130) = box12112_31_gram288_run0 :=
  box12112_31_gram288_run0_eq

def box12112_31_gram288 : Tree 12 := .close 31 0x6194648184904081819681638632849186909183936290629271907192869183867393629062763271327032728381528632813261325132603292712130
private theorem box12112_31_gram288_checked : box12112_31_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram286_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram288_run (by decide +kernel)

def box12112_31_gram286 : Tree 12 := .split 8 0x86737632728372857532728575217283 2 3 (48142616650169) box12112_31_gram287 box12112_31_gram288
private theorem box12112_31_gram286_checked : box12112_31_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram285_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram286_run box12112_31_gram286_left_eq box12112_31_gram286_right_eq box12112_31_gram287_checked box12112_31_gram288_checked

private def box12112_31_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram285_right.bind (run row12112Orientation.signs 20 0xa285b263b372a8b5b873b563b263b372b832b263b372b263b372b263917265327132b16572835382))).map Grid.toRows)
private def box12112_31_gram289_run0 : Option (Grid 12) := box12112_31_gram289_run0Rows.map Grid.ofRows
private theorem box12112_31_gram289_run0_eq : (box12112_31_gram285_right.bind (run row12112Orientation.signs 20 0xa285b263b372a8b5b873b563b263b372b832b263b372b263b372b263917265327132b16572835382)) = box12112_31_gram289_run0 := by decide +kernel

private theorem box12112_31_gram289_run : box12112_31_gram285_right.bind (run row12112Orientation.signs 20 0xa285b263b372a8b5b873b563b263b372b832b263b372b263b372b263917265327132b16572835382) = box12112_31_gram289_run0 :=
  box12112_31_gram289_run0_eq

private def box12112_31_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram289_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram289_left : Option (Grid 12) := box12112_31_gram289_leftRows.map Grid.ofRows
private theorem box12112_31_gram289_left_eq : splitChild? row12112Orientation.signs box12112_31_gram289_run0 0 0 2 3 (48142616650169) false = box12112_31_gram289_left := by decide +kernel

private def box12112_31_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram289_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram289_right : Option (Grid 12) := box12112_31_gram289_rightRows.map Grid.ofRows
private theorem box12112_31_gram289_right_eq : splitChild? row12112Orientation.signs box12112_31_gram289_run0 0 0 2 3 (48142616650169) true = box12112_31_gram289_right := by decide +kernel

private def box12112_31_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram289_left.bind (run row12112Orientation.signs 10 0x51bab1a5b5635382b372a1526532b13251322130))).map Grid.toRows)
private def box12112_31_gram290_run0 : Option (Grid 12) := box12112_31_gram290_run0Rows.map Grid.ofRows
private theorem box12112_31_gram290_run0_eq : (box12112_31_gram289_left.bind (run row12112Orientation.signs 10 0x51bab1a5b5635382b372a1526532b13251322130)) = box12112_31_gram290_run0 := by decide +kernel

private theorem box12112_31_gram290_run : box12112_31_gram289_left.bind (run row12112Orientation.signs 10 0x51bab1a5b5635382b372a1526532b13251322130) = box12112_31_gram290_run0 :=
  box12112_31_gram290_run0_eq

def box12112_31_gram290 : Tree 12 := .close 10 0x51bab1a5b5635382b372a1526532b13251322130
private theorem box12112_31_gram290_checked : box12112_31_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram290_run (by decide +kernel)

private def box12112_31_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram289_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_31_gram291_run0 : Option (Grid 12) := box12112_31_gram291_run0Rows.map Grid.ofRows
private theorem box12112_31_gram291_run0_eq : (box12112_31_gram289_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130)) = box12112_31_gram291_run0 := by decide +kernel

private theorem box12112_31_gram291_run : box12112_31_gram289_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130) = box12112_31_gram291_run0 :=
  box12112_31_gram291_run0_eq

def box12112_31_gram291 : Tree 12 := .close 16 0x21b7b1a5a19472839183b563b2635382b3729362653281327132513292712130
private theorem box12112_31_gram291_checked : box12112_31_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram289_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram291_run (by decide +kernel)

def box12112_31_gram289 : Tree 12 := .split 20 0xa285b263b372a8b5b873b563b263b372b832b263b372b263b372b263917265327132b16572835382 2 3 (48142616650169) box12112_31_gram290 box12112_31_gram291
private theorem box12112_31_gram289_checked : box12112_31_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram289_run box12112_31_gram289_left_eq box12112_31_gram289_right_eq box12112_31_gram290_checked box12112_31_gram291_checked

def box12112_31_gram285 : Tree 12 := .split 0 0x0 2 8 (-131267027983806) box12112_31_gram286 box12112_31_gram289
private theorem box12112_31_gram285_checked : box12112_31_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram285_run box12112_31_gram285_left_eq box12112_31_gram285_right_eq box12112_31_gram286_checked box12112_31_gram289_checked

def box12112_31_gram277 : Tree 12 := .split 3 0x865251322130 3 6 (-12912544200996) box12112_31_gram278 box12112_31_gram285
private theorem box12112_31_gram277_checked : box12112_31_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram277_run box12112_31_gram277_left_eq box12112_31_gram277_right_eq box12112_31_gram278_checked box12112_31_gram285_checked

def box12112_31_gram265 : Tree 12 := .split 0 0x0 2 3 (42237112476109) box12112_31_gram266 box12112_31_gram277
theorem box12112_31_gram265_checked : box12112_31_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram265_run box12112_31_gram265_left_eq box12112_31_gram265_right_eq box12112_31_gram266_checked box12112_31_gram277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
