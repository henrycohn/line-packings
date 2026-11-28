module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_13_gram132_run : box12112_13_gram131_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram131_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram131_left

private def box12112_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram131_left 0 0 2 3 (47749254982126) false).map Grid.toRows)
private def box12112_13_gram132_left : Option (Grid 12) := box12112_13_gram132_leftRows.map Grid.ofRows
private theorem box12112_13_gram132_left_eq : splitChild? row12112Orientation.signs box12112_13_gram131_left 0 0 2 3 (47749254982126) false = box12112_13_gram132_left := by decide +kernel

private def box12112_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram131_left 0 0 2 3 (47749254982126) true).map Grid.toRows)
private def box12112_13_gram132_right : Option (Grid 12) := box12112_13_gram132_rightRows.map Grid.ofRows
private theorem box12112_13_gram132_right_eq : splitChild? row12112Orientation.signs box12112_13_gram131_left 0 0 2 3 (47749254982126) true = box12112_13_gram132_right := by decide +kernel

private def box12112_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram132_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
private def box12112_13_gram133_run0 : Option (Grid 12) := box12112_13_gram133_run0Rows.map Grid.ofRows
private theorem box12112_13_gram133_run0_eq : (box12112_13_gram132_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_13_gram133_run0 := by decide +kernel

private theorem box12112_13_gram133_run : box12112_13_gram132_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_13_gram133_run0 :=
  box12112_13_gram133_run0_eq

private def box12112_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram133_run0 0 0 3 6 (-9263717389197) false).map Grid.toRows)
private def box12112_13_gram133_left : Option (Grid 12) := box12112_13_gram133_leftRows.map Grid.ofRows
private theorem box12112_13_gram133_left_eq : splitChild? row12112Orientation.signs box12112_13_gram133_run0 0 0 3 6 (-9263717389197) false = box12112_13_gram133_left := by decide +kernel

private def box12112_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram133_run0 0 0 3 6 (-9263717389197) true).map Grid.toRows)
private def box12112_13_gram133_right : Option (Grid 12) := box12112_13_gram133_rightRows.map Grid.ofRows
private theorem box12112_13_gram133_right_eq : splitChild? row12112Orientation.signs box12112_13_gram133_run0 0 0 3 6 (-9263717389197) true = box12112_13_gram133_right := by decide +kernel

private def box12112_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram133_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132))).map Grid.toRows)
private def box12112_13_gram134_run0 : Option (Grid 12) := box12112_13_gram134_run0Rows.map Grid.ofRows
private theorem box12112_13_gram134_run0_eq : (box12112_13_gram133_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132)) = box12112_13_gram134_run0 := by decide +kernel

private theorem box12112_13_gram134_run : box12112_13_gram133_left.bind (run row12112Orientation.signs 8 0x75637683867351635162863265326132) = box12112_13_gram134_run0 :=
  box12112_13_gram134_run0_eq

private def box12112_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram134_run0 0 0 2 8 (-183152831718296) false).map Grid.toRows)
private def box12112_13_gram134_left : Option (Grid 12) := box12112_13_gram134_leftRows.map Grid.ofRows
private theorem box12112_13_gram134_left_eq : splitChild? row12112Orientation.signs box12112_13_gram134_run0 0 0 2 8 (-183152831718296) false = box12112_13_gram134_left := by decide +kernel

private def box12112_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram134_run0 0 0 2 8 (-183152831718296) true).map Grid.toRows)
private def box12112_13_gram134_right : Option (Grid 12) := box12112_13_gram134_rightRows.map Grid.ofRows
private theorem box12112_13_gram134_right_eq : splitChild? row12112Orientation.signs box12112_13_gram134_run0 0 0 2 8 (-183152831718296) true = box12112_13_gram134_right := by decide +kernel

private def box12112_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram134_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_13_gram135_run0 : Option (Grid 12) := box12112_13_gram135_run0Rows.map Grid.ofRows
private theorem box12112_13_gram135_run0_eq : (box12112_13_gram134_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_13_gram135_run0 := by decide +kernel

private theorem box12112_13_gram135_run : box12112_13_gram134_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_13_gram135_run0 :=
  box12112_13_gram135_run0_eq

def box12112_13_gram135 : Tree 12 := .close 1 0x8120
private theorem box12112_13_gram135_checked : box12112_13_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram135_run (by decide +kernel)

private def box12112_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram134_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_13_gram136_run0 : Option (Grid 12) := box12112_13_gram136_run0Rows.map Grid.ofRows
private theorem box12112_13_gram136_run0_eq : (box12112_13_gram134_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_13_gram136_run0 := by decide +kernel

private theorem box12112_13_gram136_run : box12112_13_gram134_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_13_gram136_run0 :=
  box12112_13_gram136_run0_eq

private def box12112_13_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram136_run0 0 0 2 3 (34177183659594) false).map Grid.toRows)
private def box12112_13_gram136_left : Option (Grid 12) := box12112_13_gram136_leftRows.map Grid.ofRows
private theorem box12112_13_gram136_left_eq : splitChild? row12112Orientation.signs box12112_13_gram136_run0 0 0 2 3 (34177183659594) false = box12112_13_gram136_left := by decide +kernel

private def box12112_13_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram136_run0 0 0 2 3 (34177183659594) true).map Grid.toRows)
private def box12112_13_gram136_right : Option (Grid 12) := box12112_13_gram136_rightRows.map Grid.ofRows
private theorem box12112_13_gram136_right_eq : splitChild? row12112Orientation.signs box12112_13_gram136_run0 0 0 2 3 (34177183659594) true = box12112_13_gram136_right := by decide +kernel

private def box12112_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram136_left.bind (run row12112Orientation.signs 4 0x9271728386322130))).map Grid.toRows)
private def box12112_13_gram137_run0 : Option (Grid 12) := box12112_13_gram137_run0Rows.map Grid.ofRows
private theorem box12112_13_gram137_run0_eq : (box12112_13_gram136_left.bind (run row12112Orientation.signs 4 0x9271728386322130)) = box12112_13_gram137_run0 := by decide +kernel

private theorem box12112_13_gram137_run : box12112_13_gram136_left.bind (run row12112Orientation.signs 4 0x9271728386322130) = box12112_13_gram137_run0 :=
  box12112_13_gram137_run0_eq

private def box12112_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram137_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram137_left : Option (Grid 12) := box12112_13_gram137_leftRows.map Grid.ofRows
private theorem box12112_13_gram137_left_eq : splitChild? row12112Orientation.signs box12112_13_gram137_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram137_left := by decide +kernel

private def box12112_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram137_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram137_right : Option (Grid 12) := box12112_13_gram137_rightRows.map Grid.ofRows
private theorem box12112_13_gram137_right_eq : splitChild? row12112Orientation.signs box12112_13_gram137_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram137_right := by decide +kernel

private def box12112_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram137_left.bind (run row12112Orientation.signs 5 0x93628632653261326032))).map Grid.toRows)
private def box12112_13_gram138_run0 : Option (Grid 12) := box12112_13_gram138_run0Rows.map Grid.ofRows
private theorem box12112_13_gram138_run0_eq : (box12112_13_gram137_left.bind (run row12112Orientation.signs 5 0x93628632653261326032)) = box12112_13_gram138_run0 := by decide +kernel

private theorem box12112_13_gram138_run : box12112_13_gram137_left.bind (run row12112Orientation.signs 5 0x93628632653261326032) = box12112_13_gram138_run0 :=
  box12112_13_gram138_run0_eq

private def box12112_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram138_run0 0 0 2 8 (-171542280333922) false).map Grid.toRows)
private def box12112_13_gram138_left : Option (Grid 12) := box12112_13_gram138_leftRows.map Grid.ofRows
private theorem box12112_13_gram138_left_eq : splitChild? row12112Orientation.signs box12112_13_gram138_run0 0 0 2 8 (-171542280333922) false = box12112_13_gram138_left := by decide +kernel

private def box12112_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram138_run0 0 0 2 8 (-171542280333922) true).map Grid.toRows)
private def box12112_13_gram138_right : Option (Grid 12) := box12112_13_gram138_rightRows.map Grid.ofRows
private theorem box12112_13_gram138_right_eq : splitChild? row12112Orientation.signs box12112_13_gram138_run0 0 0 2 8 (-171542280333922) true = box12112_13_gram138_right := by decide +kernel

private def box12112_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram138_left.bind (run row12112Orientation.signs 32 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941a3416431a7218490648042804398a3b76197b3878196917676959365906597838673b863516321639582a172713284914391408192719071a25140519031a721619781969176a2857285a8759365a19481637163516321637063a7b2958275326532927161979286917672857683758372839183756353825082863281328032))).map Grid.toRows)
private def box12112_13_gram139_run0 : Option (Grid 12) := box12112_13_gram139_run0Rows.map Grid.ofRows
private theorem box12112_13_gram139_run0_eq : (box12112_13_gram138_left.bind (run row12112Orientation.signs 32 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941a3416431a7218490648042804398a3b76197b3878196917676959365906597838673b863516321639582a172713284914391408192719071a25140519031a721619781969176a2857285a8759365a19481637163516321637063a7b2958275326532927161979286917672857683758372839183756353825082863281328032)) = box12112_13_gram139_run0 := by decide +kernel

private def box12112_13_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram139_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941a3416431a7218490648042804398a3b76197b3878196917676959365906597838673b863516321639582a172713284914391408192719071a25140519031a721))).map Grid.toRows)
private def box12112_13_gram139_run32 : Option (Grid 12) := box12112_13_gram139_run32Rows.map Grid.ofRows
private theorem box12112_13_gram139_run32_eq : (box12112_13_gram139_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941a3416431a7218490648042804398a3b76197b3878196917676959365906597838673b863516321639582a172713284914391408192719071a25140519031a721)) = box12112_13_gram139_run32 := by decide +kernel

private def box12112_13_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram139_run32.bind (run row12112Orientation.signs 23 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941))).map Grid.toRows)
private def box12112_13_gram139_run64 : Option (Grid 12) := box12112_13_gram139_run64Rows.map Grid.ofRows
private theorem box12112_13_gram139_run64_eq : (box12112_13_gram139_run32.bind (run row12112Orientation.signs 23 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941)) = box12112_13_gram139_run64 := by decide +kernel

private theorem box12112_13_gram139_run : box12112_13_gram138_left.bind (run row12112Orientation.signs 87 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941a3416431a7218490648042804398a3b76197b3878196917676959365906597838673b863516321639582a172713284914391408192719071a25140519031a721619781969176a2857285a8759365a19481637163516321637063a7b2958275326532927161979286917672857683758372839183756353825082863281328032) = box12112_13_gram139_run64 :=
  run_from_eq row12112Orientation.signs 32 55 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941a3416431a7218490648042804398a3b76197b3878196917676959365906597838673b863516321639582a172713284914391408192719071a25140519031a721619781969176a2857285a8759365a19481637163516321637063a7b2958275326532927161979286917672857683758372839183756353825082863281328032 box12112_13_gram139_run0_eq (run_from_eq row12112Orientation.signs 32 23 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941a3416431a7218490648042804398a3b76197b3878196917676959365906597838673b863516321639582a172713284914391408192719071a25140519031a721 box12112_13_gram139_run32_eq (box12112_13_gram139_run64_eq))

def box12112_13_gram139 : Tree 12 := .close 87 0xa253a243a372a342a2514231a72143214398a3b7a194426351632163a253b372a1727132649164814361a251a941a3416431a7218490648042804398a3b76197b3878196917676959365906597838673b863516321639582a172713284914391408192719071a25140519031a721619781969176a2857285a8759365a19481637163516321637063a7b2958275326532927161979286917672857683758372839183756353825082863281328032
private theorem box12112_13_gram139_checked : box12112_13_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram138_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram139_run (by decide +kernel)

private def box12112_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram138_right.bind (run row12112Orientation.signs 8 0x71327285917275327285753292868652))).map Grid.toRows)
private def box12112_13_gram140_run0 : Option (Grid 12) := box12112_13_gram140_run0Rows.map Grid.ofRows
private theorem box12112_13_gram140_run0_eq : (box12112_13_gram138_right.bind (run row12112Orientation.signs 8 0x71327285917275327285753292868652)) = box12112_13_gram140_run0 := by decide +kernel

private theorem box12112_13_gram140_run : box12112_13_gram138_right.bind (run row12112Orientation.signs 8 0x71327285917275327285753292868652) = box12112_13_gram140_run0 :=
  box12112_13_gram140_run0_eq

private def box12112_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram140_run0 0 0 2 3 (27391147998328) false).map Grid.toRows)
private def box12112_13_gram140_left : Option (Grid 12) := box12112_13_gram140_leftRows.map Grid.ofRows
private theorem box12112_13_gram140_left_eq : splitChild? row12112Orientation.signs box12112_13_gram140_run0 0 0 2 3 (27391147998328) false = box12112_13_gram140_left := by decide +kernel

private def box12112_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram140_run0 0 0 2 3 (27391147998328) true).map Grid.toRows)
private def box12112_13_gram140_right : Option (Grid 12) := box12112_13_gram140_rightRows.map Grid.ofRows
private theorem box12112_13_gram140_right_eq : splitChild? row12112Orientation.signs box12112_13_gram140_run0 0 0 2 3 (27391147998328) true = box12112_13_gram140_right := by decide +kernel

private def box12112_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram140_left.bind (run row12112Orientation.signs 12 0xb37672857632753271327285753272857283863275322130))).map Grid.toRows)
private def box12112_13_gram141_run0 : Option (Grid 12) := box12112_13_gram141_run0Rows.map Grid.ofRows
private theorem box12112_13_gram141_run0_eq : (box12112_13_gram140_left.bind (run row12112Orientation.signs 12 0xb37672857632753271327285753272857283863275322130)) = box12112_13_gram141_run0 := by decide +kernel

private theorem box12112_13_gram141_run : box12112_13_gram140_left.bind (run row12112Orientation.signs 12 0xb37672857632753271327285753272857283863275322130) = box12112_13_gram141_run0 :=
  box12112_13_gram141_run0_eq

private def box12112_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram141_run0 0 0 3 6 (-27233521712217) false).map Grid.toRows)
private def box12112_13_gram141_left : Option (Grid 12) := box12112_13_gram141_leftRows.map Grid.ofRows
private theorem box12112_13_gram141_left_eq : splitChild? row12112Orientation.signs box12112_13_gram141_run0 0 0 3 6 (-27233521712217) false = box12112_13_gram141_left := by decide +kernel

private def box12112_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram141_run0 0 0 3 6 (-27233521712217) true).map Grid.toRows)
private def box12112_13_gram141_right : Option (Grid 12) := box12112_13_gram141_rightRows.map Grid.ofRows
private theorem box12112_13_gram141_right_eq : splitChild? row12112Orientation.signs box12112_13_gram141_run0 0 0 3 6 (-27233521712217) true = box12112_13_gram141_right := by decide +kernel

private def box12112_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram141_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b5638163b372b132b361b1a5b563b263b372b132b263b1635163b372b263b372b263b372a194b2636197b37691767683863265326132))).map Grid.toRows)
private def box12112_13_gram142_run0 : Option (Grid 12) := box12112_13_gram142_run0Rows.map Grid.ofRows
private theorem box12112_13_gram142_run0_eq : (box12112_13_gram141_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b5638163b372b132b361b1a5b563b263b372b132b263b1635163b372b263b372b263b372a194b2636197b37691767683863265326132)) = box12112_13_gram142_run0 := by decide +kernel

private theorem box12112_13_gram142_run : box12112_13_gram141_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b5638163b372b132b361b1a5b563b263b372b132b263b1635163b372b263b372b263b372a194b2636197b37691767683863265326132) = box12112_13_gram142_run0 :=
  box12112_13_gram142_run0_eq

def box12112_13_gram142 : Tree 12 := .close 32 0x51baa1b8a8b5b1a5b873b5638163b372b132b361b1a5b563b263b372b132b263b1635163b372b263b372b263b372a194b2636197b37691767683863265326132
private theorem box12112_13_gram142_checked : box12112_13_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram142_run (by decide +kernel)

private def box12112_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram141_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372a152a2b1a721b32151ba9176b1a5a285a1949783b563b263b1635163b372b1329176a8b59365b863b563b263b1639582b3729271619791769783b263b3729365b2639582b37292716197928691767683b2638652763265326132))).map Grid.toRows)
private def box12112_13_gram143_run0 : Option (Grid 12) := box12112_13_gram143_run0Rows.map Grid.ofRows
private theorem box12112_13_gram143_run0_eq : (box12112_13_gram141_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372a152a2b1a721b32151ba9176b1a5a285a1949783b563b263b1635163b372b1329176a8b59365b863b563b263b1639582b3729271619791769783b263b3729365b2639582b37292716197928691767683b2638652763265326132)) = box12112_13_gram143_run0 := by decide +kernel

private def box12112_13_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram143_run0.bind (run row12112Orientation.signs 19 0x51baa1b7b1a5a194b563b372a152a2b1a721b32151ba9176b1a5a285a1949783b563b263b163))).map Grid.toRows)
private def box12112_13_gram143_run32 : Option (Grid 12) := box12112_13_gram143_run32Rows.map Grid.ofRows
private theorem box12112_13_gram143_run32_eq : (box12112_13_gram143_run0.bind (run row12112Orientation.signs 19 0x51baa1b7b1a5a194b563b372a152a2b1a721b32151ba9176b1a5a285a1949783b563b263b163)) = box12112_13_gram143_run32 := by decide +kernel

private theorem box12112_13_gram143_run : box12112_13_gram141_right.bind (run row12112Orientation.signs 51 0x51baa1b7b1a5a194b563b372a152a2b1a721b32151ba9176b1a5a285a1949783b563b263b1635163b372b1329176a8b59365b863b563b263b1639582b3729271619791769783b263b3729365b2639582b37292716197928691767683b2638652763265326132) = box12112_13_gram143_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x51baa1b7b1a5a194b563b372a152a2b1a721b32151ba9176b1a5a285a1949783b563b263b1635163b372b1329176a8b59365b863b563b263b1639582b3729271619791769783b263b3729365b2639582b37292716197928691767683b2638652763265326132 box12112_13_gram143_run0_eq (box12112_13_gram143_run32_eq)

def box12112_13_gram143 : Tree 12 := .close 51 0x51baa1b7b1a5a194b563b372a152a2b1a721b32151ba9176b1a5a285a1949783b563b263b1635163b372b1329176a8b59365b863b563b263b1639582b3729271619791769783b263b3729365b2639582b37292716197928691767683b2638652763265326132
private theorem box12112_13_gram143_checked : box12112_13_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram143_run (by decide +kernel)

def box12112_13_gram141 : Tree 12 := .split 12 0xb37672857632753271327285753272857283863275322130 3 6 (-27233521712217) box12112_13_gram142 box12112_13_gram143
private theorem box12112_13_gram141_checked : box12112_13_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram141_run box12112_13_gram141_left_eq box12112_13_gram141_right_eq box12112_13_gram142_checked box12112_13_gram143_checked

private def box12112_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram140_right.bind (run row12112Orientation.signs 16 0x1063603232616321619771969783768391839362863276328132613292712130))).map Grid.toRows)
private def box12112_13_gram144_run0 : Option (Grid 12) := box12112_13_gram144_run0Rows.map Grid.ofRows
private theorem box12112_13_gram144_run0_eq : (box12112_13_gram140_right.bind (run row12112Orientation.signs 16 0x1063603232616321619771969783768391839362863276328132613292712130)) = box12112_13_gram144_run0 := by decide +kernel

private theorem box12112_13_gram144_run : box12112_13_gram140_right.bind (run row12112Orientation.signs 16 0x1063603232616321619771969783768391839362863276328132613292712130) = box12112_13_gram144_run0 :=
  box12112_13_gram144_run0_eq

def box12112_13_gram144 : Tree 12 := .close 16 0x1063603232616321619771969783768391839362863276328132613292712130
private theorem box12112_13_gram144_checked : box12112_13_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram140_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram144_run (by decide +kernel)

def box12112_13_gram140 : Tree 12 := .split 8 0x71327285917275327285753292868652 2 3 (27391147998328) box12112_13_gram141 box12112_13_gram144
private theorem box12112_13_gram140_checked : box12112_13_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram138_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram140_run box12112_13_gram140_left_eq box12112_13_gram140_right_eq box12112_13_gram141_checked box12112_13_gram144_checked

def box12112_13_gram138 : Tree 12 := .split 5 0x93628632653261326032 2 8 (-171542280333922) box12112_13_gram139 box12112_13_gram140
private theorem box12112_13_gram138_checked : box12112_13_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram137_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram138_run box12112_13_gram138_left_eq box12112_13_gram138_right_eq box12112_13_gram139_checked box12112_13_gram140_checked

private def box12112_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram137_right.bind (run row12112Orientation.signs 4 0xb387b86365326132))).map Grid.toRows)
private def box12112_13_gram145_run0 : Option (Grid 12) := box12112_13_gram145_run0Rows.map Grid.ofRows
private theorem box12112_13_gram145_run0_eq : (box12112_13_gram137_right.bind (run row12112Orientation.signs 4 0xb387b86365326132)) = box12112_13_gram145_run0 := by decide +kernel

private theorem box12112_13_gram145_run : box12112_13_gram137_right.bind (run row12112Orientation.signs 4 0xb387b86365326132) = box12112_13_gram145_run0 :=
  box12112_13_gram145_run0_eq

private def box12112_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram145_run0 0 0 2 8 (-171542280333922) false).map Grid.toRows)
private def box12112_13_gram145_left : Option (Grid 12) := box12112_13_gram145_leftRows.map Grid.ofRows
private theorem box12112_13_gram145_left_eq : splitChild? row12112Orientation.signs box12112_13_gram145_run0 0 0 2 8 (-171542280333922) false = box12112_13_gram145_left := by decide +kernel

private def box12112_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram145_run0 0 0 2 8 (-171542280333922) true).map Grid.toRows)
private def box12112_13_gram145_right : Option (Grid 12) := box12112_13_gram145_rightRows.map Grid.ofRows
private theorem box12112_13_gram145_right_eq : splitChild? row12112Orientation.signs box12112_13_gram145_run0 0 0 2 8 (-171542280333922) true = box12112_13_gram145_right := by decide +kernel

private def box12112_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram145_left.bind (run row12112Orientation.signs 32 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941a7219183b26351632163b372a1728132713270328491a721619781969176a2857285a8759365906581939783b26321639582a17276327532713292716031a7216197b387a2857285a8759365a194b173b863a7b29582b372917276327532653271329271b38792867285768375837283b8637563865353825082863281328032))).map Grid.toRows)
private def box12112_13_gram146_run0 : Option (Grid 12) := box12112_13_gram146_run0Rows.map Grid.ofRows
private theorem box12112_13_gram146_run0_eq : (box12112_13_gram145_left.bind (run row12112Orientation.signs 32 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941a7219183b26351632163b372a1728132713270328491a721619781969176a2857285a8759365906581939783b26321639582a17276327532713292716031a7216197b387a2857285a8759365a194b173b863a7b29582b372917276327532653271329271b38792867285768375837283b8637563865353825082863281328032)) = box12112_13_gram146_run0 := by decide +kernel

private def box12112_13_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram146_run0.bind (run row12112Orientation.signs 32 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941a7219183b26351632163b372a1728132713270328491a721619781969176a2857285a8759365906581939783b26321639582a17276327532713292716031a721))).map Grid.toRows)
private def box12112_13_gram146_run32 : Option (Grid 12) := box12112_13_gram146_run32Rows.map Grid.ofRows
private theorem box12112_13_gram146_run32_eq : (box12112_13_gram146_run0.bind (run row12112Orientation.signs 32 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941a7219183b26351632163b372a1728132713270328491a721619781969176a2857285a8759365906581939783b26321639582a17276327532713292716031a721)) = box12112_13_gram146_run32 := by decide +kernel

private def box12112_13_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram146_run32.bind (run row12112Orientation.signs 32 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941))).map Grid.toRows)
private def box12112_13_gram146_run64 : Option (Grid 12) := box12112_13_gram146_run64Rows.map Grid.ofRows
private theorem box12112_13_gram146_run64_eq : (box12112_13_gram146_run32.bind (run row12112Orientation.signs 32 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941)) = box12112_13_gram146_run64 := by decide +kernel

private def box12112_13_gram146_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram146_run64.bind (run row12112Orientation.signs 18 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5))).map Grid.toRows)
private def box12112_13_gram146_run96 : Option (Grid 12) := box12112_13_gram146_run96Rows.map Grid.ofRows
private theorem box12112_13_gram146_run96_eq : (box12112_13_gram146_run64.bind (run row12112Orientation.signs 18 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5)) = box12112_13_gram146_run96 := by decide +kernel

private theorem box12112_13_gram146_run : box12112_13_gram145_left.bind (run row12112Orientation.signs 114 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941a7219183b26351632163b372a1728132713270328491a721619781969176a2857285a8759365906581939783b26321639582a17276327532713292716031a7216197b387a2857285a8759365a194b173b863a7b29582b372917276327532653271329271b38792867285768375837283b8637563865353825082863281328032) = box12112_13_gram146_run96 :=
  run_from_eq row12112Orientation.signs 32 82 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941a7219183b26351632163b372a1728132713270328491a721619781969176a2857285a8759365906581939783b26321639582a17276327532713292716031a7216197b387a2857285a8759365a194b173b863a7b29582b372917276327532653271329271b38792867285768375837283b8637563865353825082863281328032 box12112_13_gram146_run0_eq (run_from_eq row12112Orientation.signs 32 50 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941a7219183b26351632163b372a1728132713270328491a721619781969176a2857285a8759365906581939783b26321639582a17276327532713292716031a721 box12112_13_gram146_run32_eq (run_from_eq row12112Orientation.signs 32 18 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941 box12112_13_gram146_run64_eq (box12112_13_gram146_run96_eq)))

def box12112_13_gram146 : Tree 12 := .close 114 0xa253a243a3b2b372a372b342a342a2514251a3214321a32054ba51baa1b7b4964296b1a5a194b563b263b16351632163b972b3726481a051a941a7218490a3b761979065a19497839183b263b372a1727632b1328132713284914081927190714051a941a7219183b26351632163b372a1728132713270328491a721619781969176a2857285a8759365906581939783b26321639582a17276327532713292716031a7216197b387a2857285a8759365a194b173b863a7b29582b372917276327532653271329271b38792867285768375837283b8637563865353825082863281328032
private theorem box12112_13_gram146_checked : box12112_13_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram146_run (by decide +kernel)

private def box12112_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram145_right.bind (run row12112Orientation.signs 11 0xb3769172763272857532728575329286768350828652))).map Grid.toRows)
private def box12112_13_gram147_run0 : Option (Grid 12) := box12112_13_gram147_run0Rows.map Grid.ofRows
private theorem box12112_13_gram147_run0_eq : (box12112_13_gram145_right.bind (run row12112Orientation.signs 11 0xb3769172763272857532728575329286768350828652)) = box12112_13_gram147_run0 := by decide +kernel

private theorem box12112_13_gram147_run : box12112_13_gram145_right.bind (run row12112Orientation.signs 11 0xb3769172763272857532728575329286768350828652) = box12112_13_gram147_run0 :=
  box12112_13_gram147_run0_eq

private def box12112_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram147_run0 0 0 2 3 (27391147998328) false).map Grid.toRows)
private def box12112_13_gram147_left : Option (Grid 12) := box12112_13_gram147_leftRows.map Grid.ofRows
private theorem box12112_13_gram147_left_eq : splitChild? row12112Orientation.signs box12112_13_gram147_run0 0 0 2 3 (27391147998328) false = box12112_13_gram147_left := by decide +kernel

private def box12112_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram147_run0 0 0 2 3 (27391147998328) true).map Grid.toRows)
private def box12112_13_gram147_right : Option (Grid 12) := box12112_13_gram147_rightRows.map Grid.ofRows
private theorem box12112_13_gram147_right_eq : splitChild? row12112Orientation.signs box12112_13_gram147_run0 0 0 2 3 (27391147998328) true = box12112_13_gram147_right := by decide +kernel

private def box12112_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram147_left.bind (run row12112Orientation.signs 30 0x3041436554bab563b372b4324251431054bab563b263b372405154bab563b263b372b263b372b263b37242107285b263516350627532653251322130))).map Grid.toRows)
private def box12112_13_gram148_run0 : Option (Grid 12) := box12112_13_gram148_run0Rows.map Grid.ofRows
private theorem box12112_13_gram148_run0_eq : (box12112_13_gram147_left.bind (run row12112Orientation.signs 30 0x3041436554bab563b372b4324251431054bab563b263b372405154bab563b263b372b263b372b263b37242107285b263516350627532653251322130)) = box12112_13_gram148_run0 := by decide +kernel

private theorem box12112_13_gram148_run : box12112_13_gram147_left.bind (run row12112Orientation.signs 30 0x3041436554bab563b372b4324251431054bab563b263b372405154bab563b263b372b263b372b263b37242107285b263516350627532653251322130) = box12112_13_gram148_run0 :=
  box12112_13_gram148_run0_eq

def box12112_13_gram148 : Tree 12 := .close 30 0x3041436554bab563b372b4324251431054bab563b263b372405154bab563b263b372b263b372b263b37242107285b263516350627532653251322130
private theorem box12112_13_gram148_checked : box12112_13_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram148_run (by decide +kernel)

private def box12112_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram147_right.bind (run row12112Orientation.signs 32 0x946164316480439861988196918380739362703286918491439172817081927161978196928697837683728391839362865286326532813271326132603292712130))).map Grid.toRows)
private def box12112_13_gram149_run0 : Option (Grid 12) := box12112_13_gram149_run0Rows.map Grid.ofRows
private theorem box12112_13_gram149_run0_eq : (box12112_13_gram147_right.bind (run row12112Orientation.signs 32 0x946164316480439861988196918380739362703286918491439172817081927161978196928697837683728391839362865286326532813271326132603292712130)) = box12112_13_gram149_run0 := by decide +kernel

private def box12112_13_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram149_run0.bind (run row12112Orientation.signs 1 0x9461))).map Grid.toRows)
private def box12112_13_gram149_run32 : Option (Grid 12) := box12112_13_gram149_run32Rows.map Grid.ofRows
private theorem box12112_13_gram149_run32_eq : (box12112_13_gram149_run0.bind (run row12112Orientation.signs 1 0x9461)) = box12112_13_gram149_run32 := by decide +kernel

private theorem box12112_13_gram149_run : box12112_13_gram147_right.bind (run row12112Orientation.signs 33 0x946164316480439861988196918380739362703286918491439172817081927161978196928697837683728391839362865286326532813271326132603292712130) = box12112_13_gram149_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x946164316480439861988196918380739362703286918491439172817081927161978196928697837683728391839362865286326532813271326132603292712130 box12112_13_gram149_run0_eq (box12112_13_gram149_run32_eq)

def box12112_13_gram149 : Tree 12 := .close 33 0x946164316480439861988196918380739362703286918491439172817081927161978196928697837683728391839362865286326532813271326132603292712130
private theorem box12112_13_gram149_checked : box12112_13_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram149_run (by decide +kernel)

def box12112_13_gram147 : Tree 12 := .split 11 0xb3769172763272857532728575329286768350828652 2 3 (27391147998328) box12112_13_gram148 box12112_13_gram149
private theorem box12112_13_gram147_checked : box12112_13_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram145_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram147_run box12112_13_gram147_left_eq box12112_13_gram147_right_eq box12112_13_gram148_checked box12112_13_gram149_checked

def box12112_13_gram145 : Tree 12 := .split 4 0xb387b86365326132 2 8 (-171542280333922) box12112_13_gram146 box12112_13_gram147
private theorem box12112_13_gram145_checked : box12112_13_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram137_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram145_run box12112_13_gram145_left_eq box12112_13_gram145_right_eq box12112_13_gram146_checked box12112_13_gram147_checked

def box12112_13_gram137 : Tree 12 := .split 4 0x9271728386322130 3 6 (-21243586937877) box12112_13_gram138 box12112_13_gram145
private theorem box12112_13_gram137_checked : box12112_13_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram136_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram137_run box12112_13_gram137_left_eq box12112_13_gram137_right_eq box12112_13_gram138_checked box12112_13_gram145_checked

private def box12112_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram136_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_13_gram150_run0 : Option (Grid 12) := box12112_13_gram150_run0Rows.map Grid.ofRows
private theorem box12112_13_gram150_run0_eq : (box12112_13_gram136_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130)) = box12112_13_gram150_run0 := by decide +kernel

private theorem box12112_13_gram150_run : box12112_13_gram136_right.bind (run row12112Orientation.signs 11 0x61988196918393628152863281326132513292712130) = box12112_13_gram150_run0 :=
  box12112_13_gram150_run0_eq

def box12112_13_gram150 : Tree 12 := .close 11 0x61988196918393628152863281326132513292712130
private theorem box12112_13_gram150_checked : box12112_13_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram136_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram150_run (by decide +kernel)

def box12112_13_gram136 : Tree 12 := .split 1 0x7285 2 3 (34177183659594) box12112_13_gram137 box12112_13_gram150
private theorem box12112_13_gram136_checked : box12112_13_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram134_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram136_run box12112_13_gram136_left_eq box12112_13_gram136_right_eq box12112_13_gram137_checked box12112_13_gram150_checked

def box12112_13_gram134 : Tree 12 := .split 8 0x75637683867351635162863265326132 2 8 (-183152831718296) box12112_13_gram135 box12112_13_gram136
private theorem box12112_13_gram134_checked : box12112_13_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram134_run box12112_13_gram134_left_eq box12112_13_gram134_right_eq box12112_13_gram135_checked box12112_13_gram136_checked

private def box12112_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram133_right.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_13_gram151_run0 : Option (Grid 12) := box12112_13_gram151_run0Rows.map Grid.ofRows
private theorem box12112_13_gram151_run0_eq : (box12112_13_gram133_right.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_13_gram151_run0 := by decide +kernel

private theorem box12112_13_gram151_run : box12112_13_gram133_right.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_13_gram151_run0 :=
  box12112_13_gram151_run0_eq

private def box12112_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram151_run0 0 0 2 8 (-183152831718296) false).map Grid.toRows)
private def box12112_13_gram151_left : Option (Grid 12) := box12112_13_gram151_leftRows.map Grid.ofRows
private theorem box12112_13_gram151_left_eq : splitChild? row12112Orientation.signs box12112_13_gram151_run0 0 0 2 8 (-183152831718296) false = box12112_13_gram151_left := by decide +kernel

private def box12112_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram151_run0 0 0 2 8 (-183152831718296) true).map Grid.toRows)
private def box12112_13_gram151_right : Option (Grid 12) := box12112_13_gram151_rightRows.map Grid.ofRows
private theorem box12112_13_gram151_right_eq : splitChild? row12112Orientation.signs box12112_13_gram151_run0 0 0 2 8 (-183152831718296) true = box12112_13_gram151_right := by decide +kernel

private def box12112_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram151_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_13_gram152_run0 : Option (Grid 12) := box12112_13_gram152_run0Rows.map Grid.ofRows
private theorem box12112_13_gram152_run0_eq : (box12112_13_gram151_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_13_gram152_run0 := by decide +kernel

private theorem box12112_13_gram152_run : box12112_13_gram151_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_13_gram152_run0 :=
  box12112_13_gram152_run0_eq

def box12112_13_gram152 : Tree 12 := .close 1 0x8120
private theorem box12112_13_gram152_checked : box12112_13_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram152_run (by decide +kernel)

private def box12112_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram151_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_13_gram153_run0 : Option (Grid 12) := box12112_13_gram153_run0Rows.map Grid.ofRows
private theorem box12112_13_gram153_run0_eq : (box12112_13_gram151_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_13_gram153_run0 := by decide +kernel

private theorem box12112_13_gram153_run : box12112_13_gram151_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_13_gram153_run0 :=
  box12112_13_gram153_run0_eq

private def box12112_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram153_run0 0 0 2 3 (34177183659594) false).map Grid.toRows)
private def box12112_13_gram153_left : Option (Grid 12) := box12112_13_gram153_leftRows.map Grid.ofRows
private theorem box12112_13_gram153_left_eq : splitChild? row12112Orientation.signs box12112_13_gram153_run0 0 0 2 3 (34177183659594) false = box12112_13_gram153_left := by decide +kernel

private def box12112_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram153_run0 0 0 2 3 (34177183659594) true).map Grid.toRows)
private def box12112_13_gram153_right : Option (Grid 12) := box12112_13_gram153_rightRows.map Grid.ofRows
private theorem box12112_13_gram153_right_eq : splitChild? row12112Orientation.signs box12112_13_gram153_run0 0 0 2 3 (34177183659594) true = box12112_13_gram153_right := by decide +kernel

private def box12112_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram153_left.bind (run row12112Orientation.signs 3 0x421072832130))).map Grid.toRows)
private def box12112_13_gram154_run0 : Option (Grid 12) := box12112_13_gram154_run0Rows.map Grid.ofRows
private theorem box12112_13_gram154_run0_eq : (box12112_13_gram153_left.bind (run row12112Orientation.signs 3 0x421072832130)) = box12112_13_gram154_run0 := by decide +kernel

private theorem box12112_13_gram154_run : box12112_13_gram153_left.bind (run row12112Orientation.signs 3 0x421072832130) = box12112_13_gram154_run0 :=
  box12112_13_gram154_run0_eq

private def box12112_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram154_run0 0 0 3 6 (2716152159483) false).map Grid.toRows)
private def box12112_13_gram154_left : Option (Grid 12) := box12112_13_gram154_leftRows.map Grid.ofRows
private theorem box12112_13_gram154_left_eq : splitChild? row12112Orientation.signs box12112_13_gram154_run0 0 0 3 6 (2716152159483) false = box12112_13_gram154_left := by decide +kernel

private def box12112_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram154_run0 0 0 3 6 (2716152159483) true).map Grid.toRows)
private def box12112_13_gram154_right : Option (Grid 12) := box12112_13_gram154_rightRows.map Grid.ofRows
private theorem box12112_13_gram154_right_eq : splitChild? row12112Orientation.signs box12112_13_gram154_run0 0 0 3 6 (2716152159483) true = box12112_13_gram154_right := by decide +kernel

private def box12112_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram154_left.bind (run row12112Orientation.signs 3 0x516365326132))).map Grid.toRows)
private def box12112_13_gram155_run0 : Option (Grid 12) := box12112_13_gram155_run0Rows.map Grid.ofRows
private theorem box12112_13_gram155_run0_eq : (box12112_13_gram154_left.bind (run row12112Orientation.signs 3 0x516365326132)) = box12112_13_gram155_run0 := by decide +kernel

private theorem box12112_13_gram155_run : box12112_13_gram154_left.bind (run row12112Orientation.signs 3 0x516365326132) = box12112_13_gram155_run0 :=
  box12112_13_gram155_run0_eq

private def box12112_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram155_run0 0 0 2 8 (-171542280333922) false).map Grid.toRows)
private def box12112_13_gram155_left : Option (Grid 12) := box12112_13_gram155_leftRows.map Grid.ofRows
private theorem box12112_13_gram155_left_eq : splitChild? row12112Orientation.signs box12112_13_gram155_run0 0 0 2 8 (-171542280333922) false = box12112_13_gram155_left := by decide +kernel

private def box12112_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram155_run0 0 0 2 8 (-171542280333922) true).map Grid.toRows)
private def box12112_13_gram155_right : Option (Grid 12) := box12112_13_gram155_rightRows.map Grid.ofRows
private theorem box12112_13_gram155_right_eq : splitChild? row12112Orientation.signs box12112_13_gram155_run0 0 0 2 8 (-171542280333922) true = box12112_13_gram155_right := by decide +kernel

private def box12112_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram155_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b563b163b37251bab1a59365a1949183b563b263b16351639582b372b172a1729271a72161979365a194b263b372a17291727632713295869286a2857285a875b165b5637563b2638653a7b26532b38776837283b863538286328132))).map Grid.toRows)
private def box12112_13_gram156_run0 : Option (Grid 12) := box12112_13_gram156_run0Rows.map Grid.ofRows
private theorem box12112_13_gram156_run0_eq : (box12112_13_gram155_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b563b163b37251bab1a59365a1949183b563b263b16351639582b372b172a1729271a72161979365a194b263b372a17291727632713295869286a2857285a875b165b5637563b2638653a7b26532b38776837283b863538286328132)) = box12112_13_gram156_run0 := by decide +kernel

private def box12112_13_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram156_run0.bind (run row12112Orientation.signs 19 0x51baa1b7b1a5a1949183b563b163b37251bab1a59365a1949183b563b263b16351639582b372))).map Grid.toRows)
private def box12112_13_gram156_run32 : Option (Grid 12) := box12112_13_gram156_run32Rows.map Grid.ofRows
private theorem box12112_13_gram156_run32_eq : (box12112_13_gram156_run0.bind (run row12112Orientation.signs 19 0x51baa1b7b1a5a1949183b563b163b37251bab1a59365a1949183b563b263b16351639582b372)) = box12112_13_gram156_run32 := by decide +kernel

private theorem box12112_13_gram156_run : box12112_13_gram155_left.bind (run row12112Orientation.signs 51 0x51baa1b7b1a5a1949183b563b163b37251bab1a59365a1949183b563b263b16351639582b372b172a1729271a72161979365a194b263b372a17291727632713295869286a2857285a875b165b5637563b2638653a7b26532b38776837283b863538286328132) = box12112_13_gram156_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x51baa1b7b1a5a1949183b563b163b37251bab1a59365a1949183b563b263b16351639582b372b172a1729271a72161979365a194b263b372a17291727632713295869286a2857285a875b165b5637563b2638653a7b26532b38776837283b863538286328132 box12112_13_gram156_run0_eq (box12112_13_gram156_run32_eq)

def box12112_13_gram156 : Tree 12 := .close 51 0x51baa1b7b1a5a1949183b563b163b37251bab1a59365a1949183b563b263b16351639582b372b172a1729271a72161979365a194b263b372a17291727632713295869286a2857285a875b165b5637563b2638653a7b26532b38776837283b863538286328132
private theorem box12112_13_gram156_checked : box12112_13_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram156_run (by decide +kernel)

private def box12112_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram155_right.bind (run row12112Orientation.signs 25 0xb372405154bab563b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372753272857532b165b2635082))).map Grid.toRows)
private def box12112_13_gram157_run0 : Option (Grid 12) := box12112_13_gram157_run0Rows.map Grid.ofRows
private theorem box12112_13_gram157_run0_eq : (box12112_13_gram155_right.bind (run row12112Orientation.signs 25 0xb372405154bab563b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372753272857532b165b2635082)) = box12112_13_gram157_run0 := by decide +kernel

private theorem box12112_13_gram157_run : box12112_13_gram155_right.bind (run row12112Orientation.signs 25 0xb372405154bab563b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372753272857532b165b2635082) = box12112_13_gram157_run0 :=
  box12112_13_gram157_run0_eq

private def box12112_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram157_run0 0 0 2 3 (27391147998328) false).map Grid.toRows)
private def box12112_13_gram157_left : Option (Grid 12) := box12112_13_gram157_leftRows.map Grid.ofRows
private theorem box12112_13_gram157_left_eq : splitChild? row12112Orientation.signs box12112_13_gram157_run0 0 0 2 3 (27391147998328) false = box12112_13_gram157_left := by decide +kernel

private def box12112_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram157_run0 0 0 2 3 (27391147998328) true).map Grid.toRows)
private def box12112_13_gram157_right : Option (Grid 12) := box12112_13_gram157_rightRows.map Grid.ofRows
private theorem box12112_13_gram157_right_eq : splitChild? row12112Orientation.signs box12112_13_gram157_run0 0 0 2 3 (27391147998328) true = box12112_13_gram157_right := by decide +kernel

private def box12112_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram157_left.bind (run row12112Orientation.signs 32 0x61949174918374b29362b43274329271743164314231431043b2b432713242514051421054ba7283b563b26381635163b37250626532b4326132425121304310))).map Grid.toRows)
private def box12112_13_gram158_run0 : Option (Grid 12) := box12112_13_gram158_run0Rows.map Grid.ofRows
private theorem box12112_13_gram158_run0_eq : (box12112_13_gram157_left.bind (run row12112Orientation.signs 32 0x61949174918374b29362b43274329271743164314231431043b2b432713242514051421054ba7283b563b26381635163b37250626532b4326132425121304310)) = box12112_13_gram158_run0 := by decide +kernel

private theorem box12112_13_gram158_run : box12112_13_gram157_left.bind (run row12112Orientation.signs 32 0x61949174918374b29362b43274329271743164314231431043b2b432713242514051421054ba7283b563b26381635163b37250626532b4326132425121304310) = box12112_13_gram158_run0 :=
  box12112_13_gram158_run0_eq

def box12112_13_gram158 : Tree 12 := .close 32 0x61949174918374b29362b43274329271743164314231431043b2b432713242514051421054ba7283b563b26381635163b37250626532b4326132425121304310
private theorem box12112_13_gram158_checked : box12112_13_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram158_run (by decide +kernel)

private def box12112_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram157_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_13_gram159_run0 : Option (Grid 12) := box12112_13_gram159_run0Rows.map Grid.ofRows
private theorem box12112_13_gram159_run0_eq : (box12112_13_gram157_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_13_gram159_run0 := by decide +kernel

private theorem box12112_13_gram159_run : box12112_13_gram157_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_13_gram159_run0 :=
  box12112_13_gram159_run0_eq

def box12112_13_gram159 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_13_gram159_checked : box12112_13_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram159_run (by decide +kernel)

def box12112_13_gram157 : Tree 12 := .split 25 0xb372405154bab563b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372753272857532b165b2635082 2 3 (27391147998328) box12112_13_gram158 box12112_13_gram159
private theorem box12112_13_gram157_checked : box12112_13_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram155_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram157_run box12112_13_gram157_left_eq box12112_13_gram157_right_eq box12112_13_gram158_checked box12112_13_gram159_checked

def box12112_13_gram155 : Tree 12 := .split 3 0x516365326132 2 8 (-171542280333922) box12112_13_gram156 box12112_13_gram157
private theorem box12112_13_gram155_checked : box12112_13_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram155_run box12112_13_gram155_left_eq box12112_13_gram155_right_eq box12112_13_gram156_checked box12112_13_gram157_checked

private def box12112_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram154_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b1657563b263a05251635062763265326132))).map Grid.toRows)
private def box12112_13_gram160_run0 : Option (Grid 12) := box12112_13_gram160_run0Rows.map Grid.ofRows
private theorem box12112_13_gram160_run0_eq : (box12112_13_gram154_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b1657563b263a05251635062763265326132)) = box12112_13_gram160_run0 := by decide +kernel

private theorem box12112_13_gram160_run : box12112_13_gram154_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b1657563b263a05251635062763265326132) = box12112_13_gram160_run0 :=
  box12112_13_gram160_run0_eq

private def box12112_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram160_run0 0 0 2 8 (-171542280333922) false).map Grid.toRows)
private def box12112_13_gram160_left : Option (Grid 12) := box12112_13_gram160_leftRows.map Grid.ofRows
private theorem box12112_13_gram160_left_eq : splitChild? row12112Orientation.signs box12112_13_gram160_run0 0 0 2 8 (-171542280333922) false = box12112_13_gram160_left := by decide +kernel

private def box12112_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram160_run0 0 0 2 8 (-171542280333922) true).map Grid.toRows)
private def box12112_13_gram160_right : Option (Grid 12) := box12112_13_gram160_rightRows.map Grid.ofRows
private theorem box12112_13_gram160_right_eq : splitChild? row12112Orientation.signs box12112_13_gram160_run0 0 0 2 8 (-171542280333922) true = box12112_13_gram160_right := by decide +kernel

private def box12112_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram160_left.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b372a1729172b432b13271324251a721a150431054baa2b8a0b89286a8b5a7b5a28572859265a194b5637563b2635163b0638653b37291728062b83265327132405154ba95869286a8b57285768375837283b563b263516386535382b0825082b372b8328632))).map Grid.toRows)
private def box12112_13_gram161_run0 : Option (Grid 12) := box12112_13_gram161_run0Rows.map Grid.ofRows
private theorem box12112_13_gram161_run0_eq : (box12112_13_gram160_left.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563b372a1729172b432b13271324251a721a150431054baa2b8a0b89286a8b5a7b5a28572859265a194b5637563b2635163b0638653b37291728062b83265327132405154ba95869286a8b57285768375837283b563b263516386535382b0825082b372b8328632)) = box12112_13_gram161_run0 := by decide +kernel

private def box12112_13_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram161_run0.bind (run row12112Orientation.signs 23 0x51bab1a4a194b563b372a1729172b432b13271324251a721a150431054baa2b8a0b89286a8b5a7b5a28572859265))).map Grid.toRows)
private def box12112_13_gram161_run32 : Option (Grid 12) := box12112_13_gram161_run32Rows.map Grid.ofRows
private theorem box12112_13_gram161_run32_eq : (box12112_13_gram161_run0.bind (run row12112Orientation.signs 23 0x51bab1a4a194b563b372a1729172b432b13271324251a721a150431054baa2b8a0b89286a8b5a7b5a28572859265)) = box12112_13_gram161_run32 := by decide +kernel

private theorem box12112_13_gram161_run : box12112_13_gram160_left.bind (run row12112Orientation.signs 55 0x51bab1a4a194b563b372a1729172b432b13271324251a721a150431054baa2b8a0b89286a8b5a7b5a28572859265a194b5637563b2635163b0638653b37291728062b83265327132405154ba95869286a8b57285768375837283b563b263516386535382b0825082b372b8328632) = box12112_13_gram161_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x51bab1a4a194b563b372a1729172b432b13271324251a721a150431054baa2b8a0b89286a8b5a7b5a28572859265a194b5637563b2635163b0638653b37291728062b83265327132405154ba95869286a8b57285768375837283b563b263516386535382b0825082b372b8328632 box12112_13_gram161_run0_eq (box12112_13_gram161_run32_eq)

def box12112_13_gram161 : Tree 12 := .close 55 0x51bab1a4a194b563b372a1729172b432b13271324251a721a150431054baa2b8a0b89286a8b5a7b5a28572859265a194b5637563b2635163b0638653b37291728062b83265327132405154ba95869286a8b57285768375837283b563b263516386535382b0825082b372b8328632
private theorem box12112_13_gram161_checked : box12112_13_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram160_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram161_run (by decide +kernel)

private def box12112_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram160_right.bind (run row12112Orientation.signs 32 0xa254a2b35463b26342636432a3414231431054ba4365a154b43242314031431054baa3b64365b563b43242514051431054bab372b43242514051431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372))).map Grid.toRows)
private def box12112_13_gram162_run0 : Option (Grid 12) := box12112_13_gram162_run0Rows.map Grid.ofRows
private theorem box12112_13_gram162_run0_eq : (box12112_13_gram160_right.bind (run row12112Orientation.signs 32 0xa254a2b35463b26342636432a3414231431054ba4365a154b43242314031431054baa3b64365b563b43242514051431054bab372b43242514051431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372)) = box12112_13_gram162_run0 := by decide +kernel

private def box12112_13_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram162_run0.bind (run row12112Orientation.signs 13 0xa254a2b35463b26342636432a3414231431054ba4365a154b432))).map Grid.toRows)
private def box12112_13_gram162_run32 : Option (Grid 12) := box12112_13_gram162_run32Rows.map Grid.ofRows
private theorem box12112_13_gram162_run32_eq : (box12112_13_gram162_run0.bind (run row12112Orientation.signs 13 0xa254a2b35463b26342636432a3414231431054ba4365a154b432)) = box12112_13_gram162_run32 := by decide +kernel

private theorem box12112_13_gram162_run : box12112_13_gram160_right.bind (run row12112Orientation.signs 45 0xa254a2b35463b26342636432a3414231431054ba4365a154b43242314031431054baa3b64365b563b43242514051431054bab372b43242514051431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372) = box12112_13_gram162_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa254a2b35463b26342636432a3414231431054ba4365a154b43242314031431054baa3b64365b563b43242514051431054bab372b43242514051431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372 box12112_13_gram162_run0_eq (box12112_13_gram162_run32_eq)

def box12112_13_gram162 : Tree 12 := .close 45 0xa254a2b35463b26342636432a3414231431054ba4365a154b43242314031431054baa3b64365b563b43242514051431054bab372b43242514051431054bab563b263b372405154ba7285b563b263b37275327285b2635082b372
private theorem box12112_13_gram162_checked : box12112_13_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram162_run (by decide +kernel)

def box12112_13_gram160 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b1657563b263a05251635062763265326132 2 8 (-171542280333922) box12112_13_gram161 box12112_13_gram162
private theorem box12112_13_gram160_checked : box12112_13_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram154_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram160_run box12112_13_gram160_left_eq box12112_13_gram160_right_eq box12112_13_gram161_checked box12112_13_gram162_checked

def box12112_13_gram154 : Tree 12 := .split 3 0x421072832130 3 6 (2716152159483) box12112_13_gram155 box12112_13_gram160
private theorem box12112_13_gram154_checked : box12112_13_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram153_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram154_run box12112_13_gram154_left_eq box12112_13_gram154_right_eq box12112_13_gram155_checked box12112_13_gram160_checked

private def box12112_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram153_right.bind (run row12112Orientation.signs 29 0x61946491648164806198819691838673936280525032769184919271619892869183718350638653936281528632813261325132603292712130))).map Grid.toRows)
private def box12112_13_gram163_run0 : Option (Grid 12) := box12112_13_gram163_run0Rows.map Grid.ofRows
private theorem box12112_13_gram163_run0_eq : (box12112_13_gram153_right.bind (run row12112Orientation.signs 29 0x61946491648164806198819691838673936280525032769184919271619892869183718350638653936281528632813261325132603292712130)) = box12112_13_gram163_run0 := by decide +kernel

private theorem box12112_13_gram163_run : box12112_13_gram153_right.bind (run row12112Orientation.signs 29 0x61946491648164806198819691838673936280525032769184919271619892869183718350638653936281528632813261325132603292712130) = box12112_13_gram163_run0 :=
  box12112_13_gram163_run0_eq

def box12112_13_gram163 : Tree 12 := .close 29 0x61946491648164806198819691838673936280525032769184919271619892869183718350638653936281528632813261325132603292712130
private theorem box12112_13_gram163_checked : box12112_13_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram163_run (by decide +kernel)

def box12112_13_gram153 : Tree 12 := .split 1 0x7285 2 3 (34177183659594) box12112_13_gram154 box12112_13_gram163
private theorem box12112_13_gram153_checked : box12112_13_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram151_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram153_run box12112_13_gram153_left_eq box12112_13_gram153_right_eq box12112_13_gram154_checked box12112_13_gram163_checked

def box12112_13_gram151 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-183152831718296) box12112_13_gram152 box12112_13_gram153
private theorem box12112_13_gram151_checked : box12112_13_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram151_run box12112_13_gram151_left_eq box12112_13_gram151_right_eq box12112_13_gram152_checked box12112_13_gram153_checked

def box12112_13_gram133 : Tree 12 := .split 2 0x86322130 3 6 (-9263717389197) box12112_13_gram134 box12112_13_gram151
private theorem box12112_13_gram133_checked : box12112_13_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram133_run box12112_13_gram133_left_eq box12112_13_gram133_right_eq box12112_13_gram134_checked box12112_13_gram151_checked

private def box12112_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram132_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram164_run0 : Option (Grid 12) := box12112_13_gram164_run0Rows.map Grid.ofRows
private theorem box12112_13_gram164_run0_eq : (box12112_13_gram132_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram164_run0 := by decide +kernel

private theorem box12112_13_gram164_run : box12112_13_gram132_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram164_run0 :=
  box12112_13_gram164_run0_eq

def box12112_13_gram164 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram164_checked : box12112_13_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram164_run (by decide +kernel)

def box12112_13_gram132 : Tree 12 := .split 0 0x0 2 3 (47749254982126) box12112_13_gram133 box12112_13_gram164
theorem box12112_13_gram132_checked : box12112_13_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram131_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram132_run box12112_13_gram132_left_eq box12112_13_gram132_right_eq box12112_13_gram133_checked box12112_13_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
