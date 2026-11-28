module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram1266_run : box17503_6_gram1265_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1265_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1265_left

private def box17503_6_gram1266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1265_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1266_left : Option (Grid 11) := box17503_6_gram1266_leftRows.map Grid.ofRows
private theorem box17503_6_gram1266_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1265_left 0 0 1 8 (172583114980650) false = box17503_6_gram1266_left := by decide +kernel

private def box17503_6_gram1266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1265_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1266_right : Option (Grid 11) := box17503_6_gram1266_rightRows.map Grid.ofRows
private theorem box17503_6_gram1266_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1265_left 0 0 1 8 (172583114980650) true = box17503_6_gram1266_right := by decide +kernel

private def box17503_6_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1266_left.bind (run row17503Orientation.signs 5 0x84a554a151a451a88031))).map Grid.toRows)
private def box17503_6_gram1267_run0 : Option (Grid 11) := box17503_6_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1267_run0_eq : (box17503_6_gram1266_left.bind (run row17503Orientation.signs 5 0x84a554a151a451a88031)) = box17503_6_gram1267_run0 := by decide +kernel

private theorem box17503_6_gram1267_run : box17503_6_gram1266_left.bind (run row17503Orientation.signs 5 0x84a554a151a451a88031) = box17503_6_gram1267_run0 :=
  box17503_6_gram1267_run0_eq

private def box17503_6_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1267_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1267_left : Option (Grid 11) := box17503_6_gram1267_leftRows.map Grid.ofRows
private theorem box17503_6_gram1267_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1267_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1267_left := by decide +kernel

private def box17503_6_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1267_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1267_right : Option (Grid 11) := box17503_6_gram1267_rightRows.map Grid.ofRows
private theorem box17503_6_gram1267_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1267_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1267_right := by decide +kernel

private def box17503_6_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1267_left.bind (run row17503Orientation.signs 5 0x903191a491839381a371))).map Grid.toRows)
private def box17503_6_gram1268_run0 : Option (Grid 11) := box17503_6_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1268_run0_eq : (box17503_6_gram1267_left.bind (run row17503Orientation.signs 5 0x903191a491839381a371)) = box17503_6_gram1268_run0 := by decide +kernel

private theorem box17503_6_gram1268_run : box17503_6_gram1267_left.bind (run row17503Orientation.signs 5 0x903191a491839381a371) = box17503_6_gram1268_run0 :=
  box17503_6_gram1268_run0_eq

private def box17503_6_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1268_run0 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1268_left : Option (Grid 11) := box17503_6_gram1268_leftRows.map Grid.ofRows
private theorem box17503_6_gram1268_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1268_run0 0 0 8 10 (-31870477412520) false = box17503_6_gram1268_left := by decide +kernel

private def box17503_6_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1268_run0 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1268_right : Option (Grid 11) := box17503_6_gram1268_rightRows.map Grid.ofRows
private theorem box17503_6_gram1268_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1268_run0 0 0 8 10 (-31870477412520) true = box17503_6_gram1268_right := by decide +kernel

private def box17503_6_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1268_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_6_gram1269_run0 : Option (Grid 11) := box17503_6_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1269_run0_eq : (box17503_6_gram1268_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_6_gram1269_run0 := by decide +kernel

private theorem box17503_6_gram1269_run : box17503_6_gram1268_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_6_gram1269_run0 :=
  box17503_6_gram1269_run0_eq

private def box17503_6_gram1269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1269_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1269_left : Option (Grid 11) := box17503_6_gram1269_leftRows.map Grid.ofRows
private theorem box17503_6_gram1269_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1269_run0 0 0 1 8 (160261277774816) false = box17503_6_gram1269_left := by decide +kernel

private def box17503_6_gram1269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1269_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1269_right : Option (Grid 11) := box17503_6_gram1269_rightRows.map Grid.ofRows
private theorem box17503_6_gram1269_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1269_run0 0 0 1 8 (160261277774816) true = box17503_6_gram1269_right := by decide +kernel

private def box17503_6_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1269_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1270_run0 : Option (Grid 11) := box17503_6_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1270_run0_eq : (box17503_6_gram1269_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a8918484a140a1a381a0818031)) = box17503_6_gram1270_run0 := by decide +kernel

private def box17503_6_gram1270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1270_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a8))).map Grid.toRows)
private def box17503_6_gram1270_run8 : Option (Grid 11) := box17503_6_gram1270_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1270_run8_eq : (box17503_6_gram1270_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a8)) = box17503_6_gram1270_run8 := by decide +kernel

private def box17503_6_gram1270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1270_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_6_gram1270_run16 : Option (Grid 11) := box17503_6_gram1270_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1270_run16_eq : (box17503_6_gram1270_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_6_gram1270_run16 := by decide +kernel

private theorem box17503_6_gram1270_run : box17503_6_gram1269_left.bind (run row17503Orientation.signs 18 0x8410409890529285954354a19381438182a053a851a850a8918484a140a1a381a0818031) = box17503_6_gram1270_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8410409890529285954354a19381438182a053a851a850a8918484a140a1a381a0818031 box17503_6_gram1270_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890529285954354a19381438182a053a8 box17503_6_gram1270_run8_eq (box17503_6_gram1270_run16_eq))

def box17503_6_gram1270 : Tree 11 := .close 18 0x8410409890529285954354a19381438182a053a851a850a8918484a140a1a381a0818031
private theorem box17503_6_gram1270_checked : box17503_6_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1269_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1270_run (by decide +kernel)

private def box17503_6_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1269_right.bind (run row17503Orientation.signs 8 0x80944093905293a890a89285a943954382a093a8a28554a193814381a94182a053a851a850a89184918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1271_run0 : Option (Grid 11) := box17503_6_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1271_run0_eq : (box17503_6_gram1269_right.bind (run row17503Orientation.signs 8 0x80944093905293a890a89285a943954382a093a8a28554a193814381a94182a053a851a850a89184918384a140a1a381a0818031)) = box17503_6_gram1271_run0 := by decide +kernel

private def box17503_6_gram1271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1271_run0.bind (run row17503Orientation.signs 8 0x80944093905293a890a89285a943954382a093a8a28554a193814381a94182a053a851a8))).map Grid.toRows)
private def box17503_6_gram1271_run8 : Option (Grid 11) := box17503_6_gram1271_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1271_run8_eq : (box17503_6_gram1271_run0.bind (run row17503Orientation.signs 8 0x80944093905293a890a89285a943954382a093a8a28554a193814381a94182a053a851a8)) = box17503_6_gram1271_run8 := by decide +kernel

private def box17503_6_gram1271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1271_run8.bind (run row17503Orientation.signs 8 0x80944093905293a890a89285a943954382a093a8))).map Grid.toRows)
private def box17503_6_gram1271_run16 : Option (Grid 11) := box17503_6_gram1271_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1271_run16_eq : (box17503_6_gram1271_run8.bind (run row17503Orientation.signs 8 0x80944093905293a890a89285a943954382a093a8)) = box17503_6_gram1271_run16 := by decide +kernel

private def box17503_6_gram1271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1271_run16.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_6_gram1271_run24 : Option (Grid 11) := box17503_6_gram1271_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1271_run24_eq : (box17503_6_gram1271_run16.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_6_gram1271_run24 := by decide +kernel

private theorem box17503_6_gram1271_run : box17503_6_gram1269_right.bind (run row17503Orientation.signs 26 0x80944093905293a890a89285a943954382a093a8a28554a193814381a94182a053a851a850a89184918384a140a1a381a0818031) = box17503_6_gram1271_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x80944093905293a890a89285a943954382a093a8a28554a193814381a94182a053a851a850a89184918384a140a1a381a0818031 box17503_6_gram1271_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905293a890a89285a943954382a093a8a28554a193814381a94182a053a851a8 box17503_6_gram1271_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905293a890a89285a943954382a093a8 box17503_6_gram1271_run16_eq (box17503_6_gram1271_run24_eq)))

def box17503_6_gram1271 : Tree 11 := .close 26 0x80944093905293a890a89285a943954382a093a8a28554a193814381a94182a053a851a850a89184918384a140a1a381a0818031
private theorem box17503_6_gram1271_checked : box17503_6_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1269_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1271_run (by decide +kernel)

def box17503_6_gram1269 : Tree 11 := .split 2 0xa25151a8 1 8 (160261277774816) box17503_6_gram1270 box17503_6_gram1271
private theorem box17503_6_gram1269_checked : box17503_6_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1268_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1269_run box17503_6_gram1269_left_eq box17503_6_gram1269_right_eq box17503_6_gram1270_checked box17503_6_gram1271_checked

private def box17503_6_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1268_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918354a19381a25153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_6_gram1272_run0 : Option (Grid 11) := box17503_6_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1272_run0_eq : (box17503_6_gram1268_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918354a19381a25153a851a8918484a1a381a081)) = box17503_6_gram1272_run0 := by decide +kernel

private def box17503_6_gram1272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1272_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918354a1))).map Grid.toRows)
private def box17503_6_gram1272_run8 : Option (Grid 11) := box17503_6_gram1272_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1272_run8_eq : (box17503_6_gram1272_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918354a1)) = box17503_6_gram1272_run8 := by decide +kernel

private def box17503_6_gram1272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1272_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285))).map Grid.toRows)
private def box17503_6_gram1272_run16 : Option (Grid 11) := box17503_6_gram1272_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1272_run16_eq : (box17503_6_gram1272_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285)) = box17503_6_gram1272_run16 := by decide +kernel

private def box17503_6_gram1272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1272_run16.bind (run row17503Orientation.signs 4 0x93a8a285a94182a0))).map Grid.toRows)
private def box17503_6_gram1272_run24 : Option (Grid 11) := box17503_6_gram1272_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1272_run24_eq : (box17503_6_gram1272_run16.bind (run row17503Orientation.signs 4 0x93a8a285a94182a0)) = box17503_6_gram1272_run24 := by decide +kernel

private theorem box17503_6_gram1272_run : box17503_6_gram1268_right.bind (run row17503Orientation.signs 28 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918354a19381a25153a851a8918484a1a381a081) = box17503_6_gram1272_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918354a19381a25153a851a8918484a1a381a081 box17503_6_gram1272_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918354a1 box17503_6_gram1272_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285 box17503_6_gram1272_run16_eq (box17503_6_gram1272_run24_eq)))

private def box17503_6_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1272_run24 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1272_left : Option (Grid 11) := box17503_6_gram1272_leftRows.map Grid.ofRows
private theorem box17503_6_gram1272_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1272_run24 0 0 1 8 (160261277774816) false = box17503_6_gram1272_left := by decide +kernel

private def box17503_6_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1272_run24 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1272_right : Option (Grid 11) := box17503_6_gram1272_rightRows.map Grid.ofRows
private theorem box17503_6_gram1272_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1272_run24 0 0 1 8 (160261277774816) true = box17503_6_gram1272_right := by decide +kernel

private def box17503_6_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1272_left.bind (run row17503Orientation.signs 8 0x4310409890524381408192a850a8a2859285a943954384a1a3814381a081803182a0))).map Grid.toRows)
private def box17503_6_gram1273_run0 : Option (Grid 11) := box17503_6_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1273_run0_eq : (box17503_6_gram1272_left.bind (run row17503Orientation.signs 8 0x4310409890524381408192a850a8a2859285a943954384a1a3814381a081803182a0)) = box17503_6_gram1273_run0 := by decide +kernel

private def box17503_6_gram1273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1273_run0.bind (run row17503Orientation.signs 8 0x4310409890524381408192a850a8a2859285))).map Grid.toRows)
private def box17503_6_gram1273_run8 : Option (Grid 11) := box17503_6_gram1273_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1273_run8_eq : (box17503_6_gram1273_run0.bind (run row17503Orientation.signs 8 0x4310409890524381408192a850a8a2859285)) = box17503_6_gram1273_run8 := by decide +kernel

private def box17503_6_gram1273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1273_run8.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_6_gram1273_run16 : Option (Grid 11) := box17503_6_gram1273_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1273_run16_eq : (box17503_6_gram1273_run8.bind (run row17503Orientation.signs 1 0x4310)) = box17503_6_gram1273_run16 := by decide +kernel

private theorem box17503_6_gram1273_run : box17503_6_gram1272_left.bind (run row17503Orientation.signs 17 0x4310409890524381408192a850a8a2859285a943954384a1a3814381a081803182a0) = box17503_6_gram1273_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4310409890524381408192a850a8a2859285a943954384a1a3814381a081803182a0 box17503_6_gram1273_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4310409890524381408192a850a8a2859285 box17503_6_gram1273_run8_eq (box17503_6_gram1273_run16_eq))

def box17503_6_gram1273 : Tree 11 := .close 17 0x4310409890524381408192a850a8a2859285a943954384a1a3814381a081803182a0
private theorem box17503_6_gram1273_checked : box17503_6_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1272_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1273_run (by decide +kernel)

private def box17503_6_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1272_right.bind (run row17503Orientation.signs 8 0x841040989052408192a850a8a2859285a943954384a1a3814381a081803182a0))).map Grid.toRows)
private def box17503_6_gram1274_run0 : Option (Grid 11) := box17503_6_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1274_run0_eq : (box17503_6_gram1272_right.bind (run row17503Orientation.signs 8 0x841040989052408192a850a8a2859285a943954384a1a3814381a081803182a0)) = box17503_6_gram1274_run0 := by decide +kernel

private def box17503_6_gram1274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1274_run0.bind (run row17503Orientation.signs 8 0x841040989052408192a850a8a2859285))).map Grid.toRows)
private def box17503_6_gram1274_run8 : Option (Grid 11) := box17503_6_gram1274_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1274_run8_eq : (box17503_6_gram1274_run0.bind (run row17503Orientation.signs 8 0x841040989052408192a850a8a2859285)) = box17503_6_gram1274_run8 := by decide +kernel

private theorem box17503_6_gram1274_run : box17503_6_gram1272_right.bind (run row17503Orientation.signs 16 0x841040989052408192a850a8a2859285a943954384a1a3814381a081803182a0) = box17503_6_gram1274_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x841040989052408192a850a8a2859285a943954384a1a3814381a081803182a0 box17503_6_gram1274_run0_eq (box17503_6_gram1274_run8_eq)

def box17503_6_gram1274 : Tree 11 := .close 16 0x841040989052408192a850a8a2859285a943954384a1a3814381a081803182a0
private theorem box17503_6_gram1274_checked : box17503_6_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1272_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1274_run (by decide +kernel)

def box17503_6_gram1272 : Tree 11 := .split 28 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918354a19381a25153a851a8918484a1a381a081 1 8 (160261277774816) box17503_6_gram1273 box17503_6_gram1274
private theorem box17503_6_gram1272_checked : box17503_6_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1268_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1272_run box17503_6_gram1272_left_eq box17503_6_gram1272_right_eq box17503_6_gram1273_checked box17503_6_gram1274_checked

def box17503_6_gram1268 : Tree 11 := .split 5 0x903191a491839381a371 8 10 (-31870477412520) box17503_6_gram1269 box17503_6_gram1272
private theorem box17503_6_gram1268_checked : box17503_6_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1267_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1268_run box17503_6_gram1268_left_eq box17503_6_gram1268_right_eq box17503_6_gram1269_checked box17503_6_gram1272_checked

private def box17503_6_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1267_right.bind (run row17503Orientation.signs 8 0x91a491839381a94191a491839381a9419183938184a591a454a1a041))).map Grid.toRows)
private def box17503_6_gram1275_run0 : Option (Grid 11) := box17503_6_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1275_run0_eq : (box17503_6_gram1267_right.bind (run row17503Orientation.signs 8 0x91a491839381a94191a491839381a9419183938184a591a454a1a041)) = box17503_6_gram1275_run0 := by decide +kernel

private def box17503_6_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1275_run0.bind (run row17503Orientation.signs 6 0x91a491839381a94191a49183))).map Grid.toRows)
private def box17503_6_gram1275_run8 : Option (Grid 11) := box17503_6_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1275_run8_eq : (box17503_6_gram1275_run0.bind (run row17503Orientation.signs 6 0x91a491839381a94191a49183)) = box17503_6_gram1275_run8 := by decide +kernel

private theorem box17503_6_gram1275_run : box17503_6_gram1267_right.bind (run row17503Orientation.signs 14 0x91a491839381a94191a491839381a9419183938184a591a454a1a041) = box17503_6_gram1275_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a491839381a94191a491839381a9419183938184a591a454a1a041 box17503_6_gram1275_run0_eq (box17503_6_gram1275_run8_eq)

private def box17503_6_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1275_run8 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1275_left : Option (Grid 11) := box17503_6_gram1275_leftRows.map Grid.ofRows
private theorem box17503_6_gram1275_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1275_run8 0 0 8 10 (-31870477412520) false = box17503_6_gram1275_left := by decide +kernel

private def box17503_6_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1275_run8 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1275_right : Option (Grid 11) := box17503_6_gram1275_rightRows.map Grid.ofRows
private theorem box17503_6_gram1275_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1275_run8 0 0 8 10 (-31870477412520) true = box17503_6_gram1275_right := by decide +kernel

private def box17503_6_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1275_left.bind (run row17503Orientation.signs 8 0x51a454a1a25151a454a151a454a151a8))).map Grid.toRows)
private def box17503_6_gram1276_run0 : Option (Grid 11) := box17503_6_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1276_run0_eq : (box17503_6_gram1275_left.bind (run row17503Orientation.signs 8 0x51a454a1a25151a454a151a454a151a8)) = box17503_6_gram1276_run0 := by decide +kernel

private theorem box17503_6_gram1276_run : box17503_6_gram1275_left.bind (run row17503Orientation.signs 8 0x51a454a1a25151a454a151a454a151a8) = box17503_6_gram1276_run0 :=
  box17503_6_gram1276_run0_eq

private def box17503_6_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1276_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1276_left : Option (Grid 11) := box17503_6_gram1276_leftRows.map Grid.ofRows
private theorem box17503_6_gram1276_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1276_run0 0 0 1 8 (160261277774816) false = box17503_6_gram1276_left := by decide +kernel

private def box17503_6_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1276_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1276_right : Option (Grid 11) := box17503_6_gram1276_rightRows.map Grid.ofRows
private theorem box17503_6_gram1276_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1276_run0 0 0 1 8 (160261277774816) true = box17503_6_gram1276_right := by decide +kernel

private def box17503_6_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1276_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a2854081a94182a053a850a89184918384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1277_run0 : Option (Grid 11) := box17503_6_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1277_run0_eq : (box17503_6_gram1276_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a2854081a94182a053a850a89184918384a1a38193814381a0818031)) = box17503_6_gram1277_run0 := by decide +kernel

private def box17503_6_gram1277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1277_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a2854081a94182a053a850a8))).map Grid.toRows)
private def box17503_6_gram1277_run8 : Option (Grid 11) := box17503_6_gram1277_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1277_run8_eq : (box17503_6_gram1277_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954382a093a8a2854081a94182a053a850a8)) = box17503_6_gram1277_run8 := by decide +kernel

private def box17503_6_gram1277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1277_run8.bind (run row17503Orientation.signs 7 0x8094905292a8a2859285a9439543))).map Grid.toRows)
private def box17503_6_gram1277_run16 : Option (Grid 11) := box17503_6_gram1277_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1277_run16_eq : (box17503_6_gram1277_run8.bind (run row17503Orientation.signs 7 0x8094905292a8a2859285a9439543)) = box17503_6_gram1277_run16 := by decide +kernel

private theorem box17503_6_gram1277_run : box17503_6_gram1276_left.bind (run row17503Orientation.signs 23 0x8094905292a8a2859285a943954382a093a8a2854081a94182a053a850a89184918384a1a38193814381a0818031) = box17503_6_gram1277_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292a8a2859285a943954382a093a8a2854081a94182a053a850a89184918384a1a38193814381a0818031 box17503_6_gram1277_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a8a2859285a943954382a093a8a2854081a94182a053a850a8 box17503_6_gram1277_run8_eq (box17503_6_gram1277_run16_eq))

def box17503_6_gram1277 : Tree 11 := .close 23 0x8094905292a8a2859285a943954382a093a8a2854081a94182a053a850a89184918384a1a38193814381a0818031
private theorem box17503_6_gram1277_checked : box17503_6_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1276_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1277_run (by decide +kernel)

private def box17503_6_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1276_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a891a484a150a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_6_gram1278_run0 : Option (Grid 11) := box17503_6_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1278_run0_eq : (box17503_6_gram1276_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a891a484a150a140a1a981a381a0818031)) = box17503_6_gram1278_run0 := by decide +kernel

private def box17503_6_gram1278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1278_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram1278_run8 : Option (Grid 11) := box17503_6_gram1278_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1278_run8_eq : (box17503_6_gram1278_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a8)) = box17503_6_gram1278_run8 := by decide +kernel

private def box17503_6_gram1278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1278_run8.bind (run row17503Orientation.signs 8 0x84104098905295a89285a94382a095a893a8a285a9439543))).map Grid.toRows)
private def box17503_6_gram1278_run16 : Option (Grid 11) := box17503_6_gram1278_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1278_run16_eq : (box17503_6_gram1278_run8.bind (run row17503Orientation.signs 8 0x84104098905295a89285a94382a095a893a8a285a9439543)) = box17503_6_gram1278_run16 := by decide +kernel

private def box17503_6_gram1278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1278_run16.bind (run row17503Orientation.signs 4 0x84104098905295a8))).map Grid.toRows)
private def box17503_6_gram1278_run24 : Option (Grid 11) := box17503_6_gram1278_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1278_run24_eq : (box17503_6_gram1278_run16.bind (run row17503Orientation.signs 4 0x84104098905295a8)) = box17503_6_gram1278_run24 := by decide +kernel

private theorem box17503_6_gram1278_run : box17503_6_gram1276_right.bind (run row17503Orientation.signs 28 0x84104098905295a89285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a891a484a150a140a1a981a381a0818031) = box17503_6_gram1278_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84104098905295a89285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a891a484a150a140a1a981a381a0818031 box17503_6_gram1278_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84104098905295a89285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a8 box17503_6_gram1278_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098905295a89285a94382a095a893a8a285a9439543 box17503_6_gram1278_run16_eq (box17503_6_gram1278_run24_eq)))

def box17503_6_gram1278 : Tree 11 := .close 28 0x84104098905295a89285a94382a095a893a8a285a943954354a19381438182a053a891a851a850a891a484a150a140a1a981a381a0818031
private theorem box17503_6_gram1278_checked : box17503_6_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1276_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1278_run (by decide +kernel)

def box17503_6_gram1276 : Tree 11 := .split 8 0x51a454a1a25151a454a151a454a151a8 1 8 (160261277774816) box17503_6_gram1277 box17503_6_gram1278
private theorem box17503_6_gram1276_checked : box17503_6_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1275_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1276_run box17503_6_gram1276_left_eq box17503_6_gram1276_right_eq box17503_6_gram1277_checked box17503_6_gram1278_checked

private def box17503_6_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1275_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a4918354a151a454a151a454a151a8918484a193819031))).map Grid.toRows)
private def box17503_6_gram1279_run0 : Option (Grid 11) := box17503_6_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1279_run0_eq : (box17503_6_gram1275_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a4918354a151a454a151a454a151a8918484a193819031)) = box17503_6_gram1279_run0 := by decide +kernel

private def box17503_6_gram1279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1279_run0.bind (run row17503Orientation.signs 7 0xa25151a454a151a4918354a151a4))).map Grid.toRows)
private def box17503_6_gram1279_run8 : Option (Grid 11) := box17503_6_gram1279_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1279_run8_eq : (box17503_6_gram1279_run0.bind (run row17503Orientation.signs 7 0xa25151a454a151a4918354a151a4)) = box17503_6_gram1279_run8 := by decide +kernel

private theorem box17503_6_gram1279_run : box17503_6_gram1275_right.bind (run row17503Orientation.signs 15 0xa25151a454a151a4918354a151a454a151a454a151a8918484a193819031) = box17503_6_gram1279_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25151a454a151a4918354a151a454a151a454a151a8918484a193819031 box17503_6_gram1279_run0_eq (box17503_6_gram1279_run8_eq)

private def box17503_6_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1279_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1279_left : Option (Grid 11) := box17503_6_gram1279_leftRows.map Grid.ofRows
private theorem box17503_6_gram1279_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1279_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1279_left := by decide +kernel

private def box17503_6_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1279_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1279_right : Option (Grid 11) := box17503_6_gram1279_rightRows.map Grid.ofRows
private theorem box17503_6_gram1279_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1279_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1279_right := by decide +kernel

private def box17503_6_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1279_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_6_gram1280_run0 : Option (Grid 11) := box17503_6_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1280_run0_eq : (box17503_6_gram1279_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031)) = box17503_6_gram1280_run0 := by decide +kernel

private def box17503_6_gram1280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1280_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a14381408182a093a853a8))).map Grid.toRows)
private def box17503_6_gram1280_run8 : Option (Grid 11) := box17503_6_gram1280_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1280_run8_eq : (box17503_6_gram1280_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a943954354a14381408182a093a853a8)) = box17503_6_gram1280_run8 := by decide +kernel

private def box17503_6_gram1280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1280_run8.bind (run row17503Orientation.signs 6 0x84104098905292a8a2859285))).map Grid.toRows)
private def box17503_6_gram1280_run16 : Option (Grid 11) := box17503_6_gram1280_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1280_run16_eq : (box17503_6_gram1280_run8.bind (run row17503Orientation.signs 6 0x84104098905292a8a2859285)) = box17503_6_gram1280_run16 := by decide +kernel

private theorem box17503_6_gram1280_run : box17503_6_gram1279_left.bind (run row17503Orientation.signs 22 0x84104098905292a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031) = box17503_6_gram1280_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x84104098905292a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031 box17503_6_gram1280_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x84104098905292a8a2859285a943954354a14381408182a093a853a8 box17503_6_gram1280_run8_eq (box17503_6_gram1280_run16_eq))

def box17503_6_gram1280 : Tree 11 := .close 22 0x84104098905292a8a2859285a943954354a14381408182a093a853a851a850a884a1a381a0815081a9418031
private theorem box17503_6_gram1280_checked : box17503_6_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1279_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1280_run (by decide +kernel)

private def box17503_6_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1279_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a182a093a8a285a94382a093a853a851a850a884a140a1a3814381a0815081a9418031))).map Grid.toRows)
private def box17503_6_gram1281_run0 : Option (Grid 11) := box17503_6_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1281_run0_eq : (box17503_6_gram1279_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a182a093a8a285a94382a093a853a851a850a884a140a1a3814381a0815081a9418031)) = box17503_6_gram1281_run0 := by decide +kernel

private def box17503_6_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1281_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a182a093a8a285a94382a093a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram1281_run8 : Option (Grid 11) := box17503_6_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1281_run8_eq : (box17503_6_gram1281_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a182a093a8a285a94382a093a853a851a850a8)) = box17503_6_gram1281_run8 := by decide +kernel

private def box17503_6_gram1281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1281_run8.bind (run row17503Orientation.signs 7 0x8410409890529285954354a182a0))).map Grid.toRows)
private def box17503_6_gram1281_run16 : Option (Grid 11) := box17503_6_gram1281_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1281_run16_eq : (box17503_6_gram1281_run8.bind (run row17503Orientation.signs 7 0x8410409890529285954354a182a0)) = box17503_6_gram1281_run16 := by decide +kernel

private theorem box17503_6_gram1281_run : box17503_6_gram1279_right.bind (run row17503Orientation.signs 23 0x8410409890529285954354a182a093a8a285a94382a093a853a851a850a884a140a1a3814381a0815081a9418031) = box17503_6_gram1281_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8410409890529285954354a182a093a8a285a94382a093a853a851a850a884a140a1a3814381a0815081a9418031 box17503_6_gram1281_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8410409890529285954354a182a093a8a285a94382a093a853a851a850a8 box17503_6_gram1281_run8_eq (box17503_6_gram1281_run16_eq))

def box17503_6_gram1281 : Tree 11 := .close 23 0x8410409890529285954354a182a093a8a285a94382a093a853a851a850a884a140a1a3814381a0815081a9418031
private theorem box17503_6_gram1281_checked : box17503_6_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1279_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1281_run (by decide +kernel)

def box17503_6_gram1279 : Tree 11 := .split 15 0xa25151a454a151a4918354a151a454a151a454a151a8918484a193819031 1 8 (160261277774816) box17503_6_gram1280 box17503_6_gram1281
private theorem box17503_6_gram1279_checked : box17503_6_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1275_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1279_run box17503_6_gram1279_left_eq box17503_6_gram1279_right_eq box17503_6_gram1280_checked box17503_6_gram1281_checked

def box17503_6_gram1275 : Tree 11 := .split 14 0x91a491839381a94191a491839381a9419183938184a591a454a1a041 8 10 (-31870477412520) box17503_6_gram1276 box17503_6_gram1279
private theorem box17503_6_gram1275_checked : box17503_6_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1267_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1275_run box17503_6_gram1275_left_eq box17503_6_gram1275_right_eq box17503_6_gram1276_checked box17503_6_gram1279_checked

def box17503_6_gram1267 : Tree 11 := .split 5 0x84a554a151a451a88031 1 10 (159067640473903) box17503_6_gram1268 box17503_6_gram1275
private theorem box17503_6_gram1267_checked : box17503_6_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1266_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1267_run box17503_6_gram1267_left_eq box17503_6_gram1267_right_eq box17503_6_gram1268_checked box17503_6_gram1275_checked

private def box17503_6_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1266_right.bind (run row17503Orientation.signs 4 0x938191a451a49183))).map Grid.toRows)
private def box17503_6_gram1282_run0 : Option (Grid 11) := box17503_6_gram1282_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1282_run0_eq : (box17503_6_gram1266_right.bind (run row17503Orientation.signs 4 0x938191a451a49183)) = box17503_6_gram1282_run0 := by decide +kernel

private theorem box17503_6_gram1282_run : box17503_6_gram1266_right.bind (run row17503Orientation.signs 4 0x938191a451a49183) = box17503_6_gram1282_run0 :=
  box17503_6_gram1282_run0_eq

private def box17503_6_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1282_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1282_left : Option (Grid 11) := box17503_6_gram1282_leftRows.map Grid.ofRows
private theorem box17503_6_gram1282_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1282_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1282_left := by decide +kernel

private def box17503_6_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1282_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1282_right : Option (Grid 11) := box17503_6_gram1282_rightRows.map Grid.ofRows
private theorem box17503_6_gram1282_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1282_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1282_right := by decide +kernel

private def box17503_6_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1282_left.bind (run row17503Orientation.signs 7 0x84a184a554a151a851a454a1a371))).map Grid.toRows)
private def box17503_6_gram1283_run0 : Option (Grid 11) := box17503_6_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1283_run0_eq : (box17503_6_gram1282_left.bind (run row17503Orientation.signs 7 0x84a184a554a151a851a454a1a371)) = box17503_6_gram1283_run0 := by decide +kernel

private theorem box17503_6_gram1283_run : box17503_6_gram1282_left.bind (run row17503Orientation.signs 7 0x84a184a554a151a851a454a1a371) = box17503_6_gram1283_run0 :=
  box17503_6_gram1283_run0_eq

private def box17503_6_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1283_run0 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1283_left : Option (Grid 11) := box17503_6_gram1283_leftRows.map Grid.ofRows
private theorem box17503_6_gram1283_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1283_run0 0 0 8 10 (-31870477412520) false = box17503_6_gram1283_left := by decide +kernel

private def box17503_6_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1283_run0 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1283_right : Option (Grid 11) := box17503_6_gram1283_rightRows.map Grid.ofRows
private theorem box17503_6_gram1283_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1283_run0 0 0 8 10 (-31870477412520) true = box17503_6_gram1283_right := by decide +kernel

private def box17503_6_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1283_left.bind (run row17503Orientation.signs 8 0x93a8a251a94191a4918354a1a94193a851a4918354a1a94193a891a451a4a94153a851a891a49183a941))).map Grid.toRows)
private def box17503_6_gram1284_run0 : Option (Grid 11) := box17503_6_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1284_run0_eq : (box17503_6_gram1283_left.bind (run row17503Orientation.signs 8 0x93a8a251a94191a4918354a1a94193a851a4918354a1a94193a891a451a4a94153a851a891a49183a941)) = box17503_6_gram1284_run0 := by decide +kernel

private def box17503_6_gram1284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1284_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94191a4918354a1a94193a851a4918354a1a94193a8))).map Grid.toRows)
private def box17503_6_gram1284_run8 : Option (Grid 11) := box17503_6_gram1284_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1284_run8_eq : (box17503_6_gram1284_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94191a4918354a1a94193a851a4918354a1a94193a8)) = box17503_6_gram1284_run8 := by decide +kernel

private def box17503_6_gram1284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1284_run8.bind (run row17503Orientation.signs 5 0x93a8a251a94191a49183))).map Grid.toRows)
private def box17503_6_gram1284_run16 : Option (Grid 11) := box17503_6_gram1284_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1284_run16_eq : (box17503_6_gram1284_run8.bind (run row17503Orientation.signs 5 0x93a8a251a94191a49183)) = box17503_6_gram1284_run16 := by decide +kernel

private theorem box17503_6_gram1284_run : box17503_6_gram1283_left.bind (run row17503Orientation.signs 21 0x93a8a251a94191a4918354a1a94193a851a4918354a1a94193a891a451a4a94153a851a891a49183a941) = box17503_6_gram1284_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a8a251a94191a4918354a1a94193a851a4918354a1a94193a891a451a4a94153a851a891a49183a941 box17503_6_gram1284_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a251a94191a4918354a1a94193a851a4918354a1a94193a8 box17503_6_gram1284_run8_eq (box17503_6_gram1284_run16_eq))

private def box17503_6_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1284_run16 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1284_left : Option (Grid 11) := box17503_6_gram1284_leftRows.map Grid.ofRows
private theorem box17503_6_gram1284_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1284_run16 0 0 1 8 (184904952186484) false = box17503_6_gram1284_left := by decide +kernel

private def box17503_6_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1284_run16 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1284_right : Option (Grid 11) := box17503_6_gram1284_rightRows.map Grid.ofRows
private theorem box17503_6_gram1284_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1284_run16 0 0 1 8 (184904952186484) true = box17503_6_gram1284_right := by decide +kernel

private def box17503_6_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1284_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_6_gram1285_run0 : Option (Grid 11) := box17503_6_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1285_run0_eq : (box17503_6_gram1284_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031)) = box17503_6_gram1285_run0 := by decide +kernel

private def box17503_6_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1285_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285a943438182a095a893a850a8a9439543))).map Grid.toRows)
private def box17503_6_gram1285_run8 : Option (Grid 11) := box17503_6_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1285_run8_eq : (box17503_6_gram1285_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285a943438182a095a893a850a8a9439543)) = box17503_6_gram1285_run8 := by decide +kernel

private def box17503_6_gram1285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1285_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285))).map Grid.toRows)
private def box17503_6_gram1285_run16 : Option (Grid 11) := box17503_6_gram1285_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1285_run16_eq : (box17503_6_gram1285_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285)) = box17503_6_gram1285_run16 := by decide +kernel

private def box17503_6_gram1285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1285_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a285))).map Grid.toRows)
private def box17503_6_gram1285_run24 : Option (Grid 11) := box17503_6_gram1285_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1285_run24_eq : (box17503_6_gram1285_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a285)) = box17503_6_gram1285_run24 := by decide +kernel

private def box17503_6_gram1285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1285_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384))).map Grid.toRows)
private def box17503_6_gram1285_run32 : Option (Grid 11) := box17503_6_gram1285_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1285_run32_eq : (box17503_6_gram1285_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a285928591a4a384)) = box17503_6_gram1285_run32 := by decide +kernel

private def box17503_6_gram1285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1285_run32.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_6_gram1285_run40 : Option (Grid 11) := box17503_6_gram1285_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1285_run40_eq : (box17503_6_gram1285_run32.bind (run row17503Orientation.signs 1 0x3120)) = box17503_6_gram1285_run40 := by decide +kernel

private theorem box17503_6_gram1285_run : box17503_6_gram1284_left.bind (run row17503Orientation.signs 41 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031) = box17503_6_gram1285_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031 box17503_6_gram1285_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285a943438182a095a893a850a8a9439543 box17503_6_gram1285_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285 box17503_6_gram1285_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a285 box17503_6_gram1285_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a993a8a298a285928591a4a384 box17503_6_gram1285_run32_eq (box17503_6_gram1285_run40_eq)))))

def box17503_6_gram1285 : Tree 11 := .close 41 0x312032a921a993a8a298a285928591a4a384a943438182a08490a98091809130a2859043905282a095a893a88295a2859285a943438182a095a893a850a8a943954384a150a140a1a3814381a08190318031
private theorem box17503_6_gram1285_checked : box17503_6_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1284_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1285_run (by decide +kernel)

private def box17503_6_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1284_right.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a9434381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1286_run0 : Option (Grid 11) := box17503_6_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1286_run0_eq : (box17503_6_gram1284_right.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a9434381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031)) = box17503_6_gram1286_run0 := by decide +kernel

private def box17503_6_gram1286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1286_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a9434381a251215095a893a851a850a8a083))).map Grid.toRows)
private def box17503_6_gram1286_run8 : Option (Grid 11) := box17503_6_gram1286_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1286_run8_eq : (box17503_6_gram1286_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a9434381a251215095a893a851a850a8a083)) = box17503_6_gram1286_run8 := by decide +kernel

private def box17503_6_gram1286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1286_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a943))).map Grid.toRows)
private def box17503_6_gram1286_run16 : Option (Grid 11) := box17503_6_gram1286_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1286_run16_eq : (box17503_6_gram1286_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a943)) = box17503_6_gram1286_run16 := by decide +kernel

private def box17503_6_gram1286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1286_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a8))).map Grid.toRows)
private def box17503_6_gram1286_run24 : Option (Grid 11) := box17503_6_gram1286_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1286_run24_eq : (box17503_6_gram1286_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a8)) = box17503_6_gram1286_run24 := by decide +kernel

private def box17503_6_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1286_run24.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a941))).map Grid.toRows)
private def box17503_6_gram1286_run32 : Option (Grid 11) := box17503_6_gram1286_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1286_run32_eq : (box17503_6_gram1286_run24.bind (run row17503Orientation.signs 8 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a941)) = box17503_6_gram1286_run32 := by decide +kernel

private def box17503_6_gram1286_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1286_run32.bind (run row17503Orientation.signs 7 0xa921a2802130321082a932a921a9))).map Grid.toRows)
private def box17503_6_gram1286_run40 : Option (Grid 11) := box17503_6_gram1286_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1286_run40_eq : (box17503_6_gram1286_run32.bind (run row17503Orientation.signs 7 0xa921a2802130321082a932a921a9)) = box17503_6_gram1286_run40 := by decide +kernel

private theorem box17503_6_gram1286_run : box17503_6_gram1284_right.bind (run row17503Orientation.signs 47 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a9434381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031) = box17503_6_gram1286_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a9434381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031 box17503_6_gram1286_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a9434381a251215095a893a851a850a8a083 box17503_6_gram1286_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a943 box17503_6_gram1286_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a8 box17503_6_gram1286_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a941 box17503_6_gram1286_run32_eq (box17503_6_gram1286_run40_eq)))))

def box17503_6_gram1286 : Tree 11 := .close 47 0xa921a2802130321082a932a921a993a892a8a29882a5829591a4a251a94191802150913050989052903195a893a892a882a5829591a451a492a39183a9434381a251215095a893a851a850a8a083a943954384a1a3814381a08150818031
private theorem box17503_6_gram1286_checked : box17503_6_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1284_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1286_run (by decide +kernel)

def box17503_6_gram1284 : Tree 11 := .split 21 0x93a8a251a94191a4918354a1a94193a851a4918354a1a94193a891a451a4a94153a851a891a49183a941 1 8 (184904952186484) box17503_6_gram1285 box17503_6_gram1286
private theorem box17503_6_gram1284_checked : box17503_6_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1283_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1284_run box17503_6_gram1284_left_eq box17503_6_gram1284_right_eq box17503_6_gram1285_checked box17503_6_gram1286_checked

private def box17503_6_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1283_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a4a941918393a8a251a94191a451a4918354a151a8))).map Grid.toRows)
private def box17503_6_gram1287_run0 : Option (Grid 11) := box17503_6_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1287_run0_eq : (box17503_6_gram1283_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a4a941918393a8a251a94191a451a4918354a151a8)) = box17503_6_gram1287_run0 := by decide +kernel

private def box17503_6_gram1287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1287_run0.bind (run row17503Orientation.signs 7 0x93a8a941918393a891a4a9419183))).map Grid.toRows)
private def box17503_6_gram1287_run8 : Option (Grid 11) := box17503_6_gram1287_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1287_run8_eq : (box17503_6_gram1287_run0.bind (run row17503Orientation.signs 7 0x93a8a941918393a891a4a9419183)) = box17503_6_gram1287_run8 := by decide +kernel

private theorem box17503_6_gram1287_run : box17503_6_gram1283_right.bind (run row17503Orientation.signs 15 0x93a8a941918393a891a4a941918393a8a251a94191a451a4918354a151a8) = box17503_6_gram1287_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a941918393a891a4a941918393a8a251a94191a451a4918354a151a8 box17503_6_gram1287_run0_eq (box17503_6_gram1287_run8_eq)

private def box17503_6_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1287_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1287_left : Option (Grid 11) := box17503_6_gram1287_leftRows.map Grid.ofRows
private theorem box17503_6_gram1287_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1287_run8 0 0 1 8 (184904952186484) false = box17503_6_gram1287_left := by decide +kernel

private def box17503_6_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1287_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1287_right : Option (Grid 11) := box17503_6_gram1287_rightRows.map Grid.ofRows
private theorem box17503_6_gram1287_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1287_run8 0 0 1 8 (184904952186484) true = box17503_6_gram1287_right := by decide +kernel

private def box17503_6_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1287_left.bind (run row17503Orientation.signs 8 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a182a0a28582a0a28582a053a851a850a884a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_6_gram1288_run0 : Option (Grid 11) := box17503_6_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1288_run0_eq : (box17503_6_gram1287_left.bind (run row17503Orientation.signs 8 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a182a0a28582a0a28582a053a851a850a884a140a1a3814381a081508190318031)) = box17503_6_gram1288_run0 := by decide +kernel

private def box17503_6_gram1288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1288_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a182a0a28582a0a28582a053a851a850a8))).map Grid.toRows)
private def box17503_6_gram1288_run8 : Option (Grid 11) := box17503_6_gram1288_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1288_run8_eq : (box17503_6_gram1288_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a182a0a28582a0a28582a053a851a850a8)) = box17503_6_gram1288_run8 := by decide +kernel

private def box17503_6_gram1288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1288_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a1))).map Grid.toRows)
private def box17503_6_gram1288_run16 : Option (Grid 11) := box17503_6_gram1288_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1288_run16_eq : (box17503_6_gram1288_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a1)) = box17503_6_gram1288_run16 := by decide +kernel

private def box17503_6_gram1288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1288_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a4a943905250a1a041a980431040989285))).map Grid.toRows)
private def box17503_6_gram1288_run24 : Option (Grid 11) := box17503_6_gram1288_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1288_run24_eq : (box17503_6_gram1288_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a4a943905250a1a041a980431040989285)) = box17503_6_gram1288_run24 := by decide +kernel

private def box17503_6_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1288_run24.bind (run row17503Orientation.signs 4 0x931093a890a891a4))).map Grid.toRows)
private def box17503_6_gram1288_run32 : Option (Grid 11) := box17503_6_gram1288_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1288_run32_eq : (box17503_6_gram1288_run24.bind (run row17503Orientation.signs 4 0x931093a890a891a4)) = box17503_6_gram1288_run32 := by decide +kernel

private theorem box17503_6_gram1288_run : box17503_6_gram1287_left.bind (run row17503Orientation.signs 36 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a182a0a28582a0a28582a053a851a850a884a140a1a3814381a081508190318031) = box17503_6_gram1288_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a182a0a28582a0a28582a053a851a850a884a140a1a3814381a081508190318031 box17503_6_gram1288_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a182a0a28582a0a28582a053a851a850a8 box17503_6_gram1288_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a1 box17503_6_gram1288_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x931093a890a891a4a943905250a1a041a980431040989285 box17503_6_gram1288_run24_eq (box17503_6_gram1288_run32_eq))))

def box17503_6_gram1288 : Tree 11 := .close 36 0x931093a890a891a4a943905250a1a041a9804310409892859183905282a093a8a2859285954354a182a0a28582a0a28582a053a851a850a884a140a1a3814381a081508190318031
private theorem box17503_6_gram1288_checked : box17503_6_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1287_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1288_run (by decide +kernel)

private def box17503_6_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1287_right.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a0215093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_6_gram1289_run0 : Option (Grid 11) := box17503_6_gram1289_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1289_run0_eq : (box17503_6_gram1287_right.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a0215093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031)) = box17503_6_gram1289_run0 := by decide +kernel

private def box17503_6_gram1289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1289_run0.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a0215093a853a851a850a891a484939183a943))).map Grid.toRows)
private def box17503_6_gram1289_run8 : Option (Grid 11) := box17503_6_gram1289_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1289_run8_eq : (box17503_6_gram1289_run0.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a0215093a853a851a850a891a484939183a943)) = box17503_6_gram1289_run8 := by decide +kernel

private def box17503_6_gram1289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1289_run8.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a02150))).map Grid.toRows)
private def box17503_6_gram1289_run16 : Option (Grid 11) := box17503_6_gram1289_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1289_run16_eq : (box17503_6_gram1289_run8.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a02150)) = box17503_6_gram1289_run16 := by decide +kernel

private def box17503_6_gram1289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1289_run16.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a48493))).map Grid.toRows)
private def box17503_6_gram1289_run24 : Option (Grid 11) := box17503_6_gram1289_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1289_run24_eq : (box17503_6_gram1289_run16.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a48493)) = box17503_6_gram1289_run24 := by decide +kernel

private def box17503_6_gram1289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1289_run24.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381))).map Grid.toRows)
private def box17503_6_gram1289_run32 : Option (Grid 11) := box17503_6_gram1289_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1289_run32_eq : (box17503_6_gram1289_run24.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381)) = box17503_6_gram1289_run32 := by decide +kernel

private def box17503_6_gram1289_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1289_run32.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a04184902150))).map Grid.toRows)
private def box17503_6_gram1289_run40 : Option (Grid 11) := box17503_6_gram1289_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1289_run40_eq : (box17503_6_gram1289_run32.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a04184902150)) = box17503_6_gram1289_run40 := by decide +kernel

private def box17503_6_gram1289_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1289_run40.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285))).map Grid.toRows)
private def box17503_6_gram1289_run48 : Option (Grid 11) := box17503_6_gram1289_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1289_run48_eq : (box17503_6_gram1289_run40.bind (run row17503Orientation.signs 8 0xa25121a0a29092a890a8a298a09882a582959285)) = box17503_6_gram1289_run48 := by decide +kernel

private def box17503_6_gram1289_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1289_run48.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_6_gram1289_run56 : Option (Grid 11) := box17503_6_gram1289_run56Rows.map Grid.ofRows
private theorem box17503_6_gram1289_run56_eq : (box17503_6_gram1289_run48.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_6_gram1289_run56 := by decide +kernel

private theorem box17503_6_gram1289_run : box17503_6_gram1287_right.bind (run row17503Orientation.signs 58 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a0215093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031) = box17503_6_gram1289_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a0215093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031 box17503_6_gram1289_run0_eq (run_from_eq row17503Orientation.signs 8 42 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a0215093a853a851a850a891a484939183a943 box17503_6_gram1289_run8_eq (run_from_eq row17503Orientation.signs 8 34 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a02150 box17503_6_gram1289_run16_eq (run_from_eq row17503Orientation.signs 8 26 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a48493 box17503_6_gram1289_run24_eq (run_from_eq row17503Orientation.signs 8 18 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381 box17503_6_gram1289_run32_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a04184902150 box17503_6_gram1289_run40_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a29092a890a8a298a09882a582959285 box17503_6_gram1289_run48_eq (box17503_6_gram1289_run56_eq)))))))

def box17503_6_gram1289 : Tree 11 := .close 58 0xa25121a0a29092a890a8a298a09882a582959285a943905250a14381a251a0418490215095a893a8509840989285849390524381a941503195a893a882a5928551a484939183954354a14381a251a94182a0215093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031
private theorem box17503_6_gram1289_checked : box17503_6_gram1289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1287_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1289_run (by decide +kernel)

def box17503_6_gram1287 : Tree 11 := .split 15 0x93a8a941918393a891a4a941918393a8a251a94191a451a4918354a151a8 1 8 (184904952186484) box17503_6_gram1288 box17503_6_gram1289
private theorem box17503_6_gram1287_checked : box17503_6_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1283_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1287_run box17503_6_gram1287_left_eq box17503_6_gram1287_right_eq box17503_6_gram1288_checked box17503_6_gram1289_checked

def box17503_6_gram1283 : Tree 11 := .split 7 0x84a184a554a151a851a454a1a371 8 10 (-31870477412520) box17503_6_gram1284 box17503_6_gram1287
private theorem box17503_6_gram1283_checked : box17503_6_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1282_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1283_run box17503_6_gram1283_left_eq box17503_6_gram1283_right_eq box17503_6_gram1284_checked box17503_6_gram1287_checked

private def box17503_6_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1282_right.bind (run row17503Orientation.signs 8 0x84a554a191a451a4918354a151a8a371a941))).map Grid.toRows)
private def box17503_6_gram1290_run0 : Option (Grid 11) := box17503_6_gram1290_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1290_run0_eq : (box17503_6_gram1282_right.bind (run row17503Orientation.signs 8 0x84a554a191a451a4918354a151a8a371a941)) = box17503_6_gram1290_run0 := by decide +kernel

private def box17503_6_gram1290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1290_run0.bind (run row17503Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box17503_6_gram1290_run8 : Option (Grid 11) := box17503_6_gram1290_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1290_run8_eq : (box17503_6_gram1290_run0.bind (run row17503Orientation.signs 1 0x84a5)) = box17503_6_gram1290_run8 := by decide +kernel

private theorem box17503_6_gram1290_run : box17503_6_gram1282_right.bind (run row17503Orientation.signs 9 0x84a554a191a451a4918354a151a8a371a941) = box17503_6_gram1290_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a554a191a451a4918354a151a8a371a941 box17503_6_gram1290_run0_eq (box17503_6_gram1290_run8_eq)

private def box17503_6_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1290_run8 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1290_left : Option (Grid 11) := box17503_6_gram1290_leftRows.map Grid.ofRows
private theorem box17503_6_gram1290_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1290_run8 0 0 8 10 (-31870477412520) false = box17503_6_gram1290_left := by decide +kernel

private def box17503_6_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1290_run8 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1290_right : Option (Grid 11) := box17503_6_gram1290_rightRows.map Grid.ofRows
private theorem box17503_6_gram1290_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1290_run8 0 0 8 10 (-31870477412520) true = box17503_6_gram1290_right := by decide +kernel

private def box17503_6_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1290_left.bind (run row17503Orientation.signs 8 0x928595a893a882a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941))).map Grid.toRows)
private def box17503_6_gram1291_run0 : Option (Grid 11) := box17503_6_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1291_run0_eq : (box17503_6_gram1290_left.bind (run row17503Orientation.signs 8 0x928595a893a882a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941)) = box17503_6_gram1291_run0 := by decide +kernel

private def box17503_6_gram1291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1291_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a251a94191a451a4954354a1))).map Grid.toRows)
private def box17503_6_gram1291_run8 : Option (Grid 11) := box17503_6_gram1291_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1291_run8_eq : (box17503_6_gram1291_run0.bind (run row17503Orientation.signs 8 0x928595a893a882a5a251a94191a451a4954354a1)) = box17503_6_gram1291_run8 := by decide +kernel

private def box17503_6_gram1291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1291_run8.bind (run row17503Orientation.signs 2 0x928595a8))).map Grid.toRows)
private def box17503_6_gram1291_run16 : Option (Grid 11) := box17503_6_gram1291_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1291_run16_eq : (box17503_6_gram1291_run8.bind (run row17503Orientation.signs 2 0x928595a8)) = box17503_6_gram1291_run16 := by decide +kernel

private theorem box17503_6_gram1291_run : box17503_6_gram1290_left.bind (run row17503Orientation.signs 18 0x928595a893a882a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941) = box17503_6_gram1291_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x928595a893a882a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941 box17503_6_gram1291_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x928595a893a882a5a251a94191a451a4954354a1 box17503_6_gram1291_run8_eq (box17503_6_gram1291_run16_eq))

private def box17503_6_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1291_run16 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1291_left : Option (Grid 11) := box17503_6_gram1291_leftRows.map Grid.ofRows
private theorem box17503_6_gram1291_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1291_run16 0 0 1 8 (184904952186484) false = box17503_6_gram1291_left := by decide +kernel

private def box17503_6_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1291_run16 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1291_right : Option (Grid 11) := box17503_6_gram1291_rightRows.map Grid.ofRows
private theorem box17503_6_gram1291_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1291_run16 0 0 1 8 (184904952186484) true = box17503_6_gram1291_right := by decide +kernel

private def box17503_6_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1291_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a14381a2519031215095a893a851a850a891a4a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1292_run0 : Option (Grid 11) := box17503_6_gram1292_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1292_run0_eq : (box17503_6_gram1291_left.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a14381a2519031215095a893a851a850a891a4a94384a1a3814381a08150818031)) = box17503_6_gram1292_run0 := by decide +kernel

private def box17503_6_gram1292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1292_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a14381a2519031215095a893a851a850a8))).map Grid.toRows)
private def box17503_6_gram1292_run8 : Option (Grid 11) := box17503_6_gram1292_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1292_run8_eq : (box17503_6_gram1292_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a14381a2519031215095a893a851a850a8)) = box17503_6_gram1292_run8 := by decide +kernel

private def box17503_6_gram1292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1292_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a1))).map Grid.toRows)
private def box17503_6_gram1292_run16 : Option (Grid 11) := box17503_6_gram1292_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1292_run16_eq : (box17503_6_gram1292_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a1)) = box17503_6_gram1292_run16 := by decide +kernel

private def box17503_6_gram1292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1292_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a8))).map Grid.toRows)
private def box17503_6_gram1292_run24 : Option (Grid 11) := box17503_6_gram1292_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1292_run24_eq : (box17503_6_gram1292_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a8)) = box17503_6_gram1292_run24 := by decide +kernel

private def box17503_6_gram1292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1292_run24.bind (run row17503Orientation.signs 6 0x321032a921a993a892a8a298))).map Grid.toRows)
private def box17503_6_gram1292_run32 : Option (Grid 11) := box17503_6_gram1292_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1292_run32_eq : (box17503_6_gram1292_run24.bind (run row17503Orientation.signs 6 0x321032a921a993a892a8a298)) = box17503_6_gram1292_run32 := by decide +kernel

private theorem box17503_6_gram1292_run : box17503_6_gram1291_left.bind (run row17503Orientation.signs 38 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a14381a2519031215095a893a851a850a891a4a94384a1a3814381a08150818031) = box17503_6_gram1292_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a14381a2519031215095a893a851a850a891a4a94384a1a3814381a08150818031 box17503_6_gram1292_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a14381a2519031215095a893a851a850a8 box17503_6_gram1292_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a1 box17503_6_gram1292_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a8 box17503_6_gram1292_run24_eq (box17503_6_gram1292_run32_eq))))

def box17503_6_gram1292 : Tree 11 := .close 38 0x321032a921a993a892a8a29882a591a4a251a94191809130213032a88295928591a451a4a293a943905254a14381a2519031215095a893a851a850a891a4a94384a1a3814381a08150818031
private theorem box17503_6_gram1292_checked : box17503_6_gram1292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1291_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1292_run (by decide +kernel)

private def box17503_6_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1291_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a2988295a94343818451a2518251215095a893a891a851a8a94384a1a38143815081))).map Grid.toRows)
private def box17503_6_gram1293_run0 : Option (Grid 11) := box17503_6_gram1293_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1293_run0_eq : (box17503_6_gram1291_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a2988295a94343818451a2518251215095a893a891a851a8a94384a1a38143815081)) = box17503_6_gram1293_run0 := by decide +kernel

private def box17503_6_gram1293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1293_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a2988295a94343818451a2518251215095a8))).map Grid.toRows)
private def box17503_6_gram1293_run8 : Option (Grid 11) := box17503_6_gram1293_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1293_run8_eq : (box17503_6_gram1293_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a2988295a94343818451a2518251215095a8)) = box17503_6_gram1293_run8 := by decide +kernel

private def box17503_6_gram1293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1293_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a892a8a298))).map Grid.toRows)
private def box17503_6_gram1293_run16 : Option (Grid 11) := box17503_6_gram1293_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1293_run16_eq : (box17503_6_gram1293_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a892a8a298)) = box17503_6_gram1293_run16 := by decide +kernel

private theorem box17503_6_gram1293_run : box17503_6_gram1291_right.bind (run row17503Orientation.signs 22 0x321032a921a993a892a8a2988295a94343818451a2518251215095a893a891a851a8a94384a1a38143815081) = box17503_6_gram1293_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a892a8a2988295a94343818451a2518251215095a893a891a851a8a94384a1a38143815081 box17503_6_gram1293_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a892a8a2988295a94343818451a2518251215095a8 box17503_6_gram1293_run8_eq (box17503_6_gram1293_run16_eq))

def box17503_6_gram1293 : Tree 11 := .close 22 0x321032a921a993a892a8a2988295a94343818451a2518251215095a893a891a851a8a94384a1a38143815081
private theorem box17503_6_gram1293_checked : box17503_6_gram1293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1291_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1293_run (by decide +kernel)

def box17503_6_gram1291 : Tree 11 := .split 18 0x928595a893a882a5a251a94191a451a4954354a14381a94193a853a891a851a884a1a941 1 8 (184904952186484) box17503_6_gram1292 box17503_6_gram1293
private theorem box17503_6_gram1291_checked : box17503_6_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1290_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1291_run box17503_6_gram1291_left_eq box17503_6_gram1291_right_eq box17503_6_gram1292_checked box17503_6_gram1293_checked

private def box17503_6_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1290_right.bind (run row17503Orientation.signs 8 0x93a8a251a941503151a454a153a851a8))).map Grid.toRows)
private def box17503_6_gram1294_run0 : Option (Grid 11) := box17503_6_gram1294_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1294_run0_eq : (box17503_6_gram1290_right.bind (run row17503Orientation.signs 8 0x93a8a251a941503151a454a153a851a8)) = box17503_6_gram1294_run0 := by decide +kernel

private theorem box17503_6_gram1294_run : box17503_6_gram1290_right.bind (run row17503Orientation.signs 8 0x93a8a251a941503151a454a153a851a8) = box17503_6_gram1294_run0 :=
  box17503_6_gram1294_run0_eq

private def box17503_6_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1294_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1294_left : Option (Grid 11) := box17503_6_gram1294_leftRows.map Grid.ofRows
private theorem box17503_6_gram1294_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1294_run0 0 0 1 8 (184904952186484) false = box17503_6_gram1294_left := by decide +kernel

private def box17503_6_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1294_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1294_right : Option (Grid 11) := box17503_6_gram1294_rightRows.map Grid.ofRows
private theorem box17503_6_gram1294_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1294_run0 0 0 1 8 (184904952186484) true = box17503_6_gram1294_right := by decide +kernel

private def box17503_6_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1294_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943954382a093a853a851a890a850a8a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_6_gram1295_run0 : Option (Grid 11) := box17503_6_gram1295_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1295_run0_eq : (box17503_6_gram1294_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943954382a093a853a851a890a850a8a94384a140a1a3814381a081508190318031)) = box17503_6_gram1295_run0 := by decide +kernel

private def box17503_6_gram1295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1295_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943954382a093a853a851a890a850a8a943))).map Grid.toRows)
private def box17503_6_gram1295_run8 : Option (Grid 11) := box17503_6_gram1295_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1295_run8_eq : (box17503_6_gram1295_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943954382a093a853a851a890a850a8a943)) = box17503_6_gram1295_run8 := by decide +kernel

private def box17503_6_gram1295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1295_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943))).map Grid.toRows)
private def box17503_6_gram1295_run16 : Option (Grid 11) := box17503_6_gram1295_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1295_run16_eq : (box17503_6_gram1295_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943)) = box17503_6_gram1295_run16 := by decide +kernel

private def box17503_6_gram1295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1295_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04150318490))).map Grid.toRows)
private def box17503_6_gram1295_run24 : Option (Grid 11) := box17503_6_gram1295_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1295_run24_eq : (box17503_6_gram1295_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04150318490)) = box17503_6_gram1295_run24 := by decide +kernel

private theorem box17503_6_gram1295_run : box17503_6_gram1294_left.bind (run row17503Orientation.signs 32 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943954382a093a853a851a890a850a8a94384a140a1a3814381a081508190318031) = box17503_6_gram1295_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943954382a093a853a851a890a850a8a94384a140a1a3814381a081508190318031 box17503_6_gram1295_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943954382a093a853a851a890a850a8a943 box17503_6_gram1295_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943 box17503_6_gram1295_run16_eq (box17503_6_gram1295_run24_eq)))

def box17503_6_gram1295 : Tree 11 := .close 32 0x40988094905250a140a1a041503184904098928551a4905254a195a89285a943954382a093a853a851a890a850a8a94384a140a1a3814381a081508190318031
private theorem box17503_6_gram1295_checked : box17503_6_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1294_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1295_run (by decide +kernel)

private def box17503_6_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1294_right.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a5829591a4329492a39183a94343818451a2514251215095a893a851a8a9439543a381538143815081))).map Grid.toRows)
private def box17503_6_gram1296_run0 : Option (Grid 11) := box17503_6_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1296_run0_eq : (box17503_6_gram1294_right.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a5829591a4329492a39183a94343818451a2514251215095a893a851a8a9439543a381538143815081)) = box17503_6_gram1296_run0 := by decide +kernel

private def box17503_6_gram1296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1296_run0.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a5829591a4329492a39183a94343818451a2514251215095a8))).map Grid.toRows)
private def box17503_6_gram1296_run8 : Option (Grid 11) := box17503_6_gram1296_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1296_run8_eq : (box17503_6_gram1296_run0.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a5829591a4329492a39183a94343818451a2514251215095a8)) = box17503_6_gram1296_run8 := by decide +kernel

private def box17503_6_gram1296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1296_run8.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a5829591a4329492a3))).map Grid.toRows)
private def box17503_6_gram1296_run16 : Option (Grid 11) := box17503_6_gram1296_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1296_run16_eq : (box17503_6_gram1296_run8.bind (run row17503Orientation.signs 8 0x321021a992a8a29882a5829591a4329492a3)) = box17503_6_gram1296_run16 := by decide +kernel

private def box17503_6_gram1296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1296_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_6_gram1296_run24 : Option (Grid 11) := box17503_6_gram1296_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1296_run24_eq : (box17503_6_gram1296_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_6_gram1296_run24 := by decide +kernel

private theorem box17503_6_gram1296_run : box17503_6_gram1294_right.bind (run row17503Orientation.signs 25 0x321021a992a8a29882a5829591a4329492a39183a94343818451a2514251215095a893a851a8a9439543a381538143815081) = box17503_6_gram1296_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321021a992a8a29882a5829591a4329492a39183a94343818451a2514251215095a893a851a8a9439543a381538143815081 box17503_6_gram1296_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a992a8a29882a5829591a4329492a39183a94343818451a2514251215095a8 box17503_6_gram1296_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a992a8a29882a5829591a4329492a3 box17503_6_gram1296_run16_eq (box17503_6_gram1296_run24_eq)))

def box17503_6_gram1296 : Tree 11 := .close 25 0x321021a992a8a29882a5829591a4329492a39183a94343818451a2514251215095a893a851a8a9439543a381538143815081
private theorem box17503_6_gram1296_checked : box17503_6_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1294_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1296_run (by decide +kernel)

def box17503_6_gram1294 : Tree 11 := .split 8 0x93a8a251a941503151a454a153a851a8 1 8 (184904952186484) box17503_6_gram1295 box17503_6_gram1296
private theorem box17503_6_gram1294_checked : box17503_6_gram1294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1290_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1294_run box17503_6_gram1294_left_eq box17503_6_gram1294_right_eq box17503_6_gram1295_checked box17503_6_gram1296_checked

def box17503_6_gram1290 : Tree 11 := .split 9 0x84a554a191a451a4918354a151a8a371a941 8 10 (-31870477412520) box17503_6_gram1291 box17503_6_gram1294
private theorem box17503_6_gram1290_checked : box17503_6_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1282_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1290_run box17503_6_gram1290_left_eq box17503_6_gram1290_right_eq box17503_6_gram1291_checked box17503_6_gram1294_checked

def box17503_6_gram1282 : Tree 11 := .split 4 0x938191a451a49183 1 10 (159067640473903) box17503_6_gram1283 box17503_6_gram1290
private theorem box17503_6_gram1282_checked : box17503_6_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1266_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1282_run box17503_6_gram1282_left_eq box17503_6_gram1282_right_eq box17503_6_gram1283_checked box17503_6_gram1290_checked

def box17503_6_gram1266 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram1267 box17503_6_gram1282
theorem box17503_6_gram1266_checked : box17503_6_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1265_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1266_run box17503_6_gram1266_left_eq box17503_6_gram1266_right_eq box17503_6_gram1267_checked box17503_6_gram1282_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
