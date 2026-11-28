module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1192_right.bind (run row36647Orientation.signs 1 0x9864))).map Grid.toRows)
private def box36647_15_gram1218_run0 : Option (Grid 11) := box36647_15_gram1218_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1218_run0_eq : (box36647_15_gram1192_right.bind (run row36647Orientation.signs 1 0x9864)) = box36647_15_gram1218_run0 := by decide +kernel

private theorem box36647_15_gram1218_run : box36647_15_gram1192_right.bind (run row36647Orientation.signs 1 0x9864) = box36647_15_gram1218_run0 :=
  box36647_15_gram1218_run0_eq

private def box36647_15_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1218_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram1218_left : Option (Grid 11) := box36647_15_gram1218_leftRows.map Grid.ofRows
private theorem box36647_15_gram1218_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1218_run0 0 0 5 6 (78309170554478) false = box36647_15_gram1218_left := by decide +kernel

private def box36647_15_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1218_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram1218_right : Option (Grid 11) := box36647_15_gram1218_rightRows.map Grid.ofRows
private theorem box36647_15_gram1218_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1218_run0 0 0 5 6 (78309170554478) true = box36647_15_gram1218_right := by decide +kernel

private def box36647_15_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1218_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram1219_run0 : Option (Grid 11) := box36647_15_gram1219_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1219_run0_eq : (box36647_15_gram1218_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1219_run0 := by decide +kernel

private theorem box36647_15_gram1219_run : box36647_15_gram1218_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1219_run0 :=
  box36647_15_gram1219_run0_eq

private def box36647_15_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1219_run0 0 0 4 5 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram1219_left : Option (Grid 11) := box36647_15_gram1219_leftRows.map Grid.ofRows
private theorem box36647_15_gram1219_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1219_run0 0 0 4 5 (139702372770378) false = box36647_15_gram1219_left := by decide +kernel

private def box36647_15_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1219_run0 0 0 4 5 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram1219_right : Option (Grid 11) := box36647_15_gram1219_rightRows.map Grid.ofRows
private theorem box36647_15_gram1219_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1219_run0 0 0 4 5 (139702372770378) true = box36647_15_gram1219_right := by decide +kernel

private def box36647_15_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1219_left.bind (run row36647Orientation.signs 8 0x21a6615281a921a66194a964915442a6a46595648654))).map Grid.toRows)
private def box36647_15_gram1220_run0 : Option (Grid 11) := box36647_15_gram1220_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1220_run0_eq : (box36647_15_gram1219_left.bind (run row36647Orientation.signs 8 0x21a6615281a921a66194a964915442a6a46595648654)) = box36647_15_gram1220_run0 := by decide +kernel

private def box36647_15_gram1220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1220_run0.bind (run row36647Orientation.signs 3 0x21a6615281a9))).map Grid.toRows)
private def box36647_15_gram1220_run8 : Option (Grid 11) := box36647_15_gram1220_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1220_run8_eq : (box36647_15_gram1220_run0.bind (run row36647Orientation.signs 3 0x21a6615281a9)) = box36647_15_gram1220_run8 := by decide +kernel

private theorem box36647_15_gram1220_run : box36647_15_gram1219_left.bind (run row36647Orientation.signs 11 0x21a6615281a921a66194a964915442a6a46595648654) = box36647_15_gram1220_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x21a6615281a921a66194a964915442a6a46595648654 box36647_15_gram1220_run0_eq (box36647_15_gram1220_run8_eq)

private def box36647_15_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1220_run8 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram1220_left : Option (Grid 11) := box36647_15_gram1220_leftRows.map Grid.ofRows
private theorem box36647_15_gram1220_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1220_run8 0 0 4 6 (-164259653656738) false = box36647_15_gram1220_left := by decide +kernel

private def box36647_15_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1220_run8 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram1220_right : Option (Grid 11) := box36647_15_gram1220_rightRows.map Grid.ofRows
private theorem box36647_15_gram1220_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1220_run8 0 0 4 6 (-164259653656738) true = box36647_15_gram1220_right := by decide +kernel

private def box36647_15_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1220_left.bind (run row36647Orientation.signs 7 0x42512154425121a6426561848654))).map Grid.toRows)
private def box36647_15_gram1221_run0 : Option (Grid 11) := box36647_15_gram1221_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1221_run0_eq : (box36647_15_gram1220_left.bind (run row36647Orientation.signs 7 0x42512154425121a6426561848654)) = box36647_15_gram1221_run0 := by decide +kernel

private theorem box36647_15_gram1221_run : box36647_15_gram1220_left.bind (run row36647Orientation.signs 7 0x42512154425121a6426561848654) = box36647_15_gram1221_run0 :=
  box36647_15_gram1221_run0_eq

private def box36647_15_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1221_run0 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1221_left : Option (Grid 11) := box36647_15_gram1221_leftRows.map Grid.ofRows
private theorem box36647_15_gram1221_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1221_run0 0 0 5 6 (66030530111298) false = box36647_15_gram1221_left := by decide +kernel

private def box36647_15_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1221_run0 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1221_right : Option (Grid 11) := box36647_15_gram1221_rightRows.map Grid.ofRows
private theorem box36647_15_gram1221_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1221_run0 0 0 5 6 (66030530111298) true = box36647_15_gram1221_right := by decide +kernel

private def box36647_15_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1221_left.bind (run row36647Orientation.signs 3 0x516461546152))).map Grid.toRows)
private def box36647_15_gram1222_run0 : Option (Grid 11) := box36647_15_gram1222_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1222_run0_eq : (box36647_15_gram1221_left.bind (run row36647Orientation.signs 3 0x516461546152)) = box36647_15_gram1222_run0 := by decide +kernel

private theorem box36647_15_gram1222_run : box36647_15_gram1221_left.bind (run row36647Orientation.signs 3 0x516461546152) = box36647_15_gram1222_run0 :=
  box36647_15_gram1222_run0_eq

def box36647_15_gram1222 : Tree 11 := .close 3 0x516461546152
private theorem box36647_15_gram1222_checked : box36647_15_gram1222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1221_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1222_run (by decide +kernel)

private def box36647_15_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1221_right.bind (run row36647Orientation.signs 4 0x5164615461526542))).map Grid.toRows)
private def box36647_15_gram1223_run0 : Option (Grid 11) := box36647_15_gram1223_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1223_run0_eq : (box36647_15_gram1221_right.bind (run row36647Orientation.signs 4 0x5164615461526542)) = box36647_15_gram1223_run0 := by decide +kernel

private theorem box36647_15_gram1223_run : box36647_15_gram1221_right.bind (run row36647Orientation.signs 4 0x5164615461526542) = box36647_15_gram1223_run0 :=
  box36647_15_gram1223_run0_eq

def box36647_15_gram1223 : Tree 11 := .close 4 0x5164615461526542
private theorem box36647_15_gram1223_checked : box36647_15_gram1223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1221_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1223_run (by decide +kernel)

def box36647_15_gram1221 : Tree 11 := .split 7 0x42512154425121a6426561848654 5 6 (66030530111298) box36647_15_gram1222 box36647_15_gram1223
private theorem box36647_15_gram1221_checked : box36647_15_gram1221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1220_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1221_run box36647_15_gram1221_left_eq box36647_15_gram1221_right_eq box36647_15_gram1222_checked box36647_15_gram1223_checked

private def box36647_15_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1220_right.bind (run row36647Orientation.signs 7 0x54626542425121a6426561846152))).map Grid.toRows)
private def box36647_15_gram1224_run0 : Option (Grid 11) := box36647_15_gram1224_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1224_run0_eq : (box36647_15_gram1220_right.bind (run row36647Orientation.signs 7 0x54626542425121a6426561846152)) = box36647_15_gram1224_run0 := by decide +kernel

private theorem box36647_15_gram1224_run : box36647_15_gram1220_right.bind (run row36647Orientation.signs 7 0x54626542425121a6426561846152) = box36647_15_gram1224_run0 :=
  box36647_15_gram1224_run0_eq

def box36647_15_gram1224 : Tree 11 := .close 7 0x54626542425121a6426561846152
private theorem box36647_15_gram1224_checked : box36647_15_gram1224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1220_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1224_run (by decide +kernel)

def box36647_15_gram1220 : Tree 11 := .split 11 0x21a6615281a921a66194a964915442a6a46595648654 4 6 (-164259653656738) box36647_15_gram1221 box36647_15_gram1224
private theorem box36647_15_gram1220_checked : box36647_15_gram1220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1219_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1220_run box36647_15_gram1220_left_eq box36647_15_gram1220_right_eq box36647_15_gram1221_checked box36647_15_gram1224_checked

private def box36647_15_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1219_right.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a661849154615295a181a921a661849154615281a921a9a96495648654915481547154a4517451))).map Grid.toRows)
private def box36647_15_gram1225_run0 : Option (Grid 11) := box36647_15_gram1225_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1225_run0_eq : (box36647_15_gram1219_right.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a661849154615295a181a921a661849154615281a921a9a96495648654915481547154a4517451)) = box36647_15_gram1225_run0 := by decide +kernel

private def box36647_15_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1225_run0.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a661849154615295a181a921a661849154615281a921a9))).map Grid.toRows)
private def box36647_15_gram1225_run8 : Option (Grid 11) := box36647_15_gram1225_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1225_run8_eq : (box36647_15_gram1225_run0.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a661849154615295a181a921a661849154615281a921a9)) = box36647_15_gram1225_run8 := by decide +kernel

private def box36647_15_gram1225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1225_run8.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a6618491546152))).map Grid.toRows)
private def box36647_15_gram1225_run16 : Option (Grid 11) := box36647_15_gram1225_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1225_run16_eq : (box36647_15_gram1225_run8.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a6618491546152)) = box36647_15_gram1225_run16 := by decide +kernel

private def box36647_15_gram1225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1225_run16.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a4))).map Grid.toRows)
private def box36647_15_gram1225_run24 : Option (Grid 11) := box36647_15_gram1225_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1225_run24_eq : (box36647_15_gram1225_run16.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a4)) = box36647_15_gram1225_run24 := by decide +kernel

private def box36647_15_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1225_run24.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a9))).map Grid.toRows)
private def box36647_15_gram1225_run32 : Option (Grid 11) := box36647_15_gram1225_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1225_run32_eq : (box36647_15_gram1225_run24.bind (run row36647Orientation.signs 8 0x9154615495a6618495a1a96181a991a461846152a96181a9)) = box36647_15_gram1225_run32 := by decide +kernel

private def box36647_15_gram1225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1225_run32.bind (run row36647Orientation.signs 4 0x9154615495a66184))).map Grid.toRows)
private def box36647_15_gram1225_run40 : Option (Grid 11) := box36647_15_gram1225_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1225_run40_eq : (box36647_15_gram1225_run32.bind (run row36647Orientation.signs 4 0x9154615495a66184)) = box36647_15_gram1225_run40 := by decide +kernel

private theorem box36647_15_gram1225_run : box36647_15_gram1219_right.bind (run row36647Orientation.signs 44 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a661849154615295a181a921a661849154615281a921a9a96495648654915481547154a4517451) = box36647_15_gram1225_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a661849154615295a181a921a661849154615281a921a9a96495648654915481547154a4517451 box36647_15_gram1225_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a661849154615295a181a921a661849154615281a921a9 box36647_15_gram1225_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a6618491546152 box36647_15_gram1225_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a4 box36647_15_gram1225_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x9154615495a6618495a1a96181a991a461846152a96181a9 box36647_15_gram1225_run32_eq (box36647_15_gram1225_run40_eq)))))

private def box36647_15_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1225_run40 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram1225_left : Option (Grid 11) := box36647_15_gram1225_leftRows.map Grid.ofRows
private theorem box36647_15_gram1225_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1225_run40 0 0 4 6 (-164259653656738) false = box36647_15_gram1225_left := by decide +kernel

private def box36647_15_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1225_run40 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram1225_right : Option (Grid 11) := box36647_15_gram1225_rightRows.map Grid.ofRows
private theorem box36647_15_gram1225_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1225_run40 0 0 4 6 (-164259653656738) true = box36647_15_gram1225_right := by decide +kernel

private def box36647_15_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1225_left.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a79176914051716550427691a96142515021312042a6a49621657694986491648654915461549561))).map Grid.toRows)
private def box36647_15_gram1226_run0 : Option (Grid 11) := box36647_15_gram1226_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1226_run0_eq : (box36647_15_gram1225_left.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a79176914051716550427691a96142515021312042a6a49621657694986491648654915461549561)) = box36647_15_gram1226_run0 := by decide +kernel

private def box36647_15_gram1226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_run0.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a79176914051716550427691a96142515021312042a6a496))).map Grid.toRows)
private def box36647_15_gram1226_run8 : Option (Grid 11) := box36647_15_gram1226_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1226_run8_eq : (box36647_15_gram1226_run0.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a79176914051716550427691a96142515021312042a6a496)) = box36647_15_gram1226_run8 := by decide +kernel

private def box36647_15_gram1226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_run8.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a791769140517165))).map Grid.toRows)
private def box36647_15_gram1226_run16 : Option (Grid 11) := box36647_15_gram1226_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1226_run16_eq : (box36647_15_gram1226_run8.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a791769140517165)) = box36647_15_gram1226_run16 := by decide +kernel

private def box36647_15_gram1226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_run16.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a3617165637276913240312043107165769132403120431071657691405132404310716550427691312042657165769132404310))).map Grid.toRows)
private def box36647_15_gram1226_run24 : Option (Grid 11) := box36647_15_gram1226_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1226_run24_eq : (box36647_15_gram1226_run16.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a3617165637276913240312043107165769132403120431071657691405132404310716550427691312042657165769132404310)) = box36647_15_gram1226_run24 := by decide +kernel

private def box36647_15_gram1226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_run24.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a36171656372769132403120431071657691324031204310716576914051324043107165))).map Grid.toRows)
private def box36647_15_gram1226_run32 : Option (Grid 11) := box36647_15_gram1226_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1226_run32_eq : (box36647_15_gram1226_run24.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a36171656372769132403120431071657691324031204310716576914051324043107165)) = box36647_15_gram1226_run32 := by decide +kernel

private def box36647_15_gram1226_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_run32.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240))).map Grid.toRows)
private def box36647_15_gram1226_run40 : Option (Grid 11) := box36647_15_gram1226_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1226_run40_eq : (box36647_15_gram1226_run32.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240)) = box36647_15_gram1226_run40 := by decide +kernel

private def box36647_15_gram1226_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_run40.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a3617165))).map Grid.toRows)
private def box36647_15_gram1226_run48 : Option (Grid 11) := box36647_15_gram1226_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1226_run48_eq : (box36647_15_gram1226_run40.bind (run row36647Orientation.signs 8 0x63a8a361312063a8716563727691a3617165)) = box36647_15_gram1226_run48 := by decide +kernel

private def box36647_15_gram1226_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_run48.bind (run row36647Orientation.signs 1 0x63a8))).map Grid.toRows)
private def box36647_15_gram1226_run56 : Option (Grid 11) := box36647_15_gram1226_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1226_run56_eq : (box36647_15_gram1226_run48.bind (run row36647Orientation.signs 1 0x63a8)) = box36647_15_gram1226_run56 := by decide +kernel

private theorem box36647_15_gram1226_run : box36647_15_gram1225_left.bind (run row36647Orientation.signs 57 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a79176914051716550427691a96142515021312042a6a49621657694986491648654915461549561) = box36647_15_gram1226_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a79176914051716550427691a96142515021312042a6a49621657694986491648654915461549561 box36647_15_gram1226_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a79176914051716550427691a96142515021312042a6a496 box36647_15_gram1226_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a791769140517165 box36647_15_gram1226_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x63a8a361312063a8716563727691a3617165637276913240312043107165769132403120431071657691405132404310716550427691312042657165769132404310 box36647_15_gram1226_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x63a8a361312063a8716563727691a36171656372769132403120431071657691324031204310716576914051324043107165 box36647_15_gram1226_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240 box36647_15_gram1226_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x63a8a361312063a8716563727691a3617165 box36647_15_gram1226_run48_eq (box36647_15_gram1226_run56_eq)))))))

private def box36647_15_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1226_run56 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1226_left : Option (Grid 11) := box36647_15_gram1226_leftRows.map Grid.ofRows
private theorem box36647_15_gram1226_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1226_run56 0 0 5 6 (66030530111298) false = box36647_15_gram1226_left := by decide +kernel

private def box36647_15_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1226_run56 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1226_right : Option (Grid 11) := box36647_15_gram1226_rightRows.map Grid.ofRows
private theorem box36647_15_gram1226_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1226_run56 0 0 5 6 (66030530111298) true = box36647_15_gram1226_right := by decide +kernel

private def box36647_15_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_left.bind (run row36647Orientation.signs 8 0x723121303120321031766385716586a453427691a4615361425185413120321081a963a83176a4654265a165716521659164615461527691a361))).map Grid.toRows)
private def box36647_15_gram1227_run0 : Option (Grid 11) := box36647_15_gram1227_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1227_run0_eq : (box36647_15_gram1226_left.bind (run row36647Orientation.signs 8 0x723121303120321031766385716586a453427691a4615361425185413120321081a963a83176a4654265a165716521659164615461527691a361)) = box36647_15_gram1227_run0 := by decide +kernel

private def box36647_15_gram1227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1227_run0.bind (run row36647Orientation.signs 8 0x723121303120321031766385716586a453427691a4615361425185413120321081a963a83176a4654265))).map Grid.toRows)
private def box36647_15_gram1227_run8 : Option (Grid 11) := box36647_15_gram1227_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1227_run8_eq : (box36647_15_gram1227_run0.bind (run row36647Orientation.signs 8 0x723121303120321031766385716586a453427691a4615361425185413120321081a963a83176a4654265)) = box36647_15_gram1227_run8 := by decide +kernel

private def box36647_15_gram1227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1227_run8.bind (run row36647Orientation.signs 8 0x723121303120321031766385716586a453427691a46153614251))).map Grid.toRows)
private def box36647_15_gram1227_run16 : Option (Grid 11) := box36647_15_gram1227_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1227_run16_eq : (box36647_15_gram1227_run8.bind (run row36647Orientation.signs 8 0x723121303120321031766385716586a453427691a46153614251)) = box36647_15_gram1227_run16 := by decide +kernel

private def box36647_15_gram1227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1227_run16.bind (run row36647Orientation.signs 5 0x72312130312032103176))).map Grid.toRows)
private def box36647_15_gram1227_run24 : Option (Grid 11) := box36647_15_gram1227_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1227_run24_eq : (box36647_15_gram1227_run16.bind (run row36647Orientation.signs 5 0x72312130312032103176)) = box36647_15_gram1227_run24 := by decide +kernel

private theorem box36647_15_gram1227_run : box36647_15_gram1226_left.bind (run row36647Orientation.signs 29 0x723121303120321031766385716586a453427691a4615361425185413120321081a963a83176a4654265a165716521659164615461527691a361) = box36647_15_gram1227_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x723121303120321031766385716586a453427691a4615361425185413120321081a963a83176a4654265a165716521659164615461527691a361 box36647_15_gram1227_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x723121303120321031766385716586a453427691a4615361425185413120321081a963a83176a4654265 box36647_15_gram1227_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x723121303120321031766385716586a453427691a46153614251 box36647_15_gram1227_run16_eq (box36647_15_gram1227_run24_eq)))

def box36647_15_gram1227 : Tree 11 := .close 29 0x723121303120321031766385716586a453427691a4615361425185413120321081a963a83176a4654265a165716521659164615461527691a361
private theorem box36647_15_gram1227_checked : box36647_15_gram1227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1226_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1227_run (by decide +kernel)

private def box36647_15_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1226_right.bind (run row36647Orientation.signs 8 0x428782a6749676858675876587328541321081a9317672a57165769163a882a6a265716521659164865461546152))).map Grid.toRows)
private def box36647_15_gram1228_run0 : Option (Grid 11) := box36647_15_gram1228_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1228_run0_eq : (box36647_15_gram1226_right.bind (run row36647Orientation.signs 8 0x428782a6749676858675876587328541321081a9317672a57165769163a882a6a265716521659164865461546152)) = box36647_15_gram1228_run0 := by decide +kernel

private def box36647_15_gram1228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1228_run0.bind (run row36647Orientation.signs 8 0x428782a6749676858675876587328541321081a9317672a57165769163a8))).map Grid.toRows)
private def box36647_15_gram1228_run8 : Option (Grid 11) := box36647_15_gram1228_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1228_run8_eq : (box36647_15_gram1228_run0.bind (run row36647Orientation.signs 8 0x428782a6749676858675876587328541321081a9317672a57165769163a8)) = box36647_15_gram1228_run8 := by decide +kernel

private def box36647_15_gram1228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1228_run8.bind (run row36647Orientation.signs 7 0x428782a674967685867587658732))).map Grid.toRows)
private def box36647_15_gram1228_run16 : Option (Grid 11) := box36647_15_gram1228_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1228_run16_eq : (box36647_15_gram1228_run8.bind (run row36647Orientation.signs 7 0x428782a674967685867587658732)) = box36647_15_gram1228_run16 := by decide +kernel

private theorem box36647_15_gram1228_run : box36647_15_gram1226_right.bind (run row36647Orientation.signs 23 0x428782a6749676858675876587328541321081a9317672a57165769163a882a6a265716521659164865461546152) = box36647_15_gram1228_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x428782a6749676858675876587328541321081a9317672a57165769163a882a6a265716521659164865461546152 box36647_15_gram1228_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x428782a6749676858675876587328541321081a9317672a57165769163a8 box36647_15_gram1228_run8_eq (box36647_15_gram1228_run16_eq))

def box36647_15_gram1228 : Tree 11 := .close 23 0x428782a6749676858675876587328541321081a9317672a57165769163a882a6a265716521659164865461546152
private theorem box36647_15_gram1228_checked : box36647_15_gram1228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1226_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1228_run (by decide +kernel)

def box36647_15_gram1226 : Tree 11 := .split 57 0x63a8a361312063a8716563727691a361716563727691324031204310716576913240312043107165769140513240431071655042769131204265716576913240431042a6a475a7657165a79176914051716550427691a96142515021312042a6a49621657694986491648654915461549561 5 6 (66030530111298) box36647_15_gram1227 box36647_15_gram1228
private theorem box36647_15_gram1226_checked : box36647_15_gram1226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1225_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1226_run box36647_15_gram1226_left_eq box36647_15_gram1226_right_eq box36647_15_gram1227_checked box36647_15_gram1228_checked

private def box36647_15_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1225_right.bind (run row36647Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box36647_15_gram1229_run0 : Option (Grid 11) := box36647_15_gram1229_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1229_run0_eq : (box36647_15_gram1225_right.bind (run row36647Orientation.signs 2 0x51646154)) = box36647_15_gram1229_run0 := by decide +kernel

private theorem box36647_15_gram1229_run : box36647_15_gram1225_right.bind (run row36647Orientation.signs 2 0x51646154) = box36647_15_gram1229_run0 :=
  box36647_15_gram1229_run0_eq

def box36647_15_gram1229 : Tree 11 := .close 2 0x51646154
private theorem box36647_15_gram1229_checked : box36647_15_gram1229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1225_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1229_run (by decide +kernel)

def box36647_15_gram1225 : Tree 11 := .split 44 0x9154615495a6618495a1a96181a991a461846152a96181a921a691a461846152a96181a921a691a461846152a96181a921a661849154615295a181a921a661849154615281a921a9a96495648654915481547154a4517451 4 6 (-164259653656738) box36647_15_gram1226 box36647_15_gram1229
private theorem box36647_15_gram1225_checked : box36647_15_gram1225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1219_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1225_run box36647_15_gram1225_left_eq box36647_15_gram1225_right_eq box36647_15_gram1226_checked box36647_15_gram1229_checked

def box36647_15_gram1219 : Tree 11 := .split 1 0xa265 4 5 (139702372770378) box36647_15_gram1220 box36647_15_gram1225
private theorem box36647_15_gram1219_checked : box36647_15_gram1219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1218_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1219_run box36647_15_gram1219_left_eq box36647_15_gram1219_right_eq box36647_15_gram1220_checked box36647_15_gram1225_checked

private def box36647_15_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1218_right.bind (run row36647Orientation.signs 6 0x9276769442a67465a2659564))).map Grid.toRows)
private def box36647_15_gram1230_run0 : Option (Grid 11) := box36647_15_gram1230_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1230_run0_eq : (box36647_15_gram1218_right.bind (run row36647Orientation.signs 6 0x9276769442a67465a2659564)) = box36647_15_gram1230_run0 := by decide +kernel

private theorem box36647_15_gram1230_run : box36647_15_gram1218_right.bind (run row36647Orientation.signs 6 0x9276769442a67465a2659564) = box36647_15_gram1230_run0 :=
  box36647_15_gram1230_run0_eq

private def box36647_15_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1230_run0 0 0 4 5 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram1230_left : Option (Grid 11) := box36647_15_gram1230_leftRows.map Grid.ofRows
private theorem box36647_15_gram1230_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1230_run0 0 0 4 5 (139702372770378) false = box36647_15_gram1230_left := by decide +kernel

private def box36647_15_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1230_run0 0 0 4 5 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram1230_right : Option (Grid 11) := box36647_15_gram1230_rightRows.map Grid.ofRows
private theorem box36647_15_gram1230_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1230_run0 0 0 4 5 (139702372770378) true = box36647_15_gram1230_right := by decide +kernel

private def box36647_15_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1230_left.bind (run row36647Orientation.signs 8 0x81a9a9619164618481a97154a96174517165618482546152425181a92154425121a9a96161849154615281a921a9a9649564865491548154))).map Grid.toRows)
private def box36647_15_gram1231_run0 : Option (Grid 11) := box36647_15_gram1231_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1231_run0_eq : (box36647_15_gram1230_left.bind (run row36647Orientation.signs 8 0x81a9a9619164618481a97154a96174517165618482546152425181a92154425121a9a96161849154615281a921a9a9649564865491548154)) = box36647_15_gram1231_run0 := by decide +kernel

private def box36647_15_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1231_run0.bind (run row36647Orientation.signs 8 0x81a9a9619164618481a97154a96174517165618482546152425181a92154425121a9a96161849154))).map Grid.toRows)
private def box36647_15_gram1231_run8 : Option (Grid 11) := box36647_15_gram1231_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1231_run8_eq : (box36647_15_gram1231_run0.bind (run row36647Orientation.signs 8 0x81a9a9619164618481a97154a96174517165618482546152425181a92154425121a9a96161849154)) = box36647_15_gram1231_run8 := by decide +kernel

private def box36647_15_gram1231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1231_run8.bind (run row36647Orientation.signs 8 0x81a9a9619164618481a97154a96174517165618482546152))).map Grid.toRows)
private def box36647_15_gram1231_run16 : Option (Grid 11) := box36647_15_gram1231_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1231_run16_eq : (box36647_15_gram1231_run8.bind (run row36647Orientation.signs 8 0x81a9a9619164618481a97154a96174517165618482546152)) = box36647_15_gram1231_run16 := by decide +kernel

private def box36647_15_gram1231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1231_run16.bind (run row36647Orientation.signs 4 0x81a9a96191646184))).map Grid.toRows)
private def box36647_15_gram1231_run24 : Option (Grid 11) := box36647_15_gram1231_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1231_run24_eq : (box36647_15_gram1231_run16.bind (run row36647Orientation.signs 4 0x81a9a96191646184)) = box36647_15_gram1231_run24 := by decide +kernel

private theorem box36647_15_gram1231_run : box36647_15_gram1230_left.bind (run row36647Orientation.signs 28 0x81a9a9619164618481a97154a96174517165618482546152425181a92154425121a9a96161849154615281a921a9a9649564865491548154) = box36647_15_gram1231_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x81a9a9619164618481a97154a96174517165618482546152425181a92154425121a9a96161849154615281a921a9a9649564865491548154 box36647_15_gram1231_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x81a9a9619164618481a97154a96174517165618482546152425181a92154425121a9a96161849154 box36647_15_gram1231_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x81a9a9619164618481a97154a96174517165618482546152 box36647_15_gram1231_run16_eq (box36647_15_gram1231_run24_eq)))

private def box36647_15_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1231_run24 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram1231_left : Option (Grid 11) := box36647_15_gram1231_leftRows.map Grid.ofRows
private theorem box36647_15_gram1231_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1231_run24 0 0 4 6 (-164259653656738) false = box36647_15_gram1231_left := by decide +kernel

private def box36647_15_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1231_run24 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram1231_right : Option (Grid 11) := box36647_15_gram1231_rightRows.map Grid.ofRows
private theorem box36647_15_gram1231_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1231_run24 0 0 4 6 (-164259653656738) true = box36647_15_gram1231_right := by decide +kernel

private def box36647_15_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1231_left.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691a961749692a49164a4525042769182a642a6a496746576946184986491648654))).map Grid.toRows)
private def box36647_15_gram1232_run0 : Option (Grid 11) := box36647_15_gram1232_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1232_run0_eq : (box36647_15_gram1231_left.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691a961749692a49164a4525042769182a642a6a496746576946184986491648654)) = box36647_15_gram1232_run0 := by decide +kernel

private def box36647_15_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1232_run0.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691a961749692a49164a4525042769182a6))).map Grid.toRows)
private def box36647_15_gram1232_run8 : Option (Grid 11) := box36647_15_gram1232_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1232_run8_eq : (box36647_15_gram1232_run0.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691a961749692a49164a4525042769182a6)) = box36647_15_gram1232_run8 := by decide +kernel

private def box36647_15_gram1232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1232_run8.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691))).map Grid.toRows)
private def box36647_15_gram1232_run16 : Option (Grid 11) := box36647_15_gram1232_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1232_run16_eq : (box36647_15_gram1232_run8.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691)) = box36647_15_gram1232_run16 := by decide +kernel

private def box36647_15_gram1232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1232_run16.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a79176914051749692767154504276914051))).map Grid.toRows)
private def box36647_15_gram1232_run24 : Option (Grid 11) := box36647_15_gram1232_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1232_run24_eq : (box36647_15_gram1232_run16.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a79176914051749692767154504276914051)) = box36647_15_gram1232_run24 := by decide +kernel

private def box36647_15_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1232_run24.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a791))).map Grid.toRows)
private def box36647_15_gram1232_run32 : Option (Grid 11) := box36647_15_gram1232_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1232_run32_eq : (box36647_15_gram1232_run24.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051927676917154749272a5a7655042a791)) = box36647_15_gram1232_run32 := by decide +kernel

private def box36647_15_gram1232_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1232_run32.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051))).map Grid.toRows)
private def box36647_15_gram1232_run40 : Option (Grid 11) := box36647_15_gram1232_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1232_run40_eq : (box36647_15_gram1232_run32.bind (run row36647Orientation.signs 8 0x71547083749287428042704250424051)) = box36647_15_gram1232_run40 := by decide +kernel

private theorem box36647_15_gram1232_run : box36647_15_gram1231_left.bind (run row36647Orientation.signs 48 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691a961749692a49164a4525042769182a642a6a496746576946184986491648654) = box36647_15_gram1232_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691a961749692a49164a4525042769182a642a6a496746576946184986491648654 box36647_15_gram1232_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691a961749692a49164a4525042769182a6 box36647_15_gram1232_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691 box36647_15_gram1232_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x71547083749287428042704250424051927676917154749272a5a7655042a79176914051749692767154504276914051 box36647_15_gram1232_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x71547083749287428042704250424051927676917154749272a5a7655042a791 box36647_15_gram1232_run32_eq (box36647_15_gram1232_run40_eq)))))

private def box36647_15_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1232_run40 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram1232_left : Option (Grid 11) := box36647_15_gram1232_leftRows.map Grid.ofRows
private theorem box36647_15_gram1232_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1232_run40 0 0 5 6 (90587810997658) false = box36647_15_gram1232_left := by decide +kernel

private def box36647_15_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1232_run40 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram1232_right : Option (Grid 11) := box36647_15_gram1232_rightRows.map Grid.ofRows
private theorem box36647_15_gram1232_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1232_run40 0 0 5 6 (90587810997658) true = box36647_15_gram1232_right := by decide +kernel

private def box36647_15_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1232_left.bind (run row36647Orientation.signs 8 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a672a5a765a465a2654265a1657165216595649164615443726152769140513270))).map Grid.toRows)
private def box36647_15_gram1233_run0 : Option (Grid 11) := box36647_15_gram1233_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1233_run0_eq : (box36647_15_gram1232_left.bind (run row36647Orientation.signs 8 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a672a5a765a465a2654265a1657165216595649164615443726152769140513270)) = box36647_15_gram1233_run0 := by decide +kernel

private def box36647_15_gram1233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1233_run0.bind (run row36647Orientation.signs 8 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a672a5a765a465a2654265a16571652165))).map Grid.toRows)
private def box36647_15_gram1233_run8 : Option (Grid 11) := box36647_15_gram1233_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1233_run8_eq : (box36647_15_gram1233_run0.bind (run row36647Orientation.signs 8 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a672a5a765a465a2654265a16571652165)) = box36647_15_gram1233_run8 := by decide +kernel

private def box36647_15_gram1233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1233_run8.bind (run row36647Orientation.signs 8 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a6))).map Grid.toRows)
private def box36647_15_gram1233_run16 : Option (Grid 11) := box36647_15_gram1233_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1233_run16_eq : (box36647_15_gram1233_run8.bind (run row36647Orientation.signs 8 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a6)) = box36647_15_gram1233_run16 := by decide +kernel

private def box36647_15_gram1233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1233_run16.bind (run row36647Orientation.signs 8 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a4))).map Grid.toRows)
private def box36647_15_gram1233_run24 : Option (Grid 11) := box36647_15_gram1233_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1233_run24_eq : (box36647_15_gram1233_run16.bind (run row36647Orientation.signs 8 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a4)) = box36647_15_gram1233_run24 := by decide +kernel

private def box36647_15_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1233_run24.bind (run row36647Orientation.signs 8 0x827676a572a5a785a2657694659495747483827387437482438243728742))).map Grid.toRows)
private def box36647_15_gram1233_run32 : Option (Grid 11) := box36647_15_gram1233_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1233_run32_eq : (box36647_15_gram1233_run24.bind (run row36647Orientation.signs 8 0x827676a572a5a785a2657694659495747483827387437482438243728742)) = box36647_15_gram1233_run32 := by decide +kernel

private def box36647_15_gram1233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1233_run32.bind (run row36647Orientation.signs 7 0x827676a572a5a785a26576946594))).map Grid.toRows)
private def box36647_15_gram1233_run40 : Option (Grid 11) := box36647_15_gram1233_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1233_run40_eq : (box36647_15_gram1233_run32.bind (run row36647Orientation.signs 7 0x827676a572a5a785a26576946594)) = box36647_15_gram1233_run40 := by decide +kernel

private theorem box36647_15_gram1233_run : box36647_15_gram1232_left.bind (run row36647Orientation.signs 47 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a672a5a765a465a2654265a1657165216595649164615443726152769140513270) = box36647_15_gram1233_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a672a5a765a465a2654265a1657165216595649164615443726152769140513270 box36647_15_gram1233_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a672a5a765a465a2654265a16571652165 box36647_15_gram1233_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a6 box36647_15_gram1233_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a4 box36647_15_gram1233_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x827676a572a5a785a2657694659495747483827387437482438243728742 box36647_15_gram1233_run32_eq (box36647_15_gram1233_run40_eq)))))

def box36647_15_gram1233 : Tree 11 := .close 47 0x827676a572a5a785a265769465949574748382738743748243824372874287328541324081a982a642a6749686a44382a4627691a96140515021324082a672a5a765a465a2654265a1657165216595649164615443726152769140513270
private theorem box36647_15_gram1233_checked : box36647_15_gram1233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1232_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1233_run (by decide +kernel)

private def box36647_15_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1232_right.bind (run row36647Orientation.signs 8 0x87428732324074924382437282a642a672a5a265))).map Grid.toRows)
private def box36647_15_gram1234_run0 : Option (Grid 11) := box36647_15_gram1234_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1234_run0_eq : (box36647_15_gram1232_right.bind (run row36647Orientation.signs 8 0x87428732324074924382437282a642a672a5a265)) = box36647_15_gram1234_run0 := by decide +kernel

private def box36647_15_gram1234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1234_run0.bind (run row36647Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box36647_15_gram1234_run8 : Option (Grid 11) := box36647_15_gram1234_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1234_run8_eq : (box36647_15_gram1234_run0.bind (run row36647Orientation.signs 2 0x87428732)) = box36647_15_gram1234_run8 := by decide +kernel

private theorem box36647_15_gram1234_run : box36647_15_gram1232_right.bind (run row36647Orientation.signs 10 0x87428732324074924382437282a642a672a5a265) = box36647_15_gram1234_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x87428732324074924382437282a642a672a5a265 box36647_15_gram1234_run0_eq (box36647_15_gram1234_run8_eq)

def box36647_15_gram1234 : Tree 11 := .close 10 0x87428732324074924382437282a642a672a5a265
private theorem box36647_15_gram1234_checked : box36647_15_gram1234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1232_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1234_run (by decide +kernel)

def box36647_15_gram1232 : Tree 11 := .split 48 0x71547083749287428042704250424051927676917154749272a5a7655042a7917691405174969276715450427691405174967154504276914051749671547691a961749692a49164a4525042769182a642a6a496746576946184986491648654 5 6 (90587810997658) box36647_15_gram1233 box36647_15_gram1234
private theorem box36647_15_gram1232_checked : box36647_15_gram1232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1231_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1232_run box36647_15_gram1232_left_eq box36647_15_gram1232_right_eq box36647_15_gram1233_checked box36647_15_gram1234_checked

private def box36647_15_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1231_right.bind (run row36647Orientation.signs 7 0x96424296927692a47694a264a462))).map Grid.toRows)
private def box36647_15_gram1235_run0 : Option (Grid 11) := box36647_15_gram1235_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1235_run0_eq : (box36647_15_gram1231_right.bind (run row36647Orientation.signs 7 0x96424296927692a47694a264a462)) = box36647_15_gram1235_run0 := by decide +kernel

private theorem box36647_15_gram1235_run : box36647_15_gram1231_right.bind (run row36647Orientation.signs 7 0x96424296927692a47694a264a462) = box36647_15_gram1235_run0 :=
  box36647_15_gram1235_run0_eq

def box36647_15_gram1235 : Tree 11 := .close 7 0x96424296927692a47694a264a462
private theorem box36647_15_gram1235_checked : box36647_15_gram1235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1231_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1235_run (by decide +kernel)

def box36647_15_gram1231 : Tree 11 := .split 28 0x81a9a9619164618481a97154a96174517165618482546152425181a92154425121a9a96161849154615281a921a9a9649564865491548154 4 6 (-164259653656738) box36647_15_gram1232 box36647_15_gram1235
private theorem box36647_15_gram1231_checked : box36647_15_gram1231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1230_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1231_run box36647_15_gram1231_left_eq box36647_15_gram1231_right_eq box36647_15_gram1232_checked box36647_15_gram1235_checked

private def box36647_15_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1230_right.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a6769461849154615281a921a982a692767465a96495648654765491548154a4515041))).map Grid.toRows)
private def box36647_15_gram1236_run0 : Option (Grid 11) := box36647_15_gram1236_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1236_run0_eq : (box36647_15_gram1230_right.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a6769461849154615281a921a982a692767465a96495648654765491548154a4515041)) = box36647_15_gram1236_run0 := by decide +kernel

private def box36647_15_gram1236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_run0.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a6769461849154615281a921a982a692767465))).map Grid.toRows)
private def box36647_15_gram1236_run8 : Option (Grid 11) := box36647_15_gram1236_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1236_run8_eq : (box36647_15_gram1236_run0.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a6769461849154615281a921a982a692767465)) = box36647_15_gram1236_run8 := by decide +kernel

private def box36647_15_gram1236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_run8.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a67694))).map Grid.toRows)
private def box36647_15_gram1236_run16 : Option (Grid 11) := box36647_15_gram1236_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1236_run16_eq : (box36647_15_gram1236_run8.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a67694)) = box36647_15_gram1236_run16 := by decide +kernel

private def box36647_15_gram1236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_run16.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a9617451))).map Grid.toRows)
private def box36647_15_gram1236_run24 : Option (Grid 11) := box36647_15_gram1236_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1236_run24_eq : (box36647_15_gram1236_run16.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a9617451)) = box36647_15_gram1236_run24 := by decide +kernel

private def box36647_15_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_run24.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a9))).map Grid.toRows)
private def box36647_15_gram1236_run32 : Option (Grid 11) := box36647_15_gram1236_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1236_run32_eq : (box36647_15_gram1236_run24.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a9)) = box36647_15_gram1236_run32 := by decide +kernel

private def box36647_15_gram1236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_run32.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a62165))).map Grid.toRows)
private def box36647_15_gram1236_run40 : Option (Grid 11) := box36647_15_gram1236_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1236_run40_eq : (box36647_15_gram1236_run32.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a62165)) = box36647_15_gram1236_run40 := by decide +kernel

private def box36647_15_gram1236_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_run40.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a6749661848254915470626052))).map Grid.toRows)
private def box36647_15_gram1236_run48 : Option (Grid 11) := box36647_15_gram1236_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1236_run48_eq : (box36647_15_gram1236_run40.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561405195a6749661848254915470626052)) = box36647_15_gram1236_run48 := by decide +kernel

private def box36647_15_gram1236_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_run48.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561))).map Grid.toRows)
private def box36647_15_gram1236_run56 : Option (Grid 11) := box36647_15_gram1236_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1236_run56_eq : (box36647_15_gram1236_run48.bind (run row36647Orientation.signs 8 0x749672a5a7917691a961915471549561)) = box36647_15_gram1236_run56 := by decide +kernel

private theorem box36647_15_gram1236_run : box36647_15_gram1230_right.bind (run row36647Orientation.signs 64 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a6769461849154615281a921a982a692767465a96495648654765491548154a4515041) = box36647_15_gram1236_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a6769461849154615281a921a982a692767465a96495648654765491548154a4515041 box36647_15_gram1236_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a6769461849154615281a921a982a692767465 box36647_15_gram1236_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a67694 box36647_15_gram1236_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a9617451 box36647_15_gram1236_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a9 box36647_15_gram1236_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a62165 box36647_15_gram1236_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x749672a5a7917691a961915471549561405195a6749661848254915470626052 box36647_15_gram1236_run48_eq (box36647_15_gram1236_run56_eq)))))))

private def box36647_15_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1236_run56 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram1236_left : Option (Grid 11) := box36647_15_gram1236_leftRows.map Grid.ofRows
private theorem box36647_15_gram1236_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1236_run56 0 0 4 6 (-164259653656738) false = box36647_15_gram1236_left := by decide +kernel

private def box36647_15_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1236_run56 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram1236_right : Option (Grid 11) := box36647_15_gram1236_rightRows.map Grid.ofRows
private theorem box36647_15_gram1236_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1236_run56 0 0 4 6 (-164259653656738) true = box36647_15_gram1236_right := by decide +kernel

private def box36647_15_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_left.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042a7917691a9614251324082a642a6a49621656184986491648654715443723270))).map Grid.toRows)
private def box36647_15_gram1237_run0 : Option (Grid 11) := box36647_15_gram1237_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1237_run0_eq : (box36647_15_gram1236_left.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042a7917691a9614251324082a642a6a49621656184986491648654715443723270)) = box36647_15_gram1237_run0 := by decide +kernel

private def box36647_15_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1237_run0.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042a7917691a9614251324082a642a6a496))).map Grid.toRows)
private def box36647_15_gram1237_run8 : Option (Grid 11) := box36647_15_gram1237_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1237_run8_eq : (box36647_15_gram1237_run0.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042a7917691a9614251324082a642a6a496)) = box36647_15_gram1237_run8 := by decide +kernel

private def box36647_15_gram1237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1237_run8.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042))).map Grid.toRows)
private def box36647_15_gram1237_run16 : Option (Grid 11) := box36647_15_gram1237_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1237_run16_eq : (box36647_15_gram1237_run8.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042)) = box36647_15_gram1237_run16 := by decide +kernel

private def box36647_15_gram1237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1237_run16.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a3428732))).map Grid.toRows)
private def box36647_15_gram1237_run24 : Option (Grid 11) := box36647_15_gram1237_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1237_run24_eq : (box36647_15_gram1237_run16.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a3428732)) = box36647_15_gram1237_run24 := by decide +kernel

private def box36647_15_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1237_run24.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5))).map Grid.toRows)
private def box36647_15_gram1237_run32 : Option (Grid 11) := box36647_15_gram1237_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1237_run32_eq : (box36647_15_gram1237_run24.bind (run row36647Orientation.signs 8 0x869498749843748243829872937243728732324093a87496927672a5)) = box36647_15_gram1237_run32 := by decide +kernel

private def box36647_15_gram1237_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1237_run32.bind (run row36647Orientation.signs 6 0x869498749843748243829872))).map Grid.toRows)
private def box36647_15_gram1237_run40 : Option (Grid 11) := box36647_15_gram1237_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1237_run40_eq : (box36647_15_gram1237_run32.bind (run row36647Orientation.signs 6 0x869498749843748243829872)) = box36647_15_gram1237_run40 := by decide +kernel

private theorem box36647_15_gram1237_run : box36647_15_gram1236_left.bind (run row36647Orientation.signs 46 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042a7917691a9614251324082a642a6a49621656184986491648654715443723270) = box36647_15_gram1237_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042a7917691a9614251324082a642a6a49621656184986491648654715443723270 box36647_15_gram1237_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042a7917691a9614251324082a642a6a496 box36647_15_gram1237_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042 box36647_15_gram1237_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a3428732 box36647_15_gram1237_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x869498749843748243829872937243728732324093a87496927672a5 box36647_15_gram1237_run32_eq (box36647_15_gram1237_run40_eq)))))

def box36647_15_gram1237 : Tree 11 := .close 46 0x869498749843748243829872937243728732324093a87496927672a5a785a7657694748243829872a342873240518541324081a9749672a543825042a7917691a9614251324082a642a6a49621656184986491648654715443723270
private theorem box36647_15_gram1237_checked : box36647_15_gram1237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1236_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1237_run (by decide +kernel)

private def box36647_15_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1236_right.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a443825042a7917691a4614251324081a942a6216592a46184986491644372a462))).map Grid.toRows)
private def box36647_15_gram1238_run0 : Option (Grid 11) := box36647_15_gram1238_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1238_run0_eq : (box36647_15_gram1236_right.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a443825042a7917691a4614251324081a942a6216592a46184986491644372a462)) = box36647_15_gram1238_run0 := by decide +kernel

private def box36647_15_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1238_run0.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a443825042a7917691a4614251324081a9))).map Grid.toRows)
private def box36647_15_gram1238_run8 : Option (Grid 11) := box36647_15_gram1238_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1238_run8_eq : (box36647_15_gram1238_run0.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a443825042a7917691a4614251324081a9)) = box36647_15_gram1238_run8 := by decide +kernel

private def box36647_15_gram1238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1238_run8.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a4))).map Grid.toRows)
private def box36647_15_gram1238_run16 : Option (Grid 11) := box36647_15_gram1238_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1238_run16_eq : (box36647_15_gram1238_run8.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a4)) = box36647_15_gram1238_run16 := by decide +kernel

private def box36647_15_gram1238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1238_run16.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a765769492649243749274824382937287324051))).map Grid.toRows)
private def box36647_15_gram1238_run24 : Option (Grid 11) := box36647_15_gram1238_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1238_run24_eq : (box36647_15_gram1238_run16.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a765769492649243749274824382937287324051)) = box36647_15_gram1238_run24 := by decide +kernel

private def box36647_15_gram1238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1238_run24.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a7657694))).map Grid.toRows)
private def box36647_15_gram1238_run32 : Option (Grid 11) := box36647_15_gram1238_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1238_run32_eq : (box36647_15_gram1238_run24.bind (run row36647Orientation.signs 8 0x87428732324082a67496a296429672a5a7858675a7657694)) = box36647_15_gram1238_run32 := by decide +kernel

private def box36647_15_gram1238_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1238_run32.bind (run row36647Orientation.signs 4 0x87428732324082a6))).map Grid.toRows)
private def box36647_15_gram1238_run40 : Option (Grid 11) := box36647_15_gram1238_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1238_run40_eq : (box36647_15_gram1238_run32.bind (run row36647Orientation.signs 4 0x87428732324082a6)) = box36647_15_gram1238_run40 := by decide +kernel

private theorem box36647_15_gram1238_run : box36647_15_gram1236_right.bind (run row36647Orientation.signs 44 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a443825042a7917691a4614251324081a942a6216592a46184986491644372a462) = box36647_15_gram1238_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a443825042a7917691a4614251324081a942a6216592a46184986491644372a462 box36647_15_gram1238_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a443825042a7917691a4614251324081a9 box36647_15_gram1238_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a4 box36647_15_gram1238_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x87428732324082a67496a296429672a5a7858675a765769492649243749274824382937287324051 box36647_15_gram1238_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x87428732324082a67496a296429672a5a7858675a7657694 box36647_15_gram1238_run32_eq (box36647_15_gram1238_run40_eq)))))

def box36647_15_gram1238 : Tree 11 := .close 44 0x87428732324082a67496a296429672a5a7858675a7657694926492437492748243829372873240518541324082a67496927672a5a76586a443825042a7917691a4614251324081a942a6216592a46184986491644372a462
private theorem box36647_15_gram1238_checked : box36647_15_gram1238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1236_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1238_run (by decide +kernel)

def box36647_15_gram1236 : Tree 11 := .split 64 0x749672a5a7917691a961915471549561405195a674966184825491547062605250427691a9619561425181a995a6216561849164a96181a961849164a96181a961849164a96181a961847154a961745181a9716561846152a96181a921a6769461849154615281a921a982a692767465a96495648654765491548154a4515041 4 6 (-164259653656738) box36647_15_gram1237 box36647_15_gram1238
private theorem box36647_15_gram1236_checked : box36647_15_gram1236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1230_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1236_run box36647_15_gram1236_left_eq box36647_15_gram1236_right_eq box36647_15_gram1237_checked box36647_15_gram1238_checked

def box36647_15_gram1230 : Tree 11 := .split 6 0x9276769442a67465a2659564 4 5 (139702372770378) box36647_15_gram1231 box36647_15_gram1236
private theorem box36647_15_gram1230_checked : box36647_15_gram1230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1218_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1230_run box36647_15_gram1230_left_eq box36647_15_gram1230_right_eq box36647_15_gram1231_checked box36647_15_gram1236_checked

def box36647_15_gram1218 : Tree 11 := .split 1 0x9864 5 6 (78309170554478) box36647_15_gram1219 box36647_15_gram1230
theorem box36647_15_gram1218_checked : box36647_15_gram1218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1192_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1218_run box36647_15_gram1218_left_eq box36647_15_gram1218_right_eq box36647_15_gram1219_checked box36647_15_gram1230_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
