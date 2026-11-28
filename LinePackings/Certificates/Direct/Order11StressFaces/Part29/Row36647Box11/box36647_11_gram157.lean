module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram137_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_11_gram157_run0 : Option (Grid 11) := box36647_11_gram157_run0Rows.map Grid.ofRows
private theorem box36647_11_gram157_run0_eq : (box36647_11_gram137_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram157_run0 := by decide +kernel

private theorem box36647_11_gram157_run : box36647_11_gram137_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_11_gram157_run0 :=
  box36647_11_gram157_run0_eq

private def box36647_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram157_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram157_left : Option (Grid 11) := box36647_11_gram157_leftRows.map Grid.ofRows
private theorem box36647_11_gram157_left_eq : splitChild? row36647Orientation.signs box36647_11_gram157_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram157_left := by decide +kernel

private def box36647_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram157_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram157_right : Option (Grid 11) := box36647_11_gram157_rightRows.map Grid.ofRows
private theorem box36647_11_gram157_right_eq : splitChild? row36647Orientation.signs box36647_11_gram157_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram157_right := by decide +kernel

private def box36647_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram157_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564))).map Grid.toRows)
private def box36647_11_gram158_run0 : Option (Grid 11) := box36647_11_gram158_run0Rows.map Grid.ofRows
private theorem box36647_11_gram158_run0_eq : (box36647_11_gram157_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564)) = box36647_11_gram158_run0 := by decide +kernel

private theorem box36647_11_gram158_run : box36647_11_gram157_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564) = box36647_11_gram158_run0 :=
  box36647_11_gram158_run0_eq

private def box36647_11_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram158_run0 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram158_left : Option (Grid 11) := box36647_11_gram158_leftRows.map Grid.ofRows
private theorem box36647_11_gram158_left_eq : splitChild? row36647Orientation.signs box36647_11_gram158_run0 0 0 5 6 (87089276379343) false = box36647_11_gram158_left := by decide +kernel

private def box36647_11_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram158_run0 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram158_right : Option (Grid 11) := box36647_11_gram158_rightRows.map Grid.ofRows
private theorem box36647_11_gram158_right_eq : splitChild? row36647Orientation.signs box36647_11_gram158_run0 0 0 5 6 (87089276379343) true = box36647_11_gram158_right := by decide +kernel

private def box36647_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram158_left.bind (run row36647Orientation.signs 4 0x6152a26521656152))).map Grid.toRows)
private def box36647_11_gram159_run0 : Option (Grid 11) := box36647_11_gram159_run0Rows.map Grid.ofRows
private theorem box36647_11_gram159_run0_eq : (box36647_11_gram158_left.bind (run row36647Orientation.signs 4 0x6152a26521656152)) = box36647_11_gram159_run0 := by decide +kernel

private theorem box36647_11_gram159_run : box36647_11_gram158_left.bind (run row36647Orientation.signs 4 0x6152a26521656152) = box36647_11_gram159_run0 :=
  box36647_11_gram159_run0_eq

private def box36647_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram159_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram159_left : Option (Grid 11) := box36647_11_gram159_leftRows.map Grid.ofRows
private theorem box36647_11_gram159_left_eq : splitChild? row36647Orientation.signs box36647_11_gram159_run0 0 0 4 5 (62136645636465) false = box36647_11_gram159_left := by decide +kernel

private def box36647_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram159_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram159_right : Option (Grid 11) := box36647_11_gram159_rightRows.map Grid.ofRows
private theorem box36647_11_gram159_right_eq : splitChild? row36647Orientation.signs box36647_11_gram159_run0 0 0 4 5 (62136645636465) true = box36647_11_gram159_right := by decide +kernel

private def box36647_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram159_left.bind (run row36647Orientation.signs 6 0x9154a452a465426595644251))).map Grid.toRows)
private def box36647_11_gram160_run0 : Option (Grid 11) := box36647_11_gram160_run0Rows.map Grid.ofRows
private theorem box36647_11_gram160_run0_eq : (box36647_11_gram159_left.bind (run row36647Orientation.signs 6 0x9154a452a465426595644251)) = box36647_11_gram160_run0 := by decide +kernel

private theorem box36647_11_gram160_run : box36647_11_gram159_left.bind (run row36647Orientation.signs 6 0x9154a452a465426595644251) = box36647_11_gram160_run0 :=
  box36647_11_gram160_run0_eq

private def box36647_11_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram160_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram160_left : Option (Grid 11) := box36647_11_gram160_leftRows.map Grid.ofRows
private theorem box36647_11_gram160_left_eq : splitChild? row36647Orientation.signs box36647_11_gram160_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram160_left := by decide +kernel

private def box36647_11_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram160_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram160_right : Option (Grid 11) := box36647_11_gram160_rightRows.map Grid.ofRows
private theorem box36647_11_gram160_right_eq : splitChild? row36647Orientation.signs box36647_11_gram160_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram160_right := by decide +kernel

private def box36647_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram160_left.bind (run row36647Orientation.signs 8 0x946595747451712072547083749287428041725481547492405185a682a6865492547254502185a681a67495216586a4869495646154))).map Grid.toRows)
private def box36647_11_gram161_run0 : Option (Grid 11) := box36647_11_gram161_run0Rows.map Grid.ofRows
private theorem box36647_11_gram161_run0_eq : (box36647_11_gram160_left.bind (run row36647Orientation.signs 8 0x946595747451712072547083749287428041725481547492405185a682a6865492547254502185a681a67495216586a4869495646154)) = box36647_11_gram161_run0 := by decide +kernel

private def box36647_11_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram161_run0.bind (run row36647Orientation.signs 8 0x946595747451712072547083749287428041725481547492405185a682a68654925472545021))).map Grid.toRows)
private def box36647_11_gram161_run8 : Option (Grid 11) := box36647_11_gram161_run8Rows.map Grid.ofRows
private theorem box36647_11_gram161_run8_eq : (box36647_11_gram161_run0.bind (run row36647Orientation.signs 8 0x946595747451712072547083749287428041725481547492405185a682a68654925472545021)) = box36647_11_gram161_run8 := by decide +kernel

private def box36647_11_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram161_run8.bind (run row36647Orientation.signs 8 0x94659574745171207254708374928742804172548154))).map Grid.toRows)
private def box36647_11_gram161_run16 : Option (Grid 11) := box36647_11_gram161_run16Rows.map Grid.ofRows
private theorem box36647_11_gram161_run16_eq : (box36647_11_gram161_run8.bind (run row36647Orientation.signs 8 0x94659574745171207254708374928742804172548154)) = box36647_11_gram161_run16 := by decide +kernel

private def box36647_11_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram161_run16.bind (run row36647Orientation.signs 3 0x946595747451))).map Grid.toRows)
private def box36647_11_gram161_run24 : Option (Grid 11) := box36647_11_gram161_run24Rows.map Grid.ofRows
private theorem box36647_11_gram161_run24_eq : (box36647_11_gram161_run16.bind (run row36647Orientation.signs 3 0x946595747451)) = box36647_11_gram161_run24 := by decide +kernel

private theorem box36647_11_gram161_run : box36647_11_gram160_left.bind (run row36647Orientation.signs 27 0x946595747451712072547083749287428041725481547492405185a682a6865492547254502185a681a67495216586a4869495646154) = box36647_11_gram161_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x946595747451712072547083749287428041725481547492405185a682a6865492547254502185a681a67495216586a4869495646154 box36647_11_gram161_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x946595747451712072547083749287428041725481547492405185a682a68654925472545021 box36647_11_gram161_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x94659574745171207254708374928742804172548154 box36647_11_gram161_run16_eq (box36647_11_gram161_run24_eq)))

def box36647_11_gram161 : Tree 11 := .close 27 0x946595747451712072547083749287428041725481547492405185a682a6865492547254502185a681a67495216586a4869495646154
private theorem box36647_11_gram161_checked : box36647_11_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram160_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram161_run (by decide +kernel)

private def box36647_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram160_right.bind (run row36647Orientation.signs 8 0x90755074705470837492874290a195419041804182a681a6749586a4a964925472549154a05240519541502174954265a1652165956491646154))).map Grid.toRows)
private def box36647_11_gram162_run0 : Option (Grid 11) := box36647_11_gram162_run0Rows.map Grid.ofRows
private theorem box36647_11_gram162_run0_eq : (box36647_11_gram160_right.bind (run row36647Orientation.signs 8 0x90755074705470837492874290a195419041804182a681a6749586a4a964925472549154a05240519541502174954265a1652165956491646154)) = box36647_11_gram162_run0 := by decide +kernel

private def box36647_11_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram162_run0.bind (run row36647Orientation.signs 8 0x90755074705470837492874290a195419041804182a681a6749586a4a964925472549154a05240519541))).map Grid.toRows)
private def box36647_11_gram162_run8 : Option (Grid 11) := box36647_11_gram162_run8Rows.map Grid.ofRows
private theorem box36647_11_gram162_run8_eq : (box36647_11_gram162_run0.bind (run row36647Orientation.signs 8 0x90755074705470837492874290a195419041804182a681a6749586a4a964925472549154a05240519541)) = box36647_11_gram162_run8 := by decide +kernel

private def box36647_11_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram162_run8.bind (run row36647Orientation.signs 8 0x90755074705470837492874290a195419041804182a681a67495))).map Grid.toRows)
private def box36647_11_gram162_run16 : Option (Grid 11) := box36647_11_gram162_run16Rows.map Grid.ofRows
private theorem box36647_11_gram162_run16_eq : (box36647_11_gram162_run8.bind (run row36647Orientation.signs 8 0x90755074705470837492874290a195419041804182a681a67495)) = box36647_11_gram162_run16 := by decide +kernel

private def box36647_11_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram162_run16.bind (run row36647Orientation.signs 5 0x90755074705470837492))).map Grid.toRows)
private def box36647_11_gram162_run24 : Option (Grid 11) := box36647_11_gram162_run24Rows.map Grid.ofRows
private theorem box36647_11_gram162_run24_eq : (box36647_11_gram162_run16.bind (run row36647Orientation.signs 5 0x90755074705470837492)) = box36647_11_gram162_run24 := by decide +kernel

private theorem box36647_11_gram162_run : box36647_11_gram160_right.bind (run row36647Orientation.signs 29 0x90755074705470837492874290a195419041804182a681a6749586a4a964925472549154a05240519541502174954265a1652165956491646154) = box36647_11_gram162_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x90755074705470837492874290a195419041804182a681a6749586a4a964925472549154a05240519541502174954265a1652165956491646154 box36647_11_gram162_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x90755074705470837492874290a195419041804182a681a6749586a4a964925472549154a05240519541 box36647_11_gram162_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x90755074705470837492874290a195419041804182a681a67495 box36647_11_gram162_run16_eq (box36647_11_gram162_run24_eq)))

def box36647_11_gram162 : Tree 11 := .close 29 0x90755074705470837492874290a195419041804182a681a6749586a4a964925472549154a05240519541502174954265a1652165956491646154
private theorem box36647_11_gram162_checked : box36647_11_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram160_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram162_run (by decide +kernel)

def box36647_11_gram160 : Tree 11 := .split 6 0x9154a452a465426595644251 4 6 (-186899799350857) box36647_11_gram161 box36647_11_gram162
private theorem box36647_11_gram160_checked : box36647_11_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram159_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram160_run box36647_11_gram160_left_eq box36647_11_gram160_right_eq box36647_11_gram161_checked box36647_11_gram162_checked

private def box36647_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram159_right.bind (run row36647Orientation.signs 2 0x61544251))).map Grid.toRows)
private def box36647_11_gram163_run0 : Option (Grid 11) := box36647_11_gram163_run0Rows.map Grid.ofRows
private theorem box36647_11_gram163_run0_eq : (box36647_11_gram159_right.bind (run row36647Orientation.signs 2 0x61544251)) = box36647_11_gram163_run0 := by decide +kernel

private theorem box36647_11_gram163_run : box36647_11_gram159_right.bind (run row36647Orientation.signs 2 0x61544251) = box36647_11_gram163_run0 :=
  box36647_11_gram163_run0_eq

private def box36647_11_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram163_run0 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram163_left : Option (Grid 11) := box36647_11_gram163_leftRows.map Grid.ofRows
private theorem box36647_11_gram163_left_eq : splitChild? row36647Orientation.signs box36647_11_gram163_run0 0 0 4 6 (-186899799350857) false = box36647_11_gram163_left := by decide +kernel

private def box36647_11_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram163_run0 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram163_right : Option (Grid 11) := box36647_11_gram163_rightRows.map Grid.ofRows
private theorem box36647_11_gram163_right_eq : splitChild? row36647Orientation.signs box36647_11_gram163_run0 0 0 4 6 (-186899799350857) true = box36647_11_gram163_right := by decide +kernel

private def box36647_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram163_left.bind (run row36647Orientation.signs 8 0x42a6925472547492a45242a692547254a45242a6a452502142a67495a4652165869495646154))).map Grid.toRows)
private def box36647_11_gram164_run0 : Option (Grid 11) := box36647_11_gram164_run0Rows.map Grid.ofRows
private theorem box36647_11_gram164_run0_eq : (box36647_11_gram163_left.bind (run row36647Orientation.signs 8 0x42a6925472547492a45242a692547254a45242a6a452502142a67495a4652165869495646154)) = box36647_11_gram164_run0 := by decide +kernel

private def box36647_11_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram164_run0.bind (run row36647Orientation.signs 8 0x42a6925472547492a45242a692547254a45242a6a452))).map Grid.toRows)
private def box36647_11_gram164_run8 : Option (Grid 11) := box36647_11_gram164_run8Rows.map Grid.ofRows
private theorem box36647_11_gram164_run8_eq : (box36647_11_gram164_run0.bind (run row36647Orientation.signs 8 0x42a6925472547492a45242a692547254a45242a6a452)) = box36647_11_gram164_run8 := by decide +kernel

private def box36647_11_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram164_run8.bind (run row36647Orientation.signs 3 0x42a692547254))).map Grid.toRows)
private def box36647_11_gram164_run16 : Option (Grid 11) := box36647_11_gram164_run16Rows.map Grid.ofRows
private theorem box36647_11_gram164_run16_eq : (box36647_11_gram164_run8.bind (run row36647Orientation.signs 3 0x42a692547254)) = box36647_11_gram164_run16 := by decide +kernel

private theorem box36647_11_gram164_run : box36647_11_gram163_left.bind (run row36647Orientation.signs 19 0x42a6925472547492a45242a692547254a45242a6a452502142a67495a4652165869495646154) = box36647_11_gram164_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x42a6925472547492a45242a692547254a45242a6a452502142a67495a4652165869495646154 box36647_11_gram164_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x42a6925472547492a45242a692547254a45242a6a452 box36647_11_gram164_run8_eq (box36647_11_gram164_run16_eq))

private def box36647_11_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram164_run16 0 0 4 5 (68374803322184) false).map Grid.toRows)
private def box36647_11_gram164_left : Option (Grid 11) := box36647_11_gram164_leftRows.map Grid.ofRows
private theorem box36647_11_gram164_left_eq : splitChild? row36647Orientation.signs box36647_11_gram164_run16 0 0 4 5 (68374803322184) false = box36647_11_gram164_left := by decide +kernel

private def box36647_11_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram164_run16 0 0 4 5 (68374803322184) true).map Grid.toRows)
private def box36647_11_gram164_right : Option (Grid 11) := box36647_11_gram164_rightRows.map Grid.ofRows
private theorem box36647_11_gram164_right_eq : splitChild? row36647Orientation.signs box36647_11_gram164_run16 0 0 4 5 (68374803322184) true = box36647_11_gram164_right := by decide +kernel

private def box36647_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram164_left.bind (run row36647Orientation.signs 8 0x2170712072107154705470837492874240518041502182a681a67495a16586a495649254725461542154749242514051))).map Grid.toRows)
private def box36647_11_gram165_run0 : Option (Grid 11) := box36647_11_gram165_run0Rows.map Grid.ofRows
private theorem box36647_11_gram165_run0_eq : (box36647_11_gram164_left.bind (run row36647Orientation.signs 8 0x2170712072107154705470837492874240518041502182a681a67495a16586a495649254725461542154749242514051)) = box36647_11_gram165_run0 := by decide +kernel

private def box36647_11_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram165_run0.bind (run row36647Orientation.signs 8 0x2170712072107154705470837492874240518041502182a681a67495a16586a4))).map Grid.toRows)
private def box36647_11_gram165_run8 : Option (Grid 11) := box36647_11_gram165_run8Rows.map Grid.ofRows
private theorem box36647_11_gram165_run8_eq : (box36647_11_gram165_run0.bind (run row36647Orientation.signs 8 0x2170712072107154705470837492874240518041502182a681a67495a16586a4)) = box36647_11_gram165_run8 := by decide +kernel

private def box36647_11_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram165_run8.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742))).map Grid.toRows)
private def box36647_11_gram165_run16 : Option (Grid 11) := box36647_11_gram165_run16Rows.map Grid.ofRows
private theorem box36647_11_gram165_run16_eq : (box36647_11_gram165_run8.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742)) = box36647_11_gram165_run16 := by decide +kernel

private theorem box36647_11_gram165_run : box36647_11_gram164_left.bind (run row36647Orientation.signs 24 0x2170712072107154705470837492874240518041502182a681a67495a16586a495649254725461542154749242514051) = box36647_11_gram165_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x2170712072107154705470837492874240518041502182a681a67495a16586a495649254725461542154749242514051 box36647_11_gram165_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x2170712072107154705470837492874240518041502182a681a67495a16586a4 box36647_11_gram165_run8_eq (box36647_11_gram165_run16_eq))

def box36647_11_gram165 : Tree 11 := .close 24 0x2170712072107154705470837492874240518041502182a681a67495a16586a495649254725461542154749242514051
private theorem box36647_11_gram165_checked : box36647_11_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram164_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram165_run (by decide +kernel)

private def box36647_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram164_right.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041502182a642a681a67495a165216586a49564725461547492a452504242514051))).map Grid.toRows)
private def box36647_11_gram166_run0 : Option (Grid 11) := box36647_11_gram166_run0Rows.map Grid.ofRows
private theorem box36647_11_gram166_run0_eq : (box36647_11_gram164_right.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041502182a642a681a67495a165216586a49564725461547492a452504242514051)) = box36647_11_gram166_run0 := by decide +kernel

private def box36647_11_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram166_run0.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041502182a642a681a67495a165216586a4))).map Grid.toRows)
private def box36647_11_gram166_run8 : Option (Grid 11) := box36647_11_gram166_run8Rows.map Grid.ofRows
private theorem box36647_11_gram166_run8_eq : (box36647_11_gram166_run0.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041502182a642a681a67495a165216586a4)) = box36647_11_gram166_run8 := by decide +kernel

private def box36647_11_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram166_run8.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041))).map Grid.toRows)
private def box36647_11_gram166_run16 : Option (Grid 11) := box36647_11_gram166_run16Rows.map Grid.ofRows
private theorem box36647_11_gram166_run16_eq : (box36647_11_gram166_run8.bind (run row36647Orientation.signs 8 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041)) = box36647_11_gram166_run16 := by decide +kernel

private def box36647_11_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram166_run16.bind (run row36647Orientation.signs 8 0x704343824372407270424071745140515021327021707120))).map Grid.toRows)
private def box36647_11_gram166_run24 : Option (Grid 11) := box36647_11_gram166_run24Rows.map Grid.ofRows
private theorem box36647_11_gram166_run24_eq : (box36647_11_gram166_run16.bind (run row36647Orientation.signs 8 0x704343824372407270424071745140515021327021707120)) = box36647_11_gram166_run24 := by decide +kernel

private def box36647_11_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram166_run24.bind (run row36647Orientation.signs 4 0x7043438243724072))).map Grid.toRows)
private def box36647_11_gram166_run32 : Option (Grid 11) := box36647_11_gram166_run32Rows.map Grid.ofRows
private theorem box36647_11_gram166_run32_eq : (box36647_11_gram166_run24.bind (run row36647Orientation.signs 4 0x7043438243724072)) = box36647_11_gram166_run32 := by decide +kernel

private theorem box36647_11_gram166_run : box36647_11_gram164_right.bind (run row36647Orientation.signs 36 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041502182a642a681a67495a165216586a49564725461547492a452504242514051) = box36647_11_gram166_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041502182a642a681a67495a165216586a49564725461547492a452504242514051 box36647_11_gram166_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041502182a642a681a67495a165216586a4 box36647_11_gram166_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041 box36647_11_gram166_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x704343824372407270424071745140515021327021707120 box36647_11_gram166_run24_eq (box36647_11_gram166_run32_eq))))

def box36647_11_gram166 : Tree 11 := .close 36 0x70434382437240727042407174514051502132702170712072547154215470547083874240518041502182a642a681a67495a165216586a49564725461547492a452504242514051
private theorem box36647_11_gram166_checked : box36647_11_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram164_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram166_run (by decide +kernel)

def box36647_11_gram164 : Tree 11 := .split 19 0x42a6925472547492a45242a692547254a45242a6a452502142a67495a4652165869495646154 4 5 (68374803322184) box36647_11_gram165 box36647_11_gram166
private theorem box36647_11_gram164_checked : box36647_11_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram163_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram164_run box36647_11_gram164_left_eq box36647_11_gram164_right_eq box36647_11_gram165_checked box36647_11_gram166_checked

private def box36647_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram163_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_11_gram167_run0 : Option (Grid 11) := box36647_11_gram167_run0Rows.map Grid.ofRows
private theorem box36647_11_gram167_run0_eq : (box36647_11_gram163_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_11_gram167_run0 := by decide +kernel

private theorem box36647_11_gram167_run : box36647_11_gram163_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_11_gram167_run0 :=
  box36647_11_gram167_run0_eq

def box36647_11_gram167 : Tree 11 := .close 1 0x6541
private theorem box36647_11_gram167_checked : box36647_11_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram163_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram167_run (by decide +kernel)

def box36647_11_gram163 : Tree 11 := .split 2 0x61544251 4 6 (-186899799350857) box36647_11_gram164 box36647_11_gram167
private theorem box36647_11_gram163_checked : box36647_11_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram159_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram163_run box36647_11_gram163_left_eq box36647_11_gram163_right_eq box36647_11_gram164_checked box36647_11_gram167_checked

def box36647_11_gram159 : Tree 11 := .split 4 0x6152a26521656152 4 5 (62136645636465) box36647_11_gram160 box36647_11_gram163
private theorem box36647_11_gram159_checked : box36647_11_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram158_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram159_run box36647_11_gram159_left_eq box36647_11_gram159_right_eq box36647_11_gram160_checked box36647_11_gram163_checked

private def box36647_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram158_right.bind (run row36647Orientation.signs 7 0x6152215442a6a465a26521656152))).map Grid.toRows)
private def box36647_11_gram168_run0 : Option (Grid 11) := box36647_11_gram168_run0Rows.map Grid.ofRows
private theorem box36647_11_gram168_run0_eq : (box36647_11_gram158_right.bind (run row36647Orientation.signs 7 0x6152215442a6a465a26521656152)) = box36647_11_gram168_run0 := by decide +kernel

private theorem box36647_11_gram168_run : box36647_11_gram158_right.bind (run row36647Orientation.signs 7 0x6152215442a6a465a26521656152) = box36647_11_gram168_run0 :=
  box36647_11_gram168_run0_eq

private def box36647_11_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram168_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram168_left : Option (Grid 11) := box36647_11_gram168_leftRows.map Grid.ofRows
private theorem box36647_11_gram168_left_eq : splitChild? row36647Orientation.signs box36647_11_gram168_run0 0 0 4 5 (62136645636465) false = box36647_11_gram168_left := by decide +kernel

private def box36647_11_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram168_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram168_right : Option (Grid 11) := box36647_11_gram168_rightRows.map Grid.ofRows
private theorem box36647_11_gram168_right_eq : splitChild? row36647Orientation.signs box36647_11_gram168_run0 0 0 4 5 (62136645636465) true = box36647_11_gram168_right := by decide +kernel

private def box36647_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram168_left.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a452426561544251))).map Grid.toRows)
private def box36647_11_gram169_run0 : Option (Grid 11) := box36647_11_gram169_run0Rows.map Grid.ofRows
private theorem box36647_11_gram169_run0_eq : (box36647_11_gram168_left.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a452426561544251)) = box36647_11_gram169_run0 := by decide +kernel

private def box36647_11_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram169_run0.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_11_gram169_run8 : Option (Grid 11) := box36647_11_gram169_run8Rows.map Grid.ofRows
private theorem box36647_11_gram169_run8_eq : (box36647_11_gram169_run0.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_11_gram169_run8 := by decide +kernel

private theorem box36647_11_gram169_run : box36647_11_gram168_left.bind (run row36647Orientation.signs 9 0x42a6a45242a6a45242a6a452426561544251) = box36647_11_gram169_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x42a6a45242a6a45242a6a452426561544251 box36647_11_gram169_run0_eq (box36647_11_gram169_run8_eq)

private def box36647_11_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram169_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram169_left : Option (Grid 11) := box36647_11_gram169_leftRows.map Grid.ofRows
private theorem box36647_11_gram169_left_eq : splitChild? row36647Orientation.signs box36647_11_gram169_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram169_left := by decide +kernel

private def box36647_11_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram169_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram169_right : Option (Grid 11) := box36647_11_gram169_rightRows.map Grid.ofRows
private theorem box36647_11_gram169_right_eq : splitChild? row36647Orientation.signs box36647_11_gram169_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram169_right := by decide +kernel

private def box36647_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram169_left.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051502185a642a686a4925472542154a45242a681a67495a465869495646154a452))).map Grid.toRows)
private def box36647_11_gram170_run0 : Option (Grid 11) := box36647_11_gram170_run0Rows.map Grid.ofRows
private theorem box36647_11_gram170_run0_eq : (box36647_11_gram169_left.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051502185a642a686a4925472542154a45242a681a67495a465869495646154a452)) = box36647_11_gram170_run0 := by decide +kernel

private def box36647_11_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run0.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051502185a642a686a4925472542154a452))).map Grid.toRows)
private def box36647_11_gram170_run8 : Option (Grid 11) := box36647_11_gram170_run8Rows.map Grid.ofRows
private theorem box36647_11_gram170_run8_eq : (box36647_11_gram170_run0.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051502185a642a686a4925472542154a452)) = box36647_11_gram170_run8 := by decide +kernel

private def box36647_11_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run8.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051))).map Grid.toRows)
private def box36647_11_gram170_run16 : Option (Grid 11) := box36647_11_gram170_run16Rows.map Grid.ofRows
private theorem box36647_11_gram170_run16_eq : (box36647_11_gram170_run8.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051)) = box36647_11_gram170_run16 := by decide +kernel

private def box36647_11_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run16.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6))).map Grid.toRows)
private def box36647_11_gram170_run24 : Option (Grid 11) := box36647_11_gram170_run24Rows.map Grid.ofRows
private theorem box36647_11_gram170_run24_eq : (box36647_11_gram170_run16.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6)) = box36647_11_gram170_run24 := by decide +kernel

private def box36647_11_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run24.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492))).map Grid.toRows)
private def box36647_11_gram170_run32 : Option (Grid 11) := box36647_11_gram170_run32Rows.map Grid.ofRows
private theorem box36647_11_gram170_run32_eq : (box36647_11_gram170_run24.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492)) = box36647_11_gram170_run32 := by decide +kernel

private def box36647_11_gram170_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run32.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a6))).map Grid.toRows)
private def box36647_11_gram170_run40 : Option (Grid 11) := box36647_11_gram170_run40Rows.map Grid.ofRows
private theorem box36647_11_gram170_run40_eq : (box36647_11_gram170_run32.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a6)) = box36647_11_gram170_run40 := by decide +kernel

private def box36647_11_gram170_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run40.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492))).map Grid.toRows)
private def box36647_11_gram170_run48 : Option (Grid 11) := box36647_11_gram170_run48Rows.map Grid.ofRows
private theorem box36647_11_gram170_run48_eq : (box36647_11_gram170_run40.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492)) = box36647_11_gram170_run48 := by decide +kernel

private def box36647_11_gram170_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run48.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a7617651745180415021712076948654925472548154715421547083749240728742745180417120))).map Grid.toRows)
private def box36647_11_gram170_run56 : Option (Grid 11) := box36647_11_gram170_run56Rows.map Grid.ofRows
private theorem box36647_11_gram170_run56_eq : (box36647_11_gram170_run48.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a7617651745180415021712076948654925472548154715421547083749240728742745180417120)) = box36647_11_gram170_run56 := by decide +kernel

private def box36647_11_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run56.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a76176517451804150217120769486549254725481547154))).map Grid.toRows)
private def box36647_11_gram170_run64 : Option (Grid 11) := box36647_11_gram170_run64Rows.map Grid.ofRows
private theorem box36647_11_gram170_run64_eq : (box36647_11_gram170_run56.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a76176517451804150217120769486549254725481547154)) = box36647_11_gram170_run64 := by decide +kernel

private def box36647_11_gram170_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run64.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041))).map Grid.toRows)
private def box36647_11_gram170_run72 : Option (Grid 11) := box36647_11_gram170_run72Rows.map Grid.ofRows
private theorem box36647_11_gram170_run72_eq : (box36647_11_gram170_run64.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041)) = box36647_11_gram170_run72 := by decide +kernel

private def box36647_11_gram170_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run72.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a765716570657694957470837492))).map Grid.toRows)
private def box36647_11_gram170_run80 : Option (Grid 11) := box36647_11_gram170_run80Rows.map Grid.ofRows
private theorem box36647_11_gram170_run80_eq : (box36647_11_gram170_run72.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a765716570657694957470837492)) = box36647_11_gram170_run80 := by decide +kernel

private def box36647_11_gram170_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run80.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a5))).map Grid.toRows)
private def box36647_11_gram170_run88 : Option (Grid 11) := box36647_11_gram170_run88Rows.map Grid.ofRows
private theorem box36647_11_gram170_run88_eq : (box36647_11_gram170_run80.bind (run row36647Orientation.signs 8 0x70547083408380737492437280728742706176517451405150413270712082a6507672a5)) = box36647_11_gram170_run88 := by decide +kernel

private def box36647_11_gram170_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run88.bind (run row36647Orientation.signs 8 0x7054708340838073749243728072874270617651))).map Grid.toRows)
private def box36647_11_gram170_run96 : Option (Grid 11) := box36647_11_gram170_run96Rows.map Grid.ofRows
private theorem box36647_11_gram170_run96_eq : (box36647_11_gram170_run88.bind (run row36647Orientation.signs 8 0x7054708340838073749243728072874270617651)) = box36647_11_gram170_run96 := by decide +kernel

private def box36647_11_gram170_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram170_run96.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_11_gram170_run104 : Option (Grid 11) := box36647_11_gram170_run104Rows.map Grid.ofRows
private theorem box36647_11_gram170_run104_eq : (box36647_11_gram170_run96.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_11_gram170_run104 := by decide +kernel

private theorem box36647_11_gram170_run : box36647_11_gram169_left.bind (run row36647Orientation.signs 106 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051502185a642a686a4925472542154a45242a681a67495a465869495646154a452) = box36647_11_gram170_run104 :=
  run_from_eq row36647Orientation.signs 8 98 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051502185a642a686a4925472542154a45242a681a67495a465869495646154a452 box36647_11_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 90 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051502185a642a686a4925472542154a452 box36647_11_gram170_run8_eq (run_from_eq row36647Orientation.signs 8 82 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051 box36647_11_gram170_run16_eq (run_from_eq row36647Orientation.signs 8 74 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6 box36647_11_gram170_run24_eq (run_from_eq row36647Orientation.signs 8 66 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492 box36647_11_gram170_run32_eq (run_from_eq row36647Orientation.signs 8 58 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a6 box36647_11_gram170_run40_eq (run_from_eq row36647Orientation.signs 8 50 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492 box36647_11_gram170_run48_eq (run_from_eq row36647Orientation.signs 8 42 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a7617651745180415021712076948654925472548154715421547083749240728742745180417120 box36647_11_gram170_run56_eq (run_from_eq row36647Orientation.signs 8 34 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a76176517451804150217120769486549254725481547154 box36647_11_gram170_run64_eq (run_from_eq row36647Orientation.signs 8 26 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041 box36647_11_gram170_run72_eq (run_from_eq row36647Orientation.signs 8 18 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a765716570657694957470837492 box36647_11_gram170_run80_eq (run_from_eq row36647Orientation.signs 8 10 0x70547083408380737492437280728742706176517451405150413270712082a6507672a5 box36647_11_gram170_run88_eq (run_from_eq row36647Orientation.signs 8 2 0x7054708340838073749243728072874270617651 box36647_11_gram170_run96_eq (box36647_11_gram170_run104_eq)))))))))))))

def box36647_11_gram170 : Tree 11 := .close 106 0x70547083408380737492437280728742706176517451405150413270712082a6507672a57495a7657165706576949574708374926072407260528742a761765174518041502171207694865492547254815471542154708374924072874274518041712085a642a6865492547254815470837492a45287427451405180415021712085a642a68654925472548154215470837492a452874240518041502185a682a642a6865492547254815421547492a4524051502185a642a686a4925472542154a45242a681a67495a465869495646154a452
private theorem box36647_11_gram170_checked : box36647_11_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram169_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram170_run (by decide +kernel)

private def box36647_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram169_right.bind (run row36647Orientation.signs 3 0x654161526541))).map Grid.toRows)
private def box36647_11_gram171_run0 : Option (Grid 11) := box36647_11_gram171_run0Rows.map Grid.ofRows
private theorem box36647_11_gram171_run0_eq : (box36647_11_gram169_right.bind (run row36647Orientation.signs 3 0x654161526541)) = box36647_11_gram171_run0 := by decide +kernel

private theorem box36647_11_gram171_run : box36647_11_gram169_right.bind (run row36647Orientation.signs 3 0x654161526541) = box36647_11_gram171_run0 :=
  box36647_11_gram171_run0_eq

def box36647_11_gram171 : Tree 11 := .close 3 0x654161526541
private theorem box36647_11_gram171_checked : box36647_11_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram169_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram171_run (by decide +kernel)

def box36647_11_gram169 : Tree 11 := .split 9 0x42a6a45242a6a45242a6a452426561544251 4 6 (-186899799350857) box36647_11_gram170 box36647_11_gram171
private theorem box36647_11_gram169_checked : box36647_11_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram168_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram169_run box36647_11_gram169_left_eq box36647_11_gram169_right_eq box36647_11_gram170_checked box36647_11_gram171_checked

private def box36647_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram168_right.bind (run row36647Orientation.signs 8 0x42a6a452645242a6a45242a6a45242a6a45242a6a4524251))).map Grid.toRows)
private def box36647_11_gram172_run0 : Option (Grid 11) := box36647_11_gram172_run0Rows.map Grid.ofRows
private theorem box36647_11_gram172_run0_eq : (box36647_11_gram168_right.bind (run row36647Orientation.signs 8 0x42a6a452645242a6a45242a6a45242a6a45242a6a4524251)) = box36647_11_gram172_run0 := by decide +kernel

private def box36647_11_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram172_run0.bind (run row36647Orientation.signs 4 0x42a6a452645242a6))).map Grid.toRows)
private def box36647_11_gram172_run8 : Option (Grid 11) := box36647_11_gram172_run8Rows.map Grid.ofRows
private theorem box36647_11_gram172_run8_eq : (box36647_11_gram172_run0.bind (run row36647Orientation.signs 4 0x42a6a452645242a6)) = box36647_11_gram172_run8 := by decide +kernel

private theorem box36647_11_gram172_run : box36647_11_gram168_right.bind (run row36647Orientation.signs 12 0x42a6a452645242a6a45242a6a45242a6a45242a6a4524251) = box36647_11_gram172_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x42a6a452645242a6a45242a6a45242a6a45242a6a4524251 box36647_11_gram172_run0_eq (box36647_11_gram172_run8_eq)

private def box36647_11_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram172_run8 0 0 4 6 (-187174851976706) false).map Grid.toRows)
private def box36647_11_gram172_left : Option (Grid 11) := box36647_11_gram172_leftRows.map Grid.ofRows
private theorem box36647_11_gram172_left_eq : splitChild? row36647Orientation.signs box36647_11_gram172_run8 0 0 4 6 (-187174851976706) false = box36647_11_gram172_left := by decide +kernel

private def box36647_11_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram172_run8 0 0 4 6 (-187174851976706) true).map Grid.toRows)
private def box36647_11_gram172_right : Option (Grid 11) := box36647_11_gram172_rightRows.map Grid.ofRows
private theorem box36647_11_gram172_right_eq : splitChild? row36647Orientation.signs box36647_11_gram172_run8 0 0 4 6 (-187174851976706) true = box36647_11_gram172_right := by decide +kernel

private def box36647_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram172_left.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a49254915471542154a4526052a742502142a67495a1658694956461542154a452))).map Grid.toRows)
private def box36647_11_gram173_run0 : Option (Grid 11) := box36647_11_gram173_run0Rows.map Grid.ofRows
private theorem box36647_11_gram173_run0_eq : (box36647_11_gram172_left.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a49254915471542154a4526052a742502142a67495a1658694956461542154a452)) = box36647_11_gram173_run0 := by decide +kernel

private def box36647_11_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram173_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a49254915471542154a4526052a7425021))).map Grid.toRows)
private def box36647_11_gram173_run8 : Option (Grid 11) := box36647_11_gram173_run8Rows.map Grid.ofRows
private theorem box36647_11_gram173_run8_eq : (box36647_11_gram173_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a49254915471542154a4526052a7425021)) = box36647_11_gram173_run8 := by decide +kernel

private def box36647_11_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram173_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a4))).map Grid.toRows)
private def box36647_11_gram173_run16 : Option (Grid 11) := box36647_11_gram173_run16Rows.map Grid.ofRows
private theorem box36647_11_gram173_run16_eq : (box36647_11_gram173_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a4)) = box36647_11_gram173_run16 := by decide +kernel

private def box36647_11_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram173_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452))).map Grid.toRows)
private def box36647_11_gram173_run24 : Option (Grid 11) := box36647_11_gram173_run24Rows.map Grid.ofRows
private theorem box36647_11_gram173_run24_eq : (box36647_11_gram173_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452)) = box36647_11_gram173_run24 := by decide +kernel

private def box36647_11_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram173_run24.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a6))).map Grid.toRows)
private def box36647_11_gram173_run32 : Option (Grid 11) := box36647_11_gram173_run32Rows.map Grid.ofRows
private theorem box36647_11_gram173_run32_eq : (box36647_11_gram173_run24.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a6)) = box36647_11_gram173_run32 := by decide +kernel

private def box36647_11_gram173_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram173_run32.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a5715470547083))).map Grid.toRows)
private def box36647_11_gram173_run40 : Option (Grid 11) := box36647_11_gram173_run40Rows.map Grid.ofRows
private theorem box36647_11_gram173_run40_eq : (box36647_11_gram173_run32.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742a79174518041712072a5715470547083)) = box36647_11_gram173_run40 := by decide +kernel

private def box36647_11_gram173_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram173_run40.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742))).map Grid.toRows)
private def box36647_11_gram173_run48 : Option (Grid 11) := box36647_11_gram173_run48Rows.map Grid.ofRows
private theorem box36647_11_gram173_run48_eq : (box36647_11_gram173_run40.bind (run row36647Orientation.signs 8 0x6594957474927451712072a5a7657694708374928742)) = box36647_11_gram173_run48 := by decide +kernel

private def box36647_11_gram173_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram173_run48.bind (run row36647Orientation.signs 3 0x659495747492))).map Grid.toRows)
private def box36647_11_gram173_run56 : Option (Grid 11) := box36647_11_gram173_run56Rows.map Grid.ofRows
private theorem box36647_11_gram173_run56_eq : (box36647_11_gram173_run48.bind (run row36647Orientation.signs 3 0x659495747492)) = box36647_11_gram173_run56 := by decide +kernel

private theorem box36647_11_gram173_run : box36647_11_gram172_left.bind (run row36647Orientation.signs 59 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a49254915471542154a4526052a742502142a67495a1658694956461542154a452) = box36647_11_gram173_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a49254915471542154a4526052a742502142a67495a1658694956461542154a452 box36647_11_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a49254915471542154a4526052a7425021 box36647_11_gram173_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a4 box36647_11_gram173_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452 box36647_11_gram173_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a6 box36647_11_gram173_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x6594957474927451712072a5a7657694708374928742a79174518041712072a5715470547083 box36647_11_gram173_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x6594957474927451712072a5a7657694708374928742 box36647_11_gram173_run48_eq (box36647_11_gram173_run56_eq)))))))

def box36647_11_gram173 : Tree 11 := .close 59 0x6594957474927451712072a5a7657694708374928742a79174518041712072a571547054708374928742a79140518041502181a982a642a672a598649254715421547492a452a791a96150614051502142a672a586a49254915471542154a4526052a742502142a67495a1658694956461542154a452
private theorem box36647_11_gram173_checked : box36647_11_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram172_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram173_run (by decide +kernel)

private def box36647_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram172_right.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_11_gram174_run0 : Option (Grid 11) := box36647_11_gram174_run0Rows.map Grid.ofRows
private theorem box36647_11_gram174_run0_eq : (box36647_11_gram172_right.bind (run row36647Orientation.signs 1 0x6542)) = box36647_11_gram174_run0 := by decide +kernel

private theorem box36647_11_gram174_run : box36647_11_gram172_right.bind (run row36647Orientation.signs 1 0x6542) = box36647_11_gram174_run0 :=
  box36647_11_gram174_run0_eq

def box36647_11_gram174 : Tree 11 := .close 1 0x6542
private theorem box36647_11_gram174_checked : box36647_11_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram172_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram174_run (by decide +kernel)

def box36647_11_gram172 : Tree 11 := .split 12 0x42a6a452645242a6a45242a6a45242a6a45242a6a4524251 4 6 (-187174851976706) box36647_11_gram173 box36647_11_gram174
private theorem box36647_11_gram172_checked : box36647_11_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram168_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram172_run box36647_11_gram172_left_eq box36647_11_gram172_right_eq box36647_11_gram173_checked box36647_11_gram174_checked

def box36647_11_gram168 : Tree 11 := .split 7 0x6152215442a6a465a26521656152 4 5 (62136645636465) box36647_11_gram169 box36647_11_gram172
private theorem box36647_11_gram168_checked : box36647_11_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram158_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram168_run box36647_11_gram168_left_eq box36647_11_gram168_right_eq box36647_11_gram169_checked box36647_11_gram172_checked

def box36647_11_gram158 : Tree 11 := .split 6 0x21a661949154a49686949564 5 6 (87089276379343) box36647_11_gram159 box36647_11_gram168
private theorem box36647_11_gram158_checked : box36647_11_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram157_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram158_run box36647_11_gram158_left_eq box36647_11_gram158_right_eq box36647_11_gram159_checked box36647_11_gram168_checked

private def box36647_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram157_right.bind (run row36647Orientation.signs 8 0x5462425121a642656194915442a69564))).map Grid.toRows)
private def box36647_11_gram175_run0 : Option (Grid 11) := box36647_11_gram175_run0Rows.map Grid.ofRows
private theorem box36647_11_gram175_run0_eq : (box36647_11_gram157_right.bind (run row36647Orientation.signs 8 0x5462425121a642656194915442a69564)) = box36647_11_gram175_run0 := by decide +kernel

private theorem box36647_11_gram175_run : box36647_11_gram157_right.bind (run row36647Orientation.signs 8 0x5462425121a642656194915442a69564) = box36647_11_gram175_run0 :=
  box36647_11_gram175_run0_eq

def box36647_11_gram175 : Tree 11 := .close 8 0x5462425121a642656194915442a69564
private theorem box36647_11_gram175_checked : box36647_11_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram157_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram175_run (by decide +kernel)

def box36647_11_gram157 : Tree 11 := .split 1 0xa265 4 6 (-174423483979418) box36647_11_gram158 box36647_11_gram175
theorem box36647_11_gram157_checked : box36647_11_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram137_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram157_run box36647_11_gram157_left_eq box36647_11_gram157_right_eq box36647_11_gram158_checked box36647_11_gram175_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
