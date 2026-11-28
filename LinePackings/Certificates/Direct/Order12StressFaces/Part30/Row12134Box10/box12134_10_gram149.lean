module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

/-! # Gram checks for row 12134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_10_gram149_run : box12134_10_gram148_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram148_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram148_left

private def box12134_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram148_left 0 0 3 9 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram149_left : Option (Grid 12) := box12134_10_gram149_leftRows.map Grid.ofRows
private theorem box12134_10_gram149_left_eq : splitChild? row12134Orientation.signs box12134_10_gram148_left 0 0 3 9 (161990188302143) false = box12134_10_gram149_left := by decide +kernel

private def box12134_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram148_left 0 0 3 9 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram149_right : Option (Grid 12) := box12134_10_gram149_rightRows.map Grid.ofRows
private theorem box12134_10_gram149_right_eq : splitChild? row12134Orientation.signs box12134_10_gram148_left 0 0 3 9 (161990188302143) true = box12134_10_gram149_right := by decide +kernel

private theorem box12134_10_gram150_run : box12134_10_gram149_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram149_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram149_left

private def box12134_10_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram149_left 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12134_10_gram150_left : Option (Grid 12) := box12134_10_gram150_leftRows.map Grid.ofRows
private theorem box12134_10_gram150_left_eq : splitChild? row12134Orientation.signs box12134_10_gram149_left 0 0 3 10 (-70267208676881) false = box12134_10_gram150_left := by decide +kernel

private def box12134_10_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram149_left 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12134_10_gram150_right : Option (Grid 12) := box12134_10_gram150_rightRows.map Grid.ofRows
private theorem box12134_10_gram150_right_eq : splitChild? row12134Orientation.signs box12134_10_gram149_left 0 0 3 10 (-70267208676881) true = box12134_10_gram150_right := by decide +kernel

private theorem box12134_10_gram151_run : box12134_10_gram150_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram150_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram150_left

private def box12134_10_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram150_left 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram151_left : Option (Grid 12) := box12134_10_gram151_leftRows.map Grid.ofRows
private theorem box12134_10_gram151_left_eq : splitChild? row12134Orientation.signs box12134_10_gram150_left 0 0 9 10 (70267208676881) false = box12134_10_gram151_left := by decide +kernel

private def box12134_10_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram150_left 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram151_right : Option (Grid 12) := box12134_10_gram151_rightRows.map Grid.ofRows
private theorem box12134_10_gram151_right_eq : splitChild? row12134Orientation.signs box12134_10_gram150_left 0 0 9 10 (70267208676881) true = box12134_10_gram151_right := by decide +kernel

private def box12134_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram151_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_10_gram152_run0 : Option (Grid 12) := box12134_10_gram152_run0Rows.map Grid.ofRows
private theorem box12134_10_gram152_run0_eq : (box12134_10_gram151_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_10_gram152_run0 := by decide +kernel

private theorem box12134_10_gram152_run : box12134_10_gram151_left.bind (run row12134Orientation.signs 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_10_gram152_run0 :=
  box12134_10_gram152_run0_eq

private def box12134_10_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram152_run0 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram152_left : Option (Grid 12) := box12134_10_gram152_leftRows.map Grid.ofRows
private theorem box12134_10_gram152_left_eq : splitChild? row12134Orientation.signs box12134_10_gram152_run0 0 0 3 9 (139059443395827) false = box12134_10_gram152_left := by decide +kernel

private def box12134_10_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram152_run0 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram152_right : Option (Grid 12) := box12134_10_gram152_rightRows.map Grid.ofRows
private theorem box12134_10_gram152_right_eq : splitChild? row12134Orientation.signs box12134_10_gram152_run0 0 0 3 9 (139059443395827) true = box12134_10_gram152_right := by decide +kernel

private def box12134_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram152_left.bind (run row12134Orientation.signs 14 0x93a7a397a9b497a397838740b4a9a9b4708484934031b4a943a9a9b4))).map Grid.toRows)
private def box12134_10_gram153_run0 : Option (Grid 12) := box12134_10_gram153_run0Rows.map Grid.ofRows
private theorem box12134_10_gram153_run0_eq : (box12134_10_gram152_left.bind (run row12134Orientation.signs 14 0x93a7a397a9b497a397838740b4a9a9b4708484934031b4a943a9a9b4)) = box12134_10_gram153_run0 := by decide +kernel

private theorem box12134_10_gram153_run : box12134_10_gram152_left.bind (run row12134Orientation.signs 14 0x93a7a397a9b497a397838740b4a9a9b4708484934031b4a943a9a9b4) = box12134_10_gram153_run0 :=
  box12134_10_gram153_run0_eq

def box12134_10_gram153 : Tree 12 := .close 14 0x93a7a397a9b497a397838740b4a9a9b4708484934031b4a943a9a9b4
private theorem box12134_10_gram153_checked : box12134_10_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram152_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram153_run (by decide +kernel)

private def box12134_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram152_right.bind (run row12134Orientation.signs 32 0xb062b231b03121a0b3a960a9a6b7b3a7a197b276b1a491a4b0a4a09490a3a193a0419041b7a9a397a19772b6b276a9b4b794917497a397839143a04340318740431070848493403143a9))).map Grid.toRows)
private def box12134_10_gram154_run0 : Option (Grid 12) := box12134_10_gram154_run0Rows.map Grid.ofRows
private theorem box12134_10_gram154_run0_eq : (box12134_10_gram152_right.bind (run row12134Orientation.signs 32 0xb062b231b03121a0b3a960a9a6b7b3a7a197b276b1a491a4b0a4a09490a3a193a0419041b7a9a397a19772b6b276a9b4b794917497a397839143a04340318740431070848493403143a9)) = box12134_10_gram154_run0 := by decide +kernel

private def box12134_10_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram154_run0.bind (run row12134Orientation.signs 5 0xb062b231b03121a0b3a9))).map Grid.toRows)
private def box12134_10_gram154_run32 : Option (Grid 12) := box12134_10_gram154_run32Rows.map Grid.ofRows
private theorem box12134_10_gram154_run32_eq : (box12134_10_gram154_run0.bind (run row12134Orientation.signs 5 0xb062b231b03121a0b3a9)) = box12134_10_gram154_run32 := by decide +kernel

private theorem box12134_10_gram154_run : box12134_10_gram152_right.bind (run row12134Orientation.signs 37 0xb062b231b03121a0b3a960a9a6b7b3a7a197b276b1a491a4b0a4a09490a3a193a0419041b7a9a397a19772b6b276a9b4b794917497a397839143a04340318740431070848493403143a9) = box12134_10_gram154_run32 :=
  run_from_eq row12134Orientation.signs 32 5 0xb062b231b03121a0b3a960a9a6b7b3a7a197b276b1a491a4b0a4a09490a3a193a0419041b7a9a397a19772b6b276a9b4b794917497a397839143a04340318740431070848493403143a9 box12134_10_gram154_run0_eq (box12134_10_gram154_run32_eq)

def box12134_10_gram154 : Tree 12 := .close 37 0xb062b231b03121a0b3a960a9a6b7b3a7a197b276b1a491a4b0a4a09490a3a193a0419041b7a9a397a19772b6b276a9b4b794917497a397839143a04340318740431070848493403143a9
private theorem box12134_10_gram154_checked : box12134_10_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram152_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram154_run (by decide +kernel)

def box12134_10_gram152 : Tree 12 := .split 10 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (139059443395827) box12134_10_gram153 box12134_10_gram154
private theorem box12134_10_gram152_checked : box12134_10_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram151_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram152_run box12134_10_gram152_left_eq box12134_10_gram152_right_eq box12134_10_gram153_checked box12134_10_gram154_checked

private def box12134_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram151_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_10_gram155_run0 : Option (Grid 12) := box12134_10_gram155_run0Rows.map Grid.ofRows
private theorem box12134_10_gram155_run0_eq : (box12134_10_gram151_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_10_gram155_run0 := by decide +kernel

private theorem box12134_10_gram155_run : box12134_10_gram151_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_10_gram155_run0 :=
  box12134_10_gram155_run0_eq

private def box12134_10_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram155_run0 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram155_left : Option (Grid 12) := box12134_10_gram155_leftRows.map Grid.ofRows
private theorem box12134_10_gram155_left_eq : splitChild? row12134Orientation.signs box12134_10_gram155_run0 0 0 3 9 (139059443395827) false = box12134_10_gram155_left := by decide +kernel

private def box12134_10_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram155_run0 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram155_right : Option (Grid 12) := box12134_10_gram155_rightRows.map Grid.ofRows
private theorem box12134_10_gram155_right_eq : splitChild? row12134Orientation.signs box12134_10_gram155_run0 0 0 3 9 (139059443395827) true = box12134_10_gram155_right := by decide +kernel

private theorem box12134_10_gram156_run : box12134_10_gram155_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram155_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram155_left

private def box12134_10_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram155_left 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram156_left : Option (Grid 12) := box12134_10_gram156_leftRows.map Grid.ofRows
private theorem box12134_10_gram156_left_eq : splitChild? row12134Orientation.signs box12134_10_gram155_left 0 0 3 10 (-93197953583197) false = box12134_10_gram156_left := by decide +kernel

private def box12134_10_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram155_left 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram156_right : Option (Grid 12) := box12134_10_gram156_rightRows.map Grid.ofRows
private theorem box12134_10_gram156_right_eq : splitChild? row12134Orientation.signs box12134_10_gram155_left 0 0 3 10 (-93197953583197) true = box12134_10_gram156_right := by decide +kernel

private theorem box12134_10_gram157_run : box12134_10_gram156_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram156_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram156_left

private def box12134_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram156_left 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram157_left : Option (Grid 12) := box12134_10_gram157_leftRows.map Grid.ofRows
private theorem box12134_10_gram157_left_eq : splitChild? row12134Orientation.signs box12134_10_gram156_left 0 0 9 10 (93197953583196) false = box12134_10_gram157_left := by decide +kernel

private def box12134_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram156_left 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram157_right : Option (Grid 12) := box12134_10_gram157_rightRows.map Grid.ofRows
private theorem box12134_10_gram157_right_eq : splitChild? row12134Orientation.signs box12134_10_gram156_left 0 0 9 10 (93197953583196) true = box12134_10_gram157_right := by decide +kernel

private def box12134_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram157_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_10_gram158_run0 : Option (Grid 12) := box12134_10_gram158_run0Rows.map Grid.ofRows
private theorem box12134_10_gram158_run0_eq : (box12134_10_gram157_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893)) = box12134_10_gram158_run0 := by decide +kernel

private theorem box12134_10_gram158_run : box12134_10_gram157_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893) = box12134_10_gram158_run0 :=
  box12134_10_gram158_run0_eq

def box12134_10_gram158 : Tree 12 := .close 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893
private theorem box12134_10_gram158_checked : box12134_10_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram157_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram158_run (by decide +kernel)

private def box12134_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram157_right.bind (run row12134Orientation.signs 19 0x8074879384939741403197ba43bab3a9b3a7b794b39497839183817397bab4a943a987a3a893))).map Grid.toRows)
private def box12134_10_gram159_run0 : Option (Grid 12) := box12134_10_gram159_run0Rows.map Grid.ofRows
private theorem box12134_10_gram159_run0_eq : (box12134_10_gram157_right.bind (run row12134Orientation.signs 19 0x8074879384939741403197ba43bab3a9b3a7b794b39497839183817397bab4a943a987a3a893)) = box12134_10_gram159_run0 := by decide +kernel

private theorem box12134_10_gram159_run : box12134_10_gram157_right.bind (run row12134Orientation.signs 19 0x8074879384939741403197ba43bab3a9b3a7b794b39497839183817397bab4a943a987a3a893) = box12134_10_gram159_run0 :=
  box12134_10_gram159_run0_eq

def box12134_10_gram159 : Tree 12 := .close 19 0x8074879384939741403197ba43bab3a9b3a7b794b39497839183817397bab4a943a987a3a893
private theorem box12134_10_gram159_checked : box12134_10_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram157_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram159_run (by decide +kernel)

def box12134_10_gram157 : Tree 12 := .split 0 0x0 9 10 (93197953583196) box12134_10_gram158 box12134_10_gram159
private theorem box12134_10_gram157_checked : box12134_10_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram156_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram157_run box12134_10_gram157_left_eq box12134_10_gram157_right_eq box12134_10_gram158_checked box12134_10_gram159_checked

private def box12134_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram156_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_10_gram160_run0 : Option (Grid 12) := box12134_10_gram160_run0Rows.map Grid.ofRows
private theorem box12134_10_gram160_run0_eq : (box12134_10_gram156_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_10_gram160_run0 := by decide +kernel

private theorem box12134_10_gram160_run : box12134_10_gram156_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_10_gram160_run0 :=
  box12134_10_gram160_run0_eq

private def box12134_10_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram160_run0 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram160_left : Option (Grid 12) := box12134_10_gram160_leftRows.map Grid.ofRows
private theorem box12134_10_gram160_left_eq : splitChild? row12134Orientation.signs box12134_10_gram160_run0 0 0 9 10 (93197953583196) false = box12134_10_gram160_left := by decide +kernel

private def box12134_10_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram160_run0 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram160_right : Option (Grid 12) := box12134_10_gram160_rightRows.map Grid.ofRows
private theorem box12134_10_gram160_right_eq : splitChild? row12134Orientation.signs box12134_10_gram160_run0 0 0 9 10 (93197953583196) true = box12134_10_gram160_right := by decide +kernel

private def box12134_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram160_left.bind (run row12134Orientation.signs 14 0x94b3b49393414310b3a9b3949174403197ba43b943a9b3a7b79497a3))).map Grid.toRows)
private def box12134_10_gram161_run0 : Option (Grid 12) := box12134_10_gram161_run0Rows.map Grid.ofRows
private theorem box12134_10_gram161_run0_eq : (box12134_10_gram160_left.bind (run row12134Orientation.signs 14 0x94b3b49393414310b3a9b3949174403197ba43b943a9b3a7b79497a3)) = box12134_10_gram161_run0 := by decide +kernel

private theorem box12134_10_gram161_run : box12134_10_gram160_left.bind (run row12134Orientation.signs 14 0x94b3b49393414310b3a9b3949174403197ba43b943a9b3a7b79497a3) = box12134_10_gram161_run0 :=
  box12134_10_gram161_run0_eq

def box12134_10_gram161 : Tree 12 := .close 14 0x94b3b49393414310b3a9b3949174403197ba43b943a9b3a7b79497a3
private theorem box12134_10_gram161_checked : box12134_10_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram160_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram161_run (by decide +kernel)

private def box12134_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram160_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_10_gram162_run0 : Option (Grid 12) := box12134_10_gram162_run0Rows.map Grid.ofRows
private theorem box12134_10_gram162_run0_eq : (box12134_10_gram160_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893)) = box12134_10_gram162_run0 := by decide +kernel

private theorem box12134_10_gram162_run : box12134_10_gram160_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893) = box12134_10_gram162_run0 :=
  box12134_10_gram162_run0_eq

def box12134_10_gram162 : Tree 12 := .close 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893
private theorem box12134_10_gram162_checked : box12134_10_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram160_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram162_run (by decide +kernel)

def box12134_10_gram160 : Tree 12 := .split 3 0x978387a3a893 9 10 (93197953583196) box12134_10_gram161 box12134_10_gram162
private theorem box12134_10_gram160_checked : box12134_10_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram156_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram160_run box12134_10_gram160_left_eq box12134_10_gram160_right_eq box12134_10_gram161_checked box12134_10_gram162_checked

def box12134_10_gram156 : Tree 12 := .split 0 0x0 3 10 (-93197953583197) box12134_10_gram157 box12134_10_gram160
private theorem box12134_10_gram156_checked : box12134_10_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram155_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram156_run box12134_10_gram156_left_eq box12134_10_gram156_right_eq box12134_10_gram157_checked box12134_10_gram160_checked

private def box12134_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram155_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_10_gram163_run0 : Option (Grid 12) := box12134_10_gram163_run0Rows.map Grid.ofRows
private theorem box12134_10_gram163_run0_eq : (box12134_10_gram155_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_10_gram163_run0 := by decide +kernel

private theorem box12134_10_gram163_run : box12134_10_gram155_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_10_gram163_run0 :=
  box12134_10_gram163_run0_eq

private def box12134_10_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram163_run0 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram163_left : Option (Grid 12) := box12134_10_gram163_leftRows.map Grid.ofRows
private theorem box12134_10_gram163_left_eq : splitChild? row12134Orientation.signs box12134_10_gram163_run0 0 0 3 10 (-93197953583197) false = box12134_10_gram163_left := by decide +kernel

private def box12134_10_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram163_run0 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram163_right : Option (Grid 12) := box12134_10_gram163_rightRows.map Grid.ofRows
private theorem box12134_10_gram163_right_eq : splitChild? row12134Orientation.signs box12134_10_gram163_run0 0 0 3 10 (-93197953583197) true = box12134_10_gram163_right := by decide +kernel

private def box12134_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram163_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893))).map Grid.toRows)
private def box12134_10_gram164_run0 : Option (Grid 12) := box12134_10_gram164_run0Rows.map Grid.ofRows
private theorem box12134_10_gram164_run0_eq : (box12134_10_gram163_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893)) = box12134_10_gram164_run0 := by decide +kernel

private theorem box12134_10_gram164_run : box12134_10_gram163_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893) = box12134_10_gram164_run0 :=
  box12134_10_gram164_run0_eq

private def box12134_10_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram164_run0 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram164_left : Option (Grid 12) := box12134_10_gram164_leftRows.map Grid.ofRows
private theorem box12134_10_gram164_left_eq : splitChild? row12134Orientation.signs box12134_10_gram164_run0 0 0 9 10 (93197953583196) false = box12134_10_gram164_left := by decide +kernel

private def box12134_10_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram164_run0 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram164_right : Option (Grid 12) := box12134_10_gram164_rightRows.map Grid.ofRows
private theorem box12134_10_gram164_right_eq : splitChild? row12134Orientation.signs box12134_10_gram164_run0 0 0 9 10 (93197953583196) true = box12134_10_gram164_right := by decide +kernel

private def box12134_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram164_left.bind (run row12134Orientation.signs 13 0x91a7a197a194917497a39783879191749783974197a487a3a893))).map Grid.toRows)
private def box12134_10_gram165_run0 : Option (Grid 12) := box12134_10_gram165_run0Rows.map Grid.ofRows
private theorem box12134_10_gram165_run0_eq : (box12134_10_gram164_left.bind (run row12134Orientation.signs 13 0x91a7a197a194917497a39783879191749783974197a487a3a893)) = box12134_10_gram165_run0 := by decide +kernel

private theorem box12134_10_gram165_run : box12134_10_gram164_left.bind (run row12134Orientation.signs 13 0x91a7a197a194917497a39783879191749783974197a487a3a893) = box12134_10_gram165_run0 :=
  box12134_10_gram165_run0_eq

def box12134_10_gram165 : Tree 12 := .close 13 0x91a7a197a194917497a39783879191749783974197a487a3a893
private theorem box12134_10_gram165_checked : box12134_10_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram164_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram165_run (by decide +kernel)

private def box12134_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram164_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093))).map Grid.toRows)
private def box12134_10_gram166_run0 : Option (Grid 12) := box12134_10_gram166_run0Rows.map Grid.ofRows
private theorem box12134_10_gram166_run0_eq : (box12134_10_gram164_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093)) = box12134_10_gram166_run0 := by decide +kernel

private theorem box12134_10_gram166_run : box12134_10_gram164_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093) = box12134_10_gram166_run0 :=
  box12134_10_gram166_run0_eq

def box12134_10_gram166 : Tree 12 := .close 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093
private theorem box12134_10_gram166_checked : box12134_10_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram164_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram166_run (by decide +kernel)

def box12134_10_gram164 : Tree 12 := .split 5 0x90319183817387a3a893 9 10 (93197953583196) box12134_10_gram165 box12134_10_gram166
private theorem box12134_10_gram164_checked : box12134_10_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram163_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram164_run box12134_10_gram164_left_eq box12134_10_gram164_right_eq box12134_10_gram165_checked box12134_10_gram166_checked

private def box12134_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram163_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893))).map Grid.toRows)
private def box12134_10_gram167_run0 : Option (Grid 12) := box12134_10_gram167_run0Rows.map Grid.ofRows
private theorem box12134_10_gram167_run0_eq : (box12134_10_gram163_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893)) = box12134_10_gram167_run0 := by decide +kernel

private theorem box12134_10_gram167_run : box12134_10_gram163_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893) = box12134_10_gram167_run0 :=
  box12134_10_gram167_run0_eq

private def box12134_10_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram167_run0 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram167_left : Option (Grid 12) := box12134_10_gram167_leftRows.map Grid.ofRows
private theorem box12134_10_gram167_left_eq : splitChild? row12134Orientation.signs box12134_10_gram167_run0 0 0 9 10 (93197953583196) false = box12134_10_gram167_left := by decide +kernel

private def box12134_10_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram167_run0 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram167_right : Option (Grid 12) := box12134_10_gram167_rightRows.map Grid.ofRows
private theorem box12134_10_gram167_right_eq : splitChild? row12134Orientation.signs box12134_10_gram167_run0 0 0 9 10 (93197953583196) true = box12134_10_gram167_right := by decide +kernel

private def box12134_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram167_left.bind (run row12134Orientation.signs 32 0xb062b23121a03240421060a9a6b7b276b1a4b094a094b7a342a390a3a193b093a0734391709190414031431043bab3a9b3a7a19772b6b794b394917497a397834031b4a943a997a487a390a3a893))).map Grid.toRows)
private def box12134_10_gram168_run0 : Option (Grid 12) := box12134_10_gram168_run0Rows.map Grid.ofRows
private theorem box12134_10_gram168_run0_eq : (box12134_10_gram167_left.bind (run row12134Orientation.signs 32 0xb062b23121a03240421060a9a6b7b276b1a4b094a094b7a342a390a3a193b093a0734391709190414031431043bab3a9b3a7a19772b6b794b394917497a397834031b4a943a997a487a390a3a893)) = box12134_10_gram168_run0 := by decide +kernel

private def box12134_10_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram168_run0.bind (run row12134Orientation.signs 7 0xb062b23121a03240421060a9a6b7))).map Grid.toRows)
private def box12134_10_gram168_run32 : Option (Grid 12) := box12134_10_gram168_run32Rows.map Grid.ofRows
private theorem box12134_10_gram168_run32_eq : (box12134_10_gram168_run0.bind (run row12134Orientation.signs 7 0xb062b23121a03240421060a9a6b7)) = box12134_10_gram168_run32 := by decide +kernel

private theorem box12134_10_gram168_run : box12134_10_gram167_left.bind (run row12134Orientation.signs 39 0xb062b23121a03240421060a9a6b7b276b1a4b094a094b7a342a390a3a193b093a0734391709190414031431043bab3a9b3a7a19772b6b794b394917497a397834031b4a943a997a487a390a3a893) = box12134_10_gram168_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0xb062b23121a03240421060a9a6b7b276b1a4b094a094b7a342a390a3a193b093a0734391709190414031431043bab3a9b3a7a19772b6b794b394917497a397834031b4a943a997a487a390a3a893 box12134_10_gram168_run0_eq (box12134_10_gram168_run32_eq)

def box12134_10_gram168 : Tree 12 := .close 39 0xb062b23121a03240421060a9a6b7b276b1a4b094a094b7a342a390a3a193b093a0734391709190414031431043bab3a9b3a7a19772b6b794b394917497a397834031b4a943a997a487a390a3a893
private theorem box12134_10_gram168_checked : box12134_10_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram167_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram168_run (by decide +kernel)

private def box12134_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram167_right.bind (run row12134Orientation.signs 21 0x304143bab3a940a9b3a790a4b394a09490a3a093a0734031431090a4708484934031b4a943a987a3a893))).map Grid.toRows)
private def box12134_10_gram169_run0 : Option (Grid 12) := box12134_10_gram169_run0Rows.map Grid.ofRows
private theorem box12134_10_gram169_run0_eq : (box12134_10_gram167_right.bind (run row12134Orientation.signs 21 0x304143bab3a940a9b3a790a4b394a09490a3a093a0734031431090a4708484934031b4a943a987a3a893)) = box12134_10_gram169_run0 := by decide +kernel

private theorem box12134_10_gram169_run : box12134_10_gram167_right.bind (run row12134Orientation.signs 21 0x304143bab3a940a9b3a790a4b394a09490a3a093a0734031431090a4708484934031b4a943a987a3a893) = box12134_10_gram169_run0 :=
  box12134_10_gram169_run0_eq

def box12134_10_gram169 : Tree 12 := .close 21 0x304143bab3a940a9b3a790a4b394a09490a3a093a0734031431090a4708484934031b4a943a987a3a893
private theorem box12134_10_gram169_checked : box12134_10_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram167_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram169_run (by decide +kernel)

def box12134_10_gram167 : Tree 12 := .split 4 0xa073708187a3a893 9 10 (93197953583196) box12134_10_gram168 box12134_10_gram169
private theorem box12134_10_gram167_checked : box12134_10_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram163_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram167_run box12134_10_gram167_left_eq box12134_10_gram167_right_eq box12134_10_gram168_checked box12134_10_gram169_checked

def box12134_10_gram163 : Tree 12 := .split 1 0x8193 3 10 (-93197953583197) box12134_10_gram164 box12134_10_gram167
private theorem box12134_10_gram163_checked : box12134_10_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram155_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram163_run box12134_10_gram163_left_eq box12134_10_gram163_right_eq box12134_10_gram164_checked box12134_10_gram167_checked

def box12134_10_gram155 : Tree 12 := .split 1 0xb4a9 3 9 (139059443395827) box12134_10_gram156 box12134_10_gram163
private theorem box12134_10_gram155_checked : box12134_10_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram151_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram155_run box12134_10_gram155_left_eq box12134_10_gram155_right_eq box12134_10_gram156_checked box12134_10_gram163_checked

def box12134_10_gram151 : Tree 12 := .split 0 0x0 9 10 (70267208676881) box12134_10_gram152 box12134_10_gram155
private theorem box12134_10_gram151_checked : box12134_10_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram150_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram151_run box12134_10_gram151_left_eq box12134_10_gram151_right_eq box12134_10_gram152_checked box12134_10_gram155_checked

private theorem box12134_10_gram170_run : box12134_10_gram150_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram150_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram150_right

private def box12134_10_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram150_right 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram170_left : Option (Grid 12) := box12134_10_gram170_leftRows.map Grid.ofRows
private theorem box12134_10_gram170_left_eq : splitChild? row12134Orientation.signs box12134_10_gram150_right 0 0 9 10 (70267208676881) false = box12134_10_gram170_left := by decide +kernel

private def box12134_10_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram150_right 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram170_right : Option (Grid 12) := box12134_10_gram170_rightRows.map Grid.ofRows
private theorem box12134_10_gram170_right_eq : splitChild? row12134Orientation.signs box12134_10_gram150_right 0 0 9 10 (70267208676881) true = box12134_10_gram170_right := by decide +kernel

private def box12134_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram170_left.bind (run row12134Orientation.signs 16 0x304143a9a9b493a44310b4a940314310403143a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_10_gram171_run0 : Option (Grid 12) := box12134_10_gram171_run0Rows.map Grid.ofRows
private theorem box12134_10_gram171_run0_eq : (box12134_10_gram170_left.bind (run row12134Orientation.signs 16 0x304143a9a9b493a44310b4a940314310403143a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_10_gram171_run0 := by decide +kernel

private theorem box12134_10_gram171_run : box12134_10_gram170_left.bind (run row12134Orientation.signs 16 0x304143a9a9b493a44310b4a940314310403143a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_10_gram171_run0 :=
  box12134_10_gram171_run0_eq

def box12134_10_gram171 : Tree 12 := .close 16 0x304143a9a9b493a44310b4a940314310403143a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_10_gram171_checked : box12134_10_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram170_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram171_run (by decide +kernel)

private def box12134_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram170_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_10_gram172_run0 : Option (Grid 12) := box12134_10_gram172_run0Rows.map Grid.ofRows
private theorem box12134_10_gram172_run0_eq : (box12134_10_gram170_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_10_gram172_run0 := by decide +kernel

private theorem box12134_10_gram172_run : box12134_10_gram170_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_10_gram172_run0 :=
  box12134_10_gram172_run0_eq

private def box12134_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram172_run0 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram172_left : Option (Grid 12) := box12134_10_gram172_leftRows.map Grid.ofRows
private theorem box12134_10_gram172_left_eq : splitChild? row12134Orientation.signs box12134_10_gram172_run0 0 0 3 9 (139059443395827) false = box12134_10_gram172_left := by decide +kernel

private def box12134_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram172_run0 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram172_right : Option (Grid 12) := box12134_10_gram172_rightRows.map Grid.ofRows
private theorem box12134_10_gram172_right_eq : splitChild? row12134Orientation.signs box12134_10_gram172_run0 0 0 3 9 (139059443395827) true = box12134_10_gram172_right := by decide +kernel

private theorem box12134_10_gram173_run : box12134_10_gram172_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram172_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram172_left

private def box12134_10_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram172_left 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram173_left : Option (Grid 12) := box12134_10_gram173_leftRows.map Grid.ofRows
private theorem box12134_10_gram173_left_eq : splitChild? row12134Orientation.signs box12134_10_gram172_left 0 0 3 10 (-47336463770566) false = box12134_10_gram173_left := by decide +kernel

private def box12134_10_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram172_left 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram173_right : Option (Grid 12) := box12134_10_gram173_rightRows.map Grid.ofRows
private theorem box12134_10_gram173_right_eq : splitChild? row12134Orientation.signs box12134_10_gram172_left 0 0 3 10 (-47336463770566) true = box12134_10_gram173_right := by decide +kernel

private def box12134_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram173_left.bind (run row12134Orientation.signs 25 0xa07370434310a094708484939043904140314310a043403143bab3a9b394431040314310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_10_gram174_run0 : Option (Grid 12) := box12134_10_gram174_run0Rows.map Grid.ofRows
private theorem box12134_10_gram174_run0_eq : (box12134_10_gram173_left.bind (run row12134Orientation.signs 25 0xa07370434310a094708484939043904140314310a043403143bab3a9b394431040314310b3a7b7949783403143a987a3a893)) = box12134_10_gram174_run0 := by decide +kernel

private theorem box12134_10_gram174_run : box12134_10_gram173_left.bind (run row12134Orientation.signs 25 0xa07370434310a094708484939043904140314310a043403143bab3a9b394431040314310b3a7b7949783403143a987a3a893) = box12134_10_gram174_run0 :=
  box12134_10_gram174_run0_eq

def box12134_10_gram174 : Tree 12 := .close 25 0xa07370434310a094708484939043904140314310a043403143bab3a9b394431040314310b3a7b7949783403143a987a3a893
private theorem box12134_10_gram174_checked : box12134_10_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram173_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram174_run (by decide +kernel)

private def box12134_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram173_right.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9))).map Grid.toRows)
private def box12134_10_gram175_run0 : Option (Grid 12) := box12134_10_gram175_run0Rows.map Grid.ofRows
private theorem box12134_10_gram175_run0_eq : (box12134_10_gram173_right.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9)) = box12134_10_gram175_run0 := by decide +kernel

private theorem box12134_10_gram175_run : box12134_10_gram173_right.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9) = box12134_10_gram175_run0 :=
  box12134_10_gram175_run0_eq

def box12134_10_gram175 : Tree 12 := .close 6 0x93a4431040314310403143a9
private theorem box12134_10_gram175_checked : box12134_10_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram173_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram175_run (by decide +kernel)

def box12134_10_gram173 : Tree 12 := .split 0 0x0 3 10 (-47336463770566) box12134_10_gram174 box12134_10_gram175
private theorem box12134_10_gram173_checked : box12134_10_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram172_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram173_run box12134_10_gram173_left_eq box12134_10_gram173_right_eq box12134_10_gram174_checked box12134_10_gram175_checked

private theorem box12134_10_gram176_run : box12134_10_gram172_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram172_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram172_right

private def box12134_10_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram172_right 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram176_left : Option (Grid 12) := box12134_10_gram176_leftRows.map Grid.ofRows
private theorem box12134_10_gram176_left_eq : splitChild? row12134Orientation.signs box12134_10_gram172_right 0 0 3 10 (-47336463770566) false = box12134_10_gram176_left := by decide +kernel

private def box12134_10_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram172_right 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram176_right : Option (Grid 12) := box12134_10_gram176_rightRows.map Grid.ofRows
private theorem box12134_10_gram176_right_eq : splitChild? row12134Orientation.signs box12134_10_gram172_right 0 0 3 10 (-47336463770566) true = box12134_10_gram176_right := by decide +kernel

private def box12134_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram176_left.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_10_gram177_run0 : Option (Grid 12) := box12134_10_gram177_run0Rows.map Grid.ofRows
private theorem box12134_10_gram177_run0_eq : (box12134_10_gram176_left.bind (run row12134Orientation.signs 1 0xa073)) = box12134_10_gram177_run0 := by decide +kernel

private theorem box12134_10_gram177_run : box12134_10_gram176_left.bind (run row12134Orientation.signs 1 0xa073) = box12134_10_gram177_run0 :=
  box12134_10_gram177_run0_eq

private def box12134_10_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram177_run0 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram177_left : Option (Grid 12) := box12134_10_gram177_leftRows.map Grid.ofRows
private theorem box12134_10_gram177_left_eq : splitChild? row12134Orientation.signs box12134_10_gram177_run0 0 0 9 10 (93197953583196) false = box12134_10_gram177_left := by decide +kernel

private def box12134_10_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram177_run0 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram177_right : Option (Grid 12) := box12134_10_gram177_rightRows.map Grid.ofRows
private theorem box12134_10_gram177_right_eq : splitChild? row12134Orientation.signs box12134_10_gram177_run0 0 0 9 10 (93197953583196) true = box12134_10_gram177_right := by decide +kernel

private def box12134_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram177_left.bind (run row12134Orientation.signs 14 0xa073704340314310a094708490a38493a0434031431090a4403143a9))).map Grid.toRows)
private def box12134_10_gram178_run0 : Option (Grid 12) := box12134_10_gram178_run0Rows.map Grid.ofRows
private theorem box12134_10_gram178_run0_eq : (box12134_10_gram177_left.bind (run row12134Orientation.signs 14 0xa073704340314310a094708490a38493a0434031431090a4403143a9)) = box12134_10_gram178_run0 := by decide +kernel

private theorem box12134_10_gram178_run : box12134_10_gram177_left.bind (run row12134Orientation.signs 14 0xa073704340314310a094708490a38493a0434031431090a4403143a9) = box12134_10_gram178_run0 :=
  box12134_10_gram178_run0_eq

def box12134_10_gram178 : Tree 12 := .close 14 0xa073704340314310a094708490a38493a0434031431090a4403143a9
private theorem box12134_10_gram178_checked : box12134_10_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram177_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram178_run (by decide +kernel)

private def box12134_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram177_right.bind (run row12134Orientation.signs 11 0x304143bab3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_10_gram179_run0 : Option (Grid 12) := box12134_10_gram179_run0Rows.map Grid.ofRows
private theorem box12134_10_gram179_run0_eq : (box12134_10_gram177_right.bind (run row12134Orientation.signs 11 0x304143bab3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_10_gram179_run0 := by decide +kernel

private theorem box12134_10_gram179_run : box12134_10_gram177_right.bind (run row12134Orientation.signs 11 0x304143bab3a9b3a7b794b3949783b4a943a987a3a893) = box12134_10_gram179_run0 :=
  box12134_10_gram179_run0_eq

def box12134_10_gram179 : Tree 12 := .close 11 0x304143bab3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_10_gram179_checked : box12134_10_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram177_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram179_run (by decide +kernel)

def box12134_10_gram177 : Tree 12 := .split 1 0xa073 9 10 (93197953583196) box12134_10_gram178 box12134_10_gram179
private theorem box12134_10_gram177_checked : box12134_10_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram176_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram177_run box12134_10_gram177_left_eq box12134_10_gram177_right_eq box12134_10_gram178_checked box12134_10_gram179_checked

private def box12134_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram176_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_10_gram180_run0 : Option (Grid 12) := box12134_10_gram180_run0Rows.map Grid.ofRows
private theorem box12134_10_gram180_run0_eq : (box12134_10_gram176_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_10_gram180_run0 := by decide +kernel

private theorem box12134_10_gram180_run : box12134_10_gram176_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_10_gram180_run0 :=
  box12134_10_gram180_run0_eq

private def box12134_10_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram180_run0 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram180_left : Option (Grid 12) := box12134_10_gram180_leftRows.map Grid.ofRows
private theorem box12134_10_gram180_left_eq : splitChild? row12134Orientation.signs box12134_10_gram180_run0 0 0 9 10 (93197953583196) false = box12134_10_gram180_left := by decide +kernel

private def box12134_10_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram180_run0 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram180_right : Option (Grid 12) := box12134_10_gram180_rightRows.map Grid.ofRows
private theorem box12134_10_gram180_right_eq : splitChild? row12134Orientation.signs box12134_10_gram180_run0 0 0 9 10 (93197953583196) true = box12134_10_gram180_right := by decide +kernel

private def box12134_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram180_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3))).map Grid.toRows)
private def box12134_10_gram181_run0 : Option (Grid 12) := box12134_10_gram181_run0Rows.map Grid.ofRows
private theorem box12134_10_gram181_run0_eq : (box12134_10_gram180_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3)) = box12134_10_gram181_run0 := by decide +kernel

private theorem box12134_10_gram181_run : box12134_10_gram180_left.bind (run row12134Orientation.signs 5 0x304143a94391917497a3) = box12134_10_gram181_run0 :=
  box12134_10_gram181_run0_eq

def box12134_10_gram181 : Tree 12 := .close 5 0x304143a94391917497a3
private theorem box12134_10_gram181_checked : box12134_10_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram180_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram181_run (by decide +kernel)

private def box12134_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram180_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_10_gram182_run0 : Option (Grid 12) := box12134_10_gram182_run0Rows.map Grid.ofRows
private theorem box12134_10_gram182_run0_eq : (box12134_10_gram180_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_10_gram182_run0 := by decide +kernel

private theorem box12134_10_gram182_run : box12134_10_gram180_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_10_gram182_run0 :=
  box12134_10_gram182_run0_eq

def box12134_10_gram182 : Tree 12 := .close 2 0x304143a9
private theorem box12134_10_gram182_checked : box12134_10_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram180_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram182_run (by decide +kernel)

def box12134_10_gram180 : Tree 12 := .split 2 0x978387a3 9 10 (93197953583196) box12134_10_gram181 box12134_10_gram182
private theorem box12134_10_gram180_checked : box12134_10_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram176_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram180_run box12134_10_gram180_left_eq box12134_10_gram180_right_eq box12134_10_gram181_checked box12134_10_gram182_checked

def box12134_10_gram176 : Tree 12 := .split 0 0x0 3 10 (-47336463770566) box12134_10_gram177 box12134_10_gram180
private theorem box12134_10_gram176_checked : box12134_10_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram172_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram176_run box12134_10_gram176_left_eq box12134_10_gram176_right_eq box12134_10_gram177_checked box12134_10_gram180_checked

def box12134_10_gram172 : Tree 12 := .split 1 0xb4a9 3 9 (139059443395827) box12134_10_gram173 box12134_10_gram176
private theorem box12134_10_gram172_checked : box12134_10_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram170_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram172_run box12134_10_gram172_left_eq box12134_10_gram172_right_eq box12134_10_gram173_checked box12134_10_gram176_checked

def box12134_10_gram170 : Tree 12 := .split 0 0x0 9 10 (70267208676881) box12134_10_gram171 box12134_10_gram172
private theorem box12134_10_gram170_checked : box12134_10_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram150_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram170_run box12134_10_gram170_left_eq box12134_10_gram170_right_eq box12134_10_gram171_checked box12134_10_gram172_checked

def box12134_10_gram150 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box12134_10_gram151 box12134_10_gram170
private theorem box12134_10_gram150_checked : box12134_10_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram149_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram150_run box12134_10_gram150_left_eq box12134_10_gram150_right_eq box12134_10_gram151_checked box12134_10_gram170_checked

private theorem box12134_10_gram183_run : box12134_10_gram149_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram149_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram149_right

private def box12134_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram149_right 0 0 3 10 (-70267208676881) false).map Grid.toRows)
private def box12134_10_gram183_left : Option (Grid 12) := box12134_10_gram183_leftRows.map Grid.ofRows
private theorem box12134_10_gram183_left_eq : splitChild? row12134Orientation.signs box12134_10_gram149_right 0 0 3 10 (-70267208676881) false = box12134_10_gram183_left := by decide +kernel

private def box12134_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram149_right 0 0 3 10 (-70267208676881) true).map Grid.toRows)
private def box12134_10_gram183_right : Option (Grid 12) := box12134_10_gram183_rightRows.map Grid.ofRows
private theorem box12134_10_gram183_right_eq : splitChild? row12134Orientation.signs box12134_10_gram149_right 0 0 3 10 (-70267208676881) true = box12134_10_gram183_right := by decide +kernel

private theorem box12134_10_gram184_run : box12134_10_gram183_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram183_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram183_left

private def box12134_10_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram183_left 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram184_left : Option (Grid 12) := box12134_10_gram184_leftRows.map Grid.ofRows
private theorem box12134_10_gram184_left_eq : splitChild? row12134Orientation.signs box12134_10_gram183_left 0 0 9 10 (70267208676881) false = box12134_10_gram184_left := by decide +kernel

private def box12134_10_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram183_left 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram184_right : Option (Grid 12) := box12134_10_gram184_rightRows.map Grid.ofRows
private theorem box12134_10_gram184_right_eq : splitChild? row12134Orientation.signs box12134_10_gram183_left 0 0 9 10 (70267208676881) true = box12134_10_gram184_right := by decide +kernel

private def box12134_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram184_left.bind (run row12134Orientation.signs 18 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_10_gram185_run0 : Option (Grid 12) := box12134_10_gram185_run0Rows.map Grid.ofRows
private theorem box12134_10_gram185_run0_eq : (box12134_10_gram184_left.bind (run row12134Orientation.signs 18 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_10_gram185_run0 := by decide +kernel

private theorem box12134_10_gram185_run : box12134_10_gram184_left.bind (run row12134Orientation.signs 18 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_10_gram185_run0 :=
  box12134_10_gram185_run0_eq

private def box12134_10_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram185_run0 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box12134_10_gram185_left : Option (Grid 12) := box12134_10_gram185_leftRows.map Grid.ofRows
private theorem box12134_10_gram185_left_eq : splitChild? row12134Orientation.signs box12134_10_gram185_run0 0 0 3 9 (184920933208458) false = box12134_10_gram185_left := by decide +kernel

private def box12134_10_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram185_run0 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box12134_10_gram185_right : Option (Grid 12) := box12134_10_gram185_rightRows.map Grid.ofRows
private theorem box12134_10_gram185_right_eq : splitChild? row12134Orientation.signs box12134_10_gram185_run0 0 0 3 9 (184920933208458) true = box12134_10_gram185_right := by decide +kernel

private def box12134_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram185_left.bind (run row12134Orientation.signs 4 0x9031a9b481939183))).map Grid.toRows)
private def box12134_10_gram186_run0 : Option (Grid 12) := box12134_10_gram186_run0Rows.map Grid.ofRows
private theorem box12134_10_gram186_run0_eq : (box12134_10_gram185_left.bind (run row12134Orientation.signs 4 0x9031a9b481939183)) = box12134_10_gram186_run0 := by decide +kernel

private theorem box12134_10_gram186_run : box12134_10_gram185_left.bind (run row12134Orientation.signs 4 0x9031a9b481939183) = box12134_10_gram186_run0 :=
  box12134_10_gram186_run0_eq

private def box12134_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram186_run0 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram186_left : Option (Grid 12) := box12134_10_gram186_leftRows.map Grid.ofRows
private theorem box12134_10_gram186_left_eq : splitChild? row12134Orientation.signs box12134_10_gram186_run0 0 0 3 10 (-93197953583197) false = box12134_10_gram186_left := by decide +kernel

private def box12134_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram186_run0 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram186_right : Option (Grid 12) := box12134_10_gram186_rightRows.map Grid.ofRows
private theorem box12134_10_gram186_right_eq : splitChild? row12134Orientation.signs box12134_10_gram186_run0 0 0 3 10 (-93197953583197) true = box12134_10_gram186_right := by decide +kernel

private def box12134_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram186_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893))).map Grid.toRows)
private def box12134_10_gram187_run0 : Option (Grid 12) := box12134_10_gram187_run0Rows.map Grid.ofRows
private theorem box12134_10_gram187_run0_eq : (box12134_10_gram186_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893)) = box12134_10_gram187_run0 := by decide +kernel

private theorem box12134_10_gram187_run : box12134_10_gram186_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893) = box12134_10_gram187_run0 :=
  box12134_10_gram187_run0_eq

def box12134_10_gram187 : Tree 12 := .close 10 0xa09490a3a073a04390437081403143a987a3a893
private theorem box12134_10_gram187_checked : box12134_10_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram186_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram187_run (by decide +kernel)

private def box12134_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram186_right.bind (run row12134Orientation.signs 15 0x30a7a097a0947094907497a390a39783a073a0437081403143a987a3a893))).map Grid.toRows)
private def box12134_10_gram188_run0 : Option (Grid 12) := box12134_10_gram188_run0Rows.map Grid.ofRows
private theorem box12134_10_gram188_run0_eq : (box12134_10_gram186_right.bind (run row12134Orientation.signs 15 0x30a7a097a0947094907497a390a39783a073a0437081403143a987a3a893)) = box12134_10_gram188_run0 := by decide +kernel

private theorem box12134_10_gram188_run : box12134_10_gram186_right.bind (run row12134Orientation.signs 15 0x30a7a097a0947094907497a390a39783a073a0437081403143a987a3a893) = box12134_10_gram188_run0 :=
  box12134_10_gram188_run0_eq

def box12134_10_gram188 : Tree 12 := .close 15 0x30a7a097a0947094907497a390a39783a073a0437081403143a987a3a893
private theorem box12134_10_gram188_checked : box12134_10_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram186_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram188_run (by decide +kernel)

def box12134_10_gram186 : Tree 12 := .split 4 0x9031a9b481939183 3 10 (-93197953583197) box12134_10_gram187 box12134_10_gram188
private theorem box12134_10_gram186_checked : box12134_10_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram185_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram186_run box12134_10_gram186_left_eq box12134_10_gram186_right_eq box12134_10_gram187_checked box12134_10_gram188_checked

private def box12134_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram185_right.bind (run row12134Orientation.signs 32 0x9431431040a990a4917490a39783a07340818741849070a990a4a094a0b3978340818741b3a0849090a4b094a0b3b3a1b0814081849090a4a194b09490a3a093a07370819741b041873190314031b3a943a94398a9b4b19481939183))).map Grid.toRows)
private def box12134_10_gram189_run0 : Option (Grid 12) := box12134_10_gram189_run0Rows.map Grid.ofRows
private theorem box12134_10_gram189_run0_eq : (box12134_10_gram185_right.bind (run row12134Orientation.signs 32 0x9431431040a990a4917490a39783a07340818741849070a990a4a094a0b3978340818741b3a0849090a4b094a0b3b3a1b0814081849090a4a194b09490a3a093a07370819741b041873190314031b3a943a94398a9b4b19481939183)) = box12134_10_gram189_run0 := by decide +kernel

private def box12134_10_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram189_run0.bind (run row12134Orientation.signs 14 0x9431431040a990a4917490a39783a07340818741849070a990a4a094))).map Grid.toRows)
private def box12134_10_gram189_run32 : Option (Grid 12) := box12134_10_gram189_run32Rows.map Grid.ofRows
private theorem box12134_10_gram189_run32_eq : (box12134_10_gram189_run0.bind (run row12134Orientation.signs 14 0x9431431040a990a4917490a39783a07340818741849070a990a4a094)) = box12134_10_gram189_run32 := by decide +kernel

private theorem box12134_10_gram189_run : box12134_10_gram185_right.bind (run row12134Orientation.signs 46 0x9431431040a990a4917490a39783a07340818741849070a990a4a094a0b3978340818741b3a0849090a4b094a0b3b3a1b0814081849090a4a194b09490a3a093a07370819741b041873190314031b3a943a94398a9b4b19481939183) = box12134_10_gram189_run32 :=
  run_from_eq row12134Orientation.signs 32 14 0x9431431040a990a4917490a39783a07340818741849070a990a4a094a0b3978340818741b3a0849090a4b094a0b3b3a1b0814081849090a4a194b09490a3a093a07370819741b041873190314031b3a943a94398a9b4b19481939183 box12134_10_gram189_run0_eq (box12134_10_gram189_run32_eq)

def box12134_10_gram189 : Tree 12 := .close 46 0x9431431040a990a4917490a39783a07340818741849070a990a4a094a0b3978340818741b3a0849090a4b094a0b3b3a1b0814081849090a4a194b09490a3a093a07370819741b041873190314031b3a943a94398a9b4b19481939183
private theorem box12134_10_gram189_checked : box12134_10_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram185_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram189_run (by decide +kernel)

def box12134_10_gram185 : Tree 12 := .split 18 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (184920933208458) box12134_10_gram186 box12134_10_gram189
private theorem box12134_10_gram185_checked : box12134_10_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram184_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram185_run box12134_10_gram185_left_eq box12134_10_gram185_right_eq box12134_10_gram186_checked box12134_10_gram189_checked

private def box12134_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram184_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_10_gram190_run0 : Option (Grid 12) := box12134_10_gram190_run0Rows.map Grid.ofRows
private theorem box12134_10_gram190_run0_eq : (box12134_10_gram184_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_10_gram190_run0 := by decide +kernel

private theorem box12134_10_gram190_run : box12134_10_gram184_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_10_gram190_run0 :=
  box12134_10_gram190_run0_eq

private def box12134_10_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram190_run0 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box12134_10_gram190_left : Option (Grid 12) := box12134_10_gram190_leftRows.map Grid.ofRows
private theorem box12134_10_gram190_left_eq : splitChild? row12134Orientation.signs box12134_10_gram190_run0 0 0 3 9 (184920933208458) false = box12134_10_gram190_left := by decide +kernel

private def box12134_10_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram190_run0 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box12134_10_gram190_right : Option (Grid 12) := box12134_10_gram190_rightRows.map Grid.ofRows
private theorem box12134_10_gram190_right_eq : splitChild? row12134Orientation.signs box12134_10_gram190_run0 0 0 3 9 (184920933208458) true = box12134_10_gram190_right := by decide +kernel

private def box12134_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram190_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_10_gram191_run0 : Option (Grid 12) := box12134_10_gram191_run0Rows.map Grid.ofRows
private theorem box12134_10_gram191_run0_eq : (box12134_10_gram190_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_10_gram191_run0 := by decide +kernel

private theorem box12134_10_gram191_run : box12134_10_gram190_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_10_gram191_run0 :=
  box12134_10_gram191_run0_eq

private def box12134_10_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram191_run0 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram191_left : Option (Grid 12) := box12134_10_gram191_leftRows.map Grid.ofRows
private theorem box12134_10_gram191_left_eq : splitChild? row12134Orientation.signs box12134_10_gram191_run0 0 0 3 10 (-93197953583197) false = box12134_10_gram191_left := by decide +kernel

private def box12134_10_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram191_run0 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram191_right : Option (Grid 12) := box12134_10_gram191_rightRows.map Grid.ofRows
private theorem box12134_10_gram191_right_eq : splitChild? row12134Orientation.signs box12134_10_gram191_run0 0 0 3 10 (-93197953583197) true = box12134_10_gram191_right := by decide +kernel

private def box12134_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram191_left.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a073a04370818471403143988173847143a787a3a893))).map Grid.toRows)
private def box12134_10_gram192_run0 : Option (Grid 12) := box12134_10_gram192_run0Rows.map Grid.ofRows
private theorem box12134_10_gram192_run0_eq : (box12134_10_gram191_left.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a073a04370818471403143988173847143a787a3a893)) = box12134_10_gram192_run0 := by decide +kernel

private theorem box12134_10_gram192_run : box12134_10_gram191_left.bind (run row12134Orientation.signs 16 0x431040a9439890a490a3a073a04370818471403143988173847143a787a3a893) = box12134_10_gram192_run0 :=
  box12134_10_gram192_run0_eq

def box12134_10_gram192 : Tree 12 := .close 16 0x431040a9439890a490a3a073a04370818471403143988173847143a787a3a893
private theorem box12134_10_gram192_checked : box12134_10_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram191_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram192_run (by decide +kernel)

private theorem box12134_10_gram193_run : box12134_10_gram191_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram191_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram191_right

private def box12134_10_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram191_right 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram193_left : Option (Grid 12) := box12134_10_gram193_leftRows.map Grid.ofRows
private theorem box12134_10_gram193_left_eq : splitChild? row12134Orientation.signs box12134_10_gram191_right 0 0 9 10 (93197953583196) false = box12134_10_gram193_left := by decide +kernel

private def box12134_10_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram191_right 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram193_right : Option (Grid 12) := box12134_10_gram193_rightRows.map Grid.ofRows
private theorem box12134_10_gram193_right_eq : splitChild? row12134Orientation.signs box12134_10_gram191_right 0 0 9 10 (93197953583196) true = box12134_10_gram193_right := by decide +kernel

private theorem box12134_10_gram194_run : box12134_10_gram193_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram193_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram193_left

private def box12134_10_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram193_left 0 0 3 10 (-81732581130039) false).map Grid.toRows)
private def box12134_10_gram194_left : Option (Grid 12) := box12134_10_gram194_leftRows.map Grid.ofRows
private theorem box12134_10_gram194_left_eq : splitChild? row12134Orientation.signs box12134_10_gram193_left 0 0 3 10 (-81732581130039) false = box12134_10_gram194_left := by decide +kernel

private def box12134_10_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram193_left 0 0 3 10 (-81732581130039) true).map Grid.toRows)
private def box12134_10_gram194_right : Option (Grid 12) := box12134_10_gram194_rightRows.map Grid.ofRows
private theorem box12134_10_gram194_right_eq : splitChild? row12134Orientation.signs box12134_10_gram193_left 0 0 3 10 (-81732581130039) true = box12134_10_gram194_right := by decide +kernel

private def box12134_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram194_left.bind (run row12134Orientation.signs 10 0x91a7a197a194917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_10_gram195_run0 : Option (Grid 12) := box12134_10_gram195_run0Rows.map Grid.ofRows
private theorem box12134_10_gram195_run0_eq : (box12134_10_gram194_left.bind (run row12134Orientation.signs 10 0x91a7a197a194917497a397839183817387a3a893)) = box12134_10_gram195_run0 := by decide +kernel

private theorem box12134_10_gram195_run : box12134_10_gram194_left.bind (run row12134Orientation.signs 10 0x91a7a197a194917497a397839183817387a3a893) = box12134_10_gram195_run0 :=
  box12134_10_gram195_run0_eq

def box12134_10_gram195 : Tree 12 := .close 10 0x91a7a197a194917497a397839183817387a3a893
private theorem box12134_10_gram195_checked : box12134_10_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram194_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram195_run (by decide +kernel)

private def box12134_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram194_right.bind (run row12134Orientation.signs 9 0x91a7a19491739731917497a3978387a3a893))).map Grid.toRows)
private def box12134_10_gram196_run0 : Option (Grid 12) := box12134_10_gram196_run0Rows.map Grid.ofRows
private theorem box12134_10_gram196_run0_eq : (box12134_10_gram194_right.bind (run row12134Orientation.signs 9 0x91a7a19491739731917497a3978387a3a893)) = box12134_10_gram196_run0 := by decide +kernel

private theorem box12134_10_gram196_run : box12134_10_gram194_right.bind (run row12134Orientation.signs 9 0x91a7a19491739731917497a3978387a3a893) = box12134_10_gram196_run0 :=
  box12134_10_gram196_run0_eq

def box12134_10_gram196 : Tree 12 := .close 9 0x91a7a19491739731917497a3978387a3a893
private theorem box12134_10_gram196_checked : box12134_10_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram194_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram196_run (by decide +kernel)

def box12134_10_gram194 : Tree 12 := .split 0 0x0 3 10 (-81732581130039) box12134_10_gram195 box12134_10_gram196
private theorem box12134_10_gram194_checked : box12134_10_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram193_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram194_run box12134_10_gram194_left_eq box12134_10_gram194_right_eq box12134_10_gram195_checked box12134_10_gram196_checked

private def box12134_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram193_right.bind (run row12134Orientation.signs 18 0x431040a990a4a09490a3a0737081a0419031403143a94398a19491838173847187a3a893))).map Grid.toRows)
private def box12134_10_gram197_run0 : Option (Grid 12) := box12134_10_gram197_run0Rows.map Grid.ofRows
private theorem box12134_10_gram197_run0_eq : (box12134_10_gram193_right.bind (run row12134Orientation.signs 18 0x431040a990a4a09490a3a0737081a0419031403143a94398a19491838173847187a3a893)) = box12134_10_gram197_run0 := by decide +kernel

private theorem box12134_10_gram197_run : box12134_10_gram193_right.bind (run row12134Orientation.signs 18 0x431040a990a4a09490a3a0737081a0419031403143a94398a19491838173847187a3a893) = box12134_10_gram197_run0 :=
  box12134_10_gram197_run0_eq

def box12134_10_gram197 : Tree 12 := .close 18 0x431040a990a4a09490a3a0737081a0419031403143a94398a19491838173847187a3a893
private theorem box12134_10_gram197_checked : box12134_10_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram193_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram197_run (by decide +kernel)

def box12134_10_gram193 : Tree 12 := .split 0 0x0 9 10 (93197953583196) box12134_10_gram194 box12134_10_gram197
private theorem box12134_10_gram193_checked : box12134_10_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram191_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram193_run box12134_10_gram193_left_eq box12134_10_gram193_right_eq box12134_10_gram194_checked box12134_10_gram197_checked

def box12134_10_gram191 : Tree 12 := .split 2 0x81939183 3 10 (-93197953583197) box12134_10_gram192 box12134_10_gram193
private theorem box12134_10_gram191_checked : box12134_10_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram190_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram191_run box12134_10_gram191_left_eq box12134_10_gram191_right_eq box12134_10_gram192_checked box12134_10_gram193_checked

private def box12134_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram190_right.bind (run row12134Orientation.signs 11 0x40314310a093708187319031403143a9439881939183))).map Grid.toRows)
private def box12134_10_gram198_run0 : Option (Grid 12) := box12134_10_gram198_run0Rows.map Grid.ofRows
private theorem box12134_10_gram198_run0_eq : (box12134_10_gram190_right.bind (run row12134Orientation.signs 11 0x40314310a093708187319031403143a9439881939183)) = box12134_10_gram198_run0 := by decide +kernel

private theorem box12134_10_gram198_run : box12134_10_gram190_right.bind (run row12134Orientation.signs 11 0x40314310a093708187319031403143a9439881939183) = box12134_10_gram198_run0 :=
  box12134_10_gram198_run0_eq

private def box12134_10_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram198_run0 0 0 3 10 (-93197953583197) false).map Grid.toRows)
private def box12134_10_gram198_left : Option (Grid 12) := box12134_10_gram198_leftRows.map Grid.ofRows
private theorem box12134_10_gram198_left_eq : splitChild? row12134Orientation.signs box12134_10_gram198_run0 0 0 3 10 (-93197953583197) false = box12134_10_gram198_left := by decide +kernel

private def box12134_10_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram198_run0 0 0 3 10 (-93197953583197) true).map Grid.toRows)
private def box12134_10_gram198_right : Option (Grid 12) := box12134_10_gram198_rightRows.map Grid.ofRows
private theorem box12134_10_gram198_right_eq : splitChild? row12134Orientation.signs box12134_10_gram198_run0 0 0 3 10 (-93197953583197) true = box12134_10_gram198_right := by decide +kernel

private def box12134_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram198_left.bind (run row12134Orientation.signs 12 0xa09490a3a093a07370814081849090a487a390a3a893a073))).map Grid.toRows)
private def box12134_10_gram199_run0 : Option (Grid 12) := box12134_10_gram199_run0Rows.map Grid.ofRows
private theorem box12134_10_gram199_run0_eq : (box12134_10_gram198_left.bind (run row12134Orientation.signs 12 0xa09490a3a093a07370814081849090a487a390a3a893a073)) = box12134_10_gram199_run0 := by decide +kernel

private theorem box12134_10_gram199_run : box12134_10_gram198_left.bind (run row12134Orientation.signs 12 0xa09490a3a093a07370814081849090a487a390a3a893a073) = box12134_10_gram199_run0 :=
  box12134_10_gram199_run0_eq

def box12134_10_gram199 : Tree 12 := .close 12 0xa09490a3a093a07370814081849090a487a390a3a893a073
private theorem box12134_10_gram199_checked : box12134_10_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram198_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram199_run (by decide +kernel)

private def box12134_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram198_right.bind (run row12134Orientation.signs 26 0x4390431040a990a4a09490a3a983a873a073708140818741849090a490a3a07370814081849090a487a390a3a893a07340314310))).map Grid.toRows)
private def box12134_10_gram200_run0 : Option (Grid 12) := box12134_10_gram200_run0Rows.map Grid.ofRows
private theorem box12134_10_gram200_run0_eq : (box12134_10_gram198_right.bind (run row12134Orientation.signs 26 0x4390431040a990a4a09490a3a983a873a073708140818741849090a490a3a07370814081849090a487a390a3a893a07340314310)) = box12134_10_gram200_run0 := by decide +kernel

private theorem box12134_10_gram200_run : box12134_10_gram198_right.bind (run row12134Orientation.signs 26 0x4390431040a990a4a09490a3a983a873a073708140818741849090a490a3a07370814081849090a487a390a3a893a07340314310) = box12134_10_gram200_run0 :=
  box12134_10_gram200_run0_eq

def box12134_10_gram200 : Tree 12 := .close 26 0x4390431040a990a4a09490a3a983a873a073708140818741849090a490a3a07370814081849090a487a390a3a893a07340314310
private theorem box12134_10_gram200_checked : box12134_10_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram198_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram200_run (by decide +kernel)

def box12134_10_gram198 : Tree 12 := .split 11 0x40314310a093708187319031403143a9439881939183 3 10 (-93197953583197) box12134_10_gram199 box12134_10_gram200
private theorem box12134_10_gram198_checked : box12134_10_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram190_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram198_run box12134_10_gram198_left_eq box12134_10_gram198_right_eq box12134_10_gram199_checked box12134_10_gram200_checked

def box12134_10_gram190 : Tree 12 := .split 2 0x84b9b4a9 3 9 (184920933208458) box12134_10_gram191 box12134_10_gram198
private theorem box12134_10_gram190_checked : box12134_10_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram184_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram190_run box12134_10_gram190_left_eq box12134_10_gram190_right_eq box12134_10_gram191_checked box12134_10_gram198_checked

def box12134_10_gram184 : Tree 12 := .split 0 0x0 9 10 (70267208676881) box12134_10_gram185 box12134_10_gram190
private theorem box12134_10_gram184_checked : box12134_10_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram183_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram184_run box12134_10_gram184_left_eq box12134_10_gram184_right_eq box12134_10_gram185_checked box12134_10_gram190_checked

private theorem box12134_10_gram201_run : box12134_10_gram183_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram183_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram183_right

private def box12134_10_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram183_right 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram201_left : Option (Grid 12) := box12134_10_gram201_leftRows.map Grid.ofRows
private theorem box12134_10_gram201_left_eq : splitChild? row12134Orientation.signs box12134_10_gram183_right 0 0 9 10 (70267208676881) false = box12134_10_gram201_left := by decide +kernel

private def box12134_10_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram183_right 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram201_right : Option (Grid 12) := box12134_10_gram201_rightRows.map Grid.ofRows
private theorem box12134_10_gram201_right_eq : splitChild? row12134Orientation.signs box12134_10_gram183_right 0 0 9 10 (70267208676881) true = box12134_10_gram201_right := by decide +kernel

private def box12134_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram201_left.bind (run row12134Orientation.signs 8 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_10_gram202_run0 : Option (Grid 12) := box12134_10_gram202_run0Rows.map Grid.ofRows
private theorem box12134_10_gram202_run0_eq : (box12134_10_gram201_left.bind (run row12134Orientation.signs 8 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_10_gram202_run0 := by decide +kernel

private theorem box12134_10_gram202_run : box12134_10_gram201_left.bind (run row12134Orientation.signs 8 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_10_gram202_run0 :=
  box12134_10_gram202_run0_eq

private def box12134_10_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram202_run0 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box12134_10_gram202_left : Option (Grid 12) := box12134_10_gram202_leftRows.map Grid.ofRows
private theorem box12134_10_gram202_left_eq : splitChild? row12134Orientation.signs box12134_10_gram202_run0 0 0 3 9 (184920933208458) false = box12134_10_gram202_left := by decide +kernel

private def box12134_10_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram202_run0 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box12134_10_gram202_right : Option (Grid 12) := box12134_10_gram202_rightRows.map Grid.ofRows
private theorem box12134_10_gram202_right_eq : splitChild? row12134Orientation.signs box12134_10_gram202_run0 0 0 3 9 (184920933208458) true = box12134_10_gram202_right := by decide +kernel

private def box12134_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram202_left.bind (run row12134Orientation.signs 8 0x304143a9a9b443919174978387a3a893))).map Grid.toRows)
private def box12134_10_gram203_run0 : Option (Grid 12) := box12134_10_gram203_run0Rows.map Grid.ofRows
private theorem box12134_10_gram203_run0_eq : (box12134_10_gram202_left.bind (run row12134Orientation.signs 8 0x304143a9a9b443919174978387a3a893)) = box12134_10_gram203_run0 := by decide +kernel

private theorem box12134_10_gram203_run : box12134_10_gram202_left.bind (run row12134Orientation.signs 8 0x304143a9a9b443919174978387a3a893) = box12134_10_gram203_run0 :=
  box12134_10_gram203_run0_eq

def box12134_10_gram203 : Tree 12 := .close 8 0x304143a9a9b443919174978387a3a893
private theorem box12134_10_gram203_checked : box12134_10_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram202_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram203_run (by decide +kernel)

private def box12134_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram202_right.bind (run row12134Orientation.signs 32 0x9431431091a7a19791a4a194978397a187914081849071a9a197a9b49174978387914081819397a19031b4a984a9a194917497839741a9b487a3a89391839083))).map Grid.toRows)
private def box12134_10_gram204_run0 : Option (Grid 12) := box12134_10_gram204_run0Rows.map Grid.ofRows
private theorem box12134_10_gram204_run0_eq : (box12134_10_gram202_right.bind (run row12134Orientation.signs 32 0x9431431091a7a19791a4a194978397a187914081849071a9a197a9b49174978387914081819397a19031b4a984a9a194917497839741a9b487a3a89391839083)) = box12134_10_gram204_run0 := by decide +kernel

private theorem box12134_10_gram204_run : box12134_10_gram202_right.bind (run row12134Orientation.signs 32 0x9431431091a7a19791a4a194978397a187914081849071a9a197a9b49174978387914081819397a19031b4a984a9a194917497839741a9b487a3a89391839083) = box12134_10_gram204_run0 :=
  box12134_10_gram204_run0_eq

def box12134_10_gram204 : Tree 12 := .close 32 0x9431431091a7a19791a4a194978397a187914081849071a9a197a9b49174978387914081819397a19031b4a984a9a194917497839741a9b487a3a89391839083
private theorem box12134_10_gram204_checked : box12134_10_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram202_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram204_run (by decide +kernel)

def box12134_10_gram202 : Tree 12 := .split 8 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (184920933208458) box12134_10_gram203 box12134_10_gram204
private theorem box12134_10_gram202_checked : box12134_10_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram201_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram202_run box12134_10_gram202_left_eq box12134_10_gram202_right_eq box12134_10_gram203_checked box12134_10_gram204_checked

private def box12134_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram201_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_10_gram205_run0 : Option (Grid 12) := box12134_10_gram205_run0Rows.map Grid.ofRows
private theorem box12134_10_gram205_run0_eq : (box12134_10_gram201_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_10_gram205_run0 := by decide +kernel

private theorem box12134_10_gram205_run : box12134_10_gram201_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_10_gram205_run0 :=
  box12134_10_gram205_run0_eq

private def box12134_10_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram205_run0 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box12134_10_gram205_left : Option (Grid 12) := box12134_10_gram205_leftRows.map Grid.ofRows
private theorem box12134_10_gram205_left_eq : splitChild? row12134Orientation.signs box12134_10_gram205_run0 0 0 3 9 (184920933208458) false = box12134_10_gram205_left := by decide +kernel

private def box12134_10_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram205_run0 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box12134_10_gram205_right : Option (Grid 12) := box12134_10_gram205_rightRows.map Grid.ofRows
private theorem box12134_10_gram205_right_eq : splitChild? row12134Orientation.signs box12134_10_gram205_run0 0 0 3 9 (184920933208458) true = box12134_10_gram205_right := by decide +kernel

private def box12134_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram205_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_10_gram206_run0 : Option (Grid 12) := box12134_10_gram206_run0Rows.map Grid.ofRows
private theorem box12134_10_gram206_run0_eq : (box12134_10_gram205_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_10_gram206_run0 := by decide +kernel

private theorem box12134_10_gram206_run : box12134_10_gram205_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_10_gram206_run0 :=
  box12134_10_gram206_run0_eq

private def box12134_10_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram206_run0 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram206_left : Option (Grid 12) := box12134_10_gram206_leftRows.map Grid.ofRows
private theorem box12134_10_gram206_left_eq : splitChild? row12134Orientation.signs box12134_10_gram206_run0 0 0 3 10 (-47336463770566) false = box12134_10_gram206_left := by decide +kernel

private def box12134_10_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram206_run0 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram206_right : Option (Grid 12) := box12134_10_gram206_rightRows.map Grid.ofRows
private theorem box12134_10_gram206_right_eq : splitChild? row12134Orientation.signs box12134_10_gram206_run0 0 0 3 10 (-47336463770566) true = box12134_10_gram206_right := by decide +kernel

private theorem box12134_10_gram207_run : box12134_10_gram206_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram206_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram206_left

private def box12134_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram206_left 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram207_left : Option (Grid 12) := box12134_10_gram207_leftRows.map Grid.ofRows
private theorem box12134_10_gram207_left_eq : splitChild? row12134Orientation.signs box12134_10_gram206_left 0 0 9 10 (93197953583196) false = box12134_10_gram207_left := by decide +kernel

private def box12134_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram206_left 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram207_right : Option (Grid 12) := box12134_10_gram207_rightRows.map Grid.ofRows
private theorem box12134_10_gram207_right_eq : splitChild? row12134Orientation.signs box12134_10_gram206_left 0 0 9 10 (93197953583196) true = box12134_10_gram207_right := by decide +kernel

private def box12134_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram207_left.bind (run row12134Orientation.signs 3 0x403187a3a893))).map Grid.toRows)
private def box12134_10_gram208_run0 : Option (Grid 12) := box12134_10_gram208_run0Rows.map Grid.ofRows
private theorem box12134_10_gram208_run0_eq : (box12134_10_gram207_left.bind (run row12134Orientation.signs 3 0x403187a3a893)) = box12134_10_gram208_run0 := by decide +kernel

private theorem box12134_10_gram208_run : box12134_10_gram207_left.bind (run row12134Orientation.signs 3 0x403187a3a893) = box12134_10_gram208_run0 :=
  box12134_10_gram208_run0_eq

private def box12134_10_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram208_run0 0 0 3 9 (173455560755300) false).map Grid.toRows)
private def box12134_10_gram208_left : Option (Grid 12) := box12134_10_gram208_leftRows.map Grid.ofRows
private theorem box12134_10_gram208_left_eq : splitChild? row12134Orientation.signs box12134_10_gram208_run0 0 0 3 9 (173455560755300) false = box12134_10_gram208_left := by decide +kernel

private def box12134_10_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram208_run0 0 0 3 9 (173455560755300) true).map Grid.toRows)
private def box12134_10_gram208_right : Option (Grid 12) := box12134_10_gram208_rightRows.map Grid.ofRows
private theorem box12134_10_gram208_right_eq : splitChild? row12134Orientation.signs box12134_10_gram208_run0 0 0 3 9 (173455560755300) true = box12134_10_gram208_right := by decide +kernel

private def box12134_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram208_left.bind (run row12134Orientation.signs 20 0x407370434031431070a3a093709390414031431043a9a07343917081408184a9917497a3a8939783))).map Grid.toRows)
private def box12134_10_gram209_run0 : Option (Grid 12) := box12134_10_gram209_run0Rows.map Grid.ofRows
private theorem box12134_10_gram209_run0_eq : (box12134_10_gram208_left.bind (run row12134Orientation.signs 20 0x407370434031431070a3a093709390414031431043a9a07343917081408184a9917497a3a8939783)) = box12134_10_gram209_run0 := by decide +kernel

private theorem box12134_10_gram209_run : box12134_10_gram208_left.bind (run row12134Orientation.signs 20 0x407370434031431070a3a093709390414031431043a9a07343917081408184a9917497a3a8939783) = box12134_10_gram209_run0 :=
  box12134_10_gram209_run0_eq

def box12134_10_gram209 : Tree 12 := .close 20 0x407370434031431070a3a093709390414031431043a9a07343917081408184a9917497a3a8939783
private theorem box12134_10_gram209_checked : box12134_10_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram208_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram209_run (by decide +kernel)

private def box12134_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram208_right.bind (run row12134Orientation.signs 26 0x30a7a09470a3a09170314031a190431043a9a19490a37193a093a0734391709140819731903184a9917497a3a893819397839183))).map Grid.toRows)
private def box12134_10_gram210_run0 : Option (Grid 12) := box12134_10_gram210_run0Rows.map Grid.ofRows
private theorem box12134_10_gram210_run0_eq : (box12134_10_gram208_right.bind (run row12134Orientation.signs 26 0x30a7a09470a3a09170314031a190431043a9a19490a37193a093a0734391709140819731903184a9917497a3a893819397839183)) = box12134_10_gram210_run0 := by decide +kernel

private theorem box12134_10_gram210_run : box12134_10_gram208_right.bind (run row12134Orientation.signs 26 0x30a7a09470a3a09170314031a190431043a9a19490a37193a093a0734391709140819731903184a9917497a3a893819397839183) = box12134_10_gram210_run0 :=
  box12134_10_gram210_run0_eq

def box12134_10_gram210 : Tree 12 := .close 26 0x30a7a09470a3a09170314031a190431043a9a19490a37193a093a0734391709140819731903184a9917497a3a893819397839183
private theorem box12134_10_gram210_checked : box12134_10_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram208_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram210_run (by decide +kernel)

def box12134_10_gram208 : Tree 12 := .split 3 0x403187a3a893 3 9 (173455560755300) box12134_10_gram209 box12134_10_gram210
private theorem box12134_10_gram208_checked : box12134_10_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram207_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram208_run box12134_10_gram208_left_eq box12134_10_gram208_right_eq box12134_10_gram209_checked box12134_10_gram210_checked

private theorem box12134_10_gram211_run : box12134_10_gram207_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram207_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram207_right

private def box12134_10_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram207_right 0 0 9 10 (104663326036354) false).map Grid.toRows)
private def box12134_10_gram211_left : Option (Grid 12) := box12134_10_gram211_leftRows.map Grid.ofRows
private theorem box12134_10_gram211_left_eq : splitChild? row12134Orientation.signs box12134_10_gram207_right 0 0 9 10 (104663326036354) false = box12134_10_gram211_left := by decide +kernel

private def box12134_10_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram207_right 0 0 9 10 (104663326036354) true).map Grid.toRows)
private def box12134_10_gram211_right : Option (Grid 12) := box12134_10_gram211_rightRows.map Grid.ofRows
private theorem box12134_10_gram211_right_eq : splitChild? row12134Orientation.signs box12134_10_gram207_right 0 0 9 10 (104663326036354) true = box12134_10_gram211_right := by decide +kernel

private def box12134_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram211_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_10_gram212_run0 : Option (Grid 12) := box12134_10_gram212_run0Rows.map Grid.ofRows
private theorem box12134_10_gram212_run0_eq : (box12134_10_gram211_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_10_gram212_run0 := by decide +kernel

private theorem box12134_10_gram212_run : box12134_10_gram211_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_10_gram212_run0 :=
  box12134_10_gram212_run0_eq

def box12134_10_gram212 : Tree 12 := .close 2 0x304143a9
private theorem box12134_10_gram212_checked : box12134_10_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram211_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram212_run (by decide +kernel)

private def box12134_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram211_right.bind (run row12134Orientation.signs 10 0x431040a990a490a3a0737081a041403143a9a194))).map Grid.toRows)
private def box12134_10_gram213_run0 : Option (Grid 12) := box12134_10_gram213_run0Rows.map Grid.ofRows
private theorem box12134_10_gram213_run0_eq : (box12134_10_gram211_right.bind (run row12134Orientation.signs 10 0x431040a990a490a3a0737081a041403143a9a194)) = box12134_10_gram213_run0 := by decide +kernel

private theorem box12134_10_gram213_run : box12134_10_gram211_right.bind (run row12134Orientation.signs 10 0x431040a990a490a3a0737081a041403143a9a194) = box12134_10_gram213_run0 :=
  box12134_10_gram213_run0_eq

def box12134_10_gram213 : Tree 12 := .close 10 0x431040a990a490a3a0737081a041403143a9a194
private theorem box12134_10_gram213_checked : box12134_10_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram211_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram213_run (by decide +kernel)

def box12134_10_gram211 : Tree 12 := .split 0 0x0 9 10 (104663326036354) box12134_10_gram212 box12134_10_gram213
private theorem box12134_10_gram211_checked : box12134_10_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram207_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram211_run box12134_10_gram211_left_eq box12134_10_gram211_right_eq box12134_10_gram212_checked box12134_10_gram213_checked

def box12134_10_gram207 : Tree 12 := .split 0 0x0 9 10 (93197953583196) box12134_10_gram208 box12134_10_gram211
private theorem box12134_10_gram207_checked : box12134_10_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram206_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram207_run box12134_10_gram207_left_eq box12134_10_gram207_right_eq box12134_10_gram208_checked box12134_10_gram211_checked

private def box12134_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram206_right.bind (run row12134Orientation.signs 4 0x9174978397a387a3))).map Grid.toRows)
private def box12134_10_gram214_run0 : Option (Grid 12) := box12134_10_gram214_run0Rows.map Grid.ofRows
private theorem box12134_10_gram214_run0_eq : (box12134_10_gram206_right.bind (run row12134Orientation.signs 4 0x9174978397a387a3)) = box12134_10_gram214_run0 := by decide +kernel

private theorem box12134_10_gram214_run : box12134_10_gram206_right.bind (run row12134Orientation.signs 4 0x9174978397a387a3) = box12134_10_gram214_run0 :=
  box12134_10_gram214_run0_eq

private def box12134_10_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram214_run0 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram214_left : Option (Grid 12) := box12134_10_gram214_leftRows.map Grid.ofRows
private theorem box12134_10_gram214_left_eq : splitChild? row12134Orientation.signs box12134_10_gram214_run0 0 0 9 10 (93197953583196) false = box12134_10_gram214_left := by decide +kernel

private def box12134_10_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram214_run0 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram214_right : Option (Grid 12) := box12134_10_gram214_rightRows.map Grid.ofRows
private theorem box12134_10_gram214_right_eq : splitChild? row12134Orientation.signs box12134_10_gram214_run0 0 0 9 10 (93197953583196) true = box12134_10_gram214_right := by decide +kernel

private def box12134_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram214_left.bind (run row12134Orientation.signs 3 0x304143a94391))).map Grid.toRows)
private def box12134_10_gram215_run0 : Option (Grid 12) := box12134_10_gram215_run0Rows.map Grid.ofRows
private theorem box12134_10_gram215_run0_eq : (box12134_10_gram214_left.bind (run row12134Orientation.signs 3 0x304143a94391)) = box12134_10_gram215_run0 := by decide +kernel

private theorem box12134_10_gram215_run : box12134_10_gram214_left.bind (run row12134Orientation.signs 3 0x304143a94391) = box12134_10_gram215_run0 :=
  box12134_10_gram215_run0_eq

def box12134_10_gram215 : Tree 12 := .close 3 0x304143a94391
private theorem box12134_10_gram215_checked : box12134_10_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram214_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram215_run (by decide +kernel)

private def box12134_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram214_right.bind (run row12134Orientation.signs 3 0x304143a94391))).map Grid.toRows)
private def box12134_10_gram216_run0 : Option (Grid 12) := box12134_10_gram216_run0Rows.map Grid.ofRows
private theorem box12134_10_gram216_run0_eq : (box12134_10_gram214_right.bind (run row12134Orientation.signs 3 0x304143a94391)) = box12134_10_gram216_run0 := by decide +kernel

private theorem box12134_10_gram216_run : box12134_10_gram214_right.bind (run row12134Orientation.signs 3 0x304143a94391) = box12134_10_gram216_run0 :=
  box12134_10_gram216_run0_eq

def box12134_10_gram216 : Tree 12 := .close 3 0x304143a94391
private theorem box12134_10_gram216_checked : box12134_10_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram214_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram216_run (by decide +kernel)

def box12134_10_gram214 : Tree 12 := .split 4 0x9174978397a387a3 9 10 (93197953583196) box12134_10_gram215 box12134_10_gram216
private theorem box12134_10_gram214_checked : box12134_10_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram206_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram214_run box12134_10_gram214_left_eq box12134_10_gram214_right_eq box12134_10_gram215_checked box12134_10_gram216_checked

def box12134_10_gram206 : Tree 12 := .split 2 0x81939183 3 10 (-47336463770566) box12134_10_gram207 box12134_10_gram214
private theorem box12134_10_gram206_checked : box12134_10_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram205_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram206_run box12134_10_gram206_left_eq box12134_10_gram206_right_eq box12134_10_gram207_checked box12134_10_gram214_checked

private def box12134_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram205_right.bind (run row12134Orientation.signs 4 0x9031439881939183))).map Grid.toRows)
private def box12134_10_gram217_run0 : Option (Grid 12) := box12134_10_gram217_run0Rows.map Grid.ofRows
private theorem box12134_10_gram217_run0_eq : (box12134_10_gram205_right.bind (run row12134Orientation.signs 4 0x9031439881939183)) = box12134_10_gram217_run0 := by decide +kernel

private theorem box12134_10_gram217_run : box12134_10_gram205_right.bind (run row12134Orientation.signs 4 0x9031439881939183) = box12134_10_gram217_run0 :=
  box12134_10_gram217_run0_eq

private def box12134_10_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram217_run0 0 0 3 10 (-47336463770566) false).map Grid.toRows)
private def box12134_10_gram217_left : Option (Grid 12) := box12134_10_gram217_leftRows.map Grid.ofRows
private theorem box12134_10_gram217_left_eq : splitChild? row12134Orientation.signs box12134_10_gram217_run0 0 0 3 10 (-47336463770566) false = box12134_10_gram217_left := by decide +kernel

private def box12134_10_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram217_run0 0 0 3 10 (-47336463770566) true).map Grid.toRows)
private def box12134_10_gram217_right : Option (Grid 12) := box12134_10_gram217_rightRows.map Grid.ofRows
private theorem box12134_10_gram217_right_eq : splitChild? row12134Orientation.signs box12134_10_gram217_run0 0 0 3 10 (-47336463770566) true = box12134_10_gram217_right := by decide +kernel

private def box12134_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram217_left.bind (run row12134Orientation.signs 8 0x4031431040314310a0737081403187a3))).map Grid.toRows)
private def box12134_10_gram218_run0 : Option (Grid 12) := box12134_10_gram218_run0Rows.map Grid.ofRows
private theorem box12134_10_gram218_run0_eq : (box12134_10_gram217_left.bind (run row12134Orientation.signs 8 0x4031431040314310a0737081403187a3)) = box12134_10_gram218_run0 := by decide +kernel

private theorem box12134_10_gram218_run : box12134_10_gram217_left.bind (run row12134Orientation.signs 8 0x4031431040314310a0737081403187a3) = box12134_10_gram218_run0 :=
  box12134_10_gram218_run0_eq

private def box12134_10_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram218_run0 0 0 9 10 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram218_left : Option (Grid 12) := box12134_10_gram218_leftRows.map Grid.ofRows
private theorem box12134_10_gram218_left_eq : splitChild? row12134Orientation.signs box12134_10_gram218_run0 0 0 9 10 (93197953583196) false = box12134_10_gram218_left := by decide +kernel

private def box12134_10_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram218_run0 0 0 9 10 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram218_right : Option (Grid 12) := box12134_10_gram218_rightRows.map Grid.ofRows
private theorem box12134_10_gram218_right_eq : splitChild? row12134Orientation.signs box12134_10_gram218_run0 0 0 9 10 (93197953583196) true = box12134_10_gram218_right := by decide +kernel

private def box12134_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram218_left.bind (run row12134Orientation.signs 32 0x431040a990a4a07343a143a0a13070a9a194a09490a3a0939783a073708140818741849090a44081849090a44081849090a4a074a07370814081849084b9b8a9b4a987a390a3a893))).map Grid.toRows)
private def box12134_10_gram219_run0 : Option (Grid 12) := box12134_10_gram219_run0Rows.map Grid.ofRows
private theorem box12134_10_gram219_run0_eq : (box12134_10_gram218_left.bind (run row12134Orientation.signs 32 0x431040a990a4a07343a143a0a13070a9a194a09490a3a0939783a073708140818741849090a44081849090a44081849090a4a074a07370814081849084b9b8a9b4a987a390a3a893)) = box12134_10_gram219_run0 := by decide +kernel

private def box12134_10_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram219_run0.bind (run row12134Orientation.signs 4 0x431040a990a4a073))).map Grid.toRows)
private def box12134_10_gram219_run32 : Option (Grid 12) := box12134_10_gram219_run32Rows.map Grid.ofRows
private theorem box12134_10_gram219_run32_eq : (box12134_10_gram219_run0.bind (run row12134Orientation.signs 4 0x431040a990a4a073)) = box12134_10_gram219_run32 := by decide +kernel

private theorem box12134_10_gram219_run : box12134_10_gram218_left.bind (run row12134Orientation.signs 36 0x431040a990a4a07343a143a0a13070a9a194a09490a3a0939783a073708140818741849090a44081849090a44081849090a4a074a07370814081849084b9b8a9b4a987a390a3a893) = box12134_10_gram219_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0x431040a990a4a07343a143a0a13070a9a194a09490a3a0939783a073708140818741849090a44081849090a44081849090a4a074a07370814081849084b9b8a9b4a987a390a3a893 box12134_10_gram219_run0_eq (box12134_10_gram219_run32_eq)

def box12134_10_gram219 : Tree 12 := .close 36 0x431040a990a4a07343a143a0a13070a9a194a09490a3a0939783a073708140818741849090a44081849090a44081849090a4a074a07370814081849084b9b8a9b4a987a390a3a893
private theorem box12134_10_gram219_checked : box12134_10_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram218_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram219_run (by decide +kernel)

private def box12134_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram218_right.bind (run row12134Orientation.signs 5 0x10a3a093a03190a4a194))).map Grid.toRows)
private def box12134_10_gram220_run0 : Option (Grid 12) := box12134_10_gram220_run0Rows.map Grid.ofRows
private theorem box12134_10_gram220_run0_eq : (box12134_10_gram218_right.bind (run row12134Orientation.signs 5 0x10a3a093a03190a4a194)) = box12134_10_gram220_run0 := by decide +kernel

private theorem box12134_10_gram220_run : box12134_10_gram218_right.bind (run row12134Orientation.signs 5 0x10a3a093a03190a4a194) = box12134_10_gram220_run0 :=
  box12134_10_gram220_run0_eq

def box12134_10_gram220 : Tree 12 := .close 5 0x10a3a093a03190a4a194
private theorem box12134_10_gram220_checked : box12134_10_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram218_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram220_run (by decide +kernel)

def box12134_10_gram218 : Tree 12 := .split 8 0x4031431040314310a0737081403187a3 9 10 (93197953583196) box12134_10_gram219 box12134_10_gram220
private theorem box12134_10_gram218_checked : box12134_10_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram217_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram218_run box12134_10_gram218_left_eq box12134_10_gram218_right_eq box12134_10_gram219_checked box12134_10_gram220_checked

private def box12134_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram217_right.bind (run row12134Orientation.signs 22 0x10a3a073a320a031a130a210a094a041403143107081403143108193439190314031a1949174978387a3a073))).map Grid.toRows)
private def box12134_10_gram221_run0 : Option (Grid 12) := box12134_10_gram221_run0Rows.map Grid.ofRows
private theorem box12134_10_gram221_run0_eq : (box12134_10_gram217_right.bind (run row12134Orientation.signs 22 0x10a3a073a320a031a130a210a094a041403143107081403143108193439190314031a1949174978387a3a073)) = box12134_10_gram221_run0 := by decide +kernel

private theorem box12134_10_gram221_run : box12134_10_gram217_right.bind (run row12134Orientation.signs 22 0x10a3a073a320a031a130a210a094a041403143107081403143108193439190314031a1949174978387a3a073) = box12134_10_gram221_run0 :=
  box12134_10_gram221_run0_eq

def box12134_10_gram221 : Tree 12 := .close 22 0x10a3a073a320a031a130a210a094a041403143107081403143108193439190314031a1949174978387a3a073
private theorem box12134_10_gram221_checked : box12134_10_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram217_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram221_run (by decide +kernel)

def box12134_10_gram217 : Tree 12 := .split 4 0x9031439881939183 3 10 (-47336463770566) box12134_10_gram218 box12134_10_gram221
private theorem box12134_10_gram217_checked : box12134_10_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram205_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram217_run box12134_10_gram217_left_eq box12134_10_gram217_right_eq box12134_10_gram218_checked box12134_10_gram221_checked

def box12134_10_gram205 : Tree 12 := .split 2 0x84b9b4a9 3 9 (184920933208458) box12134_10_gram206 box12134_10_gram217
private theorem box12134_10_gram205_checked : box12134_10_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram201_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram205_run box12134_10_gram205_left_eq box12134_10_gram205_right_eq box12134_10_gram206_checked box12134_10_gram217_checked

def box12134_10_gram201 : Tree 12 := .split 0 0x0 9 10 (70267208676881) box12134_10_gram202 box12134_10_gram205
private theorem box12134_10_gram201_checked : box12134_10_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram183_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram201_run box12134_10_gram201_left_eq box12134_10_gram201_right_eq box12134_10_gram202_checked box12134_10_gram205_checked

def box12134_10_gram183 : Tree 12 := .split 0 0x0 3 10 (-70267208676881) box12134_10_gram184 box12134_10_gram201
private theorem box12134_10_gram183_checked : box12134_10_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram149_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram183_run box12134_10_gram183_left_eq box12134_10_gram183_right_eq box12134_10_gram184_checked box12134_10_gram201_checked

def box12134_10_gram149 : Tree 12 := .split 0 0x0 3 9 (161990188302143) box12134_10_gram150 box12134_10_gram183
theorem box12134_10_gram149_checked : box12134_10_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram148_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram149_run box12134_10_gram149_left_eq box12134_10_gram149_right_eq box12134_10_gram150_checked box12134_10_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
