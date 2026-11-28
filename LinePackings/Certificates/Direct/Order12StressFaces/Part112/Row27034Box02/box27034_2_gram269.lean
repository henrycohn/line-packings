module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

/-! # Gram checks for row 27034 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_2_gram269_run : box27034_2_gram185_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram185_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram185_right

private def box27034_2_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram185_right 0 0 0 11 (61814350029589) false).map Grid.toRows)
private def box27034_2_gram269_left : Option (Grid 12) := box27034_2_gram269_leftRows.map Grid.ofRows
private theorem box27034_2_gram269_left_eq : splitChild? row27034Orientation.signs box27034_2_gram185_right 0 0 0 11 (61814350029589) false = box27034_2_gram269_left := by decide +kernel

private def box27034_2_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram185_right 0 0 0 11 (61814350029589) true).map Grid.toRows)
private def box27034_2_gram269_right : Option (Grid 12) := box27034_2_gram269_rightRows.map Grid.ofRows
private theorem box27034_2_gram269_right_eq : splitChild? row27034Orientation.signs box27034_2_gram185_right 0 0 0 11 (61814350029589) true = box27034_2_gram269_right := by decide +kernel

private def box27034_2_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram269_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_2_gram270_run0 : Option (Grid 12) := box27034_2_gram270_run0Rows.map Grid.ofRows
private theorem box27034_2_gram270_run0_eq : (box27034_2_gram269_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_2_gram270_run0 := by decide +kernel

private theorem box27034_2_gram270_run : box27034_2_gram269_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_2_gram270_run0 :=
  box27034_2_gram270_run0_eq

private def box27034_2_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram270_run0 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27034_2_gram270_left : Option (Grid 12) := box27034_2_gram270_leftRows.map Grid.ofRows
private theorem box27034_2_gram270_left_eq : splitChild? row27034Orientation.signs box27034_2_gram270_run0 0 0 0 6 (157610525625455) false = box27034_2_gram270_left := by decide +kernel

private def box27034_2_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram270_run0 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27034_2_gram270_right : Option (Grid 12) := box27034_2_gram270_rightRows.map Grid.ofRows
private theorem box27034_2_gram270_right_eq : splitChild? row27034Orientation.signs box27034_2_gram270_run0 0 0 0 6 (157610525625455) true = box27034_2_gram270_right := by decide +kernel

private def box27034_2_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram270_left.bind (run row27034Orientation.signs 2 0xb2606320))).map Grid.toRows)
private def box27034_2_gram271_run0 : Option (Grid 12) := box27034_2_gram271_run0Rows.map Grid.ofRows
private theorem box27034_2_gram271_run0_eq : (box27034_2_gram270_left.bind (run row27034Orientation.signs 2 0xb2606320)) = box27034_2_gram271_run0 := by decide +kernel

private theorem box27034_2_gram271_run : box27034_2_gram270_left.bind (run row27034Orientation.signs 2 0xb2606320) = box27034_2_gram271_run0 :=
  box27034_2_gram271_run0_eq

private def box27034_2_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram271_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram271_left : Option (Grid 12) := box27034_2_gram271_leftRows.map Grid.ofRows
private theorem box27034_2_gram271_left_eq : splitChild? row27034Orientation.signs box27034_2_gram271_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram271_left := by decide +kernel

private def box27034_2_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram271_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram271_right : Option (Grid 12) := box27034_2_gram271_rightRows.map Grid.ofRows
private theorem box27034_2_gram271_right_eq : splitChild? row27034Orientation.signs box27034_2_gram271_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram271_right := by decide +kernel

private theorem box27034_2_gram272_run : box27034_2_gram271_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram271_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram271_left

private def box27034_2_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram271_left 0 0 0 11 (37967376557969) false).map Grid.toRows)
private def box27034_2_gram272_left : Option (Grid 12) := box27034_2_gram272_leftRows.map Grid.ofRows
private theorem box27034_2_gram272_left_eq : splitChild? row27034Orientation.signs box27034_2_gram271_left 0 0 0 11 (37967376557969) false = box27034_2_gram272_left := by decide +kernel

private def box27034_2_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram271_left 0 0 0 11 (37967376557969) true).map Grid.toRows)
private def box27034_2_gram272_right : Option (Grid 12) := box27034_2_gram272_rightRows.map Grid.ofRows
private theorem box27034_2_gram272_right_eq : splitChild? row27034Orientation.signs box27034_2_gram271_left 0 0 0 11 (37967376557969) true = box27034_2_gram272_right := by decide +kernel

private def box27034_2_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram272_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_2_gram273_run0 : Option (Grid 12) := box27034_2_gram273_run0Rows.map Grid.ofRows
private theorem box27034_2_gram273_run0_eq : (box27034_2_gram272_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_2_gram273_run0 := by decide +kernel

private theorem box27034_2_gram273_run : box27034_2_gram272_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_2_gram273_run0 :=
  box27034_2_gram273_run0_eq

private def box27034_2_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram273_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram273_left : Option (Grid 12) := box27034_2_gram273_leftRows.map Grid.ofRows
private theorem box27034_2_gram273_left_eq : splitChild? row27034Orientation.signs box27034_2_gram273_run0 0 0 0 6 (133967693008527) false = box27034_2_gram273_left := by decide +kernel

private def box27034_2_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram273_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram273_right : Option (Grid 12) := box27034_2_gram273_rightRows.map Grid.ofRows
private theorem box27034_2_gram273_right_eq : splitChild? row27034Orientation.signs box27034_2_gram273_run0 0 0 0 6 (133967693008527) true = box27034_2_gram273_right := by decide +kernel

private def box27034_2_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram273_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_2_gram274_run0 : Option (Grid 12) := box27034_2_gram274_run0Rows.map Grid.ofRows
private theorem box27034_2_gram274_run0_eq : (box27034_2_gram273_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_2_gram274_run0 := by decide +kernel

private theorem box27034_2_gram274_run : box27034_2_gram273_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_2_gram274_run0 :=
  box27034_2_gram274_run0_eq

def box27034_2_gram274 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_2_gram274_checked : box27034_2_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram273_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram274_run (by decide +kernel)

private def box27034_2_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram273_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_2_gram275_run0 : Option (Grid 12) := box27034_2_gram275_run0Rows.map Grid.ofRows
private theorem box27034_2_gram275_run0_eq : (box27034_2_gram273_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_2_gram275_run0 := by decide +kernel

private theorem box27034_2_gram275_run : box27034_2_gram273_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_2_gram275_run0 :=
  box27034_2_gram275_run0_eq

def box27034_2_gram275 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_2_gram275_checked : box27034_2_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram273_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram275_run (by decide +kernel)

def box27034_2_gram273 : Tree 12 := .split 1 0xb410 0 6 (133967693008527) box27034_2_gram274 box27034_2_gram275
private theorem box27034_2_gram273_checked : box27034_2_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram272_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram273_run box27034_2_gram273_left_eq box27034_2_gram273_right_eq box27034_2_gram274_checked box27034_2_gram275_checked

private def box27034_2_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram272_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_2_gram276_run0 : Option (Grid 12) := box27034_2_gram276_run0Rows.map Grid.ofRows
private theorem box27034_2_gram276_run0_eq : (box27034_2_gram272_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410)) = box27034_2_gram276_run0 := by decide +kernel

private theorem box27034_2_gram276_run : box27034_2_gram272_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410) = box27034_2_gram276_run0 :=
  box27034_2_gram276_run0_eq

private def box27034_2_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram276_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram276_left : Option (Grid 12) := box27034_2_gram276_leftRows.map Grid.ofRows
private theorem box27034_2_gram276_left_eq : splitChild? row27034Orientation.signs box27034_2_gram276_run0 0 0 0 6 (133967693008527) false = box27034_2_gram276_left := by decide +kernel

private def box27034_2_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram276_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram276_right : Option (Grid 12) := box27034_2_gram276_rightRows.map Grid.ofRows
private theorem box27034_2_gram276_right_eq : splitChild? row27034Orientation.signs box27034_2_gram276_run0 0 0 0 6 (133967693008527) true = box27034_2_gram276_right := by decide +kernel

private def box27034_2_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram276_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_2_gram277_run0 : Option (Grid 12) := box27034_2_gram277_run0Rows.map Grid.ofRows
private theorem box27034_2_gram277_run0_eq : (box27034_2_gram276_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_2_gram277_run0 := by decide +kernel

private theorem box27034_2_gram277_run : box27034_2_gram276_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_2_gram277_run0 :=
  box27034_2_gram277_run0_eq

def box27034_2_gram277 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_2_gram277_checked : box27034_2_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram276_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram277_run (by decide +kernel)

private def box27034_2_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram276_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_2_gram278_run0 : Option (Grid 12) := box27034_2_gram278_run0Rows.map Grid.ofRows
private theorem box27034_2_gram278_run0_eq : (box27034_2_gram276_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_2_gram278_run0 := by decide +kernel

private theorem box27034_2_gram278_run : box27034_2_gram276_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_2_gram278_run0 :=
  box27034_2_gram278_run0_eq

def box27034_2_gram278 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_2_gram278_checked : box27034_2_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram276_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram278_run (by decide +kernel)

def box27034_2_gram276 : Tree 12 := .split 6 0x421021b0b260b430b130b410 0 6 (133967693008527) box27034_2_gram277 box27034_2_gram278
private theorem box27034_2_gram276_checked : box27034_2_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram272_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram276_run box27034_2_gram276_left_eq box27034_2_gram276_right_eq box27034_2_gram277_checked box27034_2_gram278_checked

def box27034_2_gram272 : Tree 12 := .split 0 0x0 0 11 (37967376557969) box27034_2_gram273 box27034_2_gram276
private theorem box27034_2_gram272_checked : box27034_2_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram271_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram272_run box27034_2_gram272_left_eq box27034_2_gram272_right_eq box27034_2_gram273_checked box27034_2_gram276_checked

private def box27034_2_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram271_right.bind (run row27034Orientation.signs 32 0x605465b36042534164b054b042b0b450b3506350506465b3504165b054b0b34050b1b4606340b140604242b0b460b463b310b160614061436340631061436310429661436340))).map Grid.toRows)
private def box27034_2_gram279_run0 : Option (Grid 12) := box27034_2_gram279_run0Rows.map Grid.ofRows
private theorem box27034_2_gram279_run0_eq : (box27034_2_gram271_right.bind (run row27034Orientation.signs 32 0x605465b36042534164b054b042b0b450b3506350506465b3504165b054b0b34050b1b4606340b140604242b0b460b463b310b160614061436340631061436310429661436340)) = box27034_2_gram279_run0 := by decide +kernel

private def box27034_2_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram279_run0.bind (run row27034Orientation.signs 3 0x605465b36042))).map Grid.toRows)
private def box27034_2_gram279_run32 : Option (Grid 12) := box27034_2_gram279_run32Rows.map Grid.ofRows
private theorem box27034_2_gram279_run32_eq : (box27034_2_gram279_run0.bind (run row27034Orientation.signs 3 0x605465b36042)) = box27034_2_gram279_run32 := by decide +kernel

private theorem box27034_2_gram279_run : box27034_2_gram271_right.bind (run row27034Orientation.signs 35 0x605465b36042534164b054b042b0b450b3506350506465b3504165b054b0b34050b1b4606340b140604242b0b460b463b310b160614061436340631061436310429661436340) = box27034_2_gram279_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0x605465b36042534164b054b042b0b450b3506350506465b3504165b054b0b34050b1b4606340b140604242b0b460b463b310b160614061436340631061436310429661436340 box27034_2_gram279_run0_eq (box27034_2_gram279_run32_eq)

def box27034_2_gram279 : Tree 12 := .close 35 0x605465b36042534164b054b042b0b450b3506350506465b3504165b054b0b34050b1b4606340b140604242b0b460b463b310b160614061436340631061436310429661436340
private theorem box27034_2_gram279_checked : box27034_2_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram271_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram279_run (by decide +kernel)

def box27034_2_gram271 : Tree 12 := .split 2 0xb2606320 4 6 (-63039195157743) box27034_2_gram272 box27034_2_gram279
private theorem box27034_2_gram271_checked : box27034_2_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram270_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram271_run box27034_2_gram271_left_eq box27034_2_gram271_right_eq box27034_2_gram272_checked box27034_2_gram279_checked

private def box27034_2_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram270_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_2_gram280_run0 : Option (Grid 12) := box27034_2_gram280_run0Rows.map Grid.ofRows
private theorem box27034_2_gram280_run0_eq : (box27034_2_gram270_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_2_gram280_run0 := by decide +kernel

private theorem box27034_2_gram280_run : box27034_2_gram270_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_2_gram280_run0 :=
  box27034_2_gram280_run0_eq

private def box27034_2_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram280_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram280_left : Option (Grid 12) := box27034_2_gram280_leftRows.map Grid.ofRows
private theorem box27034_2_gram280_left_eq : splitChild? row27034Orientation.signs box27034_2_gram280_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram280_left := by decide +kernel

private def box27034_2_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram280_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram280_right : Option (Grid 12) := box27034_2_gram280_rightRows.map Grid.ofRows
private theorem box27034_2_gram280_right_eq : splitChild? row27034Orientation.signs box27034_2_gram280_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram280_right := by decide +kernel

private def box27034_2_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram280_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_2_gram281_run0 : Option (Grid 12) := box27034_2_gram281_run0Rows.map Grid.ofRows
private theorem box27034_2_gram281_run0_eq : (box27034_2_gram280_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_2_gram281_run0 := by decide +kernel

private theorem box27034_2_gram281_run : box27034_2_gram280_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_2_gram281_run0 :=
  box27034_2_gram281_run0_eq

private def box27034_2_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram281_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram281_left : Option (Grid 12) := box27034_2_gram281_leftRows.map Grid.ofRows
private theorem box27034_2_gram281_left_eq : splitChild? row27034Orientation.signs box27034_2_gram281_run0 0 0 0 6 (181253358242383) false = box27034_2_gram281_left := by decide +kernel

private def box27034_2_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram281_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram281_right : Option (Grid 12) := box27034_2_gram281_rightRows.map Grid.ofRows
private theorem box27034_2_gram281_right_eq : splitChild? row27034Orientation.signs box27034_2_gram281_run0 0 0 0 6 (181253358242383) true = box27034_2_gram281_right := by decide +kernel

private def box27034_2_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram281_left.bind (run row27034Orientation.signs 8 0x62406420429692644260421021606140))).map Grid.toRows)
private def box27034_2_gram282_run0 : Option (Grid 12) := box27034_2_gram282_run0Rows.map Grid.ofRows
private theorem box27034_2_gram282_run0_eq : (box27034_2_gram281_left.bind (run row27034Orientation.signs 8 0x62406420429692644260421021606140)) = box27034_2_gram282_run0 := by decide +kernel

private theorem box27034_2_gram282_run : box27034_2_gram281_left.bind (run row27034Orientation.signs 8 0x62406420429692644260421021606140) = box27034_2_gram282_run0 :=
  box27034_2_gram282_run0_eq

def box27034_2_gram282 : Tree 12 := .close 8 0x62406420429692644260421021606140
private theorem box27034_2_gram282_checked : box27034_2_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram281_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram282_run (by decide +kernel)

private def box27034_2_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram281_right.bind (run row27034Orientation.signs 13 0x42969276764242b0b460b260b41060b2b062b26060b2b062b260))).map Grid.toRows)
private def box27034_2_gram283_run0 : Option (Grid 12) := box27034_2_gram283_run0Rows.map Grid.ofRows
private theorem box27034_2_gram283_run0_eq : (box27034_2_gram281_right.bind (run row27034Orientation.signs 13 0x42969276764242b0b460b260b41060b2b062b26060b2b062b260)) = box27034_2_gram283_run0 := by decide +kernel

private theorem box27034_2_gram283_run : box27034_2_gram281_right.bind (run row27034Orientation.signs 13 0x42969276764242b0b460b260b41060b2b062b26060b2b062b260) = box27034_2_gram283_run0 :=
  box27034_2_gram283_run0_eq

def box27034_2_gram283 : Tree 12 := .close 13 0x42969276764242b0b460b260b41060b2b062b26060b2b062b260
private theorem box27034_2_gram283_checked : box27034_2_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram281_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram283_run (by decide +kernel)

def box27034_2_gram281 : Tree 12 := .split 1 0x4296 0 6 (181253358242383) box27034_2_gram282 box27034_2_gram283
private theorem box27034_2_gram281_checked : box27034_2_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram280_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram281_run box27034_2_gram281_left_eq box27034_2_gram281_right_eq box27034_2_gram282_checked box27034_2_gram283_checked

private def box27034_2_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram280_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_2_gram284_run0 : Option (Grid 12) := box27034_2_gram284_run0Rows.map Grid.ofRows
private theorem box27034_2_gram284_run0_eq : (box27034_2_gram280_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_2_gram284_run0 := by decide +kernel

private theorem box27034_2_gram284_run : box27034_2_gram280_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_2_gram284_run0 :=
  box27034_2_gram284_run0_eq

private def box27034_2_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram284_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram284_left : Option (Grid 12) := box27034_2_gram284_leftRows.map Grid.ofRows
private theorem box27034_2_gram284_left_eq : splitChild? row27034Orientation.signs box27034_2_gram284_run0 0 0 0 6 (181253358242383) false = box27034_2_gram284_left := by decide +kernel

private def box27034_2_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram284_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram284_right : Option (Grid 12) := box27034_2_gram284_rightRows.map Grid.ofRows
private theorem box27034_2_gram284_right_eq : splitChild? row27034Orientation.signs box27034_2_gram284_run0 0 0 0 6 (181253358242383) true = box27034_2_gram284_right := by decide +kernel

private def box27034_2_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram284_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310))).map Grid.toRows)
private def box27034_2_gram285_run0 : Option (Grid 12) := box27034_2_gram285_run0Rows.map Grid.ofRows
private theorem box27034_2_gram285_run0_eq : (box27034_2_gram284_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310)) = box27034_2_gram285_run0 := by decide +kernel

private theorem box27034_2_gram285_run : box27034_2_gram284_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310) = box27034_2_gram285_run0 :=
  box27034_2_gram285_run0_eq

def box27034_2_gram285 : Tree 12 := .close 8 0x60424260421021606140614363406310
private theorem box27034_2_gram285_checked : box27034_2_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram284_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram285_run (by decide +kernel)

private def box27034_2_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram284_right.bind (run row27034Orientation.signs 9 0x60b26042b2604260421060b2b26021606120))).map Grid.toRows)
private def box27034_2_gram286_run0 : Option (Grid 12) := box27034_2_gram286_run0Rows.map Grid.ofRows
private theorem box27034_2_gram286_run0_eq : (box27034_2_gram284_right.bind (run row27034Orientation.signs 9 0x60b26042b2604260421060b2b26021606120)) = box27034_2_gram286_run0 := by decide +kernel

private theorem box27034_2_gram286_run : box27034_2_gram284_right.bind (run row27034Orientation.signs 9 0x60b26042b2604260421060b2b26021606120) = box27034_2_gram286_run0 :=
  box27034_2_gram286_run0_eq

def box27034_2_gram286 : Tree 12 := .close 9 0x60b26042b2604260421060b2b26021606120
private theorem box27034_2_gram286_checked : box27034_2_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram284_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram286_run (by decide +kernel)

def box27034_2_gram284 : Tree 12 := .split 1 0x4296 0 6 (181253358242383) box27034_2_gram285 box27034_2_gram286
private theorem box27034_2_gram284_checked : box27034_2_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram280_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram284_run box27034_2_gram284_left_eq box27034_2_gram284_right_eq box27034_2_gram285_checked box27034_2_gram286_checked

def box27034_2_gram280 : Tree 12 := .split 1 0x6120 4 6 (-63039195157743) box27034_2_gram281 box27034_2_gram284
private theorem box27034_2_gram280_checked : box27034_2_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram270_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram280_run box27034_2_gram280_left_eq box27034_2_gram280_right_eq box27034_2_gram281_checked box27034_2_gram284_checked

def box27034_2_gram270 : Tree 12 := .split 1 0xb430 0 6 (157610525625455) box27034_2_gram271 box27034_2_gram280
private theorem box27034_2_gram270_checked : box27034_2_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram269_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram270_run box27034_2_gram270_left_eq box27034_2_gram270_right_eq box27034_2_gram271_checked box27034_2_gram280_checked

private def box27034_2_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram269_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_2_gram287_run0 : Option (Grid 12) := box27034_2_gram287_run0Rows.map Grid.ofRows
private theorem box27034_2_gram287_run0_eq : (box27034_2_gram269_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_2_gram287_run0 := by decide +kernel

private theorem box27034_2_gram287_run : box27034_2_gram269_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_2_gram287_run0 :=
  box27034_2_gram287_run0_eq

private def box27034_2_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram287_run0 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27034_2_gram287_left : Option (Grid 12) := box27034_2_gram287_leftRows.map Grid.ofRows
private theorem box27034_2_gram287_left_eq : splitChild? row27034Orientation.signs box27034_2_gram287_run0 0 0 0 6 (157610525625455) false = box27034_2_gram287_left := by decide +kernel

private def box27034_2_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram287_run0 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27034_2_gram287_right : Option (Grid 12) := box27034_2_gram287_rightRows.map Grid.ofRows
private theorem box27034_2_gram287_right_eq : splitChild? row27034Orientation.signs box27034_2_gram287_run0 0 0 0 6 (157610525625455) true = box27034_2_gram287_right := by decide +kernel

private def box27034_2_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram287_left.bind (run row27034Orientation.signs 5 0x6320321021b0b2606140))).map Grid.toRows)
private def box27034_2_gram288_run0 : Option (Grid 12) := box27034_2_gram288_run0Rows.map Grid.ofRows
private theorem box27034_2_gram288_run0_eq : (box27034_2_gram287_left.bind (run row27034Orientation.signs 5 0x6320321021b0b2606140)) = box27034_2_gram288_run0 := by decide +kernel

private theorem box27034_2_gram288_run : box27034_2_gram287_left.bind (run row27034Orientation.signs 5 0x6320321021b0b2606140) = box27034_2_gram288_run0 :=
  box27034_2_gram288_run0_eq

private def box27034_2_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram288_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram288_left : Option (Grid 12) := box27034_2_gram288_leftRows.map Grid.ofRows
private theorem box27034_2_gram288_left_eq : splitChild? row27034Orientation.signs box27034_2_gram288_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram288_left := by decide +kernel

private def box27034_2_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram288_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram288_right : Option (Grid 12) := box27034_2_gram288_rightRows.map Grid.ofRows
private theorem box27034_2_gram288_right_eq : splitChild? row27034Orientation.signs box27034_2_gram288_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram288_right := by decide +kernel

private theorem box27034_2_gram289_run : box27034_2_gram288_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram288_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram288_left

private def box27034_2_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram288_left 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram289_left : Option (Grid 12) := box27034_2_gram289_leftRows.map Grid.ofRows
private theorem box27034_2_gram289_left_eq : splitChild? row27034Orientation.signs box27034_2_gram288_left 0 0 0 11 (85661323501209) false = box27034_2_gram289_left := by decide +kernel

private def box27034_2_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram288_left 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram289_right : Option (Grid 12) := box27034_2_gram289_rightRows.map Grid.ofRows
private theorem box27034_2_gram289_right_eq : splitChild? row27034Orientation.signs box27034_2_gram288_left 0 0 0 11 (85661323501209) true = box27034_2_gram289_right := by decide +kernel

private def box27034_2_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram289_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130))).map Grid.toRows)
private def box27034_2_gram290_run0 : Option (Grid 12) := box27034_2_gram290_run0Rows.map Grid.ofRows
private theorem box27034_2_gram290_run0_eq : (box27034_2_gram289_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130)) = box27034_2_gram290_run0 := by decide +kernel

private theorem box27034_2_gram290_run : box27034_2_gram289_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130) = box27034_2_gram290_run0 :=
  box27034_2_gram290_run0_eq

private def box27034_2_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram290_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram290_left : Option (Grid 12) := box27034_2_gram290_leftRows.map Grid.ofRows
private theorem box27034_2_gram290_left_eq : splitChild? row27034Orientation.signs box27034_2_gram290_run0 0 0 0 6 (133967693008527) false = box27034_2_gram290_left := by decide +kernel

private def box27034_2_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram290_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram290_right : Option (Grid 12) := box27034_2_gram290_rightRows.map Grid.ofRows
private theorem box27034_2_gram290_right_eq : splitChild? row27034Orientation.signs box27034_2_gram290_run0 0 0 0 6 (133967693008527) true = box27034_2_gram290_right := by decide +kernel

private def box27034_2_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram290_left.bind (run row27034Orientation.signs 13 0x429692b3b963b34142b0b460b16061409364b463614363406310))).map Grid.toRows)
private def box27034_2_gram291_run0 : Option (Grid 12) := box27034_2_gram291_run0Rows.map Grid.ofRows
private theorem box27034_2_gram291_run0_eq : (box27034_2_gram290_left.bind (run row27034Orientation.signs 13 0x429692b3b963b34142b0b460b16061409364b463614363406310)) = box27034_2_gram291_run0 := by decide +kernel

private theorem box27034_2_gram291_run : box27034_2_gram290_left.bind (run row27034Orientation.signs 13 0x429692b3b963b34142b0b460b16061409364b463614363406310) = box27034_2_gram291_run0 :=
  box27034_2_gram291_run0_eq

def box27034_2_gram291 : Tree 12 := .close 13 0x429692b3b963b34142b0b460b16061409364b463614363406310
private theorem box27034_2_gram291_checked : box27034_2_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram290_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram291_run (by decide +kernel)

private def box27034_2_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram290_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_2_gram292_run0 : Option (Grid 12) := box27034_2_gram292_run0Rows.map Grid.ofRows
private theorem box27034_2_gram292_run0_eq : (box27034_2_gram290_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_2_gram292_run0 := by decide +kernel

private theorem box27034_2_gram292_run : box27034_2_gram290_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_2_gram292_run0 :=
  box27034_2_gram292_run0_eq

def box27034_2_gram292 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_2_gram292_checked : box27034_2_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram290_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram292_run (by decide +kernel)

def box27034_2_gram290 : Tree 12 := .split 4 0x421021b0b260b130 0 6 (133967693008527) box27034_2_gram291 box27034_2_gram292
private theorem box27034_2_gram290_checked : box27034_2_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram289_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram290_run box27034_2_gram290_left_eq box27034_2_gram290_right_eq box27034_2_gram291_checked box27034_2_gram292_checked

private def box27034_2_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram289_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b130))).map Grid.toRows)
private def box27034_2_gram293_run0 : Option (Grid 12) := box27034_2_gram293_run0Rows.map Grid.ofRows
private theorem box27034_2_gram293_run0_eq : (box27034_2_gram289_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b130)) = box27034_2_gram293_run0 := by decide +kernel

private theorem box27034_2_gram293_run : box27034_2_gram289_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b130) = box27034_2_gram293_run0 :=
  box27034_2_gram293_run0_eq

private def box27034_2_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram293_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram293_left : Option (Grid 12) := box27034_2_gram293_leftRows.map Grid.ofRows
private theorem box27034_2_gram293_left_eq : splitChild? row27034Orientation.signs box27034_2_gram293_run0 0 0 0 6 (133967693008527) false = box27034_2_gram293_left := by decide +kernel

private def box27034_2_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram293_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram293_right : Option (Grid 12) := box27034_2_gram293_rightRows.map Grid.ofRows
private theorem box27034_2_gram293_right_eq : splitChild? row27034Orientation.signs box27034_2_gram293_run0 0 0 0 6 (133967693008527) true = box27034_2_gram293_right := by decide +kernel

private def box27034_2_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram293_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_2_gram294_run0 : Option (Grid 12) := box27034_2_gram294_run0Rows.map Grid.ofRows
private theorem box27034_2_gram294_run0_eq : (box27034_2_gram293_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_2_gram294_run0 := by decide +kernel

private theorem box27034_2_gram294_run : box27034_2_gram293_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_2_gram294_run0 :=
  box27034_2_gram294_run0_eq

def box27034_2_gram294 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_2_gram294_checked : box27034_2_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram293_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram294_run (by decide +kernel)

private def box27034_2_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram293_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_2_gram295_run0 : Option (Grid 12) := box27034_2_gram295_run0Rows.map Grid.ofRows
private theorem box27034_2_gram295_run0_eq : (box27034_2_gram293_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_2_gram295_run0 := by decide +kernel

private theorem box27034_2_gram295_run : box27034_2_gram293_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_2_gram295_run0 :=
  box27034_2_gram295_run0_eq

def box27034_2_gram295 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_2_gram295_checked : box27034_2_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram293_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram295_run (by decide +kernel)

def box27034_2_gram293 : Tree 12 := .split 6 0x4231421021b0b260b430b130 0 6 (133967693008527) box27034_2_gram294 box27034_2_gram295
private theorem box27034_2_gram293_checked : box27034_2_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram289_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram293_run box27034_2_gram293_left_eq box27034_2_gram293_right_eq box27034_2_gram294_checked box27034_2_gram295_checked

def box27034_2_gram289 : Tree 12 := .split 0 0x0 0 11 (85661323501209) box27034_2_gram290 box27034_2_gram293
private theorem box27034_2_gram289_checked : box27034_2_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram288_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram289_run box27034_2_gram289_left_eq box27034_2_gram289_right_eq box27034_2_gram290_checked box27034_2_gram293_checked

private def box27034_2_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram288_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340))).map Grid.toRows)
private def box27034_2_gram296_run0 : Option (Grid 12) := box27034_2_gram296_run0Rows.map Grid.ofRows
private theorem box27034_2_gram296_run0_eq : (box27034_2_gram288_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340)) = box27034_2_gram296_run0 := by decide +kernel

private theorem box27034_2_gram296_run : box27034_2_gram288_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340) = box27034_2_gram296_run0 :=
  box27034_2_gram296_run0_eq

def box27034_2_gram296 : Tree 12 := .close 9 0x64b0b460b430b064b4636340631061436340
private theorem box27034_2_gram296_checked : box27034_2_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram288_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram296_run (by decide +kernel)

def box27034_2_gram288 : Tree 12 := .split 5 0x6320321021b0b2606140 4 6 (-63039195157743) box27034_2_gram289 box27034_2_gram296
private theorem box27034_2_gram288_checked : box27034_2_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram287_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram288_run box27034_2_gram288_left_eq box27034_2_gram288_right_eq box27034_2_gram289_checked box27034_2_gram296_checked

private def box27034_2_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram287_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_2_gram297_run0 : Option (Grid 12) := box27034_2_gram297_run0Rows.map Grid.ofRows
private theorem box27034_2_gram297_run0_eq : (box27034_2_gram287_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_2_gram297_run0 := by decide +kernel

private theorem box27034_2_gram297_run : box27034_2_gram287_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_2_gram297_run0 :=
  box27034_2_gram297_run0_eq

private def box27034_2_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram297_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram297_left : Option (Grid 12) := box27034_2_gram297_leftRows.map Grid.ofRows
private theorem box27034_2_gram297_left_eq : splitChild? row27034Orientation.signs box27034_2_gram297_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram297_left := by decide +kernel

private def box27034_2_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram297_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram297_right : Option (Grid 12) := box27034_2_gram297_rightRows.map Grid.ofRows
private theorem box27034_2_gram297_right_eq : splitChild? row27034Orientation.signs box27034_2_gram297_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram297_right := by decide +kernel

private def box27034_2_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram297_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_2_gram298_run0 : Option (Grid 12) := box27034_2_gram298_run0Rows.map Grid.ofRows
private theorem box27034_2_gram298_run0_eq : (box27034_2_gram297_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_2_gram298_run0 := by decide +kernel

private theorem box27034_2_gram298_run : box27034_2_gram297_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_2_gram298_run0 :=
  box27034_2_gram298_run0_eq

private def box27034_2_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram298_run0 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram298_left : Option (Grid 12) := box27034_2_gram298_leftRows.map Grid.ofRows
private theorem box27034_2_gram298_left_eq : splitChild? row27034Orientation.signs box27034_2_gram298_run0 0 0 0 11 (85661323501209) false = box27034_2_gram298_left := by decide +kernel

private def box27034_2_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram298_run0 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram298_right : Option (Grid 12) := box27034_2_gram298_rightRows.map Grid.ofRows
private theorem box27034_2_gram298_right_eq : splitChild? row27034Orientation.signs box27034_2_gram298_run0 0 0 0 11 (85661323501209) true = box27034_2_gram298_right := by decide +kernel

private def box27034_2_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram298_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410))).map Grid.toRows)
private def box27034_2_gram299_run0 : Option (Grid 12) := box27034_2_gram299_run0Rows.map Grid.ofRows
private theorem box27034_2_gram299_run0_eq : (box27034_2_gram298_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410)) = box27034_2_gram299_run0 := by decide +kernel

private theorem box27034_2_gram299_run : box27034_2_gram298_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410) = box27034_2_gram299_run0 :=
  box27034_2_gram299_run0_eq

private def box27034_2_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram299_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram299_left : Option (Grid 12) := box27034_2_gram299_leftRows.map Grid.ofRows
private theorem box27034_2_gram299_left_eq : splitChild? row27034Orientation.signs box27034_2_gram299_run0 0 0 0 6 (181253358242383) false = box27034_2_gram299_left := by decide +kernel

private def box27034_2_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram299_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram299_right : Option (Grid 12) := box27034_2_gram299_rightRows.map Grid.ofRows
private theorem box27034_2_gram299_right_eq : splitChild? row27034Orientation.signs box27034_2_gram299_run0 0 0 0 6 (181253358242383) true = box27034_2_gram299_right := by decide +kernel

private def box27034_2_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram299_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b410b310631032109364b260b1602160634061406310))).map Grid.toRows)
private def box27034_2_gram300_run0 : Option (Grid 12) := box27034_2_gram300_run0Rows.map Grid.ofRows
private theorem box27034_2_gram300_run0_eq : (box27034_2_gram299_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b410b310631032109364b260b1602160634061406310)) = box27034_2_gram300_run0 := by decide +kernel

private theorem box27034_2_gram300_run : box27034_2_gram299_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b410b310631032109364b260b1602160634061406310) = box27034_2_gram300_run0 :=
  box27034_2_gram300_run0_eq

def box27034_2_gram300 : Tree 12 := .close 15 0x429692b3b96342b0b410b310631032109364b260b1602160634061406310
private theorem box27034_2_gram300_checked : box27034_2_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram299_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram300_run (by decide +kernel)

private def box27034_2_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram299_right.bind (run row27034Orientation.signs 17 0x6240429692b3b9634260b3103210936421606340631060b242b0b260b16061406120))).map Grid.toRows)
private def box27034_2_gram301_run0 : Option (Grid 12) := box27034_2_gram301_run0Rows.map Grid.ofRows
private theorem box27034_2_gram301_run0_eq : (box27034_2_gram299_right.bind (run row27034Orientation.signs 17 0x6240429692b3b9634260b3103210936421606340631060b242b0b260b16061406120)) = box27034_2_gram301_run0 := by decide +kernel

private theorem box27034_2_gram301_run : box27034_2_gram299_right.bind (run row27034Orientation.signs 17 0x6240429692b3b9634260b3103210936421606340631060b242b0b260b16061406120) = box27034_2_gram301_run0 :=
  box27034_2_gram301_run0_eq

def box27034_2_gram301 : Tree 12 := .close 17 0x6240429692b3b9634260b3103210936421606340631060b242b0b260b16061406120
private theorem box27034_2_gram301_checked : box27034_2_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram299_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram301_run (by decide +kernel)

def box27034_2_gram299 : Tree 12 := .split 4 0x421021b0b260b410 0 6 (181253358242383) box27034_2_gram300 box27034_2_gram301
private theorem box27034_2_gram299_checked : box27034_2_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram298_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram299_run box27034_2_gram299_left_eq box27034_2_gram299_right_eq box27034_2_gram300_checked box27034_2_gram301_checked

private def box27034_2_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram298_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260))).map Grid.toRows)
private def box27034_2_gram302_run0 : Option (Grid 12) := box27034_2_gram302_run0Rows.map Grid.ofRows
private theorem box27034_2_gram302_run0_eq : (box27034_2_gram298_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260)) = box27034_2_gram302_run0 := by decide +kernel

private theorem box27034_2_gram302_run : box27034_2_gram298_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260) = box27034_2_gram302_run0 :=
  box27034_2_gram302_run0_eq

private def box27034_2_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram302_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram302_left : Option (Grid 12) := box27034_2_gram302_leftRows.map Grid.ofRows
private theorem box27034_2_gram302_left_eq : splitChild? row27034Orientation.signs box27034_2_gram302_run0 0 0 0 6 (181253358242383) false = box27034_2_gram302_left := by decide +kernel

private def box27034_2_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram302_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram302_right : Option (Grid 12) := box27034_2_gram302_rightRows.map Grid.ofRows
private theorem box27034_2_gram302_right_eq : splitChild? row27034Orientation.signs box27034_2_gram302_run0 0 0 0 6 (181253358242383) true = box27034_2_gram302_right := by decide +kernel

private def box27034_2_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram302_left.bind (run row27034Orientation.signs 5 0x62406420429692644260))).map Grid.toRows)
private def box27034_2_gram303_run0 : Option (Grid 12) := box27034_2_gram303_run0Rows.map Grid.ofRows
private theorem box27034_2_gram303_run0_eq : (box27034_2_gram302_left.bind (run row27034Orientation.signs 5 0x62406420429692644260)) = box27034_2_gram303_run0 := by decide +kernel

private theorem box27034_2_gram303_run : box27034_2_gram302_left.bind (run row27034Orientation.signs 5 0x62406420429692644260) = box27034_2_gram303_run0 :=
  box27034_2_gram303_run0_eq

def box27034_2_gram303 : Tree 12 := .close 5 0x62406420429692644260
private theorem box27034_2_gram303_checked : box27034_2_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram302_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram303_run (by decide +kernel)

private def box27034_2_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram302_right.bind (run row27034Orientation.signs 13 0x6420429692b3b96393646340b310631032104260b16061406120))).map Grid.toRows)
private def box27034_2_gram304_run0 : Option (Grid 12) := box27034_2_gram304_run0Rows.map Grid.ofRows
private theorem box27034_2_gram304_run0_eq : (box27034_2_gram302_right.bind (run row27034Orientation.signs 13 0x6420429692b3b96393646340b310631032104260b16061406120)) = box27034_2_gram304_run0 := by decide +kernel

private theorem box27034_2_gram304_run : box27034_2_gram302_right.bind (run row27034Orientation.signs 13 0x6420429692b3b96393646340b310631032104260b16061406120) = box27034_2_gram304_run0 :=
  box27034_2_gram304_run0_eq

def box27034_2_gram304 : Tree 12 := .close 13 0x6420429692b3b96393646340b310631032104260b16061406120
private theorem box27034_2_gram304_checked : box27034_2_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram302_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram304_run (by decide +kernel)

def box27034_2_gram302 : Tree 12 := .split 4 0x4231421021b0b260 0 6 (181253358242383) box27034_2_gram303 box27034_2_gram304
private theorem box27034_2_gram302_checked : box27034_2_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram298_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram302_run box27034_2_gram302_left_eq box27034_2_gram302_right_eq box27034_2_gram303_checked box27034_2_gram304_checked

def box27034_2_gram298 : Tree 12 := .split 1 0x4296 0 11 (85661323501209) box27034_2_gram299 box27034_2_gram302
private theorem box27034_2_gram298_checked : box27034_2_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram297_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram298_run box27034_2_gram298_left_eq box27034_2_gram298_right_eq box27034_2_gram299_checked box27034_2_gram302_checked

private def box27034_2_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram297_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_2_gram305_run0 : Option (Grid 12) := box27034_2_gram305_run0Rows.map Grid.ofRows
private theorem box27034_2_gram305_run0_eq : (box27034_2_gram297_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_2_gram305_run0 := by decide +kernel

private theorem box27034_2_gram305_run : box27034_2_gram297_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_2_gram305_run0 :=
  box27034_2_gram305_run0_eq

private def box27034_2_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram305_run0 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram305_left : Option (Grid 12) := box27034_2_gram305_leftRows.map Grid.ofRows
private theorem box27034_2_gram305_left_eq : splitChild? row27034Orientation.signs box27034_2_gram305_run0 0 0 0 11 (85661323501209) false = box27034_2_gram305_left := by decide +kernel

private def box27034_2_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram305_run0 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram305_right : Option (Grid 12) := box27034_2_gram305_rightRows.map Grid.ofRows
private theorem box27034_2_gram305_right_eq : splitChild? row27034Orientation.signs box27034_2_gram305_run0 0 0 0 11 (85661323501209) true = box27034_2_gram305_right := by decide +kernel

private def box27034_2_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram305_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410))).map Grid.toRows)
private def box27034_2_gram306_run0 : Option (Grid 12) := box27034_2_gram306_run0Rows.map Grid.ofRows
private theorem box27034_2_gram306_run0_eq : (box27034_2_gram305_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410)) = box27034_2_gram306_run0 := by decide +kernel

private theorem box27034_2_gram306_run : box27034_2_gram305_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410) = box27034_2_gram306_run0 :=
  box27034_2_gram306_run0_eq

private def box27034_2_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram306_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram306_left : Option (Grid 12) := box27034_2_gram306_leftRows.map Grid.ofRows
private theorem box27034_2_gram306_left_eq : splitChild? row27034Orientation.signs box27034_2_gram306_run0 0 0 0 6 (181253358242383) false = box27034_2_gram306_left := by decide +kernel

private def box27034_2_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram306_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram306_right : Option (Grid 12) := box27034_2_gram306_rightRows.map Grid.ofRows
private theorem box27034_2_gram306_right_eq : splitChild? row27034Orientation.signs box27034_2_gram306_run0 0 0 0 6 (181253358242383) true = box27034_2_gram306_right := by decide +kernel

private def box27034_2_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram306_left.bind (run row27034Orientation.signs 4 0x6420604242b0b260))).map Grid.toRows)
private def box27034_2_gram307_run0 : Option (Grid 12) := box27034_2_gram307_run0Rows.map Grid.ofRows
private theorem box27034_2_gram307_run0_eq : (box27034_2_gram306_left.bind (run row27034Orientation.signs 4 0x6420604242b0b260)) = box27034_2_gram307_run0 := by decide +kernel

private theorem box27034_2_gram307_run : box27034_2_gram306_left.bind (run row27034Orientation.signs 4 0x6420604242b0b260) = box27034_2_gram307_run0 :=
  box27034_2_gram307_run0_eq

def box27034_2_gram307 : Tree 12 := .close 4 0x6420604242b0b260
private theorem box27034_2_gram307_checked : box27034_2_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram306_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram307_run (by decide +kernel)

private def box27034_2_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram306_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260))).map Grid.toRows)
private def box27034_2_gram308_run0 : Option (Grid 12) := box27034_2_gram308_run0Rows.map Grid.ofRows
private theorem box27034_2_gram308_run0_eq : (box27034_2_gram306_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260)) = box27034_2_gram308_run0 := by decide +kernel

private theorem box27034_2_gram308_run : box27034_2_gram306_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260) = box27034_2_gram308_run0 :=
  box27034_2_gram308_run0_eq

def box27034_2_gram308 : Tree 12 := .close 6 0x429692644260642042b0b260
private theorem box27034_2_gram308_checked : box27034_2_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram306_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram308_run (by decide +kernel)

def box27034_2_gram306 : Tree 12 := .split 4 0x421021b0b260b410 0 6 (181253358242383) box27034_2_gram307 box27034_2_gram308
private theorem box27034_2_gram306_checked : box27034_2_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram305_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram306_run box27034_2_gram306_left_eq box27034_2_gram306_right_eq box27034_2_gram307_checked box27034_2_gram308_checked

private def box27034_2_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram305_right.bind (run row27034Orientation.signs 10 0x4296926442606420604242604231421021b0b260))).map Grid.toRows)
private def box27034_2_gram309_run0 : Option (Grid 12) := box27034_2_gram309_run0Rows.map Grid.ofRows
private theorem box27034_2_gram309_run0_eq : (box27034_2_gram305_right.bind (run row27034Orientation.signs 10 0x4296926442606420604242604231421021b0b260)) = box27034_2_gram309_run0 := by decide +kernel

private theorem box27034_2_gram309_run : box27034_2_gram305_right.bind (run row27034Orientation.signs 10 0x4296926442606420604242604231421021b0b260) = box27034_2_gram309_run0 :=
  box27034_2_gram309_run0_eq

def box27034_2_gram309 : Tree 12 := .close 10 0x4296926442606420604242604231421021b0b260
private theorem box27034_2_gram309_checked : box27034_2_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram305_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram309_run (by decide +kernel)

def box27034_2_gram305 : Tree 12 := .split 1 0x4296 0 11 (85661323501209) box27034_2_gram306 box27034_2_gram309
private theorem box27034_2_gram305_checked : box27034_2_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram297_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram305_run box27034_2_gram305_left_eq box27034_2_gram305_right_eq box27034_2_gram306_checked box27034_2_gram309_checked

def box27034_2_gram297 : Tree 12 := .split 1 0x6120 4 6 (-63039195157743) box27034_2_gram298 box27034_2_gram305
private theorem box27034_2_gram297_checked : box27034_2_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram287_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram297_run box27034_2_gram297_left_eq box27034_2_gram297_right_eq box27034_2_gram298_checked box27034_2_gram305_checked

def box27034_2_gram287 : Tree 12 := .split 2 0xb430b310 0 6 (157610525625455) box27034_2_gram288 box27034_2_gram297
private theorem box27034_2_gram287_checked : box27034_2_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram269_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram287_run box27034_2_gram287_left_eq box27034_2_gram287_right_eq box27034_2_gram288_checked box27034_2_gram297_checked

def box27034_2_gram269 : Tree 12 := .split 0 0x0 0 11 (61814350029589) box27034_2_gram270 box27034_2_gram287
theorem box27034_2_gram269_checked : box27034_2_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram185_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram269_run box27034_2_gram269_left_eq box27034_2_gram269_right_eq box27034_2_gram270_checked box27034_2_gram287_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
