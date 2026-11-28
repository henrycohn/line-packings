module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

/-! # Gram checks for row 27654 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_14_gram37_run : box27654_14_gram36_left.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram36_left :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram36_left

private def box27654_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram36_left 0 0 0 7 (110220574780902) false).map Grid.toRows)
private def box27654_14_gram37_left : Option (Grid 12) := box27654_14_gram37_leftRows.map Grid.ofRows
private theorem box27654_14_gram37_left_eq : splitChild? row27654Orientation.signs box27654_14_gram36_left 0 0 0 7 (110220574780902) false = box27654_14_gram37_left := by decide +kernel

private def box27654_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram36_left 0 0 0 7 (110220574780902) true).map Grid.toRows)
private def box27654_14_gram37_right : Option (Grid 12) := box27654_14_gram37_rightRows.map Grid.ofRows
private theorem box27654_14_gram37_right_eq : splitChild? row27654Orientation.signs box27654_14_gram36_left 0 0 0 7 (110220574780902) true = box27654_14_gram37_right := by decide +kernel

private def box27654_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram37_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_14_gram38_run0 : Option (Grid 12) := box27654_14_gram38_run0Rows.map Grid.ofRows
private theorem box27654_14_gram38_run0_eq : (box27654_14_gram37_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_14_gram38_run0 := by decide +kernel

private theorem box27654_14_gram38_run : box27654_14_gram37_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_14_gram38_run0 :=
  box27654_14_gram38_run0_eq

private def box27654_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram38_run0 0 0 1 7 (-87979638910069) false).map Grid.toRows)
private def box27654_14_gram38_left : Option (Grid 12) := box27654_14_gram38_leftRows.map Grid.ofRows
private theorem box27654_14_gram38_left_eq : splitChild? row27654Orientation.signs box27654_14_gram38_run0 0 0 1 7 (-87979638910069) false = box27654_14_gram38_left := by decide +kernel

private def box27654_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram38_run0 0 0 1 7 (-87979638910069) true).map Grid.toRows)
private def box27654_14_gram38_right : Option (Grid 12) := box27654_14_gram38_rightRows.map Grid.ofRows
private theorem box27654_14_gram38_right_eq : splitChild? row27654Orientation.signs box27654_14_gram38_run0 0 0 1 7 (-87979638910069) true = box27654_14_gram38_right := by decide +kernel

private def box27654_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram38_left.bind (run row27654Orientation.signs 15 0xb175b540954092539053b0727341534143509540b2875471507187212170))).map Grid.toRows)
private def box27654_14_gram39_run0 : Option (Grid 12) := box27654_14_gram39_run0Rows.map Grid.ofRows
private theorem box27654_14_gram39_run0_eq : (box27654_14_gram38_left.bind (run row27654Orientation.signs 15 0xb175b540954092539053b0727341534143509540b2875471507187212170)) = box27654_14_gram39_run0 := by decide +kernel

private theorem box27654_14_gram39_run : box27654_14_gram38_left.bind (run row27654Orientation.signs 15 0xb175b540954092539053b0727341534143509540b2875471507187212170) = box27654_14_gram39_run0 :=
  box27654_14_gram39_run0_eq

private def box27654_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram39_run0 0 0 0 7 (105288200623930) false).map Grid.toRows)
private def box27654_14_gram39_left : Option (Grid 12) := box27654_14_gram39_leftRows.map Grid.ofRows
private theorem box27654_14_gram39_left_eq : splitChild? row27654Orientation.signs box27654_14_gram39_run0 0 0 0 7 (105288200623930) false = box27654_14_gram39_left := by decide +kernel

private def box27654_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram39_run0 0 0 0 7 (105288200623930) true).map Grid.toRows)
private def box27654_14_gram39_right : Option (Grid 12) := box27654_14_gram39_rightRows.map Grid.ofRows
private theorem box27654_14_gram39_right_eq : splitChild? row27654Orientation.signs box27654_14_gram39_run0 0 0 0 7 (105288200623930) true = box27654_14_gram39_right := by decide +kernel

private def box27654_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram39_left.bind (run row27654Orientation.signs 10 0xb54042b78493b072807298528532437132707310))).map Grid.toRows)
private def box27654_14_gram40_run0 : Option (Grid 12) := box27654_14_gram40_run0Rows.map Grid.ofRows
private theorem box27654_14_gram40_run0_eq : (box27654_14_gram39_left.bind (run row27654Orientation.signs 10 0xb54042b78493b072807298528532437132707310)) = box27654_14_gram40_run0 := by decide +kernel

private theorem box27654_14_gram40_run : box27654_14_gram39_left.bind (run row27654Orientation.signs 10 0xb54042b78493b072807298528532437132707310) = box27654_14_gram40_run0 :=
  box27654_14_gram40_run0_eq

private def box27654_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram40_run0 0 0 1 7 (-92208301528023) false).map Grid.toRows)
private def box27654_14_gram40_left : Option (Grid 12) := box27654_14_gram40_leftRows.map Grid.ofRows
private theorem box27654_14_gram40_left_eq : splitChild? row27654Orientation.signs box27654_14_gram40_run0 0 0 1 7 (-92208301528023) false = box27654_14_gram40_left := by decide +kernel

private def box27654_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram40_run0 0 0 1 7 (-92208301528023) true).map Grid.toRows)
private def box27654_14_gram40_right : Option (Grid 12) := box27654_14_gram40_rightRows.map Grid.ofRows
private theorem box27654_14_gram40_right_eq : splitChild? row27654Orientation.signs box27654_14_gram40_run0 0 0 1 7 (-92208301528023) true = box27654_14_gram40_right := by decide +kernel

private def box27654_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram40_left.bind (run row27654Orientation.signs 32 0x74a5a795a475a7b497a4a754a751a451a490a170a095a0b4b084975390538471b071a45153414031849098409540a475b1759053a152843254714371507173418721327021707310))).map Grid.toRows)
private def box27654_14_gram41_run0 : Option (Grid 12) := box27654_14_gram41_run0Rows.map Grid.ofRows
private theorem box27654_14_gram41_run0_eq : (box27654_14_gram40_left.bind (run row27654Orientation.signs 32 0x74a5a795a475a7b497a4a754a751a451a490a170a095a0b4b084975390538471b071a45153414031849098409540a475b1759053a152843254714371507173418721327021707310)) = box27654_14_gram41_run0 := by decide +kernel

private def box27654_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram41_run0.bind (run row27654Orientation.signs 4 0x74a5a795a475a7b4))).map Grid.toRows)
private def box27654_14_gram41_run32 : Option (Grid 12) := box27654_14_gram41_run32Rows.map Grid.ofRows
private theorem box27654_14_gram41_run32_eq : (box27654_14_gram41_run0.bind (run row27654Orientation.signs 4 0x74a5a795a475a7b4)) = box27654_14_gram41_run32 := by decide +kernel

private theorem box27654_14_gram41_run : box27654_14_gram40_left.bind (run row27654Orientation.signs 36 0x74a5a795a475a7b497a4a754a751a451a490a170a095a0b4b084975390538471b071a45153414031849098409540a475b1759053a152843254714371507173418721327021707310) = box27654_14_gram41_run32 :=
  run_from_eq row27654Orientation.signs 32 4 0x74a5a795a475a7b497a4a754a751a451a490a170a095a0b4b084975390538471b071a45153414031849098409540a475b1759053a152843254714371507173418721327021707310 box27654_14_gram41_run0_eq (box27654_14_gram41_run32_eq)

def box27654_14_gram41 : Tree 12 := .close 36 0x74a5a795a475a7b497a4a754a751a451a490a170a095a0b4b084975390538471b071a45153414031849098409540a475b1759053a152843254714371507173418721327021707310
private theorem box27654_14_gram41_checked : box27654_14_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram41_run (by decide +kernel)

private def box27654_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram40_right.bind (run row27654Orientation.signs 32 0xb980b940b0a940a9a095a475a7b4a0b480b4b0a4b084b983a7539053a45184b095a0a4908490a350a15098409540b310a31050a9a1b750b7a095b375b175a0b4b0a4b0849053b071a751a45184b08490a150b5409540b0a5a095b175905398525341b5409540905384325471b0715071))).map Grid.toRows)
private def box27654_14_gram42_run0 : Option (Grid 12) := box27654_14_gram42_run0Rows.map Grid.ofRows
private theorem box27654_14_gram42_run0_eq : (box27654_14_gram40_right.bind (run row27654Orientation.signs 32 0xb980b940b0a940a9a095a475a7b4a0b480b4b0a4b084b983a7539053a45184b095a0a4908490a350a15098409540b310a31050a9a1b750b7a095b375b175a0b4b0a4b0849053b071a751a45184b08490a150b5409540b0a5a095b175905398525341b5409540905384325471b0715071)) = box27654_14_gram42_run0 := by decide +kernel

private def box27654_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram42_run0.bind (run row27654Orientation.signs 24 0xb980b940b0a940a9a095a475a7b4a0b480b4b0a4b084b983a7539053a45184b095a0a4908490a350a15098409540b310))).map Grid.toRows)
private def box27654_14_gram42_run32 : Option (Grid 12) := box27654_14_gram42_run32Rows.map Grid.ofRows
private theorem box27654_14_gram42_run32_eq : (box27654_14_gram42_run0.bind (run row27654Orientation.signs 24 0xb980b940b0a940a9a095a475a7b4a0b480b4b0a4b084b983a7539053a45184b095a0a4908490a350a15098409540b310)) = box27654_14_gram42_run32 := by decide +kernel

private theorem box27654_14_gram42_run : box27654_14_gram40_right.bind (run row27654Orientation.signs 56 0xb980b940b0a940a9a095a475a7b4a0b480b4b0a4b084b983a7539053a45184b095a0a4908490a350a15098409540b310a31050a9a1b750b7a095b375b175a0b4b0a4b0849053b071a751a45184b08490a150b5409540b0a5a095b175905398525341b5409540905384325471b0715071) = box27654_14_gram42_run32 :=
  run_from_eq row27654Orientation.signs 32 24 0xb980b940b0a940a9a095a475a7b4a0b480b4b0a4b084b983a7539053a45184b095a0a4908490a350a15098409540b310a31050a9a1b750b7a095b375b175a0b4b0a4b0849053b071a751a45184b08490a150b5409540b0a5a095b175905398525341b5409540905384325471b0715071 box27654_14_gram42_run0_eq (box27654_14_gram42_run32_eq)

def box27654_14_gram42 : Tree 12 := .close 56 0xb980b940b0a940a9a095a475a7b4a0b480b4b0a4b084b983a7539053a45184b095a0a4908490a350a15098409540b310a31050a9a1b750b7a095b375b175a0b4b0a4b0849053b071a751a45184b08490a150b5409540b0a5a095b175905398525341b5409540905384325471b0715071
private theorem box27654_14_gram42_checked : box27654_14_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram42_run (by decide +kernel)

def box27654_14_gram40 : Tree 12 := .split 10 0xb54042b78493b072807298528532437132707310 1 7 (-92208301528023) box27654_14_gram41 box27654_14_gram42
private theorem box27654_14_gram40_checked : box27654_14_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram40_run box27654_14_gram40_left_eq box27654_14_gram40_right_eq box27654_14_gram41_checked box27654_14_gram42_checked

private def box27654_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram39_right.bind (run row27654Orientation.signs 32 0x905495a39053a371a75195a0a3507350a1509540a31050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a170954050b7b0a5a095b1759053b5409540b0a5a0959053b07150717310))).map Grid.toRows)
private def box27654_14_gram43_run0 : Option (Grid 12) := box27654_14_gram43_run0Rows.map Grid.ofRows
private theorem box27654_14_gram43_run0_eq : (box27654_14_gram39_right.bind (run row27654Orientation.signs 32 0x905495a39053a371a75195a0a3507350a1509540a31050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a170954050b7b0a5a095b1759053b5409540b0a5a0959053b07150717310)) = box27654_14_gram43_run0 := by decide +kernel

private def box27654_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram43_run0.bind (run row27654Orientation.signs 6 0x905495a39053a371a75195a0))).map Grid.toRows)
private def box27654_14_gram43_run32 : Option (Grid 12) := box27654_14_gram43_run32Rows.map Grid.ofRows
private theorem box27654_14_gram43_run32_eq : (box27654_14_gram43_run0.bind (run row27654Orientation.signs 6 0x905495a39053a371a75195a0)) = box27654_14_gram43_run32 := by decide +kernel

private theorem box27654_14_gram43_run : box27654_14_gram39_right.bind (run row27654Orientation.signs 38 0x905495a39053a371a75195a0a3507350a1509540a31050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a170954050b7b0a5a095b1759053b5409540b0a5a0959053b07150717310) = box27654_14_gram43_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x905495a39053a371a75195a0a3507350a1509540a31050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a170954050b7b0a5a095b1759053b5409540b0a5a0959053b07150717310 box27654_14_gram43_run0_eq (box27654_14_gram43_run32_eq)

def box27654_14_gram43 : Tree 12 := .close 38 0x905495a39053a371a75195a0a3507350a1509540a31050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a170954050b7b0a5a095b1759053b5409540b0a5a0959053b07150717310
private theorem box27654_14_gram43_checked : box27654_14_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram43_run (by decide +kernel)

def box27654_14_gram39 : Tree 12 := .split 15 0xb175b540954092539053b0727341534143509540b2875471507187212170 0 7 (105288200623930) box27654_14_gram40 box27654_14_gram43
private theorem box27654_14_gram39_checked : box27654_14_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram39_run box27654_14_gram39_left_eq box27654_14_gram39_right_eq box27654_14_gram40_checked box27654_14_gram43_checked

private def box27654_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram38_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_14_gram44_run0 : Option (Grid 12) := box27654_14_gram44_run0Rows.map Grid.ofRows
private theorem box27654_14_gram44_run0_eq : (box27654_14_gram38_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_14_gram44_run0 := by decide +kernel

private theorem box27654_14_gram44_run : box27654_14_gram38_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_14_gram44_run0 :=
  box27654_14_gram44_run0_eq

private def box27654_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram44_run0 0 0 0 7 (105288200623930) false).map Grid.toRows)
private def box27654_14_gram44_left : Option (Grid 12) := box27654_14_gram44_leftRows.map Grid.ofRows
private theorem box27654_14_gram44_left_eq : splitChild? row27654Orientation.signs box27654_14_gram44_run0 0 0 0 7 (105288200623930) false = box27654_14_gram44_left := by decide +kernel

private def box27654_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram44_run0 0 0 0 7 (105288200623930) true).map Grid.toRows)
private def box27654_14_gram44_right : Option (Grid 12) := box27654_14_gram44_rightRows.map Grid.ofRows
private theorem box27654_14_gram44_right_eq : splitChild? row27654Orientation.signs box27654_14_gram44_run0 0 0 0 7 (105288200623930) true = box27654_14_gram44_right := by decide +kernel

private def box27654_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram44_left.bind (run row27654Orientation.signs 1 0x9180))).map Grid.toRows)
private def box27654_14_gram45_run0 : Option (Grid 12) := box27654_14_gram45_run0Rows.map Grid.ofRows
private theorem box27654_14_gram45_run0_eq : (box27654_14_gram44_left.bind (run row27654Orientation.signs 1 0x9180)) = box27654_14_gram45_run0 := by decide +kernel

private theorem box27654_14_gram45_run : box27654_14_gram44_left.bind (run row27654Orientation.signs 1 0x9180) = box27654_14_gram45_run0 :=
  box27654_14_gram45_run0_eq

private def box27654_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram45_run0 0 0 1 7 (-83750976292115) false).map Grid.toRows)
private def box27654_14_gram45_left : Option (Grid 12) := box27654_14_gram45_leftRows.map Grid.ofRows
private theorem box27654_14_gram45_left_eq : splitChild? row27654Orientation.signs box27654_14_gram45_run0 0 0 1 7 (-83750976292115) false = box27654_14_gram45_left := by decide +kernel

private def box27654_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram45_run0 0 0 1 7 (-83750976292115) true).map Grid.toRows)
private def box27654_14_gram45_right : Option (Grid 12) := box27654_14_gram45_rightRows.map Grid.ofRows
private theorem box27654_14_gram45_right_eq : splitChild? row27654Orientation.signs box27654_14_gram45_run0 0 0 1 7 (-83750976292115) true = box27654_14_gram45_right := by decide +kernel

private def box27654_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram45_left.bind (run row27654Orientation.signs 20 0xa095a0b4b0848493a0525071a45198704350974095404310b0745074547150714071974187212170))).map Grid.toRows)
private def box27654_14_gram46_run0 : Option (Grid 12) := box27654_14_gram46_run0Rows.map Grid.ofRows
private theorem box27654_14_gram46_run0_eq : (box27654_14_gram45_left.bind (run row27654Orientation.signs 20 0xa095a0b4b0848493a0525071a45198704350974095404310b0745074547150714071974187212170)) = box27654_14_gram46_run0 := by decide +kernel

private theorem box27654_14_gram46_run : box27654_14_gram45_left.bind (run row27654Orientation.signs 20 0xa095a0b4b0848493a0525071a45198704350974095404310b0745074547150714071974187212170) = box27654_14_gram46_run0 :=
  box27654_14_gram46_run0_eq

def box27654_14_gram46 : Tree 12 := .close 20 0xa095a0b4b0848493a0525071a45198704350974095404310b0745074547150714071974187212170
private theorem box27654_14_gram46_checked : box27654_14_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram46_run (by decide +kernel)

private def box27654_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram45_right.bind (run row27654Orientation.signs 23 0xa095a0b4b08484939852a05252715071a45185219270217043502150974095404310b07450745471507140719741))).map Grid.toRows)
private def box27654_14_gram47_run0 : Option (Grid 12) := box27654_14_gram47_run0Rows.map Grid.ofRows
private theorem box27654_14_gram47_run0_eq : (box27654_14_gram45_right.bind (run row27654Orientation.signs 23 0xa095a0b4b08484939852a05252715071a45185219270217043502150974095404310b07450745471507140719741)) = box27654_14_gram47_run0 := by decide +kernel

private theorem box27654_14_gram47_run : box27654_14_gram45_right.bind (run row27654Orientation.signs 23 0xa095a0b4b08484939852a05252715071a45185219270217043502150974095404310b07450745471507140719741) = box27654_14_gram47_run0 :=
  box27654_14_gram47_run0_eq

def box27654_14_gram47 : Tree 12 := .close 23 0xa095a0b4b08484939852a05252715071a45185219270217043502150974095404310b07450745471507140719741
private theorem box27654_14_gram47_checked : box27654_14_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram47_run (by decide +kernel)

def box27654_14_gram45 : Tree 12 := .split 1 0x9180 1 7 (-83750976292115) box27654_14_gram46 box27654_14_gram47
private theorem box27654_14_gram45_checked : box27654_14_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram45_run box27654_14_gram45_left_eq box27654_14_gram45_right_eq box27654_14_gram46_checked box27654_14_gram47_checked

private def box27654_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram44_right.bind (run row27654Orientation.signs 6 0xb0729540b287507187212170))).map Grid.toRows)
private def box27654_14_gram48_run0 : Option (Grid 12) := box27654_14_gram48_run0Rows.map Grid.ofRows
private theorem box27654_14_gram48_run0_eq : (box27654_14_gram44_right.bind (run row27654Orientation.signs 6 0xb0729540b287507187212170)) = box27654_14_gram48_run0 := by decide +kernel

private theorem box27654_14_gram48_run : box27654_14_gram44_right.bind (run row27654Orientation.signs 6 0xb0729540b287507187212170) = box27654_14_gram48_run0 :=
  box27654_14_gram48_run0_eq

private def box27654_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram48_run0 0 0 1 7 (-83750976292115) false).map Grid.toRows)
private def box27654_14_gram48_left : Option (Grid 12) := box27654_14_gram48_leftRows.map Grid.ofRows
private theorem box27654_14_gram48_left_eq : splitChild? row27654Orientation.signs box27654_14_gram48_run0 0 0 1 7 (-83750976292115) false = box27654_14_gram48_left := by decide +kernel

private def box27654_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram48_run0 0 0 1 7 (-83750976292115) true).map Grid.toRows)
private def box27654_14_gram48_right : Option (Grid 12) := box27654_14_gram48_rightRows.map Grid.ofRows
private theorem box27654_14_gram48_right_eq : splitChild? row27654Orientation.signs box27654_14_gram48_run0 0 0 1 7 (-83750976292115) true = box27654_14_gram48_right := by decide +kernel

private def box27654_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram48_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a48094b9838471a45195a0a490a150b94098409540b310b0a950b7b0a5a095a175a0b4b9839053a7b187b1b5718471b071a451b3218490b170a1509840b540954050b7b0a5a095b175849390539852853287b1b07184b03270b170b5409540b0a5a095b17592539053843243717341534132704350b540954042b790535471b071507121707310))).map Grid.toRows)
private def box27654_14_gram49_run0 : Option (Grid 12) := box27654_14_gram49_run0Rows.map Grid.ofRows
private theorem box27654_14_gram49_run0_eq : (box27654_14_gram48_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a48094b9838471a45195a0a490a150b94098409540b310b0a950b7b0a5a095a175a0b4b9839053a7b187b1b5718471b071a451b3218490b170a1509840b540954050b7b0a5a095b175849390539852853287b1b07184b03270b170b5409540b0a5a095b17592539053843243717341534132704350b540954042b790535471b071507121707310)) = box27654_14_gram49_run0 := by decide +kernel

private def box27654_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram49_run0.bind (run row27654Orientation.signs 32 0xb098b9a5b0a48094b9838471a45195a0a490a150b94098409540b310b0a950b7b0a5a095a175a0b4b9839053a7b187b1b5718471b071a451b3218490b170a1509840b540954050b7b0a5a095))).map Grid.toRows)
private def box27654_14_gram49_run32 : Option (Grid 12) := box27654_14_gram49_run32Rows.map Grid.ofRows
private theorem box27654_14_gram49_run32_eq : (box27654_14_gram49_run0.bind (run row27654Orientation.signs 32 0xb098b9a5b0a48094b9838471a45195a0a490a150b94098409540b310b0a950b7b0a5a095a175a0b4b9839053a7b187b1b5718471b071a451b3218490b170a1509840b540954050b7b0a5a095)) = box27654_14_gram49_run32 := by decide +kernel

private def box27654_14_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram49_run32.bind (run row27654Orientation.signs 6 0xb098b9a5b0a48094b9838471))).map Grid.toRows)
private def box27654_14_gram49_run64 : Option (Grid 12) := box27654_14_gram49_run64Rows.map Grid.ofRows
private theorem box27654_14_gram49_run64_eq : (box27654_14_gram49_run32.bind (run row27654Orientation.signs 6 0xb098b9a5b0a48094b9838471)) = box27654_14_gram49_run64 := by decide +kernel

private theorem box27654_14_gram49_run : box27654_14_gram48_left.bind (run row27654Orientation.signs 70 0xb098b9a5b0a48094b9838471a45195a0a490a150b94098409540b310b0a950b7b0a5a095a175a0b4b9839053a7b187b1b5718471b071a451b3218490b170a1509840b540954050b7b0a5a095b175849390539852853287b1b07184b03270b170b5409540b0a5a095b17592539053843243717341534132704350b540954042b790535471b071507121707310) = box27654_14_gram49_run64 :=
  run_from_eq row27654Orientation.signs 32 38 0xb098b9a5b0a48094b9838471a45195a0a490a150b94098409540b310b0a950b7b0a5a095a175a0b4b9839053a7b187b1b5718471b071a451b3218490b170a1509840b540954050b7b0a5a095b175849390539852853287b1b07184b03270b170b5409540b0a5a095b17592539053843243717341534132704350b540954042b790535471b071507121707310 box27654_14_gram49_run0_eq (run_from_eq row27654Orientation.signs 32 6 0xb098b9a5b0a48094b9838471a45195a0a490a150b94098409540b310b0a950b7b0a5a095a175a0b4b9839053a7b187b1b5718471b071a451b3218490b170a1509840b540954050b7b0a5a095 box27654_14_gram49_run32_eq (box27654_14_gram49_run64_eq))

def box27654_14_gram49 : Tree 12 := .close 70 0xb098b9a5b0a48094b9838471a45195a0a490a150b94098409540b310b0a950b7b0a5a095a175a0b4b9839053a7b187b1b5718471b071a451b3218490b170a1509840b540954050b7b0a5a095b175849390539852853287b1b07184b03270b170b5409540b0a5a095b17592539053843243717341534132704350b540954042b790535471b071507121707310
private theorem box27654_14_gram49_checked : box27654_14_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram49_run (by decide +kernel)

private def box27654_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram48_right.bind (run row27654Orientation.signs 6 0xa45173414350b17454715071))).map Grid.toRows)
private def box27654_14_gram50_run0 : Option (Grid 12) := box27654_14_gram50_run0Rows.map Grid.ofRows
private theorem box27654_14_gram50_run0_eq : (box27654_14_gram48_right.bind (run row27654Orientation.signs 6 0xa45173414350b17454715071)) = box27654_14_gram50_run0 := by decide +kernel

private theorem box27654_14_gram50_run : box27654_14_gram48_right.bind (run row27654Orientation.signs 6 0xa45173414350b17454715071) = box27654_14_gram50_run0 :=
  box27654_14_gram50_run0_eq

private def box27654_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram50_run0 0 0 0 7 (107754387702416) false).map Grid.toRows)
private def box27654_14_gram50_left : Option (Grid 12) := box27654_14_gram50_leftRows.map Grid.ofRows
private theorem box27654_14_gram50_left_eq : splitChild? row27654Orientation.signs box27654_14_gram50_run0 0 0 0 7 (107754387702416) false = box27654_14_gram50_left := by decide +kernel

private def box27654_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram50_run0 0 0 0 7 (107754387702416) true).map Grid.toRows)
private def box27654_14_gram50_right : Option (Grid 12) := box27654_14_gram50_rightRows.map Grid.ofRows
private theorem box27654_14_gram50_right_eq : splitChild? row27654Orientation.signs box27654_14_gram50_run0 0 0 0 7 (107754387702416) true = box27654_14_gram50_right := by decide +kernel

private def box27654_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram50_left.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939053985285328432803253714371407192703270974097307310))).map Grid.toRows)
private def box27654_14_gram51_run0 : Option (Grid 12) := box27654_14_gram51_run0Rows.map Grid.ofRows
private theorem box27654_14_gram51_run0_eq : (box27654_14_gram50_left.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939053985285328432803253714371407192703270974097307310)) = box27654_14_gram51_run0 := by decide +kernel

private theorem box27654_14_gram51_run : box27654_14_gram50_left.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939053985285328432803253714371407192703270974097307310) = box27654_14_gram51_run0 :=
  box27654_14_gram51_run0_eq

def box27654_14_gram51 : Tree 12 := .close 19 0x20a5a095a0b4b084507484939053985285328432803253714371407192703270974097307310
private theorem box27654_14_gram51_checked : box27654_14_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram51_run (by decide +kernel)

private def box27654_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram50_right.bind (run row27654Orientation.signs 19 0x9540905395409053534195408493905398528532437173413270435095405341435050717310))).map Grid.toRows)
private def box27654_14_gram52_run0 : Option (Grid 12) := box27654_14_gram52_run0Rows.map Grid.ofRows
private theorem box27654_14_gram52_run0_eq : (box27654_14_gram50_right.bind (run row27654Orientation.signs 19 0x9540905395409053534195408493905398528532437173413270435095405341435050717310)) = box27654_14_gram52_run0 := by decide +kernel

private theorem box27654_14_gram52_run : box27654_14_gram50_right.bind (run row27654Orientation.signs 19 0x9540905395409053534195408493905398528532437173413270435095405341435050717310) = box27654_14_gram52_run0 :=
  box27654_14_gram52_run0_eq

private def box27654_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram52_run0 0 0 1 7 (-81636644983138) false).map Grid.toRows)
private def box27654_14_gram52_left : Option (Grid 12) := box27654_14_gram52_leftRows.map Grid.ofRows
private theorem box27654_14_gram52_left_eq : splitChild? row27654Orientation.signs box27654_14_gram52_run0 0 0 1 7 (-81636644983138) false = box27654_14_gram52_left := by decide +kernel

private def box27654_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram52_run0 0 0 1 7 (-81636644983138) true).map Grid.toRows)
private def box27654_14_gram52_right : Option (Grid 12) := box27654_14_gram52_rightRows.map Grid.ofRows
private theorem box27654_14_gram52_right_eq : splitChild? row27654Orientation.signs box27654_14_gram52_run0 0 0 1 7 (-81636644983138) true = box27654_14_gram52_right := by decide +kernel

private def box27654_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram52_left.bind (run row27654Orientation.signs 32 0x40b840b7b0a5a09590538052b571b0715071854184b08490b1709840954050b7b0a5a095b1759053534184b0b5409540b0a5a0959053843254714371b07150717310))).map Grid.toRows)
private def box27654_14_gram53_run0 : Option (Grid 12) := box27654_14_gram53_run0Rows.map Grid.ofRows
private theorem box27654_14_gram53_run0_eq : (box27654_14_gram52_left.bind (run row27654Orientation.signs 32 0x40b840b7b0a5a09590538052b571b0715071854184b08490b1709840954050b7b0a5a095b1759053534184b0b5409540b0a5a0959053843254714371b07150717310)) = box27654_14_gram53_run0 := by decide +kernel

private def box27654_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram53_run0.bind (run row27654Orientation.signs 1 0x40b8))).map Grid.toRows)
private def box27654_14_gram53_run32 : Option (Grid 12) := box27654_14_gram53_run32Rows.map Grid.ofRows
private theorem box27654_14_gram53_run32_eq : (box27654_14_gram53_run0.bind (run row27654Orientation.signs 1 0x40b8)) = box27654_14_gram53_run32 := by decide +kernel

private theorem box27654_14_gram53_run : box27654_14_gram52_left.bind (run row27654Orientation.signs 33 0x40b840b7b0a5a09590538052b571b0715071854184b08490b1709840954050b7b0a5a095b1759053534184b0b5409540b0a5a0959053843254714371b07150717310) = box27654_14_gram53_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0x40b840b7b0a5a09590538052b571b0715071854184b08490b1709840954050b7b0a5a095b1759053534184b0b5409540b0a5a0959053843254714371b07150717310 box27654_14_gram53_run0_eq (box27654_14_gram53_run32_eq)

def box27654_14_gram53 : Tree 12 := .close 33 0x40b840b7b0a5a09590538052b571b0715071854184b08490b1709840954050b7b0a5a095b1759053534184b0b5409540b0a5a0959053843254714371b07150717310
private theorem box27654_14_gram53_checked : box27654_14_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram53_run (by decide +kernel)

private def box27654_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram52_right.bind (run row27654Orientation.signs 12 0x80b4b0848493b07380739871437197409140731040717341))).map Grid.toRows)
private def box27654_14_gram54_run0 : Option (Grid 12) := box27654_14_gram54_run0Rows.map Grid.ofRows
private theorem box27654_14_gram54_run0_eq : (box27654_14_gram52_right.bind (run row27654Orientation.signs 12 0x80b4b0848493b07380739871437197409140731040717341)) = box27654_14_gram54_run0 := by decide +kernel

private theorem box27654_14_gram54_run : box27654_14_gram52_right.bind (run row27654Orientation.signs 12 0x80b4b0848493b07380739871437197409140731040717341) = box27654_14_gram54_run0 :=
  box27654_14_gram54_run0_eq

def box27654_14_gram54 : Tree 12 := .close 12 0x80b4b0848493b07380739871437197409140731040717341
private theorem box27654_14_gram54_checked : box27654_14_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram54_run (by decide +kernel)

def box27654_14_gram52 : Tree 12 := .split 19 0x9540905395409053534195408493905398528532437173413270435095405341435050717310 1 7 (-81636644983138) box27654_14_gram53 box27654_14_gram54
private theorem box27654_14_gram52_checked : box27654_14_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram52_run box27654_14_gram52_left_eq box27654_14_gram52_right_eq box27654_14_gram53_checked box27654_14_gram54_checked

def box27654_14_gram50 : Tree 12 := .split 6 0xa45173414350b17454715071 0 7 (107754387702416) box27654_14_gram51 box27654_14_gram52
private theorem box27654_14_gram50_checked : box27654_14_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram50_run box27654_14_gram50_left_eq box27654_14_gram50_right_eq box27654_14_gram51_checked box27654_14_gram52_checked

def box27654_14_gram48 : Tree 12 := .split 6 0xb0729540b287507187212170 1 7 (-83750976292115) box27654_14_gram49 box27654_14_gram50
private theorem box27654_14_gram48_checked : box27654_14_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram48_run box27654_14_gram48_left_eq box27654_14_gram48_right_eq box27654_14_gram49_checked box27654_14_gram50_checked

def box27654_14_gram44 : Tree 12 := .split 1 0x5471 0 7 (105288200623930) box27654_14_gram45 box27654_14_gram48
private theorem box27654_14_gram44_checked : box27654_14_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram44_run box27654_14_gram44_left_eq box27654_14_gram44_right_eq box27654_14_gram45_checked box27654_14_gram48_checked

def box27654_14_gram38 : Tree 12 := .split 1 0x8072 1 7 (-87979638910069) box27654_14_gram39 box27654_14_gram44
private theorem box27654_14_gram38_checked : box27654_14_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram38_run box27654_14_gram38_left_eq box27654_14_gram38_right_eq box27654_14_gram39_checked box27654_14_gram44_checked

private def box27654_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram37_right.bind (run row27654Orientation.signs 6 0xb0724350b287507187212170))).map Grid.toRows)
private def box27654_14_gram55_run0 : Option (Grid 12) := box27654_14_gram55_run0Rows.map Grid.ofRows
private theorem box27654_14_gram55_run0_eq : (box27654_14_gram37_right.bind (run row27654Orientation.signs 6 0xb0724350b287507187212170)) = box27654_14_gram55_run0 := by decide +kernel

private theorem box27654_14_gram55_run : box27654_14_gram37_right.bind (run row27654Orientation.signs 6 0xb0724350b287507187212170) = box27654_14_gram55_run0 :=
  box27654_14_gram55_run0_eq

private def box27654_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram55_run0 0 0 1 7 (-87979638910069) false).map Grid.toRows)
private def box27654_14_gram55_left : Option (Grid 12) := box27654_14_gram55_leftRows.map Grid.ofRows
private theorem box27654_14_gram55_left_eq : splitChild? row27654Orientation.signs box27654_14_gram55_run0 0 0 1 7 (-87979638910069) false = box27654_14_gram55_left := by decide +kernel

private def box27654_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram55_run0 0 0 1 7 (-87979638910069) true).map Grid.toRows)
private def box27654_14_gram55_right : Option (Grid 12) := box27654_14_gram55_rightRows.map Grid.ofRows
private theorem box27654_14_gram55_right_eq : splitChild? row27654Orientation.signs box27654_14_gram55_run0 0 0 1 7 (-87979638910069) true = box27654_14_gram55_right := by decide +kernel

private def box27654_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram55_left.bind (run row27654Orientation.signs 32 0xa541a490a15050a940a950b7a095a475a175a7b4a0b4b0a49053b071a751a451a490a170b5409540b0a5a495a095b175a0b49053a45153414031b5409540a15254714371b071507121707310))).map Grid.toRows)
private def box27654_14_gram56_run0 : Option (Grid 12) := box27654_14_gram56_run0Rows.map Grid.ofRows
private theorem box27654_14_gram56_run0_eq : (box27654_14_gram55_left.bind (run row27654Orientation.signs 32 0xa541a490a15050a940a950b7a095a475a175a7b4a0b4b0a49053b071a751a451a490a170b5409540b0a5a495a095b175a0b49053a45153414031b5409540a15254714371b071507121707310)) = box27654_14_gram56_run0 := by decide +kernel

private def box27654_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram56_run0.bind (run row27654Orientation.signs 6 0xa541a490a15050a940a950b7))).map Grid.toRows)
private def box27654_14_gram56_run32 : Option (Grid 12) := box27654_14_gram56_run32Rows.map Grid.ofRows
private theorem box27654_14_gram56_run32_eq : (box27654_14_gram56_run0.bind (run row27654Orientation.signs 6 0xa541a490a15050a940a950b7)) = box27654_14_gram56_run32 := by decide +kernel

private theorem box27654_14_gram56_run : box27654_14_gram55_left.bind (run row27654Orientation.signs 38 0xa541a490a15050a940a950b7a095a475a175a7b4a0b4b0a49053b071a751a451a490a170b5409540b0a5a495a095b175a0b49053a45153414031b5409540a15254714371b071507121707310) = box27654_14_gram56_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0xa541a490a15050a940a950b7a095a475a175a7b4a0b4b0a49053b071a751a451a490a170b5409540b0a5a495a095b175a0b49053a45153414031b5409540a15254714371b071507121707310 box27654_14_gram56_run0_eq (box27654_14_gram56_run32_eq)

def box27654_14_gram56 : Tree 12 := .close 38 0xa541a490a15050a940a950b7a095a475a175a7b4a0b4b0a49053b071a751a451a490a170b5409540b0a5a495a095b175a0b49053a45153414031b5409540a15254714371b071507121707310
private theorem box27654_14_gram56_checked : box27654_14_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram56_run (by decide +kernel)

private def box27654_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram55_right.bind (run row27654Orientation.signs 9 0x954090539540905343509540b17454715071))).map Grid.toRows)
private def box27654_14_gram57_run0 : Option (Grid 12) := box27654_14_gram57_run0Rows.map Grid.ofRows
private theorem box27654_14_gram57_run0_eq : (box27654_14_gram55_right.bind (run row27654Orientation.signs 9 0x954090539540905343509540b17454715071)) = box27654_14_gram57_run0 := by decide +kernel

private theorem box27654_14_gram57_run : box27654_14_gram55_right.bind (run row27654Orientation.signs 9 0x954090539540905343509540b17454715071) = box27654_14_gram57_run0 :=
  box27654_14_gram57_run0_eq

private def box27654_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram57_run0 0 0 0 7 (115152948937874) false).map Grid.toRows)
private def box27654_14_gram57_left : Option (Grid 12) := box27654_14_gram57_leftRows.map Grid.ofRows
private theorem box27654_14_gram57_left_eq : splitChild? row27654Orientation.signs box27654_14_gram57_run0 0 0 0 7 (115152948937874) false = box27654_14_gram57_left := by decide +kernel

private def box27654_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram57_run0 0 0 0 7 (115152948937874) true).map Grid.toRows)
private def box27654_14_gram57_right : Option (Grid 12) := box27654_14_gram57_rightRows.map Grid.ofRows
private theorem box27654_14_gram57_right_eq : splitChild? row27654Orientation.signs box27654_14_gram57_run0 0 0 0 7 (115152948937874) true = box27654_14_gram57_right := by decide +kernel

private def box27654_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram57_left.bind (run row27654Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27654_14_gram58_run0 : Option (Grid 12) := box27654_14_gram58_run0Rows.map Grid.ofRows
private theorem box27654_14_gram58_run0_eq : (box27654_14_gram57_left.bind (run row27654Orientation.signs 1 0x7310)) = box27654_14_gram58_run0 := by decide +kernel

private theorem box27654_14_gram58_run : box27654_14_gram57_left.bind (run row27654Orientation.signs 1 0x7310) = box27654_14_gram58_run0 :=
  box27654_14_gram58_run0_eq

private def box27654_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram58_run0 0 0 1 7 (-83750976292115) false).map Grid.toRows)
private def box27654_14_gram58_left : Option (Grid 12) := box27654_14_gram58_leftRows.map Grid.ofRows
private theorem box27654_14_gram58_left_eq : splitChild? row27654Orientation.signs box27654_14_gram58_run0 0 0 1 7 (-83750976292115) false = box27654_14_gram58_left := by decide +kernel

private def box27654_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram58_run0 0 0 1 7 (-83750976292115) true).map Grid.toRows)
private def box27654_14_gram58_right : Option (Grid 12) := box27654_14_gram58_rightRows.map Grid.ofRows
private theorem box27654_14_gram58_right_eq : splitChild? row27654Orientation.signs box27654_14_gram58_run0 0 0 1 7 (-83750976292115) true = box27654_14_gram58_right := by decide +kernel

private def box27654_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram58_left.bind (run row27654Orientation.signs 32 0xa794a9749783a7b187b1a751a4519741b170a1707350984050b791a5a095b175a175a7b4b0a4a451b54184b0a490b170a450a1509540b0a5a095a0b484939053a451534195409053a152843254714371b0715071327021707310))).map Grid.toRows)
private def box27654_14_gram59_run0 : Option (Grid 12) := box27654_14_gram59_run0Rows.map Grid.ofRows
private theorem box27654_14_gram59_run0_eq : (box27654_14_gram58_left.bind (run row27654Orientation.signs 32 0xa794a9749783a7b187b1a751a4519741b170a1707350984050b791a5a095b175a175a7b4b0a4a451b54184b0a490b170a450a1509540b0a5a095a0b484939053a451534195409053a152843254714371b0715071327021707310)) = box27654_14_gram59_run0 := by decide +kernel

private def box27654_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram59_run0.bind (run row27654Orientation.signs 13 0xa794a9749783a7b187b1a751a4519741b170a1707350984050b7))).map Grid.toRows)
private def box27654_14_gram59_run32 : Option (Grid 12) := box27654_14_gram59_run32Rows.map Grid.ofRows
private theorem box27654_14_gram59_run32_eq : (box27654_14_gram59_run0.bind (run row27654Orientation.signs 13 0xa794a9749783a7b187b1a751a4519741b170a1707350984050b7)) = box27654_14_gram59_run32 := by decide +kernel

private theorem box27654_14_gram59_run : box27654_14_gram58_left.bind (run row27654Orientation.signs 45 0xa794a9749783a7b187b1a751a4519741b170a1707350984050b791a5a095b175a175a7b4b0a4a451b54184b0a490b170a450a1509540b0a5a095a0b484939053a451534195409053a152843254714371b0715071327021707310) = box27654_14_gram59_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0xa794a9749783a7b187b1a751a4519741b170a1707350984050b791a5a095b175a175a7b4b0a4a451b54184b0a490b170a450a1509540b0a5a095a0b484939053a451534195409053a152843254714371b0715071327021707310 box27654_14_gram59_run0_eq (box27654_14_gram59_run32_eq)

def box27654_14_gram59 : Tree 12 := .close 45 0xa794a9749783a7b187b1a751a4519741b170a1707350984050b791a5a095b175a175a7b4b0a4a451b54184b0a490b170a450a1509540b0a5a095a0b484939053a451534195409053a152843254714371b0715071327021707310
private theorem box27654_14_gram59_checked : box27654_14_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram59_run (by decide +kernel)

private def box27654_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram58_right.bind (run row27654Orientation.signs 32 0x90b8b9a5b983b94098409540b310b0a950b7b0a5a095b1758493b9839053b571b071b32184b0b270b1709840b540954050b7b0a5a095b175849390539852853284b0b5409540b0a5a095925390538432b07153413270b540954042b7b174905354714371b071507173412170))).map Grid.toRows)
private def box27654_14_gram60_run0 : Option (Grid 12) := box27654_14_gram60_run0Rows.map Grid.ofRows
private theorem box27654_14_gram60_run0_eq : (box27654_14_gram58_right.bind (run row27654Orientation.signs 32 0x90b8b9a5b983b94098409540b310b0a950b7b0a5a095b1758493b9839053b571b071b32184b0b270b1709840b540954050b7b0a5a095b175849390539852853284b0b5409540b0a5a095925390538432b07153413270b540954042b7b174905354714371b071507173412170)) = box27654_14_gram60_run0 := by decide +kernel

private def box27654_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram60_run0.bind (run row27654Orientation.signs 22 0x90b8b9a5b983b94098409540b310b0a950b7b0a5a095b1758493b9839053b571b071b32184b0b270b1709840))).map Grid.toRows)
private def box27654_14_gram60_run32 : Option (Grid 12) := box27654_14_gram60_run32Rows.map Grid.ofRows
private theorem box27654_14_gram60_run32_eq : (box27654_14_gram60_run0.bind (run row27654Orientation.signs 22 0x90b8b9a5b983b94098409540b310b0a950b7b0a5a095b1758493b9839053b571b071b32184b0b270b1709840)) = box27654_14_gram60_run32 := by decide +kernel

private theorem box27654_14_gram60_run : box27654_14_gram58_right.bind (run row27654Orientation.signs 54 0x90b8b9a5b983b94098409540b310b0a950b7b0a5a095b1758493b9839053b571b071b32184b0b270b1709840b540954050b7b0a5a095b175849390539852853284b0b5409540b0a5a095925390538432b07153413270b540954042b7b174905354714371b071507173412170) = box27654_14_gram60_run32 :=
  run_from_eq row27654Orientation.signs 32 22 0x90b8b9a5b983b94098409540b310b0a950b7b0a5a095b1758493b9839053b571b071b32184b0b270b1709840b540954050b7b0a5a095b175849390539852853284b0b5409540b0a5a095925390538432b07153413270b540954042b7b174905354714371b071507173412170 box27654_14_gram60_run0_eq (box27654_14_gram60_run32_eq)

def box27654_14_gram60 : Tree 12 := .close 54 0x90b8b9a5b983b94098409540b310b0a950b7b0a5a095b1758493b9839053b571b071b32184b0b270b1709840b540954050b7b0a5a095b175849390539852853284b0b5409540b0a5a095925390538432b07153413270b540954042b7b174905354714371b071507173412170
private theorem box27654_14_gram60_checked : box27654_14_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram60_run (by decide +kernel)

def box27654_14_gram58 : Tree 12 := .split 1 0x7310 1 7 (-83750976292115) box27654_14_gram59 box27654_14_gram60
private theorem box27654_14_gram58_checked : box27654_14_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram58_run box27654_14_gram58_left_eq box27654_14_gram58_right_eq box27654_14_gram59_checked box27654_14_gram60_checked

private def box27654_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram57_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a4b9839053a451b32198b095a0a490b270a150b940a0b4b983b071b541b321b9a09540b0a5a095b175a0b490539852a451b170a150b5409540b0a5a09590538532b0715071327021707310))).map Grid.toRows)
private def box27654_14_gram61_run0 : Option (Grid 12) := box27654_14_gram61_run0Rows.map Grid.ofRows
private theorem box27654_14_gram61_run0_eq : (box27654_14_gram57_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a4b9839053a451b32198b095a0a490b270a150b940a0b4b983b071b541b321b9a09540b0a5a095b175a0b490539852a451b170a150b5409540b0a5a09590538532b0715071327021707310)) = box27654_14_gram61_run0 := by decide +kernel

private def box27654_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram61_run0.bind (run row27654Orientation.signs 9 0x90b8b098b9a5b0a4b9839053a451b32198b0))).map Grid.toRows)
private def box27654_14_gram61_run32 : Option (Grid 12) := box27654_14_gram61_run32Rows.map Grid.ofRows
private theorem box27654_14_gram61_run32_eq : (box27654_14_gram61_run0.bind (run row27654Orientation.signs 9 0x90b8b098b9a5b0a4b9839053a451b32198b0)) = box27654_14_gram61_run32 := by decide +kernel

private theorem box27654_14_gram61_run : box27654_14_gram57_right.bind (run row27654Orientation.signs 41 0x90b8b098b9a5b0a4b9839053a451b32198b095a0a490b270a150b940a0b4b983b071b541b321b9a09540b0a5a095b175a0b490539852a451b170a150b5409540b0a5a09590538532b0715071327021707310) = box27654_14_gram61_run32 :=
  run_from_eq row27654Orientation.signs 32 9 0x90b8b098b9a5b0a4b9839053a451b32198b095a0a490b270a150b940a0b4b983b071b541b321b9a09540b0a5a095b175a0b490539852a451b170a150b5409540b0a5a09590538532b0715071327021707310 box27654_14_gram61_run0_eq (box27654_14_gram61_run32_eq)

def box27654_14_gram61 : Tree 12 := .close 41 0x90b8b098b9a5b0a4b9839053a451b32198b095a0a490b270a150b940a0b4b983b071b541b321b9a09540b0a5a095b175a0b490539852a451b170a150b5409540b0a5a09590538532b0715071327021707310
private theorem box27654_14_gram61_checked : box27654_14_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram61_run (by decide +kernel)

def box27654_14_gram57 : Tree 12 := .split 9 0x954090539540905343509540b17454715071 0 7 (115152948937874) box27654_14_gram58 box27654_14_gram61
private theorem box27654_14_gram57_checked : box27654_14_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram57_run box27654_14_gram57_left_eq box27654_14_gram57_right_eq box27654_14_gram58_checked box27654_14_gram61_checked

def box27654_14_gram55 : Tree 12 := .split 6 0xb0724350b287507187212170 1 7 (-87979638910069) box27654_14_gram56 box27654_14_gram57
private theorem box27654_14_gram55_checked : box27654_14_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram55_run box27654_14_gram55_left_eq box27654_14_gram55_right_eq box27654_14_gram56_checked box27654_14_gram57_checked

def box27654_14_gram37 : Tree 12 := .split 0 0x0 0 7 (110220574780902) box27654_14_gram38 box27654_14_gram55
theorem box27654_14_gram37_checked : box27654_14_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram37_run box27654_14_gram37_left_eq box27654_14_gram37_right_eq box27654_14_gram38_checked box27654_14_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
