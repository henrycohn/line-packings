module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds

/-! # Gram checks for row 27654 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_12_gram35_run : box27654_12_gram34_left.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram34_left :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram34_left

private def box27654_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram34_left 0 0 0 7 (108250116031866) false).map Grid.toRows)
private def box27654_12_gram35_left : Option (Grid 12) := box27654_12_gram35_leftRows.map Grid.ofRows
private theorem box27654_12_gram35_left_eq : splitChild? row27654Orientation.signs box27654_12_gram34_left 0 0 0 7 (108250116031866) false = box27654_12_gram35_left := by decide +kernel

private def box27654_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram34_left 0 0 0 7 (108250116031866) true).map Grid.toRows)
private def box27654_12_gram35_right : Option (Grid 12) := box27654_12_gram35_rightRows.map Grid.ofRows
private theorem box27654_12_gram35_right_eq : splitChild? row27654Orientation.signs box27654_12_gram34_left 0 0 0 7 (108250116031866) true = box27654_12_gram35_right := by decide +kernel

private theorem box27654_12_gram36_run : box27654_12_gram35_left.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram35_left :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram35_left

private def box27654_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram35_left 0 0 1 7 (-88724982390422) false).map Grid.toRows)
private def box27654_12_gram36_left : Option (Grid 12) := box27654_12_gram36_leftRows.map Grid.ofRows
private theorem box27654_12_gram36_left_eq : splitChild? row27654Orientation.signs box27654_12_gram35_left 0 0 1 7 (-88724982390422) false = box27654_12_gram36_left := by decide +kernel

private def box27654_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram35_left 0 0 1 7 (-88724982390422) true).map Grid.toRows)
private def box27654_12_gram36_right : Option (Grid 12) := box27654_12_gram36_rightRows.map Grid.ofRows
private theorem box27654_12_gram36_right_eq : splitChild? row27654Orientation.signs box27654_12_gram35_left 0 0 1 7 (-88724982390422) true = box27654_12_gram36_right := by decide +kernel

private def box27654_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram36_left.bind (run row27654Orientation.signs 14 0xb175b5409540b071b175b072734153414350b2875471507187212170))).map Grid.toRows)
private def box27654_12_gram37_run0 : Option (Grid 12) := box27654_12_gram37_run0Rows.map Grid.ofRows
private theorem box27654_12_gram37_run0_eq : (box27654_12_gram36_left.bind (run row27654Orientation.signs 14 0xb175b5409540b071b175b072734153414350b2875471507187212170)) = box27654_12_gram37_run0 := by decide +kernel

private theorem box27654_12_gram37_run : box27654_12_gram36_left.bind (run row27654Orientation.signs 14 0xb175b5409540b071b175b072734153414350b2875471507187212170) = box27654_12_gram37_run0 :=
  box27654_12_gram37_run0_eq

private def box27654_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram37_run0 0 0 0 7 (103105688719167) false).map Grid.toRows)
private def box27654_12_gram37_left : Option (Grid 12) := box27654_12_gram37_leftRows.map Grid.ofRows
private theorem box27654_12_gram37_left_eq : splitChild? row27654Orientation.signs box27654_12_gram37_run0 0 0 0 7 (103105688719167) false = box27654_12_gram37_left := by decide +kernel

private def box27654_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram37_run0 0 0 0 7 (103105688719167) true).map Grid.toRows)
private def box27654_12_gram37_right : Option (Grid 12) := box27654_12_gram37_rightRows.map Grid.ofRows
private theorem box27654_12_gram37_right_eq : splitChild? row27654Orientation.signs box27654_12_gram37_run0 0 0 0 7 (103105688719167) true = box27654_12_gram37_right := by decide +kernel

private def box27654_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram37_left.bind (run row27654Orientation.signs 5 0xb540b175b071b540b072))).map Grid.toRows)
private def box27654_12_gram38_run0 : Option (Grid 12) := box27654_12_gram38_run0Rows.map Grid.ofRows
private theorem box27654_12_gram38_run0_eq : (box27654_12_gram37_left.bind (run row27654Orientation.signs 5 0xb540b175b071b540b072)) = box27654_12_gram38_run0 := by decide +kernel

private theorem box27654_12_gram38_run : box27654_12_gram37_left.bind (run row27654Orientation.signs 5 0xb540b175b071b540b072) = box27654_12_gram38_run0 :=
  box27654_12_gram38_run0_eq

private def box27654_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram38_run0 0 0 1 7 (-93163326740848) false).map Grid.toRows)
private def box27654_12_gram38_left : Option (Grid 12) := box27654_12_gram38_leftRows.map Grid.ofRows
private theorem box27654_12_gram38_left_eq : splitChild? row27654Orientation.signs box27654_12_gram38_run0 0 0 1 7 (-93163326740848) false = box27654_12_gram38_left := by decide +kernel

private def box27654_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram38_run0 0 0 1 7 (-93163326740848) true).map Grid.toRows)
private def box27654_12_gram38_right : Option (Grid 12) := box27654_12_gram38_rightRows.map Grid.ofRows
private theorem box27654_12_gram38_right_eq : splitChild? row27654Orientation.signs box27654_12_gram38_run0 0 0 1 7 (-93163326740848) true = box27654_12_gram38_right := by decide +kernel

private def box27654_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram38_left.bind (run row27654Orientation.signs 32 0x40a9a0b7a795a475a7b497a4a754a7539053a7b1b071a751a451a490a170a35097409540a310a495a095b175a0b497539053b071a4515341b5409540b175905354714371b07150717310))).map Grid.toRows)
private def box27654_12_gram39_run0 : Option (Grid 12) := box27654_12_gram39_run0Rows.map Grid.ofRows
private theorem box27654_12_gram39_run0_eq : (box27654_12_gram38_left.bind (run row27654Orientation.signs 32 0x40a9a0b7a795a475a7b497a4a754a7539053a7b1b071a751a451a490a170a35097409540a310a495a095b175a0b497539053b071a4515341b5409540b175905354714371b07150717310)) = box27654_12_gram39_run0 := by decide +kernel

private def box27654_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram39_run0.bind (run row27654Orientation.signs 5 0x40a9a0b7a795a475a7b4))).map Grid.toRows)
private def box27654_12_gram39_run32 : Option (Grid 12) := box27654_12_gram39_run32Rows.map Grid.ofRows
private theorem box27654_12_gram39_run32_eq : (box27654_12_gram39_run0.bind (run row27654Orientation.signs 5 0x40a9a0b7a795a475a7b4)) = box27654_12_gram39_run32 := by decide +kernel

private theorem box27654_12_gram39_run : box27654_12_gram38_left.bind (run row27654Orientation.signs 37 0x40a9a0b7a795a475a7b497a4a754a7539053a7b1b071a751a451a490a170a35097409540a310a495a095b175a0b497539053b071a4515341b5409540b175905354714371b07150717310) = box27654_12_gram39_run32 :=
  run_from_eq row27654Orientation.signs 32 5 0x40a9a0b7a795a475a7b497a4a754a7539053a7b1b071a751a451a490a170a35097409540a310a495a095b175a0b497539053b071a4515341b5409540b175905354714371b07150717310 box27654_12_gram39_run0_eq (box27654_12_gram39_run32_eq)

def box27654_12_gram39 : Tree 12 := .close 37 0x40a9a0b7a795a475a7b497a4a754a7539053a7b1b071a751a451a490a170a35097409540a310a495a095b175a0b497539053b071a4515341b5409540b175905354714371b07150717310
private theorem box27654_12_gram39_checked : box27654_12_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram39_run (by decide +kernel)

private def box27654_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram38_right.bind (run row27654Orientation.signs 18 0xa095a0b4b0848493905380725071a45187909870974095404310507497535471b0714071))).map Grid.toRows)
private def box27654_12_gram40_run0 : Option (Grid 12) := box27654_12_gram40_run0Rows.map Grid.ofRows
private theorem box27654_12_gram40_run0_eq : (box27654_12_gram38_right.bind (run row27654Orientation.signs 18 0xa095a0b4b0848493905380725071a45187909870974095404310507497535471b0714071)) = box27654_12_gram40_run0 := by decide +kernel

private theorem box27654_12_gram40_run : box27654_12_gram38_right.bind (run row27654Orientation.signs 18 0xa095a0b4b0848493905380725071a45187909870974095404310507497535471b0714071) = box27654_12_gram40_run0 :=
  box27654_12_gram40_run0_eq

def box27654_12_gram40 : Tree 12 := .close 18 0xa095a0b4b0848493905380725071a45187909870974095404310507497535471b0714071
private theorem box27654_12_gram40_checked : box27654_12_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram40_run (by decide +kernel)

def box27654_12_gram38 : Tree 12 := .split 5 0xb540b175b071b540b072 1 7 (-93163326740848) box27654_12_gram39 box27654_12_gram40
private theorem box27654_12_gram38_checked : box27654_12_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram38_run box27654_12_gram38_left_eq box27654_12_gram38_right_eq box27654_12_gram39_checked box27654_12_gram40_checked

private def box27654_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram37_right.bind (run row27654Orientation.signs 32 0x40a940b8b0a5a095a475a7b4a0b480948493a753905384b1b571b071a751a45195a0a490a370b170a17098409540a31050b7a095b175a175a7b4a0b4b0a4b071a45184b0a490a470a170b5409540b0a5a095b1759053a0528432b071b5409540a295b17592539053b0725341b540954042b7b28784939053985285324371b07150718721327021707310))).map Grid.toRows)
private def box27654_12_gram41_run0 : Option (Grid 12) := box27654_12_gram41_run0Rows.map Grid.ofRows
private theorem box27654_12_gram41_run0_eq : (box27654_12_gram37_right.bind (run row27654Orientation.signs 32 0x40a940b8b0a5a095a475a7b4a0b480948493a753905384b1b571b071a751a45195a0a490a370b170a17098409540a31050b7a095b175a175a7b4a0b4b0a4b071a45184b0a490a470a170b5409540b0a5a095b1759053a0528432b071b5409540a295b17592539053b0725341b540954042b7b28784939053985285324371b07150718721327021707310)) = box27654_12_gram41_run0 := by decide +kernel

private def box27654_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram41_run0.bind (run row27654Orientation.signs 32 0x40a940b8b0a5a095a475a7b4a0b480948493a753905384b1b571b071a751a45195a0a490a370b170a17098409540a31050b7a095b175a175a7b4a0b4b0a4b071a45184b0a490a470a170))).map Grid.toRows)
private def box27654_12_gram41_run32 : Option (Grid 12) := box27654_12_gram41_run32Rows.map Grid.ofRows
private theorem box27654_12_gram41_run32_eq : (box27654_12_gram41_run0.bind (run row27654Orientation.signs 32 0x40a940b8b0a5a095a475a7b4a0b480948493a753905384b1b571b071a751a45195a0a490a370b170a17098409540a31050b7a095b175a175a7b4a0b4b0a4b071a45184b0a490a470a170)) = box27654_12_gram41_run32 := by decide +kernel

private def box27654_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram41_run32.bind (run row27654Orientation.signs 5 0x40a940b8b0a5a095a475))).map Grid.toRows)
private def box27654_12_gram41_run64 : Option (Grid 12) := box27654_12_gram41_run64Rows.map Grid.ofRows
private theorem box27654_12_gram41_run64_eq : (box27654_12_gram41_run32.bind (run row27654Orientation.signs 5 0x40a940b8b0a5a095a475)) = box27654_12_gram41_run64 := by decide +kernel

private theorem box27654_12_gram41_run : box27654_12_gram37_right.bind (run row27654Orientation.signs 69 0x40a940b8b0a5a095a475a7b4a0b480948493a753905384b1b571b071a751a45195a0a490a370b170a17098409540a31050b7a095b175a175a7b4a0b4b0a4b071a45184b0a490a470a170b5409540b0a5a095b1759053a0528432b071b5409540a295b17592539053b0725341b540954042b7b28784939053985285324371b07150718721327021707310) = box27654_12_gram41_run64 :=
  run_from_eq row27654Orientation.signs 32 37 0x40a940b8b0a5a095a475a7b4a0b480948493a753905384b1b571b071a751a45195a0a490a370b170a17098409540a31050b7a095b175a175a7b4a0b4b0a4b071a45184b0a490a470a170b5409540b0a5a095b1759053a0528432b071b5409540a295b17592539053b0725341b540954042b7b28784939053985285324371b07150718721327021707310 box27654_12_gram41_run0_eq (run_from_eq row27654Orientation.signs 32 5 0x40a940b8b0a5a095a475a7b4a0b480948493a753905384b1b571b071a751a45195a0a490a370b170a17098409540a31050b7a095b175a175a7b4a0b4b0a4b071a45184b0a490a470a170 box27654_12_gram41_run32_eq (box27654_12_gram41_run64_eq))

def box27654_12_gram41 : Tree 12 := .close 69 0x40a940b8b0a5a095a475a7b4a0b480948493a753905384b1b571b071a751a45195a0a490a370b170a17098409540a31050b7a095b175a175a7b4a0b4b0a4b071a45184b0a490a470a170b5409540b0a5a095b1759053a0528432b071b5409540a295b17592539053b0725341b540954042b7b28784939053985285324371b07150718721327021707310
private theorem box27654_12_gram41_checked : box27654_12_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram41_run (by decide +kernel)

def box27654_12_gram37 : Tree 12 := .split 14 0xb175b5409540b071b175b072734153414350b2875471507187212170 0 7 (103105688719167) box27654_12_gram38 box27654_12_gram41
private theorem box27654_12_gram37_checked : box27654_12_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram37_run box27654_12_gram37_left_eq box27654_12_gram37_right_eq box27654_12_gram38_checked box27654_12_gram41_checked

private def box27654_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram36_right.bind (run row27654Orientation.signs 2 0x54715071))).map Grid.toRows)
private def box27654_12_gram42_run0 : Option (Grid 12) := box27654_12_gram42_run0Rows.map Grid.ofRows
private theorem box27654_12_gram42_run0_eq : (box27654_12_gram36_right.bind (run row27654Orientation.signs 2 0x54715071)) = box27654_12_gram42_run0 := by decide +kernel

private theorem box27654_12_gram42_run : box27654_12_gram36_right.bind (run row27654Orientation.signs 2 0x54715071) = box27654_12_gram42_run0 :=
  box27654_12_gram42_run0_eq

private def box27654_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram42_run0 0 0 0 7 (103105688719167) false).map Grid.toRows)
private def box27654_12_gram42_left : Option (Grid 12) := box27654_12_gram42_leftRows.map Grid.ofRows
private theorem box27654_12_gram42_left_eq : splitChild? row27654Orientation.signs box27654_12_gram42_run0 0 0 0 7 (103105688719167) false = box27654_12_gram42_left := by decide +kernel

private def box27654_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram42_run0 0 0 0 7 (103105688719167) true).map Grid.toRows)
private def box27654_12_gram42_right : Option (Grid 12) := box27654_12_gram42_rightRows.map Grid.ofRows
private theorem box27654_12_gram42_right_eq : splitChild? row27654Orientation.signs box27654_12_gram42_run0 0 0 0 7 (103105688719167) true = box27654_12_gram42_right := by decide +kernel

private def box27654_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram42_left.bind (run row27654Orientation.signs 31 0xb0a4b084849380734371a4519841872184b0a150984091407310b0a5a0958493a0525071734184214270435021509540431042b7b287b074507480724071))).map Grid.toRows)
private def box27654_12_gram43_run0 : Option (Grid 12) := box27654_12_gram43_run0Rows.map Grid.ofRows
private theorem box27654_12_gram43_run0_eq : (box27654_12_gram42_left.bind (run row27654Orientation.signs 31 0xb0a4b084849380734371a4519841872184b0a150984091407310b0a5a0958493a0525071734184214270435021509540431042b7b287b074507480724071)) = box27654_12_gram43_run0 := by decide +kernel

private theorem box27654_12_gram43_run : box27654_12_gram42_left.bind (run row27654Orientation.signs 31 0xb0a4b084849380734371a4519841872184b0a150984091407310b0a5a0958493a0525071734184214270435021509540431042b7b287b074507480724071) = box27654_12_gram43_run0 :=
  box27654_12_gram43_run0_eq

def box27654_12_gram43 : Tree 12 := .close 31 0xb0a4b084849380734371a4519841872184b0a150984091407310b0a5a0958493a0525071734184214270435021509540431042b7b287b074507480724071
private theorem box27654_12_gram43_checked : box27654_12_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram43_run (by decide +kernel)

private def box27654_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram42_right.bind (run row27654Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27654_12_gram44_run0 : Option (Grid 12) := box27654_12_gram44_run0Rows.map Grid.ofRows
private theorem box27654_12_gram44_run0_eq : (box27654_12_gram42_right.bind (run row27654Orientation.signs 1 0x7310)) = box27654_12_gram44_run0 := by decide +kernel

private theorem box27654_12_gram44_run : box27654_12_gram42_right.bind (run row27654Orientation.signs 1 0x7310) = box27654_12_gram44_run0 :=
  box27654_12_gram44_run0_eq

private def box27654_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram44_run0 0 0 1 7 (-84286638039996) false).map Grid.toRows)
private def box27654_12_gram44_left : Option (Grid 12) := box27654_12_gram44_leftRows.map Grid.ofRows
private theorem box27654_12_gram44_left_eq : splitChild? row27654Orientation.signs box27654_12_gram44_run0 0 0 1 7 (-84286638039996) false = box27654_12_gram44_left := by decide +kernel

private def box27654_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram44_run0 0 0 1 7 (-84286638039996) true).map Grid.toRows)
private def box27654_12_gram44_right : Option (Grid 12) := box27654_12_gram44_rightRows.map Grid.ofRows
private theorem box27654_12_gram44_right_eq : splitChild? row27654Orientation.signs box27654_12_gram44_run0 0 0 1 7 (-84286638039996) true = box27654_12_gram44_right := by decide +kernel

private def box27654_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram44_left.bind (run row27654Orientation.signs 31 0x10baa095b071507150b7b175b0a4b071a451a150b540b0a5a095b175a052b071b5409540a295b17592539053b072534143509540b2875471507187212170))).map Grid.toRows)
private def box27654_12_gram45_run0 : Option (Grid 12) := box27654_12_gram45_run0Rows.map Grid.ofRows
private theorem box27654_12_gram45_run0_eq : (box27654_12_gram44_left.bind (run row27654Orientation.signs 31 0x10baa095b071507150b7b175b0a4b071a451a150b540b0a5a095b175a052b071b5409540a295b17592539053b072534143509540b2875471507187212170)) = box27654_12_gram45_run0 := by decide +kernel

private theorem box27654_12_gram45_run : box27654_12_gram44_left.bind (run row27654Orientation.signs 31 0x10baa095b071507150b7b175b0a4b071a451a150b540b0a5a095b175a052b071b5409540a295b17592539053b072534143509540b2875471507187212170) = box27654_12_gram45_run0 :=
  box27654_12_gram45_run0_eq

def box27654_12_gram45 : Tree 12 := .close 31 0x10baa095b071507150b7b175b0a4b071a451a150b540b0a5a095b175a052b071b5409540a295b17592539053b072534143509540b2875471507187212170
private theorem box27654_12_gram45_checked : box27654_12_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram45_run (by decide +kernel)

private def box27654_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram44_right.bind (run row27654Orientation.signs 28 0xa095a0b4b0848493807390539852a052843243715071a45173418721852142703270735043504250215095404310b0745074547150714071))).map Grid.toRows)
private def box27654_12_gram46_run0 : Option (Grid 12) := box27654_12_gram46_run0Rows.map Grid.ofRows
private theorem box27654_12_gram46_run0_eq : (box27654_12_gram44_right.bind (run row27654Orientation.signs 28 0xa095a0b4b0848493807390539852a052843243715071a45173418721852142703270735043504250215095404310b0745074547150714071)) = box27654_12_gram46_run0 := by decide +kernel

private theorem box27654_12_gram46_run : box27654_12_gram44_right.bind (run row27654Orientation.signs 28 0xa095a0b4b0848493807390539852a052843243715071a45173418721852142703270735043504250215095404310b0745074547150714071) = box27654_12_gram46_run0 :=
  box27654_12_gram46_run0_eq

def box27654_12_gram46 : Tree 12 := .close 28 0xa095a0b4b0848493807390539852a052843243715071a45173418721852142703270735043504250215095404310b0745074547150714071
private theorem box27654_12_gram46_checked : box27654_12_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram46_run (by decide +kernel)

def box27654_12_gram44 : Tree 12 := .split 1 0x7310 1 7 (-84286638039996) box27654_12_gram45 box27654_12_gram46
private theorem box27654_12_gram44_checked : box27654_12_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram44_run box27654_12_gram44_left_eq box27654_12_gram44_right_eq box27654_12_gram45_checked box27654_12_gram46_checked

def box27654_12_gram42 : Tree 12 := .split 2 0x54715071 0 7 (103105688719167) box27654_12_gram43 box27654_12_gram44
private theorem box27654_12_gram42_checked : box27654_12_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram42_run box27654_12_gram42_left_eq box27654_12_gram42_right_eq box27654_12_gram43_checked box27654_12_gram44_checked

def box27654_12_gram36 : Tree 12 := .split 0 0x0 1 7 (-88724982390422) box27654_12_gram37 box27654_12_gram42
private theorem box27654_12_gram36_checked : box27654_12_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram36_run box27654_12_gram36_left_eq box27654_12_gram36_right_eq box27654_12_gram37_checked box27654_12_gram42_checked

private def box27654_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram35_right.bind (run row27654Orientation.signs 5 0xb072b287b07487212170))).map Grid.toRows)
private def box27654_12_gram47_run0 : Option (Grid 12) := box27654_12_gram47_run0Rows.map Grid.ofRows
private theorem box27654_12_gram47_run0_eq : (box27654_12_gram35_right.bind (run row27654Orientation.signs 5 0xb072b287b07487212170)) = box27654_12_gram47_run0 := by decide +kernel

private theorem box27654_12_gram47_run : box27654_12_gram35_right.bind (run row27654Orientation.signs 5 0xb072b287b07487212170) = box27654_12_gram47_run0 :=
  box27654_12_gram47_run0_eq

private def box27654_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram47_run0 0 0 1 7 (-88724982390422) false).map Grid.toRows)
private def box27654_12_gram47_left : Option (Grid 12) := box27654_12_gram47_leftRows.map Grid.ofRows
private theorem box27654_12_gram47_left_eq : splitChild? row27654Orientation.signs box27654_12_gram47_run0 0 0 1 7 (-88724982390422) false = box27654_12_gram47_left := by decide +kernel

private def box27654_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram47_run0 0 0 1 7 (-88724982390422) true).map Grid.toRows)
private def box27654_12_gram47_right : Option (Grid 12) := box27654_12_gram47_rightRows.map Grid.ofRows
private theorem box27654_12_gram47_right_eq : splitChild? row27654Orientation.signs box27654_12_gram47_run0 0 0 1 7 (-88724982390422) true = box27654_12_gram47_right := by decide +kernel

private def box27654_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram47_left.bind (run row27654Orientation.signs 27 0xa451a490a15050a940a9a095a475a175a7b4a0b49053b071a751a451a490a470a1709540a095b175905353414350b540954054715071))).map Grid.toRows)
private def box27654_12_gram48_run0 : Option (Grid 12) := box27654_12_gram48_run0Rows.map Grid.ofRows
private theorem box27654_12_gram48_run0_eq : (box27654_12_gram47_left.bind (run row27654Orientation.signs 27 0xa451a490a15050a940a9a095a475a175a7b4a0b49053b071a751a451a490a470a1709540a095b175905353414350b540954054715071)) = box27654_12_gram48_run0 := by decide +kernel

private theorem box27654_12_gram48_run : box27654_12_gram47_left.bind (run row27654Orientation.signs 27 0xa451a490a15050a940a9a095a475a175a7b4a0b49053b071a751a451a490a470a1709540a095b175905353414350b540954054715071) = box27654_12_gram48_run0 :=
  box27654_12_gram48_run0_eq

def box27654_12_gram48 : Tree 12 := .close 27 0xa451a490a15050a940a9a095a475a175a7b4a0b49053b071a751a451a490a470a1709540a095b175905353414350b540954054715071
private theorem box27654_12_gram48_checked : box27654_12_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram48_run (by decide +kernel)

private def box27654_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram47_right.bind (run row27654Orientation.signs 6 0x534143509540b17454715071))).map Grid.toRows)
private def box27654_12_gram49_run0 : Option (Grid 12) := box27654_12_gram49_run0Rows.map Grid.ofRows
private theorem box27654_12_gram49_run0_eq : (box27654_12_gram47_right.bind (run row27654Orientation.signs 6 0x534143509540b17454715071)) = box27654_12_gram49_run0 := by decide +kernel

private theorem box27654_12_gram49_run : box27654_12_gram47_right.bind (run row27654Orientation.signs 6 0x534143509540b17454715071) = box27654_12_gram49_run0 :=
  box27654_12_gram49_run0_eq

private def box27654_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram49_run0 0 0 0 7 (113394543344565) false).map Grid.toRows)
private def box27654_12_gram49_left : Option (Grid 12) := box27654_12_gram49_leftRows.map Grid.ofRows
private theorem box27654_12_gram49_left_eq : splitChild? row27654Orientation.signs box27654_12_gram49_run0 0 0 0 7 (113394543344565) false = box27654_12_gram49_left := by decide +kernel

private def box27654_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram49_run0 0 0 0 7 (113394543344565) true).map Grid.toRows)
private def box27654_12_gram49_right : Option (Grid 12) := box27654_12_gram49_rightRows.map Grid.ofRows
private theorem box27654_12_gram49_right_eq : splitChild? row27654Orientation.signs box27654_12_gram49_run0 0 0 0 7 (113394543344565) true = box27654_12_gram49_right := by decide +kernel

private theorem box27654_12_gram50_run : box27654_12_gram49_left.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram49_left :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram49_left

private def box27654_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram49_left 0 0 1 7 (-84286638039996) false).map Grid.toRows)
private def box27654_12_gram50_left : Option (Grid 12) := box27654_12_gram50_leftRows.map Grid.ofRows
private theorem box27654_12_gram50_left_eq : splitChild? row27654Orientation.signs box27654_12_gram49_left 0 0 1 7 (-84286638039996) false = box27654_12_gram50_left := by decide +kernel

private def box27654_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram49_left 0 0 1 7 (-84286638039996) true).map Grid.toRows)
private def box27654_12_gram50_right : Option (Grid 12) := box27654_12_gram50_rightRows.map Grid.ofRows
private theorem box27654_12_gram50_right_eq : splitChild? row27654Orientation.signs box27654_12_gram49_left 0 0 1 7 (-84286638039996) true = box27654_12_gram50_right := by decide +kernel

private def box27654_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram50_left.bind (run row27654Orientation.signs 32 0xa974a7549783a7b187b1a751a451a490b17097507350a1509840954050b7a095b175a175a7b4a0b4b0a4b571a451b54184b0a490b170a1509540b0a5a495a0958493905384325341b540954042b7905354714371b0715071734132707310))).map Grid.toRows)
private def box27654_12_gram51_run0 : Option (Grid 12) := box27654_12_gram51_run0Rows.map Grid.ofRows
private theorem box27654_12_gram51_run0_eq : (box27654_12_gram50_left.bind (run row27654Orientation.signs 32 0xa974a7549783a7b187b1a751a451a490b17097507350a1509840954050b7a095b175a175a7b4a0b4b0a4b571a451b54184b0a490b170a1509540b0a5a495a0958493905384325341b540954042b7905354714371b0715071734132707310)) = box27654_12_gram51_run0 := by decide +kernel

private def box27654_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram51_run0.bind (run row27654Orientation.signs 15 0xa974a7549783a7b187b1a751a451a490b17097507350a1509840954050b7))).map Grid.toRows)
private def box27654_12_gram51_run32 : Option (Grid 12) := box27654_12_gram51_run32Rows.map Grid.ofRows
private theorem box27654_12_gram51_run32_eq : (box27654_12_gram51_run0.bind (run row27654Orientation.signs 15 0xa974a7549783a7b187b1a751a451a490b17097507350a1509840954050b7)) = box27654_12_gram51_run32 := by decide +kernel

private theorem box27654_12_gram51_run : box27654_12_gram50_left.bind (run row27654Orientation.signs 47 0xa974a7549783a7b187b1a751a451a490b17097507350a1509840954050b7a095b175a175a7b4a0b4b0a4b571a451b54184b0a490b170a1509540b0a5a495a0958493905384325341b540954042b7905354714371b0715071734132707310) = box27654_12_gram51_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0xa974a7549783a7b187b1a751a451a490b17097507350a1509840954050b7a095b175a175a7b4a0b4b0a4b571a451b54184b0a490b170a1509540b0a5a495a0958493905384325341b540954042b7905354714371b0715071734132707310 box27654_12_gram51_run0_eq (box27654_12_gram51_run32_eq)

def box27654_12_gram51 : Tree 12 := .close 47 0xa974a7549783a7b187b1a751a451a490b17097507350a1509840954050b7a095b175a175a7b4a0b4b0a4b571a451b54184b0a490b170a1509540b0a5a495a0958493905384325341b540954042b7905354714371b0715071734132707310
private theorem box27654_12_gram51_checked : box27654_12_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram51_run (by decide +kernel)

private def box27654_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram50_right.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a0958094b98390538052b57184715071854198b084b0b170b9409540b930b31050b7b0a5a09584758493b98390539852843287b1b5718571b071b5409540b31085b742b750b7b175b0a485939852b35287b1a451b170a150b540b0a5a0959053a0528532b5409540a29592539053534132704350954090535471b07150717341))).map Grid.toRows)
private def box27654_12_gram52_run0 : Option (Grid 12) := box27654_12_gram52_run0Rows.map Grid.ofRows
private theorem box27654_12_gram52_run0_eq : (box27654_12_gram50_right.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a0958094b98390538052b57184715071854198b084b0b170b9409540b930b31050b7b0a5a09584758493b98390539852843287b1b5718571b071b5409540b31085b742b750b7b175b0a485939852b35287b1a451b170a150b540b0a5a0959053a0528532b5409540a29592539053534132704350954090535471b07150717341)) = box27654_12_gram52_run0 := by decide +kernel

private def box27654_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram52_run0.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a0958094b98390538052b57184715071854198b084b0b170b9409540b930b31050b7b0a5a09584758493b98390539852843287b1b5718571b071b5409540b310))).map Grid.toRows)
private def box27654_12_gram52_run32 : Option (Grid 12) := box27654_12_gram52_run32Rows.map Grid.ofRows
private theorem box27654_12_gram52_run32_eq : (box27654_12_gram52_run0.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a0958094b98390538052b57184715071854198b084b0b170b9409540b930b31050b7b0a5a09584758493b98390539852843287b1b5718571b071b5409540b310)) = box27654_12_gram52_run32 := by decide +kernel

private def box27654_12_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram52_run32.bind (run row27654Orientation.signs 3 0xb098b9a5b0a5))).map Grid.toRows)
private def box27654_12_gram52_run64 : Option (Grid 12) := box27654_12_gram52_run64Rows.map Grid.ofRows
private theorem box27654_12_gram52_run64_eq : (box27654_12_gram52_run32.bind (run row27654Orientation.signs 3 0xb098b9a5b0a5)) = box27654_12_gram52_run64 := by decide +kernel

private theorem box27654_12_gram52_run : box27654_12_gram50_right.bind (run row27654Orientation.signs 67 0xb098b9a5b0a5a0958094b98390538052b57184715071854198b084b0b170b9409540b930b31050b7b0a5a09584758493b98390539852843287b1b5718571b071b5409540b31085b742b750b7b175b0a485939852b35287b1a451b170a150b540b0a5a0959053a0528532b5409540a29592539053534132704350954090535471b07150717341) = box27654_12_gram52_run64 :=
  run_from_eq row27654Orientation.signs 32 35 0xb098b9a5b0a5a0958094b98390538052b57184715071854198b084b0b170b9409540b930b31050b7b0a5a09584758493b98390539852843287b1b5718571b071b5409540b31085b742b750b7b175b0a485939852b35287b1a451b170a150b540b0a5a0959053a0528532b5409540a29592539053534132704350954090535471b07150717341 box27654_12_gram52_run0_eq (run_from_eq row27654Orientation.signs 32 3 0xb098b9a5b0a5a0958094b98390538052b57184715071854198b084b0b170b9409540b930b31050b7b0a5a09584758493b98390539852843287b1b5718571b071b5409540b310 box27654_12_gram52_run32_eq (box27654_12_gram52_run64_eq))

def box27654_12_gram52 : Tree 12 := .close 67 0xb098b9a5b0a5a0958094b98390538052b57184715071854198b084b0b170b9409540b930b31050b7b0a5a09584758493b98390539852843287b1b5718571b071b5409540b31085b742b750b7b175b0a485939852b35287b1a451b170a150b540b0a5a0959053a0528532b5409540a29592539053534132704350954090535471b07150717341
private theorem box27654_12_gram52_checked : box27654_12_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram52_run (by decide +kernel)

def box27654_12_gram50 : Tree 12 := .split 0 0x0 1 7 (-84286638039996) box27654_12_gram51 box27654_12_gram52
private theorem box27654_12_gram50_checked : box27654_12_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram50_run box27654_12_gram50_left_eq box27654_12_gram50_right_eq box27654_12_gram51_checked box27654_12_gram52_checked

private def box27654_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram49_right.bind (run row27654Orientation.signs 32 0x41a5a475a175a7b4a174a754a7b1a751a451a490a15050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a150954050b7b0a5a095b175a0b49053a451a150b5409540b0a5a095905353414350b54095409053b0715071))).map Grid.toRows)
private def box27654_12_gram53_run0 : Option (Grid 12) := box27654_12_gram53_run0Rows.map Grid.ofRows
private theorem box27654_12_gram53_run0_eq : (box27654_12_gram49_right.bind (run row27654Orientation.signs 32 0x41a5a475a175a7b4a174a754a7b1a751a451a490a15050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a150954050b7b0a5a095b175a0b49053a451a150b5409540b0a5a095905353414350b54095409053b0715071)) = box27654_12_gram53_run0 := by decide +kernel

private def box27654_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram53_run0.bind (run row27654Orientation.signs 13 0x41a5a475a175a7b4a174a754a7b1a751a451a490a15050a950b7))).map Grid.toRows)
private def box27654_12_gram53_run32 : Option (Grid 12) := box27654_12_gram53_run32Rows.map Grid.ofRows
private theorem box27654_12_gram53_run32_eq : (box27654_12_gram53_run0.bind (run row27654Orientation.signs 13 0x41a5a475a175a7b4a174a754a7b1a751a451a490a15050a950b7)) = box27654_12_gram53_run32 := by decide +kernel

private theorem box27654_12_gram53_run : box27654_12_gram49_right.bind (run row27654Orientation.signs 45 0x41a5a475a175a7b4a174a754a7b1a751a451a490a15050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a150954050b7b0a5a095b175a0b49053a451a150b5409540b0a5a095905353414350b54095409053b0715071) = box27654_12_gram53_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0x41a5a475a175a7b4a174a754a7b1a751a451a490a15050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a150954050b7b0a5a095b175a0b49053a451a150b5409540b0a5a095905353414350b54095409053b0715071 box27654_12_gram53_run0_eq (box27654_12_gram53_run32_eq)

def box27654_12_gram53 : Tree 12 := .close 45 0x41a5a475a175a7b4a174a754a7b1a751a451a490a15050a950b7b0a5a095a175a0b49053a7b1b571b071a451b170a150954050b7b0a5a095b175a0b49053a451a150b5409540b0a5a095905353414350b54095409053b0715071
private theorem box27654_12_gram53_checked : box27654_12_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram53_run (by decide +kernel)

def box27654_12_gram49 : Tree 12 := .split 6 0x534143509540b17454715071 0 7 (113394543344565) box27654_12_gram50 box27654_12_gram53
private theorem box27654_12_gram49_checked : box27654_12_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram49_run box27654_12_gram49_left_eq box27654_12_gram49_right_eq box27654_12_gram50_checked box27654_12_gram53_checked

def box27654_12_gram47 : Tree 12 := .split 5 0xb072b287b07487212170 1 7 (-88724982390422) box27654_12_gram48 box27654_12_gram49
private theorem box27654_12_gram47_checked : box27654_12_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram47_run box27654_12_gram47_left_eq box27654_12_gram47_right_eq box27654_12_gram48_checked box27654_12_gram49_checked

def box27654_12_gram35 : Tree 12 := .split 0 0x0 0 7 (108250116031866) box27654_12_gram36 box27654_12_gram47
theorem box27654_12_gram35_checked : box27654_12_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram35_run box27654_12_gram35_left_eq box27654_12_gram35_right_eq box27654_12_gram36_checked box27654_12_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
