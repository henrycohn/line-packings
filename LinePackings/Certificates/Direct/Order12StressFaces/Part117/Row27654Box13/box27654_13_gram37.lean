module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box13.Bounds

/-! # Gram checks for row 27654 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram36_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_13_gram37_run0 : Option (Grid 12) := box27654_13_gram37_run0Rows.map Grid.ofRows
private theorem box27654_13_gram37_run0_eq : (box27654_13_gram36_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_13_gram37_run0 := by decide +kernel

private theorem box27654_13_gram37_run : box27654_13_gram36_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_13_gram37_run0 :=
  box27654_13_gram37_run0_eq

private def box27654_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram37_run0 0 0 0 7 (109218515763106) false).map Grid.toRows)
private def box27654_13_gram37_left : Option (Grid 12) := box27654_13_gram37_leftRows.map Grid.ofRows
private theorem box27654_13_gram37_left_eq : splitChild? row27654Orientation.signs box27654_13_gram37_run0 0 0 0 7 (109218515763106) false = box27654_13_gram37_left := by decide +kernel

private def box27654_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram37_run0 0 0 0 7 (109218515763106) true).map Grid.toRows)
private def box27654_13_gram37_right : Option (Grid 12) := box27654_13_gram37_rightRows.map Grid.ofRows
private theorem box27654_13_gram37_right_eq : splitChild? row27654Orientation.signs box27654_13_gram37_run0 0 0 0 7 (109218515763106) true = box27654_13_gram37_right := by decide +kernel

private def box27654_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram37_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_13_gram38_run0 : Option (Grid 12) := box27654_13_gram38_run0Rows.map Grid.ofRows
private theorem box27654_13_gram38_run0_eq : (box27654_13_gram37_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_13_gram38_run0 := by decide +kernel

private theorem box27654_13_gram38_run : box27654_13_gram37_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_13_gram38_run0 :=
  box27654_13_gram38_run0_eq

private def box27654_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram38_run0 0 0 1 7 (-88366808158273) false).map Grid.toRows)
private def box27654_13_gram38_left : Option (Grid 12) := box27654_13_gram38_leftRows.map Grid.ofRows
private theorem box27654_13_gram38_left_eq : splitChild? row27654Orientation.signs box27654_13_gram38_run0 0 0 1 7 (-88366808158273) false = box27654_13_gram38_left := by decide +kernel

private def box27654_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram38_run0 0 0 1 7 (-88366808158273) true).map Grid.toRows)
private def box27654_13_gram38_right : Option (Grid 12) := box27654_13_gram38_rightRows.map Grid.ofRows
private theorem box27654_13_gram38_right_eq : splitChild? row27654Orientation.signs box27654_13_gram38_run0 0 0 1 7 (-88366808158273) true = box27654_13_gram38_right := by decide +kernel

private def box27654_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram38_left.bind (run row27654Orientation.signs 7 0xb072534143509540b28754715071))).map Grid.toRows)
private def box27654_13_gram39_run0 : Option (Grid 12) := box27654_13_gram39_run0Rows.map Grid.ofRows
private theorem box27654_13_gram39_run0_eq : (box27654_13_gram38_left.bind (run row27654Orientation.signs 7 0xb072534143509540b28754715071)) = box27654_13_gram39_run0 := by decide +kernel

private theorem box27654_13_gram39_run : box27654_13_gram38_left.bind (run row27654Orientation.signs 7 0xb072534143509540b28754715071) = box27654_13_gram39_run0 :=
  box27654_13_gram39_run0_eq

private def box27654_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram39_run0 0 0 0 7 (104178788699069) false).map Grid.toRows)
private def box27654_13_gram39_left : Option (Grid 12) := box27654_13_gram39_leftRows.map Grid.ofRows
private theorem box27654_13_gram39_left_eq : splitChild? row27654Orientation.signs box27654_13_gram39_run0 0 0 0 7 (104178788699069) false = box27654_13_gram39_left := by decide +kernel

private def box27654_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram39_run0 0 0 0 7 (104178788699069) true).map Grid.toRows)
private def box27654_13_gram39_right : Option (Grid 12) := box27654_13_gram39_rightRows.map Grid.ofRows
private theorem box27654_13_gram39_right_eq : splitChild? row27654Orientation.signs box27654_13_gram39_run0 0 0 0 7 (104178788699069) true = box27654_13_gram39_right := by decide +kernel

private def box27654_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram39_left.bind (run row27654Orientation.signs 14 0xb540b0729852734142b7b287925380728532b0718721327021707310))).map Grid.toRows)
private def box27654_13_gram40_run0 : Option (Grid 12) := box27654_13_gram40_run0Rows.map Grid.ofRows
private theorem box27654_13_gram40_run0_eq : (box27654_13_gram39_left.bind (run row27654Orientation.signs 14 0xb540b0729852734142b7b287925380728532b0718721327021707310)) = box27654_13_gram40_run0 := by decide +kernel

private theorem box27654_13_gram40_run : box27654_13_gram39_left.bind (run row27654Orientation.signs 14 0xb540b0729852734142b7b287925380728532b0718721327021707310) = box27654_13_gram40_run0 :=
  box27654_13_gram40_run0_eq

private def box27654_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram40_run0 0 0 1 7 (-92701416447983) false).map Grid.toRows)
private def box27654_13_gram40_left : Option (Grid 12) := box27654_13_gram40_leftRows.map Grid.ofRows
private theorem box27654_13_gram40_left_eq : splitChild? row27654Orientation.signs box27654_13_gram40_run0 0 0 1 7 (-92701416447983) false = box27654_13_gram40_left := by decide +kernel

private def box27654_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram40_run0 0 0 1 7 (-92701416447983) true).map Grid.toRows)
private def box27654_13_gram40_right : Option (Grid 12) := box27654_13_gram40_rightRows.map Grid.ofRows
private theorem box27654_13_gram40_right_eq : splitChild? row27654Orientation.signs box27654_13_gram40_run0 0 0 1 7 (-92701416447983) true = box27654_13_gram40_right := by decide +kernel

private def box27654_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram40_left.bind (run row27654Orientation.signs 32 0x41a5a175a7b4a174a754a751a451a490a170a095a0b4b08490538471b071a451534184909540a495b17584939053985285328432547143715071872132707310))).map Grid.toRows)
private def box27654_13_gram41_run0 : Option (Grid 12) := box27654_13_gram41_run0Rows.map Grid.ofRows
private theorem box27654_13_gram41_run0_eq : (box27654_13_gram40_left.bind (run row27654Orientation.signs 32 0x41a5a175a7b4a174a754a751a451a490a170a095a0b4b08490538471b071a451534184909540a495b17584939053985285328432547143715071872132707310)) = box27654_13_gram41_run0 := by decide +kernel

private theorem box27654_13_gram41_run : box27654_13_gram40_left.bind (run row27654Orientation.signs 32 0x41a5a175a7b4a174a754a751a451a490a170a095a0b4b08490538471b071a451534184909540a495b17584939053985285328432547143715071872132707310) = box27654_13_gram41_run0 :=
  box27654_13_gram41_run0_eq

def box27654_13_gram41 : Tree 12 := .close 32 0x41a5a175a7b4a174a754a751a451a490a170a095a0b4b08490538471b071a451534184909540a495b17584939053985285328432547143715071872132707310
private theorem box27654_13_gram41_checked : box27654_13_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram41_run (by decide +kernel)

private def box27654_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram40_right.bind (run row27654Orientation.signs 32 0x80b48094b0844071405184b050a950b7a0b4b0a4b084a45184b0a4908490a150b5409540b0a5a495a09590539852b0719540b1759253905353413270b5409540849390538432547143715071))).map Grid.toRows)
private def box27654_13_gram42_run0 : Option (Grid 12) := box27654_13_gram42_run0Rows.map Grid.ofRows
private theorem box27654_13_gram42_run0_eq : (box27654_13_gram40_right.bind (run row27654Orientation.signs 32 0x80b48094b0844071405184b050a950b7a0b4b0a4b084a45184b0a4908490a150b5409540b0a5a495a09590539852b0719540b1759253905353413270b5409540849390538432547143715071)) = box27654_13_gram42_run0 := by decide +kernel

private def box27654_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram42_run0.bind (run row27654Orientation.signs 6 0x80b48094b0844071405184b0))).map Grid.toRows)
private def box27654_13_gram42_run32 : Option (Grid 12) := box27654_13_gram42_run32Rows.map Grid.ofRows
private theorem box27654_13_gram42_run32_eq : (box27654_13_gram42_run0.bind (run row27654Orientation.signs 6 0x80b48094b0844071405184b0)) = box27654_13_gram42_run32 := by decide +kernel

private theorem box27654_13_gram42_run : box27654_13_gram40_right.bind (run row27654Orientation.signs 38 0x80b48094b0844071405184b050a950b7a0b4b0a4b084a45184b0a4908490a150b5409540b0a5a495a09590539852b0719540b1759253905353413270b5409540849390538432547143715071) = box27654_13_gram42_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x80b48094b0844071405184b050a950b7a0b4b0a4b084a45184b0a4908490a150b5409540b0a5a495a09590539852b0719540b1759253905353413270b5409540849390538432547143715071 box27654_13_gram42_run0_eq (box27654_13_gram42_run32_eq)

def box27654_13_gram42 : Tree 12 := .close 38 0x80b48094b0844071405184b050a950b7a0b4b0a4b084a45184b0a4908490a150b5409540b0a5a495a09590539852b0719540b1759253905353413270b5409540849390538432547143715071
private theorem box27654_13_gram42_checked : box27654_13_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram42_run (by decide +kernel)

def box27654_13_gram40 : Tree 12 := .split 14 0xb540b0729852734142b7b287925380728532b0718721327021707310 1 7 (-92701416447983) box27654_13_gram41 box27654_13_gram42
private theorem box27654_13_gram40_checked : box27654_13_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram40_run box27654_13_gram40_left_eq box27654_13_gram40_right_eq box27654_13_gram41_checked box27654_13_gram42_checked

private def box27654_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram39_right.bind (run row27654Orientation.signs 23 0x10baa095b071954050b7b175b0a49053b071a451b541b170a1709540b0a5a095b1759053b54095409053b0715071))).map Grid.toRows)
private def box27654_13_gram43_run0 : Option (Grid 12) := box27654_13_gram43_run0Rows.map Grid.ofRows
private theorem box27654_13_gram43_run0_eq : (box27654_13_gram39_right.bind (run row27654Orientation.signs 23 0x10baa095b071954050b7b175b0a49053b071a451b541b170a1709540b0a5a095b1759053b54095409053b0715071)) = box27654_13_gram43_run0 := by decide +kernel

private theorem box27654_13_gram43_run : box27654_13_gram39_right.bind (run row27654Orientation.signs 23 0x10baa095b071954050b7b175b0a49053b071a451b541b170a1709540b0a5a095b1759053b54095409053b0715071) = box27654_13_gram43_run0 :=
  box27654_13_gram43_run0_eq

def box27654_13_gram43 : Tree 12 := .close 23 0x10baa095b071954050b7b175b0a49053b071a451b541b170a1709540b0a5a095b1759053b54095409053b0715071
private theorem box27654_13_gram43_checked : box27654_13_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram43_run (by decide +kernel)

def box27654_13_gram39 : Tree 12 := .split 7 0xb072534143509540b28754715071 0 7 (104178788699069) box27654_13_gram40 box27654_13_gram43
private theorem box27654_13_gram39_checked : box27654_13_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram39_run box27654_13_gram39_left_eq box27654_13_gram39_right_eq box27654_13_gram40_checked box27654_13_gram43_checked

private def box27654_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram38_right.bind (run row27654Orientation.signs 2 0x54715071))).map Grid.toRows)
private def box27654_13_gram44_run0 : Option (Grid 12) := box27654_13_gram44_run0Rows.map Grid.ofRows
private theorem box27654_13_gram44_run0_eq : (box27654_13_gram38_right.bind (run row27654Orientation.signs 2 0x54715071)) = box27654_13_gram44_run0 := by decide +kernel

private theorem box27654_13_gram44_run : box27654_13_gram38_right.bind (run row27654Orientation.signs 2 0x54715071) = box27654_13_gram44_run0 :=
  box27654_13_gram44_run0_eq

private def box27654_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram44_run0 0 0 0 7 (104178788699069) false).map Grid.toRows)
private def box27654_13_gram44_left : Option (Grid 12) := box27654_13_gram44_leftRows.map Grid.ofRows
private theorem box27654_13_gram44_left_eq : splitChild? row27654Orientation.signs box27654_13_gram44_run0 0 0 0 7 (104178788699069) false = box27654_13_gram44_left := by decide +kernel

private def box27654_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram44_run0 0 0 0 7 (104178788699069) true).map Grid.toRows)
private def box27654_13_gram44_right : Option (Grid 12) := box27654_13_gram44_rightRows.map Grid.ofRows
private theorem box27654_13_gram44_right_eq : splitChild? row27654Orientation.signs box27654_13_gram44_run0 0 0 0 7 (104178788699069) true = box27654_13_gram44_right := by decide +kernel

private def box27654_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram44_left.bind (run row27654Orientation.signs 32 0xb0a4b084849380734371a4519841872184b0a15098407310b0a5a095217484939053a052507173415341842142704350215095409140431042b7b287b07450744071))).map Grid.toRows)
private def box27654_13_gram45_run0 : Option (Grid 12) := box27654_13_gram45_run0Rows.map Grid.ofRows
private theorem box27654_13_gram45_run0_eq : (box27654_13_gram44_left.bind (run row27654Orientation.signs 32 0xb0a4b084849380734371a4519841872184b0a15098407310b0a5a095217484939053a052507173415341842142704350215095409140431042b7b287b07450744071)) = box27654_13_gram45_run0 := by decide +kernel

private def box27654_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram45_run0.bind (run row27654Orientation.signs 1 0xb0a4))).map Grid.toRows)
private def box27654_13_gram45_run32 : Option (Grid 12) := box27654_13_gram45_run32Rows.map Grid.ofRows
private theorem box27654_13_gram45_run32_eq : (box27654_13_gram45_run0.bind (run row27654Orientation.signs 1 0xb0a4)) = box27654_13_gram45_run32 := by decide +kernel

private theorem box27654_13_gram45_run : box27654_13_gram44_left.bind (run row27654Orientation.signs 33 0xb0a4b084849380734371a4519841872184b0a15098407310b0a5a095217484939053a052507173415341842142704350215095409140431042b7b287b07450744071) = box27654_13_gram45_run32 :=
  run_from_eq row27654Orientation.signs 32 1 0xb0a4b084849380734371a4519841872184b0a15098407310b0a5a095217484939053a052507173415341842142704350215095409140431042b7b287b07450744071 box27654_13_gram45_run0_eq (box27654_13_gram45_run32_eq)

def box27654_13_gram45 : Tree 12 := .close 33 0xb0a4b084849380734371a4519841872184b0a15098407310b0a5a095217484939053a052507173415341842142704350215095409140431042b7b287b07450744071
private theorem box27654_13_gram45_checked : box27654_13_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram45_run (by decide +kernel)

private theorem box27654_13_gram46_run : box27654_13_gram44_right.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram44_right :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram44_right

private def box27654_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram44_right 0 0 1 7 (-84032199868563) false).map Grid.toRows)
private def box27654_13_gram46_left : Option (Grid 12) := box27654_13_gram46_leftRows.map Grid.ofRows
private theorem box27654_13_gram46_left_eq : splitChild? row27654Orientation.signs box27654_13_gram44_right 0 0 1 7 (-84032199868563) false = box27654_13_gram46_left := by decide +kernel

private def box27654_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram44_right 0 0 1 7 (-84032199868563) true).map Grid.toRows)
private def box27654_13_gram46_right : Option (Grid 12) := box27654_13_gram46_rightRows.map Grid.ofRows
private theorem box27654_13_gram46_right_eq : splitChild? row27654Orientation.signs box27654_13_gram44_right 0 0 1 7 (-84032199868563) true = box27654_13_gram46_right := by decide +kernel

private def box27654_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram46_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a094b08490538471a451405195a0a4908490a1509840954050a950b7b0a5a095a175a0b49053a7b187b1b5718471b071a45184b0b170a1509540a1b750b7a095b175a0b4b0a487b1b071a751a451b170a150b5409540b0a5a095b17584939053b54095409053b07298528532843243717341534132704350954042b7b2875471b0715071872121707310))).map Grid.toRows)
private def box27654_13_gram47_run0 : Option (Grid 12) := box27654_13_gram47_run0Rows.map Grid.ofRows
private theorem box27654_13_gram47_run0_eq : (box27654_13_gram46_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a094b08490538471a451405195a0a4908490a1509840954050a950b7b0a5a095a175a0b49053a7b187b1b5718471b071a45184b0b170a1509540a1b750b7a095b175a0b4b0a487b1b071a751a451b170a150b5409540b0a5a095b17584939053b54095409053b07298528532843243717341534132704350954042b7b2875471b0715071872121707310)) = box27654_13_gram47_run0 := by decide +kernel

private def box27654_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram47_run0.bind (run row27654Orientation.signs 32 0x80b4b0a4a094b08490538471a451405195a0a4908490a1509840954050a950b7b0a5a095a175a0b49053a7b187b1b5718471b071a45184b0b170a1509540a1b750b7a095b175a0b4b0a487b1b071))).map Grid.toRows)
private def box27654_13_gram47_run32 : Option (Grid 12) := box27654_13_gram47_run32Rows.map Grid.ofRows
private theorem box27654_13_gram47_run32_eq : (box27654_13_gram47_run0.bind (run row27654Orientation.signs 32 0x80b4b0a4a094b08490538471a451405195a0a4908490a1509840954050a950b7b0a5a095a175a0b49053a7b187b1b5718471b071a45184b0b170a1509540a1b750b7a095b175a0b4b0a487b1b071)) = box27654_13_gram47_run32 := by decide +kernel

private def box27654_13_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram47_run32.bind (run row27654Orientation.signs 7 0x80b4b0a4a094b08490538471a451))).map Grid.toRows)
private def box27654_13_gram47_run64 : Option (Grid 12) := box27654_13_gram47_run64Rows.map Grid.ofRows
private theorem box27654_13_gram47_run64_eq : (box27654_13_gram47_run32.bind (run row27654Orientation.signs 7 0x80b4b0a4a094b08490538471a451)) = box27654_13_gram47_run64 := by decide +kernel

private theorem box27654_13_gram47_run : box27654_13_gram46_left.bind (run row27654Orientation.signs 71 0x80b4b0a4a094b08490538471a451405195a0a4908490a1509840954050a950b7b0a5a095a175a0b49053a7b187b1b5718471b071a45184b0b170a1509540a1b750b7a095b175a0b4b0a487b1b071a751a451b170a150b5409540b0a5a095b17584939053b54095409053b07298528532843243717341534132704350954042b7b2875471b0715071872121707310) = box27654_13_gram47_run64 :=
  run_from_eq row27654Orientation.signs 32 39 0x80b4b0a4a094b08490538471a451405195a0a4908490a1509840954050a950b7b0a5a095a175a0b49053a7b187b1b5718471b071a45184b0b170a1509540a1b750b7a095b175a0b4b0a487b1b071a751a451b170a150b5409540b0a5a095b17584939053b54095409053b07298528532843243717341534132704350954042b7b2875471b0715071872121707310 box27654_13_gram47_run0_eq (run_from_eq row27654Orientation.signs 32 7 0x80b4b0a4a094b08490538471a451405195a0a4908490a1509840954050a950b7b0a5a095a175a0b49053a7b187b1b5718471b071a45184b0b170a1509540a1b750b7a095b175a0b4b0a487b1b071 box27654_13_gram47_run32_eq (box27654_13_gram47_run64_eq))

def box27654_13_gram47 : Tree 12 := .close 71 0x80b4b0a4a094b08490538471a451405195a0a4908490a1509840954050a950b7b0a5a095a175a0b49053a7b187b1b5718471b071a45184b0b170a1509540a1b750b7a095b175a0b4b0a487b1b071a751a451b170a150b5409540b0a5a095b17584939053b54095409053b07298528532843243717341534132704350954042b7b2875471b0715071872121707310
private theorem box27654_13_gram47_checked : box27654_13_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram47_run (by decide +kernel)

private def box27654_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram46_right.bind (run row27654Orientation.signs 30 0xa095a0b4b084849390539852a05284325071a45153418521927042703270975073504350925042502150974095404310b07450745471507140717341))).map Grid.toRows)
private def box27654_13_gram48_run0 : Option (Grid 12) := box27654_13_gram48_run0Rows.map Grid.ofRows
private theorem box27654_13_gram48_run0_eq : (box27654_13_gram46_right.bind (run row27654Orientation.signs 30 0xa095a0b4b084849390539852a05284325071a45153418521927042703270975073504350925042502150974095404310b07450745471507140717341)) = box27654_13_gram48_run0 := by decide +kernel

private theorem box27654_13_gram48_run : box27654_13_gram46_right.bind (run row27654Orientation.signs 30 0xa095a0b4b084849390539852a05284325071a45153418521927042703270975073504350925042502150974095404310b07450745471507140717341) = box27654_13_gram48_run0 :=
  box27654_13_gram48_run0_eq

def box27654_13_gram48 : Tree 12 := .close 30 0xa095a0b4b084849390539852a05284325071a45153418521927042703270975073504350925042502150974095404310b07450745471507140717341
private theorem box27654_13_gram48_checked : box27654_13_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram48_run (by decide +kernel)

def box27654_13_gram46 : Tree 12 := .split 0 0x0 1 7 (-84032199868563) box27654_13_gram47 box27654_13_gram48
private theorem box27654_13_gram46_checked : box27654_13_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram46_run box27654_13_gram46_left_eq box27654_13_gram46_right_eq box27654_13_gram47_checked box27654_13_gram48_checked

def box27654_13_gram44 : Tree 12 := .split 2 0x54715071 0 7 (104178788699069) box27654_13_gram45 box27654_13_gram46
private theorem box27654_13_gram44_checked : box27654_13_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram44_run box27654_13_gram44_left_eq box27654_13_gram44_right_eq box27654_13_gram45_checked box27654_13_gram46_checked

def box27654_13_gram38 : Tree 12 := .split 1 0x8072 1 7 (-88366808158273) box27654_13_gram39 box27654_13_gram44
private theorem box27654_13_gram38_checked : box27654_13_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram38_run box27654_13_gram38_left_eq box27654_13_gram38_right_eq box27654_13_gram39_checked box27654_13_gram44_checked

private def box27654_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram37_right.bind (run row27654Orientation.signs 6 0xb0724350b287507187212170))).map Grid.toRows)
private def box27654_13_gram49_run0 : Option (Grid 12) := box27654_13_gram49_run0Rows.map Grid.ofRows
private theorem box27654_13_gram49_run0_eq : (box27654_13_gram37_right.bind (run row27654Orientation.signs 6 0xb0724350b287507187212170)) = box27654_13_gram49_run0 := by decide +kernel

private theorem box27654_13_gram49_run : box27654_13_gram37_right.bind (run row27654Orientation.signs 6 0xb0724350b287507187212170) = box27654_13_gram49_run0 :=
  box27654_13_gram49_run0_eq

private def box27654_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram49_run0 0 0 1 7 (-88366808158273) false).map Grid.toRows)
private def box27654_13_gram49_left : Option (Grid 12) := box27654_13_gram49_leftRows.map Grid.ofRows
private theorem box27654_13_gram49_left_eq : splitChild? row27654Orientation.signs box27654_13_gram49_run0 0 0 1 7 (-88366808158273) false = box27654_13_gram49_left := by decide +kernel

private def box27654_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram49_run0 0 0 1 7 (-88366808158273) true).map Grid.toRows)
private def box27654_13_gram49_right : Option (Grid 12) := box27654_13_gram49_rightRows.map Grid.ofRows
private theorem box27654_13_gram49_right_eq : splitChild? row27654Orientation.signs box27654_13_gram49_run0 0 0 1 7 (-88366808158273) true = box27654_13_gram49_right := by decide +kernel

private def box27654_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram49_left.bind (run row27654Orientation.signs 32 0xa451a490a15050a940a950b7a095a475a175a7b4a0b49053b071a751a451b541a490b170a1709540b0a5a495a095b175a0b49053a45153414031b540954054714371b07150717310))).map Grid.toRows)
private def box27654_13_gram50_run0 : Option (Grid 12) := box27654_13_gram50_run0Rows.map Grid.ofRows
private theorem box27654_13_gram50_run0_eq : (box27654_13_gram49_left.bind (run row27654Orientation.signs 32 0xa451a490a15050a940a950b7a095a475a175a7b4a0b49053b071a751a451b541a490b170a1709540b0a5a495a095b175a0b49053a45153414031b540954054714371b07150717310)) = box27654_13_gram50_run0 := by decide +kernel

private def box27654_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram50_run0.bind (run row27654Orientation.signs 4 0xa451a490a15050a9))).map Grid.toRows)
private def box27654_13_gram50_run32 : Option (Grid 12) := box27654_13_gram50_run32Rows.map Grid.ofRows
private theorem box27654_13_gram50_run32_eq : (box27654_13_gram50_run0.bind (run row27654Orientation.signs 4 0xa451a490a15050a9)) = box27654_13_gram50_run32 := by decide +kernel

private theorem box27654_13_gram50_run : box27654_13_gram49_left.bind (run row27654Orientation.signs 36 0xa451a490a15050a940a950b7a095a475a175a7b4a0b49053b071a751a451b541a490b170a1709540b0a5a495a095b175a0b49053a45153414031b540954054714371b07150717310) = box27654_13_gram50_run32 :=
  run_from_eq row27654Orientation.signs 32 4 0xa451a490a15050a940a950b7a095a475a175a7b4a0b49053b071a751a451b541a490b170a1709540b0a5a495a095b175a0b49053a45153414031b540954054714371b07150717310 box27654_13_gram50_run0_eq (box27654_13_gram50_run32_eq)

def box27654_13_gram50 : Tree 12 := .close 36 0xa451a490a15050a940a950b7a095a475a175a7b4a0b49053b071a751a451b541a490b170a1709540b0a5a495a095b175a0b49053a45153414031b540954054714371b07150717310
private theorem box27654_13_gram50_checked : box27654_13_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram50_run (by decide +kernel)

private def box27654_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram49_right.bind (run row27654Orientation.signs 9 0x954090537341534143509540b17454715071))).map Grid.toRows)
private def box27654_13_gram51_run0 : Option (Grid 12) := box27654_13_gram51_run0Rows.map Grid.ofRows
private theorem box27654_13_gram51_run0_eq : (box27654_13_gram49_right.bind (run row27654Orientation.signs 9 0x954090537341534143509540b17454715071)) = box27654_13_gram51_run0 := by decide +kernel

private theorem box27654_13_gram51_run : box27654_13_gram49_right.bind (run row27654Orientation.signs 9 0x954090537341534143509540b17454715071) = box27654_13_gram51_run0 :=
  box27654_13_gram51_run0_eq

private def box27654_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram51_run0 0 0 0 7 (114258242827143) false).map Grid.toRows)
private def box27654_13_gram51_left : Option (Grid 12) := box27654_13_gram51_leftRows.map Grid.ofRows
private theorem box27654_13_gram51_left_eq : splitChild? row27654Orientation.signs box27654_13_gram51_run0 0 0 0 7 (114258242827143) false = box27654_13_gram51_left := by decide +kernel

private def box27654_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram51_run0 0 0 0 7 (114258242827143) true).map Grid.toRows)
private def box27654_13_gram51_right : Option (Grid 12) := box27654_13_gram51_rightRows.map Grid.ofRows
private theorem box27654_13_gram51_right_eq : splitChild? row27654Orientation.signs box27654_13_gram51_run0 0 0 0 7 (114258242827143) true = box27654_13_gram51_right := by decide +kernel

private def box27654_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram51_left.bind (run row27654Orientation.signs 7 0xb07242b7b2878072872121707310))).map Grid.toRows)
private def box27654_13_gram52_run0 : Option (Grid 12) := box27654_13_gram52_run0Rows.map Grid.ofRows
private theorem box27654_13_gram52_run0_eq : (box27654_13_gram51_left.bind (run row27654Orientation.signs 7 0xb07242b7b2878072872121707310)) = box27654_13_gram52_run0 := by decide +kernel

private theorem box27654_13_gram52_run : box27654_13_gram51_left.bind (run row27654Orientation.signs 7 0xb07242b7b2878072872121707310) = box27654_13_gram52_run0 :=
  box27654_13_gram52_run0_eq

private def box27654_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram52_run0 0 0 1 7 (-84032199868563) false).map Grid.toRows)
private def box27654_13_gram52_left : Option (Grid 12) := box27654_13_gram52_leftRows.map Grid.ofRows
private theorem box27654_13_gram52_left_eq : splitChild? row27654Orientation.signs box27654_13_gram52_run0 0 0 1 7 (-84032199868563) false = box27654_13_gram52_left := by decide +kernel

private def box27654_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram52_run0 0 0 1 7 (-84032199868563) true).map Grid.toRows)
private def box27654_13_gram52_right : Option (Grid 12) := box27654_13_gram52_rightRows.map Grid.ofRows
private theorem box27654_13_gram52_right_eq : splitChild? row27654Orientation.signs box27654_13_gram52_run0 0 0 1 7 (-84032199868563) true = box27654_13_gram52_right := by decide +kernel

private def box27654_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram52_left.bind (run row27654Orientation.signs 32 0xa974a7549783a7b187b1a751a451a490b17097507350a150531050a950b7a095b175a175a7b4a0b4b0a4b08484939852853284b1b071a451b54184b0a49092703270b1709750a450a15097409540b0a9a095b175b9839253905398528532843273415341b3213270b5409540b2879253905354714371b0715071734187213270b17021707310))).map Grid.toRows)
private def box27654_13_gram53_run0 : Option (Grid 12) := box27654_13_gram53_run0Rows.map Grid.ofRows
private theorem box27654_13_gram53_run0_eq : (box27654_13_gram52_left.bind (run row27654Orientation.signs 32 0xa974a7549783a7b187b1a751a451a490b17097507350a150531050a950b7a095b175a175a7b4a0b4b0a4b08484939852853284b1b071a451b54184b0a49092703270b1709750a450a15097409540b0a9a095b175b9839253905398528532843273415341b3213270b5409540b2879253905354714371b0715071734187213270b17021707310)) = box27654_13_gram53_run0 := by decide +kernel

private def box27654_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram53_run0.bind (run row27654Orientation.signs 32 0xa974a7549783a7b187b1a751a451a490b17097507350a150531050a950b7a095b175a175a7b4a0b4b0a4b08484939852853284b1b071a451b54184b0a49092703270b1709750))).map Grid.toRows)
private def box27654_13_gram53_run32 : Option (Grid 12) := box27654_13_gram53_run32Rows.map Grid.ofRows
private theorem box27654_13_gram53_run32_eq : (box27654_13_gram53_run0.bind (run row27654Orientation.signs 32 0xa974a7549783a7b187b1a751a451a490b17097507350a150531050a950b7a095b175a175a7b4a0b4b0a4b08484939852853284b1b071a451b54184b0a49092703270b1709750)) = box27654_13_gram53_run32 := by decide +kernel

private def box27654_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram53_run32.bind (run row27654Orientation.signs 3 0xa974a7549783))).map Grid.toRows)
private def box27654_13_gram53_run64 : Option (Grid 12) := box27654_13_gram53_run64Rows.map Grid.ofRows
private theorem box27654_13_gram53_run64_eq : (box27654_13_gram53_run32.bind (run row27654Orientation.signs 3 0xa974a7549783)) = box27654_13_gram53_run64 := by decide +kernel

private theorem box27654_13_gram53_run : box27654_13_gram52_left.bind (run row27654Orientation.signs 67 0xa974a7549783a7b187b1a751a451a490b17097507350a150531050a950b7a095b175a175a7b4a0b4b0a4b08484939852853284b1b071a451b54184b0a49092703270b1709750a450a15097409540b0a9a095b175b9839253905398528532843273415341b3213270b5409540b2879253905354714371b0715071734187213270b17021707310) = box27654_13_gram53_run64 :=
  run_from_eq row27654Orientation.signs 32 35 0xa974a7549783a7b187b1a751a451a490b17097507350a150531050a950b7a095b175a175a7b4a0b4b0a4b08484939852853284b1b071a451b54184b0a49092703270b1709750a450a15097409540b0a9a095b175b9839253905398528532843273415341b3213270b5409540b2879253905354714371b0715071734187213270b17021707310 box27654_13_gram53_run0_eq (run_from_eq row27654Orientation.signs 32 3 0xa974a7549783a7b187b1a751a451a490b17097507350a150531050a950b7a095b175a175a7b4a0b4b0a4b08484939852853284b1b071a451b54184b0a49092703270b1709750 box27654_13_gram53_run32_eq (box27654_13_gram53_run64_eq))

def box27654_13_gram53 : Tree 12 := .close 67 0xa974a7549783a7b187b1a751a451a490b17097507350a150531050a950b7a095b175a175a7b4a0b4b0a4b08484939852853284b1b071a451b54184b0a49092703270b1709750a450a15097409540b0a9a095b175b9839253905398528532843273415341b3213270b5409540b2879253905354714371b0715071734187213270b17021707310
private theorem box27654_13_gram53_checked : box27654_13_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram53_run (by decide +kernel)

private def box27654_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram52_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b94098409540b0a950b7b0a5a095b9839053b071b32184b0b270b170984050b7b0a5b17584b0b540b0a5a0958493b540954090539852853284324371b0715341327043509540b1749053547150717341))).map Grid.toRows)
private def box27654_13_gram54_run0 : Option (Grid 12) := box27654_13_gram54_run0Rows.map Grid.ofRows
private theorem box27654_13_gram54_run0_eq : (box27654_13_gram52_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b94098409540b0a950b7b0a5a095b9839053b071b32184b0b270b170984050b7b0a5b17584b0b540b0a5a0958493b540954090539852853284324371b0715341327043509540b1749053547150717341)) = box27654_13_gram54_run0 := by decide +kernel

private def box27654_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram54_run0.bind (run row27654Orientation.signs 11 0x90b8b098b9a5b94098409540b0a950b7b0a5a095b983))).map Grid.toRows)
private def box27654_13_gram54_run32 : Option (Grid 12) := box27654_13_gram54_run32Rows.map Grid.ofRows
private theorem box27654_13_gram54_run32_eq : (box27654_13_gram54_run0.bind (run row27654Orientation.signs 11 0x90b8b098b9a5b94098409540b0a950b7b0a5a095b983)) = box27654_13_gram54_run32 := by decide +kernel

private theorem box27654_13_gram54_run : box27654_13_gram52_right.bind (run row27654Orientation.signs 43 0x90b8b098b9a5b94098409540b0a950b7b0a5a095b9839053b071b32184b0b270b170984050b7b0a5b17584b0b540b0a5a0958493b540954090539852853284324371b0715341327043509540b1749053547150717341) = box27654_13_gram54_run32 :=
  run_from_eq row27654Orientation.signs 32 11 0x90b8b098b9a5b94098409540b0a950b7b0a5a095b9839053b071b32184b0b270b170984050b7b0a5b17584b0b540b0a5a0958493b540954090539852853284324371b0715341327043509540b1749053547150717341 box27654_13_gram54_run0_eq (box27654_13_gram54_run32_eq)

def box27654_13_gram54 : Tree 12 := .close 43 0x90b8b098b9a5b94098409540b0a950b7b0a5a095b9839053b071b32184b0b270b170984050b7b0a5b17584b0b540b0a5a0958493b540954090539852853284324371b0715341327043509540b1749053547150717341
private theorem box27654_13_gram54_checked : box27654_13_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram54_run (by decide +kernel)

def box27654_13_gram52 : Tree 12 := .split 7 0xb07242b7b2878072872121707310 1 7 (-84032199868563) box27654_13_gram53 box27654_13_gram54
private theorem box27654_13_gram52_checked : box27654_13_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram52_run box27654_13_gram52_left_eq box27654_13_gram52_right_eq box27654_13_gram53_checked box27654_13_gram54_checked

private def box27654_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram51_right.bind (run row27654Orientation.signs 32 0x74a5a795a475a7b497a4a751a4519741a490a17091a5a095a175a7b4a0b49174b071a451a490a15097409540a095b175a0b49053a451a150b5409540b0a5a0959053534143509540b0715071))).map Grid.toRows)
private def box27654_13_gram55_run0 : Option (Grid 12) := box27654_13_gram55_run0Rows.map Grid.ofRows
private theorem box27654_13_gram55_run0_eq : (box27654_13_gram51_right.bind (run row27654Orientation.signs 32 0x74a5a795a475a7b497a4a751a4519741a490a17091a5a095a175a7b4a0b49174b071a451a490a15097409540a095b175a0b49053a451a150b5409540b0a5a0959053534143509540b0715071)) = box27654_13_gram55_run0 := by decide +kernel

private def box27654_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram55_run0.bind (run row27654Orientation.signs 6 0x74a5a795a475a7b497a4a751))).map Grid.toRows)
private def box27654_13_gram55_run32 : Option (Grid 12) := box27654_13_gram55_run32Rows.map Grid.ofRows
private theorem box27654_13_gram55_run32_eq : (box27654_13_gram55_run0.bind (run row27654Orientation.signs 6 0x74a5a795a475a7b497a4a751)) = box27654_13_gram55_run32 := by decide +kernel

private theorem box27654_13_gram55_run : box27654_13_gram51_right.bind (run row27654Orientation.signs 38 0x74a5a795a475a7b497a4a751a4519741a490a17091a5a095a175a7b4a0b49174b071a451a490a15097409540a095b175a0b49053a451a150b5409540b0a5a0959053534143509540b0715071) = box27654_13_gram55_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x74a5a795a475a7b497a4a751a4519741a490a17091a5a095a175a7b4a0b49174b071a451a490a15097409540a095b175a0b49053a451a150b5409540b0a5a0959053534143509540b0715071 box27654_13_gram55_run0_eq (box27654_13_gram55_run32_eq)

def box27654_13_gram55 : Tree 12 := .close 38 0x74a5a795a475a7b497a4a751a4519741a490a17091a5a095a175a7b4a0b49174b071a451a490a15097409540a095b175a0b49053a451a150b5409540b0a5a0959053534143509540b0715071
private theorem box27654_13_gram55_checked : box27654_13_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram55_run (by decide +kernel)

def box27654_13_gram51 : Tree 12 := .split 9 0x954090537341534143509540b17454715071 0 7 (114258242827143) box27654_13_gram52 box27654_13_gram55
private theorem box27654_13_gram51_checked : box27654_13_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram51_run box27654_13_gram51_left_eq box27654_13_gram51_right_eq box27654_13_gram52_checked box27654_13_gram55_checked

def box27654_13_gram49 : Tree 12 := .split 6 0xb0724350b287507187212170 1 7 (-88366808158273) box27654_13_gram50 box27654_13_gram51
private theorem box27654_13_gram49_checked : box27654_13_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram49_run box27654_13_gram49_left_eq box27654_13_gram49_right_eq box27654_13_gram50_checked box27654_13_gram51_checked

def box27654_13_gram37 : Tree 12 := .split 1 0x5471 0 7 (109218515763106) box27654_13_gram38 box27654_13_gram49
theorem box27654_13_gram37_checked : box27654_13_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram37_run box27654_13_gram37_left_eq box27654_13_gram37_right_eq box27654_13_gram38_checked box27654_13_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
