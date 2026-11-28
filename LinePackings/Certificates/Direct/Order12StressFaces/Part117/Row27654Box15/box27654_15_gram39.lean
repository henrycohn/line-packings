module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

/-! # Gram checks for row 27654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram38_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_15_gram39_run0 : Option (Grid 12) := box27654_15_gram39_run0Rows.map Grid.ofRows
private theorem box27654_15_gram39_run0_eq : (box27654_15_gram38_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_15_gram39_run0 := by decide +kernel

private theorem box27654_15_gram39_run : box27654_15_gram38_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_15_gram39_run0 :=
  box27654_15_gram39_run0_eq

private def box27654_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram39_run0 0 0 0 7 (111256788181220) false).map Grid.toRows)
private def box27654_15_gram39_left : Option (Grid 12) := box27654_15_gram39_leftRows.map Grid.ofRows
private theorem box27654_15_gram39_left_eq : splitChild? row27654Orientation.signs box27654_15_gram39_run0 0 0 0 7 (111256788181220) false = box27654_15_gram39_left := by decide +kernel

private def box27654_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram39_run0 0 0 0 7 (111256788181220) true).map Grid.toRows)
private def box27654_15_gram39_right : Option (Grid 12) := box27654_15_gram39_rightRows.map Grid.ofRows
private theorem box27654_15_gram39_right_eq : splitChild? row27654Orientation.signs box27654_15_gram39_run0 0 0 0 7 (111256788181220) true = box27654_15_gram39_right := by decide +kernel

private def box27654_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram39_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_15_gram40_run0 : Option (Grid 12) := box27654_15_gram40_run0Rows.map Grid.ofRows
private theorem box27654_15_gram40_run0_eq : (box27654_15_gram39_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_15_gram40_run0 := by decide +kernel

private theorem box27654_15_gram40_run : box27654_15_gram39_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_15_gram40_run0 :=
  box27654_15_gram40_run0_eq

private def box27654_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram40_run0 0 0 1 7 (-87562835467526) false).map Grid.toRows)
private def box27654_15_gram40_left : Option (Grid 12) := box27654_15_gram40_leftRows.map Grid.ofRows
private theorem box27654_15_gram40_left_eq : splitChild? row27654Orientation.signs box27654_15_gram40_run0 0 0 1 7 (-87562835467526) false = box27654_15_gram40_left := by decide +kernel

private def box27654_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram40_run0 0 0 1 7 (-87562835467526) true).map Grid.toRows)
private def box27654_15_gram40_right : Option (Grid 12) := box27654_15_gram40_rightRows.map Grid.ofRows
private theorem box27654_15_gram40_right_eq : splitChild? row27654Orientation.signs box27654_15_gram40_run0 0 0 1 7 (-87562835467526) true = box27654_15_gram40_right := by decide +kernel

private def box27654_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram40_left.bind (run row27654Orientation.signs 17 0xb175b54095409253905395409053b0727341534143509540b2875471507187212170))).map Grid.toRows)
private def box27654_15_gram41_run0 : Option (Grid 12) := box27654_15_gram41_run0Rows.map Grid.ofRows
private theorem box27654_15_gram41_run0_eq : (box27654_15_gram40_left.bind (run row27654Orientation.signs 17 0xb175b54095409253905395409053b0727341534143509540b2875471507187212170)) = box27654_15_gram41_run0 := by decide +kernel

private theorem box27654_15_gram41_run : box27654_15_gram40_left.bind (run row27654Orientation.signs 17 0xb175b54095409253905395409053b0727341534143509540b2875471507187212170) = box27654_15_gram41_run0 :=
  box27654_15_gram41_run0_eq

private def box27654_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram41_run0 0 0 0 7 (106434465221526) false).map Grid.toRows)
private def box27654_15_gram41_left : Option (Grid 12) := box27654_15_gram41_leftRows.map Grid.ofRows
private theorem box27654_15_gram41_left_eq : splitChild? row27654Orientation.signs box27654_15_gram41_run0 0 0 0 7 (106434465221526) false = box27654_15_gram41_left := by decide +kernel

private def box27654_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram41_run0 0 0 0 7 (106434465221526) true).map Grid.toRows)
private def box27654_15_gram41_right : Option (Grid 12) := box27654_15_gram41_rightRows.map Grid.ofRows
private theorem box27654_15_gram41_right_eq : splitChild? row27654Orientation.signs box27654_15_gram41_run0 0 0 0 7 (106434465221526) true = box27654_15_gram41_right := by decide +kernel

private def box27654_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram41_left.bind (run row27654Orientation.signs 12 0xb175b54042b78493b0728072985285324371b07132707310))).map Grid.toRows)
private def box27654_15_gram42_run0 : Option (Grid 12) := box27654_15_gram42_run0Rows.map Grid.ofRows
private theorem box27654_15_gram42_run0_eq : (box27654_15_gram41_left.bind (run row27654Orientation.signs 12 0xb175b54042b78493b0728072985285324371b07132707310)) = box27654_15_gram42_run0 := by decide +kernel

private theorem box27654_15_gram42_run : box27654_15_gram41_left.bind (run row27654Orientation.signs 12 0xb175b54042b78493b0728072985285324371b07132707310) = box27654_15_gram42_run0 :=
  box27654_15_gram42_run0_eq

private def box27654_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram42_run0 0 0 1 7 (-91683297147092) false).map Grid.toRows)
private def box27654_15_gram42_left : Option (Grid 12) := box27654_15_gram42_leftRows.map Grid.ofRows
private theorem box27654_15_gram42_left_eq : splitChild? row27654Orientation.signs box27654_15_gram42_run0 0 0 1 7 (-91683297147092) false = box27654_15_gram42_left := by decide +kernel

private def box27654_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram42_run0 0 0 1 7 (-91683297147092) true).map Grid.toRows)
private def box27654_15_gram42_right : Option (Grid 12) := box27654_15_gram42_rightRows.map Grid.ofRows
private theorem box27654_15_gram42_right_eq : splitChild? row27654Orientation.signs box27654_15_gram42_run0 0 0 1 7 (-91683297147092) true = box27654_15_gram42_right := by decide +kernel

private def box27654_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram42_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a0948094905384b1a45195a0a4908490b170a15098409540b0a950a9a1b750b7b0a5a095b175a0b4b9839053985285328471b071a751a451b54153414031b3213270b170a1509540b287b0a5a095b175925390538432547143715071407173418721327021707310))).map Grid.toRows)
private def box27654_15_gram43_run0 : Option (Grid 12) := box27654_15_gram43_run0Rows.map Grid.ofRows
private theorem box27654_15_gram43_run0_eq : (box27654_15_gram42_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a0948094905384b1a45195a0a4908490b170a15098409540b0a950a9a1b750b7b0a5a095b175a0b4b9839053985285328471b071a751a451b54153414031b3213270b170a1509540b287b0a5a095b175925390538432547143715071407173418721327021707310)) = box27654_15_gram43_run0 := by decide +kernel

private def box27654_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram43_run0.bind (run row27654Orientation.signs 22 0x80b4b0a4a0948094905384b1a45195a0a4908490b170a15098409540b0a950a9a1b750b7b0a5a095b175a0b4))).map Grid.toRows)
private def box27654_15_gram43_run32 : Option (Grid 12) := box27654_15_gram43_run32Rows.map Grid.ofRows
private theorem box27654_15_gram43_run32_eq : (box27654_15_gram43_run0.bind (run row27654Orientation.signs 22 0x80b4b0a4a0948094905384b1a45195a0a4908490b170a15098409540b0a950a9a1b750b7b0a5a095b175a0b4)) = box27654_15_gram43_run32 := by decide +kernel

private theorem box27654_15_gram43_run : box27654_15_gram42_left.bind (run row27654Orientation.signs 54 0x80b4b0a4a0948094905384b1a45195a0a4908490b170a15098409540b0a950a9a1b750b7b0a5a095b175a0b4b9839053985285328471b071a751a451b54153414031b3213270b170a1509540b287b0a5a095b175925390538432547143715071407173418721327021707310) = box27654_15_gram43_run32 :=
  run_from_eq row27654Orientation.signs 32 22 0x80b4b0a4a0948094905384b1a45195a0a4908490b170a15098409540b0a950a9a1b750b7b0a5a095b175a0b4b9839053985285328471b071a751a451b54153414031b3213270b170a1509540b287b0a5a095b175925390538432547143715071407173418721327021707310 box27654_15_gram43_run0_eq (box27654_15_gram43_run32_eq)

def box27654_15_gram43 : Tree 12 := .close 54 0x80b4b0a4a0948094905384b1a45195a0a4908490b170a15098409540b0a950a9a1b750b7b0a5a095b175a0b4b9839053985285328471b071a751a451b54153414031b3213270b170a1509540b287b0a5a095b175925390538432547143715071407173418721327021707310
private theorem box27654_15_gram43_checked : box27654_15_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram43_run (by decide +kernel)

private def box27654_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram42_right.bind (run row27654Orientation.signs 29 0x90b8b098b9a5b0a5a095b9839053b9409840b540954084b0b9a0b0a5a095b08490538471534184b0849095409053b382843254714371b0715071))).map Grid.toRows)
private def box27654_15_gram44_run0 : Option (Grid 12) := box27654_15_gram44_run0Rows.map Grid.ofRows
private theorem box27654_15_gram44_run0_eq : (box27654_15_gram42_right.bind (run row27654Orientation.signs 29 0x90b8b098b9a5b0a5a095b9839053b9409840b540954084b0b9a0b0a5a095b08490538471534184b0849095409053b382843254714371b0715071)) = box27654_15_gram44_run0 := by decide +kernel

private theorem box27654_15_gram44_run : box27654_15_gram42_right.bind (run row27654Orientation.signs 29 0x90b8b098b9a5b0a5a095b9839053b9409840b540954084b0b9a0b0a5a095b08490538471534184b0849095409053b382843254714371b0715071) = box27654_15_gram44_run0 :=
  box27654_15_gram44_run0_eq

def box27654_15_gram44 : Tree 12 := .close 29 0x90b8b098b9a5b0a5a095b9839053b9409840b540954084b0b9a0b0a5a095b08490538471534184b0849095409053b382843254714371b0715071
private theorem box27654_15_gram44_checked : box27654_15_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram44_run (by decide +kernel)

def box27654_15_gram42 : Tree 12 := .split 12 0xb175b54042b78493b0728072985285324371b07132707310 1 7 (-91683297147092) box27654_15_gram43 box27654_15_gram44
private theorem box27654_15_gram42_checked : box27654_15_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram42_run box27654_15_gram42_left_eq box27654_15_gram42_right_eq box27654_15_gram43_checked box27654_15_gram44_checked

private def box27654_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram41_right.bind (run row27654Orientation.signs 32 0xa974a75497a3a7b1a371a751a4519741a7b091a0a490a3507350a150a310b0a950a950b7b0a5a095a175a0b49174b98397839053a7b187b1b571b071a451b321b170a1709840954050b7b0a5a095b1759053847184b0b5409540b0a5a095905384324371b0715071327021707310))).map Grid.toRows)
private def box27654_15_gram45_run0 : Option (Grid 12) := box27654_15_gram45_run0Rows.map Grid.ofRows
private theorem box27654_15_gram45_run0_eq : (box27654_15_gram41_right.bind (run row27654Orientation.signs 32 0xa974a75497a3a7b1a371a751a4519741a7b091a0a490a3507350a150a310b0a950a950b7b0a5a095a175a0b49174b98397839053a7b187b1b571b071a451b321b170a1709840954050b7b0a5a095b1759053847184b0b5409540b0a5a095905384324371b0715071327021707310)) = box27654_15_gram45_run0 := by decide +kernel

private def box27654_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram45_run0.bind (run row27654Orientation.signs 23 0xa974a75497a3a7b1a371a751a4519741a7b091a0a490a3507350a150a310b0a950a950b7b0a5a095a175a0b49174))).map Grid.toRows)
private def box27654_15_gram45_run32 : Option (Grid 12) := box27654_15_gram45_run32Rows.map Grid.ofRows
private theorem box27654_15_gram45_run32_eq : (box27654_15_gram45_run0.bind (run row27654Orientation.signs 23 0xa974a75497a3a7b1a371a751a4519741a7b091a0a490a3507350a150a310b0a950a950b7b0a5a095a175a0b49174)) = box27654_15_gram45_run32 := by decide +kernel

private theorem box27654_15_gram45_run : box27654_15_gram41_right.bind (run row27654Orientation.signs 55 0xa974a75497a3a7b1a371a751a4519741a7b091a0a490a3507350a150a310b0a950a950b7b0a5a095a175a0b49174b98397839053a7b187b1b571b071a451b321b170a1709840954050b7b0a5a095b1759053847184b0b5409540b0a5a095905384324371b0715071327021707310) = box27654_15_gram45_run32 :=
  run_from_eq row27654Orientation.signs 32 23 0xa974a75497a3a7b1a371a751a4519741a7b091a0a490a3507350a150a310b0a950a950b7b0a5a095a175a0b49174b98397839053a7b187b1b571b071a451b321b170a1709840954050b7b0a5a095b1759053847184b0b5409540b0a5a095905384324371b0715071327021707310 box27654_15_gram45_run0_eq (box27654_15_gram45_run32_eq)

def box27654_15_gram45 : Tree 12 := .close 55 0xa974a75497a3a7b1a371a751a4519741a7b091a0a490a3507350a150a310b0a950a950b7b0a5a095a175a0b49174b98397839053a7b187b1b571b071a451b321b170a1709840954050b7b0a5a095b1759053847184b0b5409540b0a5a095905384324371b0715071327021707310
private theorem box27654_15_gram45_checked : box27654_15_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram45_run (by decide +kernel)

def box27654_15_gram41 : Tree 12 := .split 17 0xb175b54095409253905395409053b0727341534143509540b2875471507187212170 0 7 (106434465221526) box27654_15_gram42 box27654_15_gram45
private theorem box27654_15_gram41_checked : box27654_15_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram41_run box27654_15_gram41_left_eq box27654_15_gram41_right_eq box27654_15_gram42_checked box27654_15_gram45_checked

private def box27654_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram40_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_15_gram46_run0 : Option (Grid 12) := box27654_15_gram46_run0Rows.map Grid.ofRows
private theorem box27654_15_gram46_run0_eq : (box27654_15_gram40_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_15_gram46_run0 := by decide +kernel

private theorem box27654_15_gram46_run : box27654_15_gram40_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_15_gram46_run0 :=
  box27654_15_gram46_run0_eq

private def box27654_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram46_run0 0 0 0 7 (106434465221526) false).map Grid.toRows)
private def box27654_15_gram46_left : Option (Grid 12) := box27654_15_gram46_leftRows.map Grid.ofRows
private theorem box27654_15_gram46_left_eq : splitChild? row27654Orientation.signs box27654_15_gram46_run0 0 0 0 7 (106434465221526) false = box27654_15_gram46_left := by decide +kernel

private def box27654_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram46_run0 0 0 0 7 (106434465221526) true).map Grid.toRows)
private def box27654_15_gram46_right : Option (Grid 12) := box27654_15_gram46_rightRows.map Grid.ofRows
private theorem box27654_15_gram46_right_eq : splitChild? row27654Orientation.signs box27654_15_gram46_run0 0 0 0 7 (106434465221526) true = box27654_15_gram46_right := by decide +kernel

private def box27654_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram46_left.bind (run row27654Orientation.signs 2 0x91808072))).map Grid.toRows)
private def box27654_15_gram47_run0 : Option (Grid 12) := box27654_15_gram47_run0Rows.map Grid.ofRows
private theorem box27654_15_gram47_run0_eq : (box27654_15_gram46_left.bind (run row27654Orientation.signs 2 0x91808072)) = box27654_15_gram47_run0 := by decide +kernel

private theorem box27654_15_gram47_run : box27654_15_gram46_left.bind (run row27654Orientation.signs 2 0x91808072) = box27654_15_gram47_run0 :=
  box27654_15_gram47_run0_eq

private def box27654_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram47_run0 0 0 1 7 (-83442373787960) false).map Grid.toRows)
private def box27654_15_gram47_left : Option (Grid 12) := box27654_15_gram47_leftRows.map Grid.ofRows
private theorem box27654_15_gram47_left_eq : splitChild? row27654Orientation.signs box27654_15_gram47_run0 0 0 1 7 (-83442373787960) false = box27654_15_gram47_left := by decide +kernel

private def box27654_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram47_run0 0 0 1 7 (-83442373787960) true).map Grid.toRows)
private def box27654_15_gram47_right : Option (Grid 12) := box27654_15_gram47_rightRows.map Grid.ofRows
private theorem box27654_15_gram47_right_eq : splitChild? row27654Orientation.signs box27654_15_gram47_run0 0 0 1 7 (-83442373787960) true = box27654_15_gram47_right := by decide +kernel

private def box27654_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram47_left.bind (run row27654Orientation.signs 6 0x925373414350954054715071))).map Grid.toRows)
private def box27654_15_gram48_run0 : Option (Grid 12) := box27654_15_gram48_run0Rows.map Grid.ofRows
private theorem box27654_15_gram48_run0_eq : (box27654_15_gram47_left.bind (run row27654Orientation.signs 6 0x925373414350954054715071)) = box27654_15_gram48_run0 := by decide +kernel

private theorem box27654_15_gram48_run : box27654_15_gram47_left.bind (run row27654Orientation.signs 6 0x925373414350954054715071) = box27654_15_gram48_run0 :=
  box27654_15_gram48_run0_eq

private def box27654_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram48_run0 0 0 0 7 (104023303741679) false).map Grid.toRows)
private def box27654_15_gram48_left : Option (Grid 12) := box27654_15_gram48_leftRows.map Grid.ofRows
private theorem box27654_15_gram48_left_eq : splitChild? row27654Orientation.signs box27654_15_gram48_run0 0 0 0 7 (104023303741679) false = box27654_15_gram48_left := by decide +kernel

private def box27654_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram48_run0 0 0 0 7 (104023303741679) true).map Grid.toRows)
private def box27654_15_gram48_right : Option (Grid 12) := box27654_15_gram48_rightRows.map Grid.ofRows
private theorem box27654_15_gram48_right_eq : splitChild? row27654Orientation.signs box27654_15_gram48_run0 0 0 0 7 (104023303741679) true = box27654_15_gram48_right := by decide +kernel

private def box27654_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram48_left.bind (run row27654Orientation.signs 20 0x20a5a095a0b4b084b074507484938073905398528732853284325371437140719270327097307310))).map Grid.toRows)
private def box27654_15_gram49_run0 : Option (Grid 12) := box27654_15_gram49_run0Rows.map Grid.ofRows
private theorem box27654_15_gram49_run0_eq : (box27654_15_gram48_left.bind (run row27654Orientation.signs 20 0x20a5a095a0b4b084b074507484938073905398528732853284325371437140719270327097307310)) = box27654_15_gram49_run0 := by decide +kernel

private theorem box27654_15_gram49_run : box27654_15_gram48_left.bind (run row27654Orientation.signs 20 0x20a5a095a0b4b084b074507484938073905398528732853284325371437140719270327097307310) = box27654_15_gram49_run0 :=
  box27654_15_gram49_run0_eq

def box27654_15_gram49 : Tree 12 := .close 20 0x20a5a095a0b4b084b074507484938073905398528732853284325371437140719270327097307310
private theorem box27654_15_gram49_checked : box27654_15_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram49_run (by decide +kernel)

private def box27654_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram48_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a4b9839053a451b321a150b9409840b540954050b7b0a5a095a175a7b490538471b9a0a490a095b175a0b4b084b071a45184b08490a150b5409540b0a5a095b1759053b54095409053b0729852843253419540b287849392539053985285324371b07150718721327021707310))).map Grid.toRows)
private def box27654_15_gram50_run0 : Option (Grid 12) := box27654_15_gram50_run0Rows.map Grid.ofRows
private theorem box27654_15_gram50_run0_eq : (box27654_15_gram48_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a4b9839053a451b321a150b9409840b540954050b7b0a5a095a175a7b490538471b9a0a490a095b175a0b4b084b071a45184b08490a150b5409540b0a5a095b1759053b54095409053b0729852843253419540b287849392539053985285324371b07150718721327021707310)) = box27654_15_gram50_run0 := by decide +kernel

private def box27654_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram50_run0.bind (run row27654Orientation.signs 26 0x90b8b098b9a5b0a4b9839053a451b321a150b9409840b540954050b7b0a5a095a175a7b490538471b9a0a490a095b175a0b4b084))).map Grid.toRows)
private def box27654_15_gram50_run32 : Option (Grid 12) := box27654_15_gram50_run32Rows.map Grid.ofRows
private theorem box27654_15_gram50_run32_eq : (box27654_15_gram50_run0.bind (run row27654Orientation.signs 26 0x90b8b098b9a5b0a4b9839053a451b321a150b9409840b540954050b7b0a5a095a175a7b490538471b9a0a490a095b175a0b4b084)) = box27654_15_gram50_run32 := by decide +kernel

private theorem box27654_15_gram50_run : box27654_15_gram48_right.bind (run row27654Orientation.signs 58 0x90b8b098b9a5b0a4b9839053a451b321a150b9409840b540954050b7b0a5a095a175a7b490538471b9a0a490a095b175a0b4b084b071a45184b08490a150b5409540b0a5a095b1759053b54095409053b0729852843253419540b287849392539053985285324371b07150718721327021707310) = box27654_15_gram50_run32 :=
  run_from_eq row27654Orientation.signs 32 26 0x90b8b098b9a5b0a4b9839053a451b321a150b9409840b540954050b7b0a5a095a175a7b490538471b9a0a490a095b175a0b4b084b071a45184b08490a150b5409540b0a5a095b1759053b54095409053b0729852843253419540b287849392539053985285324371b07150718721327021707310 box27654_15_gram50_run0_eq (box27654_15_gram50_run32_eq)

def box27654_15_gram50 : Tree 12 := .close 58 0x90b8b098b9a5b0a4b9839053a451b321a150b9409840b540954050b7b0a5a095a175a7b490538471b9a0a490a095b175a0b4b084b071a45184b08490a150b5409540b0a5a095b1759053b54095409053b0729852843253419540b287849392539053985285324371b07150718721327021707310
private theorem box27654_15_gram50_checked : box27654_15_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram50_run (by decide +kernel)

def box27654_15_gram48 : Tree 12 := .split 6 0x925373414350954054715071 0 7 (104023303741679) box27654_15_gram49 box27654_15_gram50
private theorem box27654_15_gram48_checked : box27654_15_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram48_run box27654_15_gram48_left_eq box27654_15_gram48_right_eq box27654_15_gram49_checked box27654_15_gram50_checked

private def box27654_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram47_right.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053a05298715071a451872121704350215097409540914053104310b07450745471507140719741))).map Grid.toRows)
private def box27654_15_gram51_run0 : Option (Grid 12) := box27654_15_gram51_run0Rows.map Grid.ofRows
private theorem box27654_15_gram51_run0_eq : (box27654_15_gram47_right.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053a05298715071a451872121704350215097409540914053104310b07450745471507140719741)) = box27654_15_gram51_run0 := by decide +kernel

private theorem box27654_15_gram51_run : box27654_15_gram47_right.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053a05298715071a451872121704350215097409540914053104310b07450745471507140719741) = box27654_15_gram51_run0 :=
  box27654_15_gram51_run0_eq

def box27654_15_gram51 : Tree 12 := .close 24 0xa095a0b4b08484939053a05298715071a451872121704350215097409540914053104310b07450745471507140719741
private theorem box27654_15_gram51_checked : box27654_15_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram51_run (by decide +kernel)

def box27654_15_gram47 : Tree 12 := .split 2 0x91808072 1 7 (-83442373787960) box27654_15_gram48 box27654_15_gram51
private theorem box27654_15_gram47_checked : box27654_15_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram47_run box27654_15_gram47_left_eq box27654_15_gram47_right_eq box27654_15_gram48_checked box27654_15_gram51_checked

private theorem box27654_15_gram52_run : box27654_15_gram46_right.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram46_right :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram46_right

private def box27654_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram46_right 0 0 1 7 (-83442373787960) false).map Grid.toRows)
private def box27654_15_gram52_left : Option (Grid 12) := box27654_15_gram52_leftRows.map Grid.ofRows
private theorem box27654_15_gram52_left_eq : splitChild? row27654Orientation.signs box27654_15_gram46_right 0 0 1 7 (-83442373787960) false = box27654_15_gram52_left := by decide +kernel

private def box27654_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram46_right 0 0 1 7 (-83442373787960) true).map Grid.toRows)
private def box27654_15_gram52_right : Option (Grid 12) := box27654_15_gram52_rightRows.map Grid.ofRows
private theorem box27654_15_gram52_right_eq : splitChild? row27654Orientation.signs box27654_15_gram46_right 0 0 1 7 (-83442373787960) true = box27654_15_gram52_right := by decide +kernel

private def box27654_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram52_left.bind (run row27654Orientation.signs 32 0x90b8b9a5b940b0a9a095b983b071b321b270b1709840954050b7b0a5a095b175905384b03270b5409540b0a5a095849390539852853284324371734153413270435095405471b071507121707310))).map Grid.toRows)
private def box27654_15_gram53_run0 : Option (Grid 12) := box27654_15_gram53_run0Rows.map Grid.ofRows
private theorem box27654_15_gram53_run0_eq : (box27654_15_gram52_left.bind (run row27654Orientation.signs 32 0x90b8b9a5b940b0a9a095b983b071b321b270b1709840954050b7b0a5a095b175905384b03270b5409540b0a5a095849390539852853284324371734153413270435095405471b071507121707310)) = box27654_15_gram53_run0 := by decide +kernel

private def box27654_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram53_run0.bind (run row27654Orientation.signs 7 0x90b8b9a5b940b0a9a095b983b071))).map Grid.toRows)
private def box27654_15_gram53_run32 : Option (Grid 12) := box27654_15_gram53_run32Rows.map Grid.ofRows
private theorem box27654_15_gram53_run32_eq : (box27654_15_gram53_run0.bind (run row27654Orientation.signs 7 0x90b8b9a5b940b0a9a095b983b071)) = box27654_15_gram53_run32 := by decide +kernel

private theorem box27654_15_gram53_run : box27654_15_gram52_left.bind (run row27654Orientation.signs 39 0x90b8b9a5b940b0a9a095b983b071b321b270b1709840954050b7b0a5a095b175905384b03270b5409540b0a5a095849390539852853284324371734153413270435095405471b071507121707310) = box27654_15_gram53_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0x90b8b9a5b940b0a9a095b983b071b321b270b1709840954050b7b0a5a095b175905384b03270b5409540b0a5a095849390539852853284324371734153413270435095405471b071507121707310 box27654_15_gram53_run0_eq (box27654_15_gram53_run32_eq)

def box27654_15_gram53 : Tree 12 := .close 39 0x90b8b9a5b940b0a9a095b983b071b321b270b1709840954050b7b0a5a095b175905384b03270b5409540b0a5a095849390539852853284324371734153413270435095405471b071507121707310
private theorem box27654_15_gram53_checked : box27654_15_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram53_run (by decide +kernel)

private def box27654_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram52_right.bind (run row27654Orientation.signs 5 0x73414350954054715071))).map Grid.toRows)
private def box27654_15_gram54_run0 : Option (Grid 12) := box27654_15_gram54_run0Rows.map Grid.ofRows
private theorem box27654_15_gram54_run0_eq : (box27654_15_gram52_right.bind (run row27654Orientation.signs 5 0x73414350954054715071)) = box27654_15_gram54_run0 := by decide +kernel

private theorem box27654_15_gram54_run : box27654_15_gram52_right.bind (run row27654Orientation.signs 5 0x73414350954054715071) = box27654_15_gram54_run0 :=
  box27654_15_gram54_run0_eq

private def box27654_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram54_run0 0 0 0 7 (108845626701373) false).map Grid.toRows)
private def box27654_15_gram54_left : Option (Grid 12) := box27654_15_gram54_leftRows.map Grid.ofRows
private theorem box27654_15_gram54_left_eq : splitChild? row27654Orientation.signs box27654_15_gram54_run0 0 0 0 7 (108845626701373) false = box27654_15_gram54_left := by decide +kernel

private def box27654_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram54_run0 0 0 0 7 (108845626701373) true).map Grid.toRows)
private def box27654_15_gram54_right : Option (Grid 12) := box27654_15_gram54_rightRows.map Grid.ofRows
private theorem box27654_15_gram54_right_eq : splitChild? row27654Orientation.signs box27654_15_gram54_run0 0 0 0 7 (108845626701373) true = box27654_15_gram54_right := by decide +kernel

private theorem box27654_15_gram55_run : box27654_15_gram54_left.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram54_left :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram54_left

private def box27654_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram54_left 0 0 1 7 (-81382142948177) false).map Grid.toRows)
private def box27654_15_gram55_left : Option (Grid 12) := box27654_15_gram55_leftRows.map Grid.ofRows
private theorem box27654_15_gram55_left_eq : splitChild? row27654Orientation.signs box27654_15_gram54_left 0 0 1 7 (-81382142948177) false = box27654_15_gram55_left := by decide +kernel

private def box27654_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram54_left 0 0 1 7 (-81382142948177) true).map Grid.toRows)
private def box27654_15_gram55_right : Option (Grid 12) := box27654_15_gram55_rightRows.map Grid.ofRows
private theorem box27654_15_gram55_right_eq : splitChild? row27654Orientation.signs box27654_15_gram54_left 0 0 1 7 (-81382142948177) true = box27654_15_gram55_right := by decide +kernel

private def box27654_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram55_left.bind (run row27654Orientation.signs 21 0xa095a0b4b0848493984095404310a47550748493905398528532843254714371b0714071734132707310))).map Grid.toRows)
private def box27654_15_gram56_run0 : Option (Grid 12) := box27654_15_gram56_run0Rows.map Grid.ofRows
private theorem box27654_15_gram56_run0_eq : (box27654_15_gram55_left.bind (run row27654Orientation.signs 21 0xa095a0b4b0848493984095404310a47550748493905398528532843254714371b0714071734132707310)) = box27654_15_gram56_run0 := by decide +kernel

private theorem box27654_15_gram56_run : box27654_15_gram55_left.bind (run row27654Orientation.signs 21 0xa095a0b4b0848493984095404310a47550748493905398528532843254714371b0714071734132707310) = box27654_15_gram56_run0 :=
  box27654_15_gram56_run0_eq

def box27654_15_gram56 : Tree 12 := .close 21 0xa095a0b4b0848493984095404310a47550748493905398528532843254714371b0714071734132707310
private theorem box27654_15_gram56_checked : box27654_15_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram56_run (by decide +kernel)

private def box27654_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram55_right.bind (run row27654Orientation.signs 14 0x80b4b084b0748493b073985285324371407192703270974097307310))).map Grid.toRows)
private def box27654_15_gram57_run0 : Option (Grid 12) := box27654_15_gram57_run0Rows.map Grid.ofRows
private theorem box27654_15_gram57_run0_eq : (box27654_15_gram55_right.bind (run row27654Orientation.signs 14 0x80b4b084b0748493b073985285324371407192703270974097307310)) = box27654_15_gram57_run0 := by decide +kernel

private theorem box27654_15_gram57_run : box27654_15_gram55_right.bind (run row27654Orientation.signs 14 0x80b4b084b0748493b073985285324371407192703270974097307310) = box27654_15_gram57_run0 :=
  box27654_15_gram57_run0_eq

def box27654_15_gram57 : Tree 12 := .close 14 0x80b4b084b0748493b073985285324371407192703270974097307310
private theorem box27654_15_gram57_checked : box27654_15_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram57_run (by decide +kernel)

def box27654_15_gram55 : Tree 12 := .split 0 0x0 1 7 (-81382142948177) box27654_15_gram56 box27654_15_gram57
private theorem box27654_15_gram55_checked : box27654_15_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram55_run box27654_15_gram55_left_eq box27654_15_gram55_right_eq box27654_15_gram56_checked box27654_15_gram57_checked

private def box27654_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram54_right.bind (run row27654Orientation.signs 18 0xb540954084939053b072985243509540b287925390538532b07150718721327021707310))).map Grid.toRows)
private def box27654_15_gram58_run0 : Option (Grid 12) := box27654_15_gram58_run0Rows.map Grid.ofRows
private theorem box27654_15_gram58_run0_eq : (box27654_15_gram54_right.bind (run row27654Orientation.signs 18 0xb540954084939053b072985243509540b287925390538532b07150718721327021707310)) = box27654_15_gram58_run0 := by decide +kernel

private theorem box27654_15_gram58_run : box27654_15_gram54_right.bind (run row27654Orientation.signs 18 0xb540954084939053b072985243509540b287925390538532b07150718721327021707310) = box27654_15_gram58_run0 :=
  box27654_15_gram58_run0_eq

private def box27654_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram58_run0 0 0 1 7 (-81382142948177) false).map Grid.toRows)
private def box27654_15_gram58_left : Option (Grid 12) := box27654_15_gram58_leftRows.map Grid.ofRows
private theorem box27654_15_gram58_left_eq : splitChild? row27654Orientation.signs box27654_15_gram58_run0 0 0 1 7 (-81382142948177) false = box27654_15_gram58_left := by decide +kernel

private def box27654_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram58_run0 0 0 1 7 (-81382142948177) true).map Grid.toRows)
private def box27654_15_gram58_right : Option (Grid 12) := box27654_15_gram58_rightRows.map Grid.ofRows
private theorem box27654_15_gram58_right_eq : splitChild? row27654Orientation.signs box27654_15_gram58_run0 0 0 1 7 (-81382142948177) true = box27654_15_gram58_right := by decide +kernel

private def box27654_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram58_left.bind (run row27654Orientation.signs 32 0x40b840b7b0a5a09580b4b0a48052b5718471b0715071a451854184b0a4908490b170a15098409540a1b750b7b0a5a095b175a0b4905387b1a751a451534184b0b170a150b5409540b0a5a0959053843254714371b07150714071))).map Grid.toRows)
private def box27654_15_gram59_run0 : Option (Grid 12) := box27654_15_gram59_run0Rows.map Grid.ofRows
private theorem box27654_15_gram59_run0_eq : (box27654_15_gram58_left.bind (run row27654Orientation.signs 32 0x40b840b7b0a5a09580b4b0a48052b5718471b0715071a451854184b0a4908490b170a15098409540a1b750b7b0a5a095b175a0b4905387b1a751a451534184b0b170a150b5409540b0a5a0959053843254714371b07150714071)) = box27654_15_gram59_run0 := by decide +kernel

private def box27654_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram59_run0.bind (run row27654Orientation.signs 13 0x40b840b7b0a5a09580b4b0a48052b5718471b0715071a4518541))).map Grid.toRows)
private def box27654_15_gram59_run32 : Option (Grid 12) := box27654_15_gram59_run32Rows.map Grid.ofRows
private theorem box27654_15_gram59_run32_eq : (box27654_15_gram59_run0.bind (run row27654Orientation.signs 13 0x40b840b7b0a5a09580b4b0a48052b5718471b0715071a4518541)) = box27654_15_gram59_run32 := by decide +kernel

private theorem box27654_15_gram59_run : box27654_15_gram58_left.bind (run row27654Orientation.signs 45 0x40b840b7b0a5a09580b4b0a48052b5718471b0715071a451854184b0a4908490b170a15098409540a1b750b7b0a5a095b175a0b4905387b1a751a451534184b0b170a150b5409540b0a5a0959053843254714371b07150714071) = box27654_15_gram59_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0x40b840b7b0a5a09580b4b0a48052b5718471b0715071a451854184b0a4908490b170a15098409540a1b750b7b0a5a095b175a0b4905387b1a751a451534184b0b170a150b5409540b0a5a0959053843254714371b07150714071 box27654_15_gram59_run0_eq (box27654_15_gram59_run32_eq)

def box27654_15_gram59 : Tree 12 := .close 45 0x40b840b7b0a5a09580b4b0a48052b5718471b0715071a451854184b0a4908490b170a15098409540a1b750b7b0a5a095b175a0b4905387b1a751a451534184b0b170a150b5409540b0a5a0959053843254714371b07150714071
private theorem box27654_15_gram59_checked : box27654_15_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram59_run (by decide +kernel)

private def box27654_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram58_right.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a0958094805284715071b9409840954050b7b0a5a09587b1b57185718471b9a08490b1709840b540954050b7b0a5a095b175a0b4b9839053985287b1b071a4515341b32184b0b170a150b5409540b0a5a095b17490538432547143715071))).map Grid.toRows)
private def box27654_15_gram60_run0 : Option (Grid 12) := box27654_15_gram60_run0Rows.map Grid.ofRows
private theorem box27654_15_gram60_run0_eq : (box27654_15_gram58_right.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a0958094805284715071b9409840954050b7b0a5a09587b1b57185718471b9a08490b1709840b540954050b7b0a5a095b175a0b4b9839053985287b1b071a4515341b32184b0b170a150b5409540b0a5a095b17490538432547143715071)) = box27654_15_gram60_run0 := by decide +kernel

private def box27654_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram60_run0.bind (run row27654Orientation.signs 18 0xb098b9a5b0a5a0958094805284715071b9409840954050b7b0a5a09587b1b57185718471))).map Grid.toRows)
private def box27654_15_gram60_run32 : Option (Grid 12) := box27654_15_gram60_run32Rows.map Grid.ofRows
private theorem box27654_15_gram60_run32_eq : (box27654_15_gram60_run0.bind (run row27654Orientation.signs 18 0xb098b9a5b0a5a0958094805284715071b9409840954050b7b0a5a09587b1b57185718471)) = box27654_15_gram60_run32 := by decide +kernel

private theorem box27654_15_gram60_run : box27654_15_gram58_right.bind (run row27654Orientation.signs 50 0xb098b9a5b0a5a0958094805284715071b9409840954050b7b0a5a09587b1b57185718471b9a08490b1709840b540954050b7b0a5a095b175a0b4b9839053985287b1b071a4515341b32184b0b170a150b5409540b0a5a095b17490538432547143715071) = box27654_15_gram60_run32 :=
  run_from_eq row27654Orientation.signs 32 18 0xb098b9a5b0a5a0958094805284715071b9409840954050b7b0a5a09587b1b57185718471b9a08490b1709840b540954050b7b0a5a095b175a0b4b9839053985287b1b071a4515341b32184b0b170a150b5409540b0a5a095b17490538432547143715071 box27654_15_gram60_run0_eq (box27654_15_gram60_run32_eq)

def box27654_15_gram60 : Tree 12 := .close 50 0xb098b9a5b0a5a0958094805284715071b9409840954050b7b0a5a09587b1b57185718471b9a08490b1709840b540954050b7b0a5a095b175a0b4b9839053985287b1b071a4515341b32184b0b170a150b5409540b0a5a095b17490538432547143715071
private theorem box27654_15_gram60_checked : box27654_15_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram60_run (by decide +kernel)

def box27654_15_gram58 : Tree 12 := .split 18 0xb540954084939053b072985243509540b287925390538532b07150718721327021707310 1 7 (-81382142948177) box27654_15_gram59 box27654_15_gram60
private theorem box27654_15_gram58_checked : box27654_15_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram58_run box27654_15_gram58_left_eq box27654_15_gram58_right_eq box27654_15_gram59_checked box27654_15_gram60_checked

def box27654_15_gram54 : Tree 12 := .split 5 0x73414350954054715071 0 7 (108845626701373) box27654_15_gram55 box27654_15_gram58
private theorem box27654_15_gram54_checked : box27654_15_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram54_run box27654_15_gram54_left_eq box27654_15_gram54_right_eq box27654_15_gram55_checked box27654_15_gram58_checked

def box27654_15_gram52 : Tree 12 := .split 0 0x0 1 7 (-83442373787960) box27654_15_gram53 box27654_15_gram54
private theorem box27654_15_gram52_checked : box27654_15_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram52_run box27654_15_gram52_left_eq box27654_15_gram52_right_eq box27654_15_gram53_checked box27654_15_gram54_checked

def box27654_15_gram46 : Tree 12 := .split 1 0xb174 0 7 (106434465221526) box27654_15_gram47 box27654_15_gram52
private theorem box27654_15_gram46_checked : box27654_15_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram46_run box27654_15_gram46_left_eq box27654_15_gram46_right_eq box27654_15_gram47_checked box27654_15_gram52_checked

def box27654_15_gram40 : Tree 12 := .split 1 0x8072 1 7 (-87562835467526) box27654_15_gram41 box27654_15_gram46
private theorem box27654_15_gram40_checked : box27654_15_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram40_run box27654_15_gram40_left_eq box27654_15_gram40_right_eq box27654_15_gram41_checked box27654_15_gram46_checked

private def box27654_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram39_right.bind (run row27654Orientation.signs 8 0xb07243509540b287b074507187212170))).map Grid.toRows)
private def box27654_15_gram61_run0 : Option (Grid 12) := box27654_15_gram61_run0Rows.map Grid.ofRows
private theorem box27654_15_gram61_run0_eq : (box27654_15_gram39_right.bind (run row27654Orientation.signs 8 0xb07243509540b287b074507187212170)) = box27654_15_gram61_run0 := by decide +kernel

private theorem box27654_15_gram61_run : box27654_15_gram39_right.bind (run row27654Orientation.signs 8 0xb07243509540b287b074507187212170) = box27654_15_gram61_run0 :=
  box27654_15_gram61_run0_eq

private def box27654_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram61_run0 0 0 1 7 (-87562835467526) false).map Grid.toRows)
private def box27654_15_gram61_left : Option (Grid 12) := box27654_15_gram61_leftRows.map Grid.ofRows
private theorem box27654_15_gram61_left_eq : splitChild? row27654Orientation.signs box27654_15_gram61_run0 0 0 1 7 (-87562835467526) false = box27654_15_gram61_left := by decide +kernel

private def box27654_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram61_run0 0 0 1 7 (-87562835467526) true).map Grid.toRows)
private def box27654_15_gram61_right : Option (Grid 12) := box27654_15_gram61_rightRows.map Grid.ofRows
private theorem box27654_15_gram61_right_eq : splitChild? row27654Orientation.signs box27654_15_gram61_run0 0 0 1 7 (-87562835467526) true = box27654_15_gram61_right := by decide +kernel

private def box27654_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram61_left.bind (run row27654Orientation.signs 32 0xa1b7a19791a5a795b175a17597a491749783a753a7b187b1a371a751a451b541a490b170a1709750a35098409540a310b0a5a095b175a0b490538471b071a45153414031b5409540b1759053843254714371507140718721327021707310))).map Grid.toRows)
private def box27654_15_gram62_run0 : Option (Grid 12) := box27654_15_gram62_run0Rows.map Grid.ofRows
private theorem box27654_15_gram62_run0_eq : (box27654_15_gram61_left.bind (run row27654Orientation.signs 32 0xa1b7a19791a5a795b175a17597a491749783a753a7b187b1a371a751a451b541a490b170a1709750a35098409540a310b0a5a095b175a0b490538471b071a45153414031b5409540b1759053843254714371507140718721327021707310)) = box27654_15_gram62_run0 := by decide +kernel

private def box27654_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram62_run0.bind (run row27654Orientation.signs 15 0xa1b7a19791a5a795b175a17597a491749783a753a7b187b1a371a751a451))).map Grid.toRows)
private def box27654_15_gram62_run32 : Option (Grid 12) := box27654_15_gram62_run32Rows.map Grid.ofRows
private theorem box27654_15_gram62_run32_eq : (box27654_15_gram62_run0.bind (run row27654Orientation.signs 15 0xa1b7a19791a5a795b175a17597a491749783a753a7b187b1a371a751a451)) = box27654_15_gram62_run32 := by decide +kernel

private theorem box27654_15_gram62_run : box27654_15_gram61_left.bind (run row27654Orientation.signs 47 0xa1b7a19791a5a795b175a17597a491749783a753a7b187b1a371a751a451b541a490b170a1709750a35098409540a310b0a5a095b175a0b490538471b071a45153414031b5409540b1759053843254714371507140718721327021707310) = box27654_15_gram62_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0xa1b7a19791a5a795b175a17597a491749783a753a7b187b1a371a751a451b541a490b170a1709750a35098409540a310b0a5a095b175a0b490538471b071a45153414031b5409540b1759053843254714371507140718721327021707310 box27654_15_gram62_run0_eq (box27654_15_gram62_run32_eq)

def box27654_15_gram62 : Tree 12 := .close 47 0xa1b7a19791a5a795b175a17597a491749783a753a7b187b1a371a751a451b541a490b170a1709750a35098409540a310b0a5a095b175a0b490538471b071a45153414031b5409540b1759053843254714371507140718721327021707310
private theorem box27654_15_gram62_checked : box27654_15_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram62_run (by decide +kernel)

private def box27654_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram61_right.bind (run row27654Orientation.signs 9 0x954090539540905343509540b17454715071))).map Grid.toRows)
private def box27654_15_gram63_run0 : Option (Grid 12) := box27654_15_gram63_run0Rows.map Grid.ofRows
private theorem box27654_15_gram63_run0_eq : (box27654_15_gram61_right.bind (run row27654Orientation.signs 9 0x954090539540905343509540b17454715071)) = box27654_15_gram63_run0 := by decide +kernel

private theorem box27654_15_gram63_run : box27654_15_gram61_right.bind (run row27654Orientation.signs 9 0x954090539540905343509540b17454715071) = box27654_15_gram63_run0 :=
  box27654_15_gram63_run0_eq

private def box27654_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram63_run0 0 0 0 7 (116079111140914) false).map Grid.toRows)
private def box27654_15_gram63_left : Option (Grid 12) := box27654_15_gram63_leftRows.map Grid.ofRows
private theorem box27654_15_gram63_left_eq : splitChild? row27654Orientation.signs box27654_15_gram63_run0 0 0 0 7 (116079111140914) false = box27654_15_gram63_left := by decide +kernel

private def box27654_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram63_run0 0 0 0 7 (116079111140914) true).map Grid.toRows)
private def box27654_15_gram63_right : Option (Grid 12) := box27654_15_gram63_rightRows.map Grid.ofRows
private theorem box27654_15_gram63_right_eq : splitChild? row27654Orientation.signs box27654_15_gram63_run0 0 0 0 7 (116079111140914) true = box27654_15_gram63_right := by decide +kernel

private def box27654_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram63_left.bind (run row27654Orientation.signs 3 0xb540b0727310))).map Grid.toRows)
private def box27654_15_gram64_run0 : Option (Grid 12) := box27654_15_gram64_run0Rows.map Grid.ofRows
private theorem box27654_15_gram64_run0_eq : (box27654_15_gram63_left.bind (run row27654Orientation.signs 3 0xb540b0727310)) = box27654_15_gram64_run0 := by decide +kernel

private theorem box27654_15_gram64_run : box27654_15_gram63_left.bind (run row27654Orientation.signs 3 0xb540b0727310) = box27654_15_gram64_run0 :=
  box27654_15_gram64_run0_eq

private def box27654_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram64_run0 0 0 1 7 (-83442373787960) false).map Grid.toRows)
private def box27654_15_gram64_left : Option (Grid 12) := box27654_15_gram64_leftRows.map Grid.ofRows
private theorem box27654_15_gram64_left_eq : splitChild? row27654Orientation.signs box27654_15_gram64_run0 0 0 1 7 (-83442373787960) false = box27654_15_gram64_left := by decide +kernel

private def box27654_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram64_run0 0 0 1 7 (-83442373787960) true).map Grid.toRows)
private def box27654_15_gram64_right : Option (Grid 12) := box27654_15_gram64_rightRows.map Grid.ofRows
private theorem box27654_15_gram64_right_eq : splitChild? row27654Orientation.signs box27654_15_gram64_run0 0 0 1 7 (-83442373787960) true = box27654_15_gram64_right := by decide +kernel

private def box27654_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram64_left.bind (run row27654Orientation.signs 32 0xa49797a5a795a975a47597a4a7549783a7b187b1a751a451a490b1709750a15098409540a1b750b7b0a5a095b175a0b4849390539852a751a45185415341403184b0a150b5409540b0a5a0959053843254714371b0715071407132707310))).map Grid.toRows)
private def box27654_15_gram65_run0 : Option (Grid 12) := box27654_15_gram65_run0Rows.map Grid.ofRows
private theorem box27654_15_gram65_run0_eq : (box27654_15_gram64_left.bind (run row27654Orientation.signs 32 0xa49797a5a795a975a47597a4a7549783a7b187b1a751a451a490b1709750a15098409540a1b750b7b0a5a095b175a0b4849390539852a751a45185415341403184b0a150b5409540b0a5a0959053843254714371b0715071407132707310)) = box27654_15_gram65_run0 := by decide +kernel

private def box27654_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram65_run0.bind (run row27654Orientation.signs 15 0xa49797a5a795a975a47597a4a7549783a7b187b1a751a451a490b1709750))).map Grid.toRows)
private def box27654_15_gram65_run32 : Option (Grid 12) := box27654_15_gram65_run32Rows.map Grid.ofRows
private theorem box27654_15_gram65_run32_eq : (box27654_15_gram65_run0.bind (run row27654Orientation.signs 15 0xa49797a5a795a975a47597a4a7549783a7b187b1a751a451a490b1709750)) = box27654_15_gram65_run32 := by decide +kernel

private theorem box27654_15_gram65_run : box27654_15_gram64_left.bind (run row27654Orientation.signs 47 0xa49797a5a795a975a47597a4a7549783a7b187b1a751a451a490b1709750a15098409540a1b750b7b0a5a095b175a0b4849390539852a751a45185415341403184b0a150b5409540b0a5a0959053843254714371b0715071407132707310) = box27654_15_gram65_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0xa49797a5a795a975a47597a4a7549783a7b187b1a751a451a490b1709750a15098409540a1b750b7b0a5a095b175a0b4849390539852a751a45185415341403184b0a150b5409540b0a5a0959053843254714371b0715071407132707310 box27654_15_gram65_run0_eq (box27654_15_gram65_run32_eq)

def box27654_15_gram65 : Tree 12 := .close 47 0xa49797a5a795a975a47597a4a7549783a7b187b1a751a451a490b1709750a15098409540a1b750b7b0a5a095b175a0b4849390539852a751a45185415341403184b0a150b5409540b0a5a0959053843254714371b0715071407132707310
private theorem box27654_15_gram65_checked : box27654_15_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram65_run (by decide +kernel)

private def box27654_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram64_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a4b983a451b321a490a150b94098409540a095a175a0b49053a7b18471b07184b0b9a050b7b287b0a5a095b175a0b487b1a451b170a150b5409540b0a5a09584939053985285328432b0713270b5409540b17490535471437150717341))).map Grid.toRows)
private def box27654_15_gram66_run0 : Option (Grid 12) := box27654_15_gram66_run0Rows.map Grid.ofRows
private theorem box27654_15_gram66_run0_eq : (box27654_15_gram64_right.bind (run row27654Orientation.signs 32 0x90b8b098b9a5b0a4b983a451b321a490a150b94098409540a095a175a0b49053a7b18471b07184b0b9a050b7b287b0a5a095b175a0b487b1a451b170a150b5409540b0a5a09584939053985285328432b0713270b5409540b17490535471437150717341)) = box27654_15_gram66_run0 := by decide +kernel

private def box27654_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram66_run0.bind (run row27654Orientation.signs 18 0x90b8b098b9a5b0a4b983a451b321a490a150b94098409540a095a175a0b49053a7b18471))).map Grid.toRows)
private def box27654_15_gram66_run32 : Option (Grid 12) := box27654_15_gram66_run32Rows.map Grid.ofRows
private theorem box27654_15_gram66_run32_eq : (box27654_15_gram66_run0.bind (run row27654Orientation.signs 18 0x90b8b098b9a5b0a4b983a451b321a490a150b94098409540a095a175a0b49053a7b18471)) = box27654_15_gram66_run32 := by decide +kernel

private theorem box27654_15_gram66_run : box27654_15_gram64_right.bind (run row27654Orientation.signs 50 0x90b8b098b9a5b0a4b983a451b321a490a150b94098409540a095a175a0b49053a7b18471b07184b0b9a050b7b287b0a5a095b175a0b487b1a451b170a150b5409540b0a5a09584939053985285328432b0713270b5409540b17490535471437150717341) = box27654_15_gram66_run32 :=
  run_from_eq row27654Orientation.signs 32 18 0x90b8b098b9a5b0a4b983a451b321a490a150b94098409540a095a175a0b49053a7b18471b07184b0b9a050b7b287b0a5a095b175a0b487b1a451b170a150b5409540b0a5a09584939053985285328432b0713270b5409540b17490535471437150717341 box27654_15_gram66_run0_eq (box27654_15_gram66_run32_eq)

def box27654_15_gram66 : Tree 12 := .close 50 0x90b8b098b9a5b0a4b983a451b321a490a150b94098409540a095a175a0b49053a7b18471b07184b0b9a050b7b287b0a5a095b175a0b487b1a451b170a150b5409540b0a5a09584939053985285328432b0713270b5409540b17490535471437150717341
private theorem box27654_15_gram66_checked : box27654_15_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram66_run (by decide +kernel)

def box27654_15_gram64 : Tree 12 := .split 3 0xb540b0727310 1 7 (-83442373787960) box27654_15_gram65 box27654_15_gram66
private theorem box27654_15_gram64_checked : box27654_15_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram64_run box27654_15_gram64_left_eq box27654_15_gram64_right_eq box27654_15_gram65_checked box27654_15_gram66_checked

private def box27654_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram63_right.bind (run row27654Orientation.signs 32 0x74a5a795a475a7b497a4a751a451974195a0a490a17091a5a095a175a7b4a0b4b071a451a490a1509540a095b175a0b49053a451a150b5409540b0a5a0959053b0715071))).map Grid.toRows)
private def box27654_15_gram67_run0 : Option (Grid 12) := box27654_15_gram67_run0Rows.map Grid.ofRows
private theorem box27654_15_gram67_run0_eq : (box27654_15_gram63_right.bind (run row27654Orientation.signs 32 0x74a5a795a475a7b497a4a751a451974195a0a490a17091a5a095a175a7b4a0b4b071a451a490a1509540a095b175a0b49053a451a150b5409540b0a5a0959053b0715071)) = box27654_15_gram67_run0 := by decide +kernel

private def box27654_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram67_run0.bind (run row27654Orientation.signs 2 0x74a5a795))).map Grid.toRows)
private def box27654_15_gram67_run32 : Option (Grid 12) := box27654_15_gram67_run32Rows.map Grid.ofRows
private theorem box27654_15_gram67_run32_eq : (box27654_15_gram67_run0.bind (run row27654Orientation.signs 2 0x74a5a795)) = box27654_15_gram67_run32 := by decide +kernel

private theorem box27654_15_gram67_run : box27654_15_gram63_right.bind (run row27654Orientation.signs 34 0x74a5a795a475a7b497a4a751a451974195a0a490a17091a5a095a175a7b4a0b4b071a451a490a1509540a095b175a0b49053a451a150b5409540b0a5a0959053b0715071) = box27654_15_gram67_run32 :=
  run_from_eq row27654Orientation.signs 32 2 0x74a5a795a475a7b497a4a751a451974195a0a490a17091a5a095a175a7b4a0b4b071a451a490a1509540a095b175a0b49053a451a150b5409540b0a5a0959053b0715071 box27654_15_gram67_run0_eq (box27654_15_gram67_run32_eq)

def box27654_15_gram67 : Tree 12 := .close 34 0x74a5a795a475a7b497a4a751a451974195a0a490a17091a5a095a175a7b4a0b4b071a451a490a1509540a095b175a0b49053a451a150b5409540b0a5a0959053b0715071
private theorem box27654_15_gram67_checked : box27654_15_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram67_run (by decide +kernel)

def box27654_15_gram63 : Tree 12 := .split 9 0x954090539540905343509540b17454715071 0 7 (116079111140914) box27654_15_gram64 box27654_15_gram67
private theorem box27654_15_gram63_checked : box27654_15_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram63_run box27654_15_gram63_left_eq box27654_15_gram63_right_eq box27654_15_gram64_checked box27654_15_gram67_checked

def box27654_15_gram61 : Tree 12 := .split 8 0xb07243509540b287b074507187212170 1 7 (-87562835467526) box27654_15_gram62 box27654_15_gram63
private theorem box27654_15_gram61_checked : box27654_15_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram61_run box27654_15_gram61_left_eq box27654_15_gram61_right_eq box27654_15_gram62_checked box27654_15_gram63_checked

def box27654_15_gram39 : Tree 12 := .split 1 0x5471 0 7 (111256788181220) box27654_15_gram40 box27654_15_gram61
theorem box27654_15_gram39_checked : box27654_15_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram39_run box27654_15_gram39_left_eq box27654_15_gram39_right_eq box27654_15_gram40_checked box27654_15_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
