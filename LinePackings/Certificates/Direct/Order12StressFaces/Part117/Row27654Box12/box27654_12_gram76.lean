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
private def box27654_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470))).map Grid.toRows)
private def box27654_12_gram76_run0 : Option (Grid 12) := box27654_12_gram76_run0Rows.map Grid.ofRows
private theorem box27654_12_gram76_run0_eq : (box27654_12_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470)) = box27654_12_gram76_run0 := by decide +kernel

private theorem box27654_12_gram76_run : box27654_12_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470) = box27654_12_gram76_run0 :=
  box27654_12_gram76_run0_eq

private def box27654_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram76_run0 0 0 1 7 (-87059687589064) false).map Grid.toRows)
private def box27654_12_gram76_left : Option (Grid 12) := box27654_12_gram76_leftRows.map Grid.ofRows
private theorem box27654_12_gram76_left_eq : splitChild? row27654Orientation.signs box27654_12_gram76_run0 0 0 1 7 (-87059687589064) false = box27654_12_gram76_left := by decide +kernel

private def box27654_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram76_run0 0 0 1 7 (-87059687589064) true).map Grid.toRows)
private def box27654_12_gram76_right : Option (Grid 12) := box27654_12_gram76_rightRows.map Grid.ofRows
private theorem box27654_12_gram76_right_eq : splitChild? row27654Orientation.signs box27654_12_gram76_run0 0 0 1 7 (-87059687589064) true = box27654_12_gram76_right := by decide +kernel

private def box27654_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram76_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_12_gram77_run0 : Option (Grid 12) := box27654_12_gram77_run0Rows.map Grid.ofRows
private theorem box27654_12_gram77_run0_eq : (box27654_12_gram76_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_12_gram77_run0 := by decide +kernel

private theorem box27654_12_gram77_run : box27654_12_gram76_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_12_gram77_run0 :=
  box27654_12_gram77_run0_eq

def box27654_12_gram77 : Tree 12 := .close 1 0x7210
private theorem box27654_12_gram77_checked : box27654_12_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram77_run (by decide +kernel)

private def box27654_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram76_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_12_gram78_run0 : Option (Grid 12) := box27654_12_gram78_run0Rows.map Grid.ofRows
private theorem box27654_12_gram78_run0_eq : (box27654_12_gram76_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_12_gram78_run0 := by decide +kernel

private theorem box27654_12_gram78_run : box27654_12_gram76_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_12_gram78_run0 :=
  box27654_12_gram78_run0_eq

private def box27654_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram78_run0 0 0 0 7 (159694389158855) false).map Grid.toRows)
private def box27654_12_gram78_left : Option (Grid 12) := box27654_12_gram78_leftRows.map Grid.ofRows
private theorem box27654_12_gram78_left_eq : splitChild? row27654Orientation.signs box27654_12_gram78_run0 0 0 0 7 (159694389158855) false = box27654_12_gram78_left := by decide +kernel

private def box27654_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram78_run0 0 0 0 7 (159694389158855) true).map Grid.toRows)
private def box27654_12_gram78_right : Option (Grid 12) := box27654_12_gram78_rightRows.map Grid.ofRows
private theorem box27654_12_gram78_right_eq : splitChild? row27654Orientation.signs box27654_12_gram78_run0 0 0 0 7 (159694389158855) true = box27654_12_gram78_right := by decide +kernel

private theorem box27654_12_gram79_run : box27654_12_gram78_left.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram78_left :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram78_left

private def box27654_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram78_left 0 0 1 7 (-56823924536761) false).map Grid.toRows)
private def box27654_12_gram79_left : Option (Grid 12) := box27654_12_gram79_leftRows.map Grid.ofRows
private theorem box27654_12_gram79_left_eq : splitChild? row27654Orientation.signs box27654_12_gram78_left 0 0 1 7 (-56823924536761) false = box27654_12_gram79_left := by decide +kernel

private def box27654_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram78_left 0 0 1 7 (-56823924536761) true).map Grid.toRows)
private def box27654_12_gram79_right : Option (Grid 12) := box27654_12_gram79_rightRows.map Grid.ofRows
private theorem box27654_12_gram79_right_eq : splitChild? row27654Orientation.signs box27654_12_gram78_left 0 0 1 7 (-56823924536761) true = box27654_12_gram79_right := by decide +kernel

private theorem box27654_12_gram80_run : box27654_12_gram79_left.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram79_left :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram79_left

private def box27654_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram79_left 0 0 0 7 (139116679908059) false).map Grid.toRows)
private def box27654_12_gram80_left : Option (Grid 12) := box27654_12_gram80_leftRows.map Grid.ofRows
private theorem box27654_12_gram80_left_eq : splitChild? row27654Orientation.signs box27654_12_gram79_left 0 0 0 7 (139116679908059) false = box27654_12_gram80_left := by decide +kernel

private def box27654_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram79_left 0 0 0 7 (139116679908059) true).map Grid.toRows)
private def box27654_12_gram80_right : Option (Grid 12) := box27654_12_gram80_rightRows.map Grid.ofRows
private theorem box27654_12_gram80_right_eq : splitChild? row27654Orientation.signs box27654_12_gram79_left 0 0 0 7 (139116679908059) true = box27654_12_gram80_right := by decide +kernel

private theorem box27654_12_gram81_run : box27654_12_gram80_left.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram80_left :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram80_left

private def box27654_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram80_left 0 0 1 7 (-71941806062913) false).map Grid.toRows)
private def box27654_12_gram81_left : Option (Grid 12) := box27654_12_gram81_leftRows.map Grid.ofRows
private theorem box27654_12_gram81_left_eq : splitChild? row27654Orientation.signs box27654_12_gram80_left 0 0 1 7 (-71941806062913) false = box27654_12_gram81_left := by decide +kernel

private def box27654_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram80_left 0 0 1 7 (-71941806062913) true).map Grid.toRows)
private def box27654_12_gram81_right : Option (Grid 12) := box27654_12_gram81_rightRows.map Grid.ofRows
private theorem box27654_12_gram81_right_eq : splitChild? row27654Orientation.signs box27654_12_gram80_left 0 0 1 7 (-71941806062913) true = box27654_12_gram81_right := by decide +kernel

private def box27654_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram81_left.bind (run row27654Orientation.signs 6 0x954090539540435054715071))).map Grid.toRows)
private def box27654_12_gram82_run0 : Option (Grid 12) := box27654_12_gram82_run0Rows.map Grid.ofRows
private theorem box27654_12_gram82_run0_eq : (box27654_12_gram81_left.bind (run row27654Orientation.signs 6 0x954090539540435054715071)) = box27654_12_gram82_run0 := by decide +kernel

private theorem box27654_12_gram82_run : box27654_12_gram81_left.bind (run row27654Orientation.signs 6 0x954090539540435054715071) = box27654_12_gram82_run0 :=
  box27654_12_gram82_run0_eq

private def box27654_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram82_run0 0 0 0 7 (128827825282661) false).map Grid.toRows)
private def box27654_12_gram82_left : Option (Grid 12) := box27654_12_gram82_leftRows.map Grid.ofRows
private theorem box27654_12_gram82_left_eq : splitChild? row27654Orientation.signs box27654_12_gram82_run0 0 0 0 7 (128827825282661) false = box27654_12_gram82_left := by decide +kernel

private def box27654_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram82_run0 0 0 0 7 (128827825282661) true).map Grid.toRows)
private def box27654_12_gram82_right : Option (Grid 12) := box27654_12_gram82_rightRows.map Grid.ofRows
private theorem box27654_12_gram82_right_eq : splitChild? row27654Orientation.signs box27654_12_gram82_run0 0 0 0 7 (128827825282661) true = box27654_12_gram82_right := by decide +kernel

private def box27654_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram82_left.bind (run row27654Orientation.signs 4 0x8721327021707310))).map Grid.toRows)
private def box27654_12_gram83_run0 : Option (Grid 12) := box27654_12_gram83_run0Rows.map Grid.ofRows
private theorem box27654_12_gram83_run0_eq : (box27654_12_gram82_left.bind (run row27654Orientation.signs 4 0x8721327021707310)) = box27654_12_gram83_run0 := by decide +kernel

private theorem box27654_12_gram83_run : box27654_12_gram82_left.bind (run row27654Orientation.signs 4 0x8721327021707310) = box27654_12_gram83_run0 :=
  box27654_12_gram83_run0_eq

private def box27654_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram83_run0 0 0 1 7 (-79500746825989) false).map Grid.toRows)
private def box27654_12_gram83_left : Option (Grid 12) := box27654_12_gram83_leftRows.map Grid.ofRows
private theorem box27654_12_gram83_left_eq : splitChild? row27654Orientation.signs box27654_12_gram83_run0 0 0 1 7 (-79500746825989) false = box27654_12_gram83_left := by decide +kernel

private def box27654_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram83_run0 0 0 1 7 (-79500746825989) true).map Grid.toRows)
private def box27654_12_gram83_right : Option (Grid 12) := box27654_12_gram83_rightRows.map Grid.ofRows
private theorem box27654_12_gram83_right_eq : splitChild? row27654Orientation.signs box27654_12_gram83_run0 0 0 1 7 (-79500746825989) true = box27654_12_gram83_right := by decide +kernel

private def box27654_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram83_left.bind (run row27654Orientation.signs 32 0xa974a7549783a7b187b1a751a451974198b0a490b170a1709150b94091a5b0a5a095b175a175a7b4a0b4b98390539852a4515341b321b9a0a490b270b1709250a150b5409540b0a5a095a475a0b4905380325471b0715071852121707310))).map Grid.toRows)
private def box27654_12_gram84_run0 : Option (Grid 12) := box27654_12_gram84_run0Rows.map Grid.ofRows
private theorem box27654_12_gram84_run0_eq : (box27654_12_gram83_left.bind (run row27654Orientation.signs 32 0xa974a7549783a7b187b1a751a451974198b0a490b170a1709150b94091a5b0a5a095b175a175a7b4a0b4b98390539852a4515341b321b9a0a490b270b1709250a150b5409540b0a5a095a475a0b4905380325471b0715071852121707310)) = box27654_12_gram84_run0 := by decide +kernel

private def box27654_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram84_run0.bind (run row27654Orientation.signs 15 0xa974a7549783a7b187b1a751a451974198b0a490b170a1709150b94091a5))).map Grid.toRows)
private def box27654_12_gram84_run32 : Option (Grid 12) := box27654_12_gram84_run32Rows.map Grid.ofRows
private theorem box27654_12_gram84_run32_eq : (box27654_12_gram84_run0.bind (run row27654Orientation.signs 15 0xa974a7549783a7b187b1a751a451974198b0a490b170a1709150b94091a5)) = box27654_12_gram84_run32 := by decide +kernel

private theorem box27654_12_gram84_run : box27654_12_gram83_left.bind (run row27654Orientation.signs 47 0xa974a7549783a7b187b1a751a451974198b0a490b170a1709150b94091a5b0a5a095b175a175a7b4a0b4b98390539852a4515341b321b9a0a490b270b1709250a150b5409540b0a5a095a475a0b4905380325471b0715071852121707310) = box27654_12_gram84_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0xa974a7549783a7b187b1a751a451974198b0a490b170a1709150b94091a5b0a5a095b175a175a7b4a0b4b98390539852a4515341b321b9a0a490b270b1709250a150b5409540b0a5a095a475a0b4905380325471b0715071852121707310 box27654_12_gram84_run0_eq (box27654_12_gram84_run32_eq)

def box27654_12_gram84 : Tree 12 := .close 47 0xa974a7549783a7b187b1a751a451974198b0a490b170a1709150b94091a5b0a5a095b175a175a7b4a0b4b98390539852a4515341b321b9a0a490b270b1709250a150b5409540b0a5a095a475a0b4905380325471b0715071852121707310
private theorem box27654_12_gram84_checked : box27654_12_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram83_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram84_run (by decide +kernel)

private def box27654_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram83_right.bind (run row27654Orientation.signs 32 0x908780a697a560a5a795a7b497a4a094905387b1a871a751a451b170a17097ba95ba65bab6a9b9a5a175a7b4b0a4b983a451b321a490b270a150b940b0a5a095b175a175a7b4a0b49053985287b1a451b9a0a490b1709250a150b5409540b0a5a0959053954090538532b07132509540a475b174905354715071))).map Grid.toRows)
private def box27654_12_gram85_run0 : Option (Grid 12) := box27654_12_gram85_run0Rows.map Grid.ofRows
private theorem box27654_12_gram85_run0_eq : (box27654_12_gram83_right.bind (run row27654Orientation.signs 32 0x908780a697a560a5a795a7b497a4a094905387b1a871a751a451b170a17097ba95ba65bab6a9b9a5a175a7b4b0a4b983a451b321a490b270a150b940b0a5a095b175a175a7b4a0b49053985287b1a451b9a0a490b1709250a150b5409540b0a5a0959053954090538532b07132509540a475b174905354715071)) = box27654_12_gram85_run0 := by decide +kernel

private def box27654_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram85_run0.bind (run row27654Orientation.signs 29 0x908780a697a560a5a795a7b497a4a094905387b1a871a751a451b170a17097ba95ba65bab6a9b9a5a175a7b4b0a4b983a451b321a490b270a150))).map Grid.toRows)
private def box27654_12_gram85_run32 : Option (Grid 12) := box27654_12_gram85_run32Rows.map Grid.ofRows
private theorem box27654_12_gram85_run32_eq : (box27654_12_gram85_run0.bind (run row27654Orientation.signs 29 0x908780a697a560a5a795a7b497a4a094905387b1a871a751a451b170a17097ba95ba65bab6a9b9a5a175a7b4b0a4b983a451b321a490b270a150)) = box27654_12_gram85_run32 := by decide +kernel

private theorem box27654_12_gram85_run : box27654_12_gram83_right.bind (run row27654Orientation.signs 61 0x908780a697a560a5a795a7b497a4a094905387b1a871a751a451b170a17097ba95ba65bab6a9b9a5a175a7b4b0a4b983a451b321a490b270a150b940b0a5a095b175a175a7b4a0b49053985287b1a451b9a0a490b1709250a150b5409540b0a5a0959053954090538532b07132509540a475b174905354715071) = box27654_12_gram85_run32 :=
  run_from_eq row27654Orientation.signs 32 29 0x908780a697a560a5a795a7b497a4a094905387b1a871a751a451b170a17097ba95ba65bab6a9b9a5a175a7b4b0a4b983a451b321a490b270a150b940b0a5a095b175a175a7b4a0b49053985287b1a451b9a0a490b1709250a150b5409540b0a5a0959053954090538532b07132509540a475b174905354715071 box27654_12_gram85_run0_eq (box27654_12_gram85_run32_eq)

def box27654_12_gram85 : Tree 12 := .close 61 0x908780a697a560a5a795a7b497a4a094905387b1a871a751a451b170a17097ba95ba65bab6a9b9a5a175a7b4b0a4b983a451b321a490b270a150b940b0a5a095b175a175a7b4a0b49053985287b1a451b9a0a490b1709250a150b5409540b0a5a0959053954090538532b07132509540a475b174905354715071
private theorem box27654_12_gram85_checked : box27654_12_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram83_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram85_run (by decide +kernel)

def box27654_12_gram83 : Tree 12 := .split 4 0x8721327021707310 1 7 (-79500746825989) box27654_12_gram84 box27654_12_gram85
private theorem box27654_12_gram83_checked : box27654_12_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram83_run box27654_12_gram83_left_eq box27654_12_gram83_right_eq box27654_12_gram84_checked box27654_12_gram85_checked

private def box27654_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram82_right.bind (run row27654Orientation.signs 32 0x40b840b7b4a7b0a7a795a095a7b480b497a48094849397839053a7b187b184b1a751a45198415341403184b0a4908490b170a17098509750a45095409140b0a5a095a0b484939053985287328532843280324371b0715071407132707310))).map Grid.toRows)
private def box27654_12_gram86_run0 : Option (Grid 12) := box27654_12_gram86_run0Rows.map Grid.ofRows
private theorem box27654_12_gram86_run0_eq : (box27654_12_gram82_right.bind (run row27654Orientation.signs 32 0x40b840b7b4a7b0a7a795a095a7b480b497a48094849397839053a7b187b184b1a751a45198415341403184b0a4908490b170a17098509750a45095409140b0a5a095a0b484939053985287328532843280324371b0715071407132707310)) = box27654_12_gram86_run0 := by decide +kernel

private def box27654_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram86_run0.bind (run row27654Orientation.signs 15 0x40b840b7b4a7b0a7a795a095a7b480b497a48094849397839053a7b187b1))).map Grid.toRows)
private def box27654_12_gram86_run32 : Option (Grid 12) := box27654_12_gram86_run32Rows.map Grid.ofRows
private theorem box27654_12_gram86_run32_eq : (box27654_12_gram86_run0.bind (run row27654Orientation.signs 15 0x40b840b7b4a7b0a7a795a095a7b480b497a48094849397839053a7b187b1)) = box27654_12_gram86_run32 := by decide +kernel

private theorem box27654_12_gram86_run : box27654_12_gram82_right.bind (run row27654Orientation.signs 47 0x40b840b7b4a7b0a7a795a095a7b480b497a48094849397839053a7b187b184b1a751a45198415341403184b0a4908490b170a17098509750a45095409140b0a5a095a0b484939053985287328532843280324371b0715071407132707310) = box27654_12_gram86_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0x40b840b7b4a7b0a7a795a095a7b480b497a48094849397839053a7b187b184b1a751a45198415341403184b0a4908490b170a17098509750a45095409140b0a5a095a0b484939053985287328532843280324371b0715071407132707310 box27654_12_gram86_run0_eq (box27654_12_gram86_run32_eq)

def box27654_12_gram86 : Tree 12 := .close 47 0x40b840b7b4a7b0a7a795a095a7b480b497a48094849397839053a7b187b184b1a751a45198415341403184b0a4908490b170a17098509750a45095409140b0a5a095a0b484939053985287328532843280324371b0715071407132707310
private theorem box27654_12_gram86_checked : box27654_12_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram86_run (by decide +kernel)

def box27654_12_gram82 : Tree 12 := .split 6 0x954090539540435054715071 0 7 (128827825282661) box27654_12_gram83 box27654_12_gram86
private theorem box27654_12_gram82_checked : box27654_12_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram82_run box27654_12_gram82_left_eq box27654_12_gram82_right_eq box27654_12_gram83_checked box27654_12_gram86_checked

private def box27654_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram81_right.bind (run row27654Orientation.signs 7 0x5471715454717154547171545471))).map Grid.toRows)
private def box27654_12_gram87_run0 : Option (Grid 12) := box27654_12_gram87_run0Rows.map Grid.ofRows
private theorem box27654_12_gram87_run0_eq : (box27654_12_gram81_right.bind (run row27654Orientation.signs 7 0x5471715454717154547171545471)) = box27654_12_gram87_run0 := by decide +kernel

private theorem box27654_12_gram87_run : box27654_12_gram81_right.bind (run row27654Orientation.signs 7 0x5471715454717154547171545471) = box27654_12_gram87_run0 :=
  box27654_12_gram87_run0_eq

def box27654_12_gram87 : Tree 12 := .close 7 0x5471715454717154547171545471
private theorem box27654_12_gram87_checked : box27654_12_gram87.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram87_run (by decide +kernel)

def box27654_12_gram81 : Tree 12 := .split 0 0x0 1 7 (-71941806062913) box27654_12_gram82 box27654_12_gram87
private theorem box27654_12_gram81_checked : box27654_12_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram81_run box27654_12_gram81_left_eq box27654_12_gram81_right_eq box27654_12_gram82_checked box27654_12_gram87_checked

private def box27654_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram80_right.bind (run row27654Orientation.signs 7 0x10baa09590539540b07450715470))).map Grid.toRows)
private def box27654_12_gram88_run0 : Option (Grid 12) := box27654_12_gram88_run0Rows.map Grid.ofRows
private theorem box27654_12_gram88_run0_eq : (box27654_12_gram80_right.bind (run row27654Orientation.signs 7 0x10baa09590539540b07450715470)) = box27654_12_gram88_run0 := by decide +kernel

private theorem box27654_12_gram88_run : box27654_12_gram80_right.bind (run row27654Orientation.signs 7 0x10baa09590539540b07450715470) = box27654_12_gram88_run0 :=
  box27654_12_gram88_run0_eq

def box27654_12_gram88 : Tree 12 := .close 7 0x10baa09590539540b07450715470
private theorem box27654_12_gram88_checked : box27654_12_gram88.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram88_run (by decide +kernel)

def box27654_12_gram80 : Tree 12 := .split 0 0x0 0 7 (139116679908059) box27654_12_gram81 box27654_12_gram88
private theorem box27654_12_gram80_checked : box27654_12_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram80_run box27654_12_gram80_left_eq box27654_12_gram80_right_eq box27654_12_gram81_checked box27654_12_gram88_checked

private def box27654_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram79_right.bind (run row27654Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27654_12_gram89_run0 : Option (Grid 12) := box27654_12_gram89_run0Rows.map Grid.ofRows
private theorem box27654_12_gram89_run0_eq : (box27654_12_gram79_right.bind (run row27654Orientation.signs 1 0x7541)) = box27654_12_gram89_run0 := by decide +kernel

private theorem box27654_12_gram89_run : box27654_12_gram79_right.bind (run row27654Orientation.signs 1 0x7541) = box27654_12_gram89_run0 :=
  box27654_12_gram89_run0_eq

def box27654_12_gram89 : Tree 12 := .close 1 0x7541
private theorem box27654_12_gram89_checked : box27654_12_gram89.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram89_run (by decide +kernel)

def box27654_12_gram79 : Tree 12 := .split 0 0x0 1 7 (-56823924536761) box27654_12_gram80 box27654_12_gram89
private theorem box27654_12_gram79_checked : box27654_12_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram79_run box27654_12_gram79_left_eq box27654_12_gram79_right_eq box27654_12_gram80_checked box27654_12_gram89_checked

private def box27654_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram78_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_12_gram90_run0 : Option (Grid 12) := box27654_12_gram90_run0Rows.map Grid.ofRows
private theorem box27654_12_gram90_run0_eq : (box27654_12_gram78_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_12_gram90_run0 := by decide +kernel

private theorem box27654_12_gram90_run : box27654_12_gram78_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_12_gram90_run0 :=
  box27654_12_gram90_run0_eq

def box27654_12_gram90 : Tree 12 := .close 1 0x5470
private theorem box27654_12_gram90_checked : box27654_12_gram90.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram90_run (by decide +kernel)

def box27654_12_gram78 : Tree 12 := .split 1 0xb174 0 7 (159694389158855) box27654_12_gram79 box27654_12_gram90
private theorem box27654_12_gram78_checked : box27654_12_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram76_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram78_run box27654_12_gram78_left_eq box27654_12_gram78_right_eq box27654_12_gram79_checked box27654_12_gram90_checked

def box27654_12_gram76 : Tree 12 := .split 2 0xa4515470 1 7 (-87059687589064) box27654_12_gram77 box27654_12_gram78
theorem box27654_12_gram76_checked : box27654_12_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram76_run box27654_12_gram76_left_eq box27654_12_gram76_right_eq box27654_12_gram77_checked box27654_12_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
