module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds

/-! # Gram checks for row 27654 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_11_gram72_run : box27654_11_gram0_right.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram0_right :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram0_right

private def box27654_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram0_right 0 0 1 7 (-87410247367052) false).map Grid.toRows)
private def box27654_11_gram72_left : Option (Grid 12) := box27654_11_gram72_leftRows.map Grid.ofRows
private theorem box27654_11_gram72_left_eq : splitChild? row27654Orientation.signs box27654_11_gram0_right 0 0 1 7 (-87410247367052) false = box27654_11_gram72_left := by decide +kernel

private def box27654_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram0_right 0 0 1 7 (-87410247367052) true).map Grid.toRows)
private def box27654_11_gram72_right : Option (Grid 12) := box27654_11_gram72_rightRows.map Grid.ofRows
private theorem box27654_11_gram72_right_eq : splitChild? row27654Orientation.signs box27654_11_gram0_right 0 0 1 7 (-87410247367052) true = box27654_11_gram72_right := by decide +kernel

private def box27654_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram72_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_11_gram73_run0 : Option (Grid 12) := box27654_11_gram73_run0Rows.map Grid.ofRows
private theorem box27654_11_gram73_run0_eq : (box27654_11_gram72_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_11_gram73_run0 := by decide +kernel

private theorem box27654_11_gram73_run : box27654_11_gram72_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_11_gram73_run0 :=
  box27654_11_gram73_run0_eq

def box27654_11_gram73 : Tree 12 := .close 1 0x7210
private theorem box27654_11_gram73_checked : box27654_11_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram73_run (by decide +kernel)

private def box27654_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram72_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_11_gram74_run0 : Option (Grid 12) := box27654_11_gram74_run0Rows.map Grid.ofRows
private theorem box27654_11_gram74_run0_eq : (box27654_11_gram72_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_11_gram74_run0 := by decide +kernel

private theorem box27654_11_gram74_run : box27654_11_gram72_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_11_gram74_run0 :=
  box27654_11_gram74_run0_eq

private def box27654_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram74_run0 0 0 0 7 (159780080933405) false).map Grid.toRows)
private def box27654_11_gram74_left : Option (Grid 12) := box27654_11_gram74_leftRows.map Grid.ofRows
private theorem box27654_11_gram74_left_eq : splitChild? row27654Orientation.signs box27654_11_gram74_run0 0 0 0 7 (159780080933405) false = box27654_11_gram74_left := by decide +kernel

private def box27654_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram74_run0 0 0 0 7 (159780080933405) true).map Grid.toRows)
private def box27654_11_gram74_right : Option (Grid 12) := box27654_11_gram74_rightRows.map Grid.ofRows
private theorem box27654_11_gram74_right_eq : splitChild? row27654Orientation.signs box27654_11_gram74_run0 0 0 0 7 (159780080933405) true = box27654_11_gram74_right := by decide +kernel

private theorem box27654_11_gram75_run : box27654_11_gram74_left.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram74_left :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram74_left

private def box27654_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram74_left 0 0 1 7 (-56453108886075) false).map Grid.toRows)
private def box27654_11_gram75_left : Option (Grid 12) := box27654_11_gram75_leftRows.map Grid.ofRows
private theorem box27654_11_gram75_left_eq : splitChild? row27654Orientation.signs box27654_11_gram74_left 0 0 1 7 (-56453108886075) false = box27654_11_gram75_left := by decide +kernel

private def box27654_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram74_left 0 0 1 7 (-56453108886075) true).map Grid.toRows)
private def box27654_11_gram75_right : Option (Grid 12) := box27654_11_gram75_rightRows.map Grid.ofRows
private theorem box27654_11_gram75_right_eq : splitChild? row27654Orientation.signs box27654_11_gram74_left 0 0 1 7 (-56453108886075) true = box27654_11_gram75_right := by decide +kernel

private theorem box27654_11_gram76_run : box27654_11_gram75_left.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram75_left :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram75_left

private def box27654_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram75_left 0 0 0 7 (138794003510095) false).map Grid.toRows)
private def box27654_11_gram76_left : Option (Grid 12) := box27654_11_gram76_leftRows.map Grid.ofRows
private theorem box27654_11_gram76_left_eq : splitChild? row27654Orientation.signs box27654_11_gram75_left 0 0 0 7 (138794003510095) false = box27654_11_gram76_left := by decide +kernel

private def box27654_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram75_left 0 0 0 7 (138794003510095) true).map Grid.toRows)
private def box27654_11_gram76_right : Option (Grid 12) := box27654_11_gram76_rightRows.map Grid.ofRows
private theorem box27654_11_gram76_right_eq : splitChild? row27654Orientation.signs box27654_11_gram75_left 0 0 0 7 (138794003510095) true = box27654_11_gram76_right := by decide +kernel

private theorem box27654_11_gram77_run : box27654_11_gram76_left.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram76_left :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram76_left

private def box27654_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram76_left 0 0 1 7 (-71931678126564) false).map Grid.toRows)
private def box27654_11_gram77_left : Option (Grid 12) := box27654_11_gram77_leftRows.map Grid.ofRows
private theorem box27654_11_gram77_left_eq : splitChild? row27654Orientation.signs box27654_11_gram76_left 0 0 1 7 (-71931678126564) false = box27654_11_gram77_left := by decide +kernel

private def box27654_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram76_left 0 0 1 7 (-71931678126564) true).map Grid.toRows)
private def box27654_11_gram77_right : Option (Grid 12) := box27654_11_gram77_rightRows.map Grid.ofRows
private theorem box27654_11_gram77_right_eq : splitChild? row27654Orientation.signs box27654_11_gram76_left 0 0 1 7 (-71931678126564) true = box27654_11_gram77_right := by decide +kernel

private def box27654_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram77_left.bind (run row27654Orientation.signs 4 0x4350954054715071))).map Grid.toRows)
private def box27654_11_gram78_run0 : Option (Grid 12) := box27654_11_gram78_run0Rows.map Grid.ofRows
private theorem box27654_11_gram78_run0_eq : (box27654_11_gram77_left.bind (run row27654Orientation.signs 4 0x4350954054715071)) = box27654_11_gram78_run0 := by decide +kernel

private theorem box27654_11_gram78_run : box27654_11_gram77_left.bind (run row27654Orientation.signs 4 0x4350954054715071) = box27654_11_gram78_run0 :=
  box27654_11_gram78_run0_eq

private def box27654_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram78_run0 0 0 0 7 (128300964798440) false).map Grid.toRows)
private def box27654_11_gram78_left : Option (Grid 12) := box27654_11_gram78_leftRows.map Grid.ofRows
private theorem box27654_11_gram78_left_eq : splitChild? row27654Orientation.signs box27654_11_gram78_run0 0 0 0 7 (128300964798440) false = box27654_11_gram78_left := by decide +kernel

private def box27654_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram78_run0 0 0 0 7 (128300964798440) true).map Grid.toRows)
private def box27654_11_gram78_right : Option (Grid 12) := box27654_11_gram78_rightRows.map Grid.ofRows
private theorem box27654_11_gram78_right_eq : splitChild? row27654Orientation.signs box27654_11_gram78_run0 0 0 0 7 (128300964798440) true = box27654_11_gram78_right := by decide +kernel

private def box27654_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram78_left.bind (run row27654Orientation.signs 4 0x8072327021707310))).map Grid.toRows)
private def box27654_11_gram79_run0 : Option (Grid 12) := box27654_11_gram79_run0Rows.map Grid.ofRows
private theorem box27654_11_gram79_run0_eq : (box27654_11_gram78_left.bind (run row27654Orientation.signs 4 0x8072327021707310)) = box27654_11_gram79_run0 := by decide +kernel

private theorem box27654_11_gram79_run : box27654_11_gram78_left.bind (run row27654Orientation.signs 4 0x8072327021707310) = box27654_11_gram79_run0 :=
  box27654_11_gram79_run0_eq

private def box27654_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram79_run0 0 0 1 7 (-79670962746808) false).map Grid.toRows)
private def box27654_11_gram79_left : Option (Grid 12) := box27654_11_gram79_leftRows.map Grid.ofRows
private theorem box27654_11_gram79_left_eq : splitChild? row27654Orientation.signs box27654_11_gram79_run0 0 0 1 7 (-79670962746808) false = box27654_11_gram79_left := by decide +kernel

private def box27654_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram79_run0 0 0 1 7 (-79670962746808) true).map Grid.toRows)
private def box27654_11_gram79_right : Option (Grid 12) := box27654_11_gram79_rightRows.map Grid.ofRows
private theorem box27654_11_gram79_right_eq : splitChild? row27654Orientation.signs box27654_11_gram79_run0 0 0 1 7 (-79670962746808) true = box27654_11_gram79_right := by decide +kernel

private def box27654_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram79_left.bind (run row27654Orientation.signs 29 0xa451a490a17040b7a095a175a7b4a0b4b0a49053a451a490a1709540a495a095a0b49053a451534195409053a15254714371b071507121707310))).map Grid.toRows)
private def box27654_11_gram80_run0 : Option (Grid 12) := box27654_11_gram80_run0Rows.map Grid.ofRows
private theorem box27654_11_gram80_run0_eq : (box27654_11_gram79_left.bind (run row27654Orientation.signs 29 0xa451a490a17040b7a095a175a7b4a0b4b0a49053a451a490a1709540a495a095a0b49053a451534195409053a15254714371b071507121707310)) = box27654_11_gram80_run0 := by decide +kernel

private theorem box27654_11_gram80_run : box27654_11_gram79_left.bind (run row27654Orientation.signs 29 0xa451a490a17040b7a095a175a7b4a0b4b0a49053a451a490a1709540a495a095a0b49053a451534195409053a15254714371b071507121707310) = box27654_11_gram80_run0 :=
  box27654_11_gram80_run0_eq

def box27654_11_gram80 : Tree 12 := .close 29 0xa451a490a17040b7a095a175a7b4a0b4b0a49053a451a490a1709540a495a095a0b49053a451534195409053a15254714371b071507121707310
private theorem box27654_11_gram80_checked : box27654_11_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram80_run (by decide +kernel)

private def box27654_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram79_right.bind (run row27654Orientation.signs 32 0x40a990b8a4b7b0a7b9a5a795a095a975a7b4a0b497a4b983a751a451974198b0a490a170b940974050b791a5a095a175a7b4a0b4b0a4b9839053b071a451b321b9a0a490b270b170a150a095b175a175a7b4a0b4a451a490a150b5409540b0a5a0959852a052a495a29592539053954090538532b07132509540b174905354715071))).map Grid.toRows)
private def box27654_11_gram81_run0 : Option (Grid 12) := box27654_11_gram81_run0Rows.map Grid.ofRows
private theorem box27654_11_gram81_run0_eq : (box27654_11_gram79_right.bind (run row27654Orientation.signs 32 0x40a990b8a4b7b0a7b9a5a795a095a975a7b4a0b497a4b983a751a451974198b0a490a170b940974050b791a5a095a175a7b4a0b4b0a4b9839053b071a451b321b9a0a490b270b170a150a095b175a175a7b4a0b4a451a490a150b5409540b0a5a0959852a052a495a29592539053954090538532b07132509540b174905354715071)) = box27654_11_gram81_run0 := by decide +kernel

private def box27654_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram81_run0.bind (run row27654Orientation.signs 32 0x40a990b8a4b7b0a7b9a5a795a095a975a7b4a0b497a4b983a751a451974198b0a490a170b940974050b791a5a095a175a7b4a0b4b0a4b9839053b071a451b321b9a0))).map Grid.toRows)
private def box27654_11_gram81_run32 : Option (Grid 12) := box27654_11_gram81_run32Rows.map Grid.ofRows
private theorem box27654_11_gram81_run32_eq : (box27654_11_gram81_run0.bind (run row27654Orientation.signs 32 0x40a990b8a4b7b0a7b9a5a795a095a975a7b4a0b497a4b983a751a451974198b0a490a170b940974050b791a5a095a175a7b4a0b4b0a4b9839053b071a451b321b9a0)) = box27654_11_gram81_run32 := by decide +kernel

private def box27654_11_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram81_run32.bind (run row27654Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box27654_11_gram81_run64 : Option (Grid 12) := box27654_11_gram81_run64Rows.map Grid.ofRows
private theorem box27654_11_gram81_run64_eq : (box27654_11_gram81_run32.bind (run row27654Orientation.signs 1 0x40a9)) = box27654_11_gram81_run64 := by decide +kernel

private theorem box27654_11_gram81_run : box27654_11_gram79_right.bind (run row27654Orientation.signs 65 0x40a990b8a4b7b0a7b9a5a795a095a975a7b4a0b497a4b983a751a451974198b0a490a170b940974050b791a5a095a175a7b4a0b4b0a4b9839053b071a451b321b9a0a490b270b170a150a095b175a175a7b4a0b4a451a490a150b5409540b0a5a0959852a052a495a29592539053954090538532b07132509540b174905354715071) = box27654_11_gram81_run64 :=
  run_from_eq row27654Orientation.signs 32 33 0x40a990b8a4b7b0a7b9a5a795a095a975a7b4a0b497a4b983a751a451974198b0a490a170b940974050b791a5a095a175a7b4a0b4b0a4b9839053b071a451b321b9a0a490b270b170a150a095b175a175a7b4a0b4a451a490a150b5409540b0a5a0959852a052a495a29592539053954090538532b07132509540b174905354715071 box27654_11_gram81_run0_eq (run_from_eq row27654Orientation.signs 32 1 0x40a990b8a4b7b0a7b9a5a795a095a975a7b4a0b497a4b983a751a451974198b0a490a170b940974050b791a5a095a175a7b4a0b4b0a4b9839053b071a451b321b9a0 box27654_11_gram81_run32_eq (box27654_11_gram81_run64_eq))

def box27654_11_gram81 : Tree 12 := .close 65 0x40a990b8a4b7b0a7b9a5a795a095a975a7b4a0b497a4b983a751a451974198b0a490a170b940974050b791a5a095a175a7b4a0b4b0a4b9839053b071a451b321b9a0a490b270b170a150a095b175a175a7b4a0b4a451a490a150b5409540b0a5a0959852a052a495a29592539053954090538532b07132509540b174905354715071
private theorem box27654_11_gram81_checked : box27654_11_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram81_run (by decide +kernel)

def box27654_11_gram79 : Tree 12 := .split 4 0x8072327021707310 1 7 (-79670962746808) box27654_11_gram80 box27654_11_gram81
private theorem box27654_11_gram79_checked : box27654_11_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram78_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram79_run box27654_11_gram79_left_eq box27654_11_gram79_right_eq box27654_11_gram80_checked box27654_11_gram81_checked

private def box27654_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram78_right.bind (run row27654Orientation.signs 28 0xb983b382b32198b0b270b170b940b930b310b0a5a095b175905398529250b5409540b0a5a095905385328032b07150714071327021707310))).map Grid.toRows)
private def box27654_11_gram82_run0 : Option (Grid 12) := box27654_11_gram82_run0Rows.map Grid.ofRows
private theorem box27654_11_gram82_run0_eq : (box27654_11_gram78_right.bind (run row27654Orientation.signs 28 0xb983b382b32198b0b270b170b940b930b310b0a5a095b175905398529250b5409540b0a5a095905385328032b07150714071327021707310)) = box27654_11_gram82_run0 := by decide +kernel

private theorem box27654_11_gram82_run : box27654_11_gram78_right.bind (run row27654Orientation.signs 28 0xb983b382b32198b0b270b170b940b930b310b0a5a095b175905398529250b5409540b0a5a095905385328032b07150714071327021707310) = box27654_11_gram82_run0 :=
  box27654_11_gram82_run0_eq

def box27654_11_gram82 : Tree 12 := .close 28 0xb983b382b32198b0b270b170b940b930b310b0a5a095b175905398529250b5409540b0a5a095905385328032b07150714071327021707310
private theorem box27654_11_gram82_checked : box27654_11_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram82_run (by decide +kernel)

def box27654_11_gram78 : Tree 12 := .split 4 0x4350954054715071 0 7 (128300964798440) box27654_11_gram79 box27654_11_gram82
private theorem box27654_11_gram78_checked : box27654_11_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram78_run box27654_11_gram78_left_eq box27654_11_gram78_right_eq box27654_11_gram79_checked box27654_11_gram82_checked

private def box27654_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram77_right.bind (run row27654Orientation.signs 32 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b98390539852a871b0715071a751a451a4909250a150b9409740b5409540b31085b7a175a7b4a0b4b0a471549253905387b15471b0715071a4518721b9a0a490b170a1509540b0a5a09571549053a0525471b07150719540a2957154925390535471507192502150954071549053547150719540a475715454715071b17471545471))).map Grid.toRows)
private def box27654_11_gram83_run0 : Option (Grid 12) := box27654_11_gram83_run0Rows.map Grid.ofRows
private theorem box27654_11_gram83_run0_eq : (box27654_11_gram77_right.bind (run row27654Orientation.signs 32 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b98390539852a871b0715071a751a451a4909250a150b9409740b5409540b31085b7a175a7b4a0b4b0a471549253905387b15471b0715071a4518721b9a0a490b170a1509540b0a5a09571549053a0525471b07150719540a2957154925390535471507192502150954071549053547150719540a475715454715071b17471545471)) = box27654_11_gram83_run0 := by decide +kernel

private def box27654_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram83_run0.bind (run row27654Orientation.signs 32 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b98390539852a871b0715071a751a451a4909250a150b9409740b5409540b31085b7a175a7b4a0b4b0a471549253905387b15471b0715071a4518721b9a0a490b170))).map Grid.toRows)
private def box27654_11_gram83_run32 : Option (Grid 12) := box27654_11_gram83_run32Rows.map Grid.ofRows
private theorem box27654_11_gram83_run32_eq : (box27654_11_gram83_run0.bind (run row27654Orientation.signs 32 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b98390539852a871b0715071a751a451a4909250a150b9409740b5409540b31085b7a175a7b4a0b4b0a471549253905387b15471b0715071a4518721b9a0a490b170)) = box27654_11_gram83_run32 := by decide +kernel

private def box27654_11_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram83_run32.bind (run row27654Orientation.signs 21 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b983))).map Grid.toRows)
private def box27654_11_gram83_run64 : Option (Grid 12) := box27654_11_gram83_run64Rows.map Grid.ofRows
private theorem box27654_11_gram83_run64_eq : (box27654_11_gram83_run32.bind (run row27654Orientation.signs 21 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b983)) = box27654_11_gram83_run64 := by decide +kernel

private theorem box27654_11_gram83_run : box27654_11_gram77_right.bind (run row27654Orientation.signs 85 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b98390539852a871b0715071a751a451a4909250a150b9409740b5409540b31085b7a175a7b4a0b4b0a471549253905387b15471b0715071a4518721b9a0a490b170a1509540b0a5a09571549053a0525471b07150719540a2957154925390535471507192502150954071549053547150719540a475715454715071b17471545471) = box27654_11_gram83_run64 :=
  run_from_eq row27654Orientation.signs 32 53 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b98390539852a871b0715071a751a451a4909250a150b9409740b5409540b31085b7a175a7b4a0b4b0a471549253905387b15471b0715071a4518721b9a0a490b170a1509540b0a5a09571549053a0525471b07150719540a2957154925390535471507192502150954071549053547150719540a475715454715071b17471545471 box27654_11_gram83_run0_eq (run_from_eq row27654Orientation.signs 32 21 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b98390539852a871b0715071a751a451a4909250a150b9409740b5409540b31085b7a175a7b4a0b4b0a471549253905387b15471b0715071a4518721b9a0a490b170 box27654_11_gram83_run32_eq (box27654_11_gram83_run64_eq))

def box27654_11_gram83 : Tree 12 := .close 85 0xb9a5a975a7b49754b9839741a49097409540b31098ba95bab0a991b8b9a5a095a4759175a7b4a0b4b98390539852a871b0715071a751a451a4909250a150b9409740b5409540b31085b7a175a7b4a0b4b0a471549253905387b15471b0715071a4518721b9a0a490b170a1509540b0a5a09571549053a0525471b07150719540a2957154925390535471507192502150954071549053547150719540a475715454715071b17471545471
private theorem box27654_11_gram83_checked : box27654_11_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram83_run (by decide +kernel)

def box27654_11_gram77 : Tree 12 := .split 0 0x0 1 7 (-71931678126564) box27654_11_gram78 box27654_11_gram83
private theorem box27654_11_gram77_checked : box27654_11_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram77_run box27654_11_gram77_left_eq box27654_11_gram77_right_eq box27654_11_gram78_checked box27654_11_gram83_checked

private def box27654_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram76_right.bind (run row27654Orientation.signs 8 0x10baa095954090539540b07450715470))).map Grid.toRows)
private def box27654_11_gram84_run0 : Option (Grid 12) := box27654_11_gram84_run0Rows.map Grid.ofRows
private theorem box27654_11_gram84_run0_eq : (box27654_11_gram76_right.bind (run row27654Orientation.signs 8 0x10baa095954090539540b07450715470)) = box27654_11_gram84_run0 := by decide +kernel

private theorem box27654_11_gram84_run : box27654_11_gram76_right.bind (run row27654Orientation.signs 8 0x10baa095954090539540b07450715470) = box27654_11_gram84_run0 :=
  box27654_11_gram84_run0_eq

def box27654_11_gram84 : Tree 12 := .close 8 0x10baa095954090539540b07450715470
private theorem box27654_11_gram84_checked : box27654_11_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram84_run (by decide +kernel)

def box27654_11_gram76 : Tree 12 := .split 0 0x0 0 7 (138794003510095) box27654_11_gram77 box27654_11_gram84
private theorem box27654_11_gram76_checked : box27654_11_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram75_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram76_run box27654_11_gram76_left_eq box27654_11_gram76_right_eq box27654_11_gram77_checked box27654_11_gram84_checked

private def box27654_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram75_right.bind (run row27654Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27654_11_gram85_run0 : Option (Grid 12) := box27654_11_gram85_run0Rows.map Grid.ofRows
private theorem box27654_11_gram85_run0_eq : (box27654_11_gram75_right.bind (run row27654Orientation.signs 1 0x7541)) = box27654_11_gram85_run0 := by decide +kernel

private theorem box27654_11_gram85_run : box27654_11_gram75_right.bind (run row27654Orientation.signs 1 0x7541) = box27654_11_gram85_run0 :=
  box27654_11_gram85_run0_eq

def box27654_11_gram85 : Tree 12 := .close 1 0x7541
private theorem box27654_11_gram85_checked : box27654_11_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram85_run (by decide +kernel)

def box27654_11_gram75 : Tree 12 := .split 0 0x0 1 7 (-56453108886075) box27654_11_gram76 box27654_11_gram85
private theorem box27654_11_gram75_checked : box27654_11_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram75_run box27654_11_gram75_left_eq box27654_11_gram75_right_eq box27654_11_gram76_checked box27654_11_gram85_checked

private def box27654_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram74_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_11_gram86_run0 : Option (Grid 12) := box27654_11_gram86_run0Rows.map Grid.ofRows
private theorem box27654_11_gram86_run0_eq : (box27654_11_gram74_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_11_gram86_run0 := by decide +kernel

private theorem box27654_11_gram86_run : box27654_11_gram74_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_11_gram86_run0 :=
  box27654_11_gram86_run0_eq

def box27654_11_gram86 : Tree 12 := .close 1 0x5470
private theorem box27654_11_gram86_checked : box27654_11_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram86_run (by decide +kernel)

def box27654_11_gram74 : Tree 12 := .split 1 0xb174 0 7 (159780080933405) box27654_11_gram75 box27654_11_gram86
private theorem box27654_11_gram74_checked : box27654_11_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram74_run box27654_11_gram74_left_eq box27654_11_gram74_right_eq box27654_11_gram75_checked box27654_11_gram86_checked

def box27654_11_gram72 : Tree 12 := .split 0 0x0 1 7 (-87410247367052) box27654_11_gram73 box27654_11_gram74
theorem box27654_11_gram72_checked : box27654_11_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram72_run box27654_11_gram72_left_eq box27654_11_gram72_right_eq box27654_11_gram73_checked box27654_11_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
