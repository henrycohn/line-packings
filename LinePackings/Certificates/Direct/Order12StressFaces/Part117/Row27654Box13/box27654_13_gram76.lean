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
private def box27654_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470))).map Grid.toRows)
private def box27654_13_gram76_run0 : Option (Grid 12) := box27654_13_gram76_run0Rows.map Grid.ofRows
private theorem box27654_13_gram76_run0_eq : (box27654_13_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470)) = box27654_13_gram76_run0 := by decide +kernel

private theorem box27654_13_gram76_run : box27654_13_gram0_right.bind (run row27654Orientation.signs 2 0xa4515470) = box27654_13_gram76_run0 :=
  box27654_13_gram76_run0_eq

private def box27654_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram76_run0 0 0 1 7 (-86680746807386) false).map Grid.toRows)
private def box27654_13_gram76_left : Option (Grid 12) := box27654_13_gram76_leftRows.map Grid.ofRows
private theorem box27654_13_gram76_left_eq : splitChild? row27654Orientation.signs box27654_13_gram76_run0 0 0 1 7 (-86680746807386) false = box27654_13_gram76_left := by decide +kernel

private def box27654_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram76_run0 0 0 1 7 (-86680746807386) true).map Grid.toRows)
private def box27654_13_gram76_right : Option (Grid 12) := box27654_13_gram76_rightRows.map Grid.ofRows
private theorem box27654_13_gram76_right_eq : splitChild? row27654Orientation.signs box27654_13_gram76_run0 0 0 1 7 (-86680746807386) true = box27654_13_gram76_right := by decide +kernel

private def box27654_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram76_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_13_gram77_run0 : Option (Grid 12) := box27654_13_gram77_run0Rows.map Grid.ofRows
private theorem box27654_13_gram77_run0_eq : (box27654_13_gram76_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_13_gram77_run0 := by decide +kernel

private theorem box27654_13_gram77_run : box27654_13_gram76_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_13_gram77_run0 :=
  box27654_13_gram77_run0_eq

def box27654_13_gram77 : Tree 12 := .close 1 0x7210
private theorem box27654_13_gram77_checked : box27654_13_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram77_run (by decide +kernel)

private def box27654_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram76_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_13_gram78_run0 : Option (Grid 12) := box27654_13_gram78_run0Rows.map Grid.ofRows
private theorem box27654_13_gram78_run0_eq : (box27654_13_gram76_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_13_gram78_run0 := by decide +kernel

private theorem box27654_13_gram78_run : box27654_13_gram76_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_13_gram78_run0 :=
  box27654_13_gram78_run0_eq

private def box27654_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram78_run0 0 0 0 7 (159615786403474) false).map Grid.toRows)
private def box27654_13_gram78_left : Option (Grid 12) := box27654_13_gram78_leftRows.map Grid.ofRows
private theorem box27654_13_gram78_left_eq : splitChild? row27654Orientation.signs box27654_13_gram78_run0 0 0 0 7 (159615786403474) false = box27654_13_gram78_left := by decide +kernel

private def box27654_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram78_run0 0 0 0 7 (159615786403474) true).map Grid.toRows)
private def box27654_13_gram78_right : Option (Grid 12) := box27654_13_gram78_rightRows.map Grid.ofRows
private theorem box27654_13_gram78_right_eq : splitChild? row27654Orientation.signs box27654_13_gram78_run0 0 0 0 7 (159615786403474) true = box27654_13_gram78_right := by decide +kernel

private theorem box27654_13_gram79_run : box27654_13_gram78_left.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram78_left :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram78_left

private def box27654_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram78_left 0 0 1 7 (-57864150572764) false).map Grid.toRows)
private def box27654_13_gram79_left : Option (Grid 12) := box27654_13_gram79_leftRows.map Grid.ofRows
private theorem box27654_13_gram79_left_eq : splitChild? row27654Orientation.signs box27654_13_gram78_left 0 0 1 7 (-57864150572764) false = box27654_13_gram79_left := by decide +kernel

private def box27654_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram78_left 0 0 1 7 (-57864150572764) true).map Grid.toRows)
private def box27654_13_gram79_right : Option (Grid 12) := box27654_13_gram79_rightRows.map Grid.ofRows
private theorem box27654_13_gram79_right_eq : splitChild? row27654Orientation.signs box27654_13_gram78_left 0 0 1 7 (-57864150572764) true = box27654_13_gram79_right := by decide +kernel

private theorem box27654_13_gram80_run : box27654_13_gram79_left.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram79_left :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram79_left

private def box27654_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram79_left 0 0 0 7 (139456878147327) false).map Grid.toRows)
private def box27654_13_gram80_left : Option (Grid 12) := box27654_13_gram80_leftRows.map Grid.ofRows
private theorem box27654_13_gram80_left_eq : splitChild? row27654Orientation.signs box27654_13_gram79_left 0 0 0 7 (139456878147327) false = box27654_13_gram80_left := by decide +kernel

private def box27654_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram79_left 0 0 0 7 (139456878147327) true).map Grid.toRows)
private def box27654_13_gram80_right : Option (Grid 12) := box27654_13_gram80_rightRows.map Grid.ofRows
private theorem box27654_13_gram80_right_eq : splitChild? row27654Orientation.signs box27654_13_gram79_left 0 0 0 7 (139456878147327) true = box27654_13_gram80_right := by decide +kernel

private theorem box27654_13_gram81_run : box27654_13_gram80_left.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram80_left :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram80_left

private def box27654_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram80_left 0 0 1 7 (-72272448690075) false).map Grid.toRows)
private def box27654_13_gram81_left : Option (Grid 12) := box27654_13_gram81_leftRows.map Grid.ofRows
private theorem box27654_13_gram81_left_eq : splitChild? row27654Orientation.signs box27654_13_gram80_left 0 0 1 7 (-72272448690075) false = box27654_13_gram81_left := by decide +kernel

private def box27654_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram80_left 0 0 1 7 (-72272448690075) true).map Grid.toRows)
private def box27654_13_gram81_right : Option (Grid 12) := box27654_13_gram81_rightRows.map Grid.ofRows
private theorem box27654_13_gram81_right_eq : splitChild? row27654Orientation.signs box27654_13_gram80_left 0 0 1 7 (-72272448690075) true = box27654_13_gram81_right := by decide +kernel

private def box27654_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram81_left.bind (run row27654Orientation.signs 12 0x954090539540905395409053954090534350954054715071))).map Grid.toRows)
private def box27654_13_gram82_run0 : Option (Grid 12) := box27654_13_gram82_run0Rows.map Grid.ofRows
private theorem box27654_13_gram82_run0_eq : (box27654_13_gram81_left.bind (run row27654Orientation.signs 12 0x954090539540905395409053954090534350954054715071)) = box27654_13_gram82_run0 := by decide +kernel

private theorem box27654_13_gram82_run : box27654_13_gram81_left.bind (run row27654Orientation.signs 12 0x954090539540905395409053954090534350954054715071) = box27654_13_gram82_run0 :=
  box27654_13_gram82_run0_eq

private def box27654_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram82_run0 0 0 0 7 (129377424019253) false).map Grid.toRows)
private def box27654_13_gram82_left : Option (Grid 12) := box27654_13_gram82_leftRows.map Grid.ofRows
private theorem box27654_13_gram82_left_eq : splitChild? row27654Orientation.signs box27654_13_gram82_run0 0 0 0 7 (129377424019253) false = box27654_13_gram82_left := by decide +kernel

private def box27654_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram82_run0 0 0 0 7 (129377424019253) true).map Grid.toRows)
private def box27654_13_gram82_right : Option (Grid 12) := box27654_13_gram82_rightRows.map Grid.ofRows
private theorem box27654_13_gram82_right_eq : splitChild? row27654Orientation.signs box27654_13_gram82_run0 0 0 0 7 (129377424019253) true = box27654_13_gram82_right := by decide +kernel

private def box27654_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram82_left.bind (run row27654Orientation.signs 4 0x8072327021707310))).map Grid.toRows)
private def box27654_13_gram83_run0 : Option (Grid 12) := box27654_13_gram83_run0Rows.map Grid.ofRows
private theorem box27654_13_gram83_run0_eq : (box27654_13_gram82_left.bind (run row27654Orientation.signs 4 0x8072327021707310)) = box27654_13_gram83_run0 := by decide +kernel

private theorem box27654_13_gram83_run : box27654_13_gram82_left.bind (run row27654Orientation.signs 4 0x8072327021707310) = box27654_13_gram83_run0 :=
  box27654_13_gram83_run0_eq

private def box27654_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram83_run0 0 0 1 7 (-79476597748731) false).map Grid.toRows)
private def box27654_13_gram83_left : Option (Grid 12) := box27654_13_gram83_leftRows.map Grid.ofRows
private theorem box27654_13_gram83_left_eq : splitChild? row27654Orientation.signs box27654_13_gram83_run0 0 0 1 7 (-79476597748731) false = box27654_13_gram83_left := by decide +kernel

private def box27654_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram83_run0 0 0 1 7 (-79476597748731) true).map Grid.toRows)
private def box27654_13_gram83_right : Option (Grid 12) := box27654_13_gram83_rightRows.map Grid.ofRows
private theorem box27654_13_gram83_right_eq : splitChild? row27654Orientation.signs box27654_13_gram83_run0 0 0 1 7 (-79476597748731) true = box27654_13_gram83_right := by decide +kernel

private def box27654_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram83_left.bind (run row27654Orientation.signs 32 0xa593a341534195a0a490a3509540a310431050a940a950b7b0a5a095a475a175a7b4a0b49053b571a751a451b54153414031a490b170a1509540b0a5a095a475a0b49053b5a254714371b071507140717310))).map Grid.toRows)
private def box27654_13_gram84_run0 : Option (Grid 12) := box27654_13_gram84_run0Rows.map Grid.ofRows
private theorem box27654_13_gram84_run0_eq : (box27654_13_gram83_left.bind (run row27654Orientation.signs 32 0xa593a341534195a0a490a3509540a310431050a940a950b7b0a5a095a475a175a7b4a0b49053b571a751a451b54153414031a490b170a1509540b0a5a095a475a0b49053b5a254714371b071507140717310)) = box27654_13_gram84_run0 := by decide +kernel

private def box27654_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram84_run0.bind (run row27654Orientation.signs 9 0xa593a341534195a0a490a3509540a3104310))).map Grid.toRows)
private def box27654_13_gram84_run32 : Option (Grid 12) := box27654_13_gram84_run32Rows.map Grid.ofRows
private theorem box27654_13_gram84_run32_eq : (box27654_13_gram84_run0.bind (run row27654Orientation.signs 9 0xa593a341534195a0a490a3509540a3104310)) = box27654_13_gram84_run32 := by decide +kernel

private theorem box27654_13_gram84_run : box27654_13_gram83_left.bind (run row27654Orientation.signs 41 0xa593a341534195a0a490a3509540a310431050a940a950b7b0a5a095a475a175a7b4a0b49053b571a751a451b54153414031a490b170a1509540b0a5a095a475a0b49053b5a254714371b071507140717310) = box27654_13_gram84_run32 :=
  run_from_eq row27654Orientation.signs 32 9 0xa593a341534195a0a490a3509540a310431050a940a950b7b0a5a095a475a175a7b4a0b49053b571a751a451b54153414031a490b170a1509540b0a5a095a475a0b49053b5a254714371b071507140717310 box27654_13_gram84_run0_eq (box27654_13_gram84_run32_eq)

def box27654_13_gram84 : Tree 12 := .close 41 0xa593a341534195a0a490a3509540a310431050a940a950b7b0a5a095a475a175a7b4a0b49053b571a751a451b54153414031a490b170a1509540b0a5a095a475a0b49053b5a254714371b071507140717310
private theorem box27654_13_gram84_checked : box27654_13_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram84_run (by decide +kernel)

private def box27654_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram83_right.bind (run row27654Orientation.signs 32 0xa953a3415341a490a3904350a9409540431095ba50a940a990b8b9a5a475a175a7b4a0b4b0a4b983b071a751a451b32198b0a490b270a150b940b0a5a095b175a175a7b4a0b4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a095a0b4925390538532b07132509540a475b174905354715071))).map Grid.toRows)
private def box27654_13_gram85_run0 : Option (Grid 12) := box27654_13_gram85_run0Rows.map Grid.ofRows
private theorem box27654_13_gram85_run0_eq : (box27654_13_gram83_right.bind (run row27654Orientation.signs 32 0xa953a3415341a490a3904350a9409540431095ba50a940a990b8b9a5a475a175a7b4a0b4b0a4b983b071a751a451b32198b0a490b270a150b940b0a5a095b175a175a7b4a0b4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a095a0b4925390538532b07132509540a475b174905354715071)) = box27654_13_gram85_run0 := by decide +kernel

private def box27654_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram85_run0.bind (run row27654Orientation.signs 29 0xa953a3415341a490a3904350a9409540431095ba50a940a990b8b9a5a475a175a7b4a0b4b0a4b983b071a751a451b32198b0a490b270a150b940))).map Grid.toRows)
private def box27654_13_gram85_run32 : Option (Grid 12) := box27654_13_gram85_run32Rows.map Grid.ofRows
private theorem box27654_13_gram85_run32_eq : (box27654_13_gram85_run0.bind (run row27654Orientation.signs 29 0xa953a3415341a490a3904350a9409540431095ba50a940a990b8b9a5a475a175a7b4a0b4b0a4b983b071a751a451b32198b0a490b270a150b940)) = box27654_13_gram85_run32 := by decide +kernel

private theorem box27654_13_gram85_run : box27654_13_gram83_right.bind (run row27654Orientation.signs 61 0xa953a3415341a490a3904350a9409540431095ba50a940a990b8b9a5a475a175a7b4a0b4b0a4b983b071a751a451b32198b0a490b270a150b940b0a5a095b175a175a7b4a0b4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a095a0b4925390538532b07132509540a475b174905354715071) = box27654_13_gram85_run32 :=
  run_from_eq row27654Orientation.signs 32 29 0xa953a3415341a490a3904350a9409540431095ba50a940a990b8b9a5a475a175a7b4a0b4b0a4b983b071a751a451b32198b0a490b270a150b940b0a5a095b175a175a7b4a0b4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a095a0b4925390538532b07132509540a475b174905354715071 box27654_13_gram85_run0_eq (box27654_13_gram85_run32_eq)

def box27654_13_gram85 : Tree 12 := .close 61 0xa953a3415341a490a3904350a9409540431095ba50a940a990b8b9a5a475a175a7b4a0b4b0a4b983b071a751a451b32198b0a490b270a150b940b0a5a095b175a175a7b4a0b4b98390539852a451b321b9a0a490b270b170a150b5409540b0a5a095a0b4925390538532b07132509540a475b174905354715071
private theorem box27654_13_gram85_checked : box27654_13_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram85_run (by decide +kernel)

def box27654_13_gram83 : Tree 12 := .split 4 0x8072327021707310 1 7 (-79476597748731) box27654_13_gram84 box27654_13_gram85
private theorem box27654_13_gram83_checked : box27654_13_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram83_run box27654_13_gram83_left_eq box27654_13_gram83_right_eq box27654_13_gram84_checked box27654_13_gram85_checked

private def box27654_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram82_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_13_gram86_run0 : Option (Grid 12) := box27654_13_gram86_run0Rows.map Grid.ofRows
private theorem box27654_13_gram86_run0_eq : (box27654_13_gram82_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_13_gram86_run0 := by decide +kernel

private theorem box27654_13_gram86_run : box27654_13_gram82_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_13_gram86_run0 :=
  box27654_13_gram86_run0_eq

def box27654_13_gram86 : Tree 12 := .close 1 0x7210
private theorem box27654_13_gram86_checked : box27654_13_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram86_run (by decide +kernel)

def box27654_13_gram82 : Tree 12 := .split 12 0x954090539540905395409053954090534350954054715071 0 7 (129377424019253) box27654_13_gram83 box27654_13_gram86
private theorem box27654_13_gram82_checked : box27654_13_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram82_run box27654_13_gram82_left_eq box27654_13_gram82_right_eq box27654_13_gram83_checked box27654_13_gram86_checked

private def box27654_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram81_right.bind (run row27654Orientation.signs 4 0x7154547171545471))).map Grid.toRows)
private def box27654_13_gram87_run0 : Option (Grid 12) := box27654_13_gram87_run0Rows.map Grid.ofRows
private theorem box27654_13_gram87_run0_eq : (box27654_13_gram81_right.bind (run row27654Orientation.signs 4 0x7154547171545471)) = box27654_13_gram87_run0 := by decide +kernel

private theorem box27654_13_gram87_run : box27654_13_gram81_right.bind (run row27654Orientation.signs 4 0x7154547171545471) = box27654_13_gram87_run0 :=
  box27654_13_gram87_run0_eq

def box27654_13_gram87 : Tree 12 := .close 4 0x7154547171545471
private theorem box27654_13_gram87_checked : box27654_13_gram87.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram87_run (by decide +kernel)

def box27654_13_gram81 : Tree 12 := .split 0 0x0 1 7 (-72272448690075) box27654_13_gram82 box27654_13_gram87
private theorem box27654_13_gram81_checked : box27654_13_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram81_run box27654_13_gram81_left_eq box27654_13_gram81_right_eq box27654_13_gram82_checked box27654_13_gram87_checked

private def box27654_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram80_right.bind (run row27654Orientation.signs 6 0x10baa0959540b07450715470))).map Grid.toRows)
private def box27654_13_gram88_run0 : Option (Grid 12) := box27654_13_gram88_run0Rows.map Grid.ofRows
private theorem box27654_13_gram88_run0_eq : (box27654_13_gram80_right.bind (run row27654Orientation.signs 6 0x10baa0959540b07450715470)) = box27654_13_gram88_run0 := by decide +kernel

private theorem box27654_13_gram88_run : box27654_13_gram80_right.bind (run row27654Orientation.signs 6 0x10baa0959540b07450715470) = box27654_13_gram88_run0 :=
  box27654_13_gram88_run0_eq

def box27654_13_gram88 : Tree 12 := .close 6 0x10baa0959540b07450715470
private theorem box27654_13_gram88_checked : box27654_13_gram88.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram88_run (by decide +kernel)

def box27654_13_gram80 : Tree 12 := .split 0 0x0 0 7 (139456878147327) box27654_13_gram81 box27654_13_gram88
private theorem box27654_13_gram80_checked : box27654_13_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram80_run box27654_13_gram80_left_eq box27654_13_gram80_right_eq box27654_13_gram81_checked box27654_13_gram88_checked

private def box27654_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram79_right.bind (run row27654Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27654_13_gram89_run0 : Option (Grid 12) := box27654_13_gram89_run0Rows.map Grid.ofRows
private theorem box27654_13_gram89_run0_eq : (box27654_13_gram79_right.bind (run row27654Orientation.signs 1 0x7541)) = box27654_13_gram89_run0 := by decide +kernel

private theorem box27654_13_gram89_run : box27654_13_gram79_right.bind (run row27654Orientation.signs 1 0x7541) = box27654_13_gram89_run0 :=
  box27654_13_gram89_run0_eq

def box27654_13_gram89 : Tree 12 := .close 1 0x7541
private theorem box27654_13_gram89_checked : box27654_13_gram89.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram89_run (by decide +kernel)

def box27654_13_gram79 : Tree 12 := .split 0 0x0 1 7 (-57864150572764) box27654_13_gram80 box27654_13_gram89
private theorem box27654_13_gram79_checked : box27654_13_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram79_run box27654_13_gram79_left_eq box27654_13_gram79_right_eq box27654_13_gram80_checked box27654_13_gram89_checked

private def box27654_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram78_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_13_gram90_run0 : Option (Grid 12) := box27654_13_gram90_run0Rows.map Grid.ofRows
private theorem box27654_13_gram90_run0_eq : (box27654_13_gram78_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_13_gram90_run0 := by decide +kernel

private theorem box27654_13_gram90_run : box27654_13_gram78_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_13_gram90_run0 :=
  box27654_13_gram90_run0_eq

def box27654_13_gram90 : Tree 12 := .close 1 0x5470
private theorem box27654_13_gram90_checked : box27654_13_gram90.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram90_run (by decide +kernel)

def box27654_13_gram78 : Tree 12 := .split 1 0xb174 0 7 (159615786403474) box27654_13_gram79 box27654_13_gram90
private theorem box27654_13_gram78_checked : box27654_13_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram78_run box27654_13_gram78_left_eq box27654_13_gram78_right_eq box27654_13_gram79_checked box27654_13_gram90_checked

def box27654_13_gram76 : Tree 12 := .split 2 0xa4515470 1 7 (-86680746807386) box27654_13_gram77 box27654_13_gram78
theorem box27654_13_gram76_checked : box27654_13_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram76_run box27654_13_gram76_left_eq box27654_13_gram76_right_eq box27654_13_gram77_checked box27654_13_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
