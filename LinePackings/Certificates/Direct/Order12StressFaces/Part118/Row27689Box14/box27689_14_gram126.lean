module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram0_right.bind (run row27689Orientation.signs 7 0x3210213032102130b39770933271))).map Grid.toRows)
private def box27689_14_gram126_run0 : Option (Grid 12) := box27689_14_gram126_run0Rows.map Grid.ofRows
private theorem box27689_14_gram126_run0_eq : (box27689_14_gram0_right.bind (run row27689Orientation.signs 7 0x3210213032102130b39770933271)) = box27689_14_gram126_run0 := by decide +kernel

private theorem box27689_14_gram126_run : box27689_14_gram0_right.bind (run row27689Orientation.signs 7 0x3210213032102130b39770933271) = box27689_14_gram126_run0 :=
  box27689_14_gram126_run0_eq

private def box27689_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram126_run0 0 0 3 7 (163310648873519) false).map Grid.toRows)
private def box27689_14_gram126_left : Option (Grid 12) := box27689_14_gram126_leftRows.map Grid.ofRows
private theorem box27689_14_gram126_left_eq : splitChild? row27689Orientation.signs box27689_14_gram126_run0 0 0 3 7 (163310648873519) false = box27689_14_gram126_left := by decide +kernel

private def box27689_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram126_run0 0 0 3 7 (163310648873519) true).map Grid.toRows)
private def box27689_14_gram126_right : Option (Grid 12) := box27689_14_gram126_rightRows.map Grid.ofRows
private theorem box27689_14_gram126_right_eq : splitChild? row27689Orientation.signs box27689_14_gram126_run0 0 0 3 7 (163310648873519) true = box27689_14_gram126_right := by decide +kernel

private def box27689_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram126_left.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_14_gram127_run0 : Option (Grid 12) := box27689_14_gram127_run0Rows.map Grid.ofRows
private theorem box27689_14_gram127_run0_eq : (box27689_14_gram126_left.bind (run row27689Orientation.signs 1 0xa387)) = box27689_14_gram127_run0 := by decide +kernel

private theorem box27689_14_gram127_run : box27689_14_gram126_left.bind (run row27689Orientation.signs 1 0xa387) = box27689_14_gram127_run0 :=
  box27689_14_gram127_run0_eq

private def box27689_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram127_run0 0 0 1 7 (-67843428558671) false).map Grid.toRows)
private def box27689_14_gram127_left : Option (Grid 12) := box27689_14_gram127_leftRows.map Grid.ofRows
private theorem box27689_14_gram127_left_eq : splitChild? row27689Orientation.signs box27689_14_gram127_run0 0 0 1 7 (-67843428558671) false = box27689_14_gram127_left := by decide +kernel

private def box27689_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram127_run0 0 0 1 7 (-67843428558671) true).map Grid.toRows)
private def box27689_14_gram127_right : Option (Grid 12) := box27689_14_gram127_rightRows.map Grid.ofRows
private theorem box27689_14_gram127_right_eq : splitChild? row27689Orientation.signs box27689_14_gram127_run0 0 0 1 7 (-67843428558671) true = box27689_14_gram127_right := by decide +kernel

private def box27689_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram127_left.bind (run row27689Orientation.signs 4 0x207575a352a37531))).map Grid.toRows)
private def box27689_14_gram128_run0 : Option (Grid 12) := box27689_14_gram128_run0Rows.map Grid.ofRows
private theorem box27689_14_gram128_run0_eq : (box27689_14_gram127_left.bind (run row27689Orientation.signs 4 0x207575a352a37531)) = box27689_14_gram128_run0 := by decide +kernel

private theorem box27689_14_gram128_run : box27689_14_gram127_left.bind (run row27689Orientation.signs 4 0x207575a352a37531) = box27689_14_gram128_run0 :=
  box27689_14_gram128_run0_eq

def box27689_14_gram128 : Tree 12 := .close 4 0x207575a352a37531
private theorem box27689_14_gram128_checked : box27689_14_gram128.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram127_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram128_run (by decide +kernel)

private theorem box27689_14_gram129_run : box27689_14_gram127_right.bind (run row27689Orientation.signs 0 0x0) = box27689_14_gram127_right :=
  run_from_zero row27689Orientation.signs 0 box27689_14_gram127_right

private def box27689_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram127_right 0 0 3 7 (142167059580054) false).map Grid.toRows)
private def box27689_14_gram129_left : Option (Grid 12) := box27689_14_gram129_leftRows.map Grid.ofRows
private theorem box27689_14_gram129_left_eq : splitChild? row27689Orientation.signs box27689_14_gram127_right 0 0 3 7 (142167059580054) false = box27689_14_gram129_left := by decide +kernel

private def box27689_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram127_right 0 0 3 7 (142167059580054) true).map Grid.toRows)
private def box27689_14_gram129_right : Option (Grid 12) := box27689_14_gram129_rightRows.map Grid.ofRows
private theorem box27689_14_gram129_right_eq : splitChild? row27689Orientation.signs box27689_14_gram127_right 0 0 3 7 (142167059580054) true = box27689_14_gram129_right := by decide +kernel

private def box27689_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram129_left.bind (run row27689Orientation.signs 4 0x75a3752152a3a387))).map Grid.toRows)
private def box27689_14_gram130_run0 : Option (Grid 12) := box27689_14_gram130_run0Rows.map Grid.ofRows
private theorem box27689_14_gram130_run0_eq : (box27689_14_gram129_left.bind (run row27689Orientation.signs 4 0x75a3752152a3a387)) = box27689_14_gram130_run0 := by decide +kernel

private theorem box27689_14_gram130_run : box27689_14_gram129_left.bind (run row27689Orientation.signs 4 0x75a3752152a3a387) = box27689_14_gram130_run0 :=
  box27689_14_gram130_run0_eq

private def box27689_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram130_run0 0 0 1 7 (-48310895408691) false).map Grid.toRows)
private def box27689_14_gram130_left : Option (Grid 12) := box27689_14_gram130_leftRows.map Grid.ofRows
private theorem box27689_14_gram130_left_eq : splitChild? row27689Orientation.signs box27689_14_gram130_run0 0 0 1 7 (-48310895408691) false = box27689_14_gram130_left := by decide +kernel

private def box27689_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram130_run0 0 0 1 7 (-48310895408691) true).map Grid.toRows)
private def box27689_14_gram130_right : Option (Grid 12) := box27689_14_gram130_rightRows.map Grid.ofRows
private theorem box27689_14_gram130_right_eq : splitChild? row27689Orientation.signs box27689_14_gram130_run0 0 0 1 7 (-48310895408691) true = box27689_14_gram130_right := by decide +kernel

private def box27689_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram130_left.bind (run row27689Orientation.signs 5 0xa175a153a13253717531))).map Grid.toRows)
private def box27689_14_gram131_run0 : Option (Grid 12) := box27689_14_gram131_run0Rows.map Grid.ofRows
private theorem box27689_14_gram131_run0_eq : (box27689_14_gram130_left.bind (run row27689Orientation.signs 5 0xa175a153a13253717531)) = box27689_14_gram131_run0 := by decide +kernel

private theorem box27689_14_gram131_run : box27689_14_gram130_left.bind (run row27689Orientation.signs 5 0xa175a153a13253717531) = box27689_14_gram131_run0 :=
  box27689_14_gram131_run0_eq

def box27689_14_gram131 : Tree 12 := .close 5 0xa175a153a13253717531
private theorem box27689_14_gram131_checked : box27689_14_gram131.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram131_run (by decide +kernel)

private def box27689_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram130_right.bind (run row27689Orientation.signs 17 0x70514051504354a3a47153715487a187a175b17475a3b19385739143547153714371))).map Grid.toRows)
private def box27689_14_gram132_run0 : Option (Grid 12) := box27689_14_gram132_run0Rows.map Grid.ofRows
private theorem box27689_14_gram132_run0_eq : (box27689_14_gram130_right.bind (run row27689Orientation.signs 17 0x70514051504354a3a47153715487a187a175b17475a3b19385739143547153714371)) = box27689_14_gram132_run0 := by decide +kernel

private theorem box27689_14_gram132_run : box27689_14_gram130_right.bind (run row27689Orientation.signs 17 0x70514051504354a3a47153715487a187a175b17475a3b19385739143547153714371) = box27689_14_gram132_run0 :=
  box27689_14_gram132_run0_eq

private def box27689_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram132_run0 0 0 3 7 (131595264933322) false).map Grid.toRows)
private def box27689_14_gram132_left : Option (Grid 12) := box27689_14_gram132_leftRows.map Grid.ofRows
private theorem box27689_14_gram132_left_eq : splitChild? row27689Orientation.signs box27689_14_gram132_run0 0 0 3 7 (131595264933322) false = box27689_14_gram132_left := by decide +kernel

private def box27689_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram132_run0 0 0 3 7 (131595264933322) true).map Grid.toRows)
private def box27689_14_gram132_right : Option (Grid 12) := box27689_14_gram132_rightRows.map Grid.ofRows
private theorem box27689_14_gram132_right_eq : splitChild? row27689Orientation.signs box27689_14_gram132_run0 0 0 3 7 (131595264933322) true = box27689_14_gram132_right := by decide +kernel

private def box27689_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram132_left.bind (run row27689Orientation.signs 32 0x53b995b8b398b59798b697b6b576967595a3975386b1b78186717621a94096b795b7b197b576b176617595a38573403176212180a94085a7617575a3807397539843a043904382714351a0517051405195415341503176212180984084a761a575a354a38073a45376b2b2815371827170512180a387a18775a38273817380737031))).map Grid.toRows)
private def box27689_14_gram133_run0 : Option (Grid 12) := box27689_14_gram133_run0Rows.map Grid.ofRows
private theorem box27689_14_gram133_run0_eq : (box27689_14_gram132_left.bind (run row27689Orientation.signs 32 0x53b995b8b398b59798b697b6b576967595a3975386b1b78186717621a94096b795b7b197b576b176617595a38573403176212180a94085a7617575a3807397539843a043904382714351a0517051405195415341503176212180984084a761a575a354a38073a45376b2b2815371827170512180a387a18775a38273817380737031)) = box27689_14_gram133_run0 := by decide +kernel

private def box27689_14_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram133_run0.bind (run row27689Orientation.signs 32 0x53b995b8b398b59798b697b6b576967595a3975386b1b78186717621a94096b795b7b197b576b176617595a38573403176212180a94085a7617575a3807397539843))).map Grid.toRows)
private def box27689_14_gram133_run32 : Option (Grid 12) := box27689_14_gram133_run32Rows.map Grid.ofRows
private theorem box27689_14_gram133_run32_eq : (box27689_14_gram133_run0.bind (run row27689Orientation.signs 32 0x53b995b8b398b59798b697b6b576967595a3975386b1b78186717621a94096b795b7b197b576b176617595a38573403176212180a94085a7617575a3807397539843)) = box27689_14_gram133_run32 := by decide +kernel

private def box27689_14_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram133_run32.bind (run row27689Orientation.signs 1 0x53b9))).map Grid.toRows)
private def box27689_14_gram133_run64 : Option (Grid 12) := box27689_14_gram133_run64Rows.map Grid.ofRows
private theorem box27689_14_gram133_run64_eq : (box27689_14_gram133_run32.bind (run row27689Orientation.signs 1 0x53b9)) = box27689_14_gram133_run64 := by decide +kernel

private theorem box27689_14_gram133_run : box27689_14_gram132_left.bind (run row27689Orientation.signs 65 0x53b995b8b398b59798b697b6b576967595a3975386b1b78186717621a94096b795b7b197b576b176617595a38573403176212180a94085a7617575a3807397539843a043904382714351a0517051405195415341503176212180984084a761a575a354a38073a45376b2b2815371827170512180a387a18775a38273817380737031) = box27689_14_gram133_run64 :=
  run_from_eq row27689Orientation.signs 32 33 0x53b995b8b398b59798b697b6b576967595a3975386b1b78186717621a94096b795b7b197b576b176617595a38573403176212180a94085a7617575a3807397539843a043904382714351a0517051405195415341503176212180984084a761a575a354a38073a45376b2b2815371827170512180a387a18775a38273817380737031 box27689_14_gram133_run0_eq (run_from_eq row27689Orientation.signs 32 1 0x53b995b8b398b59798b697b6b576967595a3975386b1b78186717621a94096b795b7b197b576b176617595a38573403176212180a94085a7617575a3807397539843 box27689_14_gram133_run32_eq (box27689_14_gram133_run64_eq))

def box27689_14_gram133 : Tree 12 := .close 65 0x53b995b8b398b59798b697b6b576967595a3975386b1b78186717621a94096b795b7b197b576b176617595a38573403176212180a94085a7617575a3807397539843a043904382714351a0517051405195415341503176212180984084a761a575a354a38073a45376b2b2815371827170512180a387a18775a38273817380737031
private theorem box27689_14_gram133_checked : box27689_14_gram133.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram132_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram133_run (by decide +kernel)

private def box27689_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram132_right.bind (run row27689Orientation.signs 4 0x7043435154a34371))).map Grid.toRows)
private def box27689_14_gram134_run0 : Option (Grid 12) := box27689_14_gram134_run0Rows.map Grid.ofRows
private theorem box27689_14_gram134_run0_eq : (box27689_14_gram132_right.bind (run row27689Orientation.signs 4 0x7043435154a34371)) = box27689_14_gram134_run0 := by decide +kernel

private theorem box27689_14_gram134_run : box27689_14_gram132_right.bind (run row27689Orientation.signs 4 0x7043435154a34371) = box27689_14_gram134_run0 :=
  box27689_14_gram134_run0_eq

def box27689_14_gram134 : Tree 12 := .close 4 0x7043435154a34371
private theorem box27689_14_gram134_checked : box27689_14_gram134.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram134_run (by decide +kernel)

def box27689_14_gram132 : Tree 12 := .split 17 0x70514051504354a3a47153715487a187a175b17475a3b19385739143547153714371 3 7 (131595264933322) box27689_14_gram133 box27689_14_gram134
private theorem box27689_14_gram132_checked : box27689_14_gram132.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram130_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram132_run box27689_14_gram132_left_eq box27689_14_gram132_right_eq box27689_14_gram133_checked box27689_14_gram134_checked

def box27689_14_gram130 : Tree 12 := .split 4 0x75a3752152a3a387 1 7 (-48310895408691) box27689_14_gram131 box27689_14_gram132
private theorem box27689_14_gram130_checked : box27689_14_gram130.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram130_run box27689_14_gram130_left_eq box27689_14_gram130_right_eq box27689_14_gram131_checked box27689_14_gram132_checked

private def box27689_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram129_right.bind (run row27689Orientation.signs 3 0x704343919173))).map Grid.toRows)
private def box27689_14_gram135_run0 : Option (Grid 12) := box27689_14_gram135_run0Rows.map Grid.ofRows
private theorem box27689_14_gram135_run0_eq : (box27689_14_gram129_right.bind (run row27689Orientation.signs 3 0x704343919173)) = box27689_14_gram135_run0 := by decide +kernel

private theorem box27689_14_gram135_run : box27689_14_gram129_right.bind (run row27689Orientation.signs 3 0x704343919173) = box27689_14_gram135_run0 :=
  box27689_14_gram135_run0_eq

def box27689_14_gram135 : Tree 12 := .close 3 0x704343919173
private theorem box27689_14_gram135_checked : box27689_14_gram135.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram135_run (by decide +kernel)

def box27689_14_gram129 : Tree 12 := .split 0 0x0 3 7 (142167059580054) box27689_14_gram130 box27689_14_gram135
private theorem box27689_14_gram129_checked : box27689_14_gram129.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram129_run box27689_14_gram129_left_eq box27689_14_gram129_right_eq box27689_14_gram130_checked box27689_14_gram135_checked

def box27689_14_gram127 : Tree 12 := .split 1 0xa387 1 7 (-67843428558671) box27689_14_gram128 box27689_14_gram129
private theorem box27689_14_gram127_checked : box27689_14_gram127.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram127_run box27689_14_gram127_left_eq box27689_14_gram127_right_eq box27689_14_gram128_checked box27689_14_gram129_checked

private def box27689_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram126_right.bind (run row27689Orientation.signs 2 0x97317130))).map Grid.toRows)
private def box27689_14_gram136_run0 : Option (Grid 12) := box27689_14_gram136_run0Rows.map Grid.ofRows
private theorem box27689_14_gram136_run0_eq : (box27689_14_gram126_right.bind (run row27689Orientation.signs 2 0x97317130)) = box27689_14_gram136_run0 := by decide +kernel

private theorem box27689_14_gram136_run : box27689_14_gram126_right.bind (run row27689Orientation.signs 2 0x97317130) = box27689_14_gram136_run0 :=
  box27689_14_gram136_run0_eq

def box27689_14_gram136 : Tree 12 := .close 2 0x97317130
private theorem box27689_14_gram136_checked : box27689_14_gram136.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram136_run (by decide +kernel)

def box27689_14_gram126 : Tree 12 := .split 7 0x3210213032102130b39770933271 3 7 (163310648873519) box27689_14_gram127 box27689_14_gram136
theorem box27689_14_gram126_checked : box27689_14_gram126.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram126_run box27689_14_gram126_left_eq box27689_14_gram126_right_eq box27689_14_gram127_checked box27689_14_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
