module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

/-! # Gram checks for row 27919 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471))).map Grid.toRows)
private def box27919_7_gram129_run0 : Option (Grid 12) := box27919_7_gram129_run0Rows.map Grid.ofRows
private theorem box27919_7_gram129_run0_eq : (box27919_7_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471)) = box27919_7_gram129_run0 := by decide +kernel

private theorem box27919_7_gram129_run : box27919_7_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471) = box27919_7_gram129_run0 :=
  box27919_7_gram129_run0_eq

private def box27919_7_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram129_run0 0 0 3 7 (67545793703079) false).map Grid.toRows)
private def box27919_7_gram129_left : Option (Grid 12) := box27919_7_gram129_leftRows.map Grid.ofRows
private theorem box27919_7_gram129_left_eq : splitChild? row27919Orientation.signs box27919_7_gram129_run0 0 0 3 7 (67545793703079) false = box27919_7_gram129_left := by decide +kernel

private def box27919_7_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram129_run0 0 0 3 7 (67545793703079) true).map Grid.toRows)
private def box27919_7_gram129_right : Option (Grid 12) := box27919_7_gram129_rightRows.map Grid.ofRows
private theorem box27919_7_gram129_right_eq : splitChild? row27919Orientation.signs box27919_7_gram129_run0 0 0 3 7 (67545793703079) true = box27919_7_gram129_right := by decide +kernel

private def box27919_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram129_left.bind (run row27919Orientation.signs 23 0x945090535341504140315471437171545471715454717154547197b8b785437571549853b7818571547150717031))).map Grid.toRows)
private def box27919_7_gram130_run0 : Option (Grid 12) := box27919_7_gram130_run0Rows.map Grid.ofRows
private theorem box27919_7_gram130_run0_eq : (box27919_7_gram129_left.bind (run row27919Orientation.signs 23 0x945090535341504140315471437171545471715454717154547197b8b785437571549853b7818571547150717031)) = box27919_7_gram130_run0 := by decide +kernel

private theorem box27919_7_gram130_run : box27919_7_gram129_left.bind (run row27919Orientation.signs 23 0x945090535341504140315471437171545471715454717154547197b8b785437571549853b7818571547150717031) = box27919_7_gram130_run0 :=
  box27919_7_gram130_run0_eq

private def box27919_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram130_run0 0 0 3 7 (44346197587929) false).map Grid.toRows)
private def box27919_7_gram130_left : Option (Grid 12) := box27919_7_gram130_leftRows.map Grid.ofRows
private theorem box27919_7_gram130_left_eq : splitChild? row27919Orientation.signs box27919_7_gram130_run0 0 0 3 7 (44346197587929) false = box27919_7_gram130_left := by decide +kernel

private def box27919_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram130_run0 0 0 3 7 (44346197587929) true).map Grid.toRows)
private def box27919_7_gram130_right : Option (Grid 12) := box27919_7_gram130_rightRows.map Grid.ofRows
private theorem box27919_7_gram130_right_eq : splitChild? row27919Orientation.signs box27919_7_gram130_run0 0 0 3 7 (44346197587929) true = box27919_7_gram130_right := by decide +kernel

private def box27919_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram130_left.bind (run row27919Orientation.signs 20 0x52a3a593a543a3523250a395a5745273a7915341504140313270a194917397539453537143717031))).map Grid.toRows)
private def box27919_7_gram131_run0 : Option (Grid 12) := box27919_7_gram131_run0Rows.map Grid.ofRows
private theorem box27919_7_gram131_run0_eq : (box27919_7_gram130_left.bind (run row27919Orientation.signs 20 0x52a3a593a543a3523250a395a5745273a7915341504140313270a194917397539453537143717031)) = box27919_7_gram131_run0 := by decide +kernel

private theorem box27919_7_gram131_run : box27919_7_gram130_left.bind (run row27919Orientation.signs 20 0x52a3a593a543a3523250a395a5745273a7915341504140313270a194917397539453537143717031) = box27919_7_gram131_run0 :=
  box27919_7_gram131_run0_eq

def box27919_7_gram131 : Tree 12 := .close 20 0x52a3a593a543a3523250a395a5745273a7915341504140313270a194917397539453537143717031
private theorem box27919_7_gram131_checked : box27919_7_gram131.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram130_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram131_run (by decide +kernel)

private def box27919_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram130_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a793a593a253a352a574a791a194527391739753945391535341327043717031))).map Grid.toRows)
private def box27919_7_gram132_run0 : Option (Grid 12) := box27919_7_gram132_run0Rows.map Grid.ofRows
private theorem box27919_7_gram132_run0_eq : (box27919_7_gram130_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a793a593a253a352a574a791a194527391739753945391535341327043717031)) = box27919_7_gram132_run0 := by decide +kernel

private theorem box27919_7_gram132_run : box27919_7_gram130_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a793a593a253a352a574a791a194527391739753945391535341327043717031) = box27919_7_gram132_run0 :=
  box27919_7_gram132_run0_eq

def box27919_7_gram132 : Tree 12 := .close 20 0x732032a5a395a574a793a593a253a352a574a791a194527391739753945391535341327043717031
private theorem box27919_7_gram132_checked : box27919_7_gram132.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram130_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram132_run (by decide +kernel)

def box27919_7_gram130 : Tree 12 := .split 23 0x945090535341504140315471437171545471715454717154547197b8b785437571549853b7818571547150717031 3 7 (44346197587929) box27919_7_gram131 box27919_7_gram132
private theorem box27919_7_gram130_checked : box27919_7_gram130.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram129_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram130_run box27919_7_gram130_left_eq box27919_7_gram130_right_eq box27919_7_gram131_checked box27919_7_gram132_checked

private def box27919_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram129_right.bind (run row27919Orientation.signs 14 0x43757154547153717154978354717154547182717154547171545471))).map Grid.toRows)
private def box27919_7_gram133_run0 : Option (Grid 12) := box27919_7_gram133_run0Rows.map Grid.ofRows
private theorem box27919_7_gram133_run0_eq : (box27919_7_gram129_right.bind (run row27919Orientation.signs 14 0x43757154547153717154978354717154547182717154547171545471)) = box27919_7_gram133_run0 := by decide +kernel

private theorem box27919_7_gram133_run : box27919_7_gram129_right.bind (run row27919Orientation.signs 14 0x43757154547153717154978354717154547182717154547171545471) = box27919_7_gram133_run0 :=
  box27919_7_gram133_run0_eq

private def box27919_7_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram133_run0 0 0 3 7 (90745389818228) false).map Grid.toRows)
private def box27919_7_gram133_left : Option (Grid 12) := box27919_7_gram133_leftRows.map Grid.ofRows
private theorem box27919_7_gram133_left_eq : splitChild? row27919Orientation.signs box27919_7_gram133_run0 0 0 3 7 (90745389818228) false = box27919_7_gram133_left := by decide +kernel

private def box27919_7_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram133_run0 0 0 3 7 (90745389818228) true).map Grid.toRows)
private def box27919_7_gram133_right : Option (Grid 12) := box27919_7_gram133_rightRows.map Grid.ofRows
private theorem box27919_7_gram133_right_eq : splitChild? row27919Orientation.signs box27919_7_gram133_run0 0 0 3 7 (90745389818228) true = box27919_7_gram133_right := by decide +kernel

private def box27919_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram133_left.bind (run row27919Orientation.signs 6 0x978398719173975353717031))).map Grid.toRows)
private def box27919_7_gram134_run0 : Option (Grid 12) := box27919_7_gram134_run0Rows.map Grid.ofRows
private theorem box27919_7_gram134_run0_eq : (box27919_7_gram133_left.bind (run row27919Orientation.signs 6 0x978398719173975353717031)) = box27919_7_gram134_run0 := by decide +kernel

private theorem box27919_7_gram134_run : box27919_7_gram133_left.bind (run row27919Orientation.signs 6 0x978398719173975353717031) = box27919_7_gram134_run0 :=
  box27919_7_gram134_run0_eq

private def box27919_7_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram134_run0 0 0 3 7 (79145591760653) false).map Grid.toRows)
private def box27919_7_gram134_left : Option (Grid 12) := box27919_7_gram134_leftRows.map Grid.ofRows
private theorem box27919_7_gram134_left_eq : splitChild? row27919Orientation.signs box27919_7_gram134_run0 0 0 3 7 (79145591760653) false = box27919_7_gram134_left := by decide +kernel

private def box27919_7_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram134_run0 0 0 3 7 (79145591760653) true).map Grid.toRows)
private def box27919_7_gram134_right : Option (Grid 12) := box27919_7_gram134_rightRows.map Grid.ofRows
private theorem box27919_7_gram134_right_eq : splitChild? row27919Orientation.signs box27919_7_gram134_run0 0 0 3 7 (79145591760653) true = box27919_7_gram134_right := by decide +kernel

private def box27919_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram134_left.bind (run row27919Orientation.signs 27 0x412042a992a5a29592a4a574a2745273945392534253a791427153413270a19497839873527391732173975394535371437170313270))).map Grid.toRows)
private def box27919_7_gram135_run0 : Option (Grid 12) := box27919_7_gram135_run0Rows.map Grid.ofRows
private theorem box27919_7_gram135_run0_eq : (box27919_7_gram134_left.bind (run row27919Orientation.signs 27 0x412042a992a5a29592a4a574a2745273945392534253a791427153413270a19497839873527391732173975394535371437170313270)) = box27919_7_gram135_run0 := by decide +kernel

private theorem box27919_7_gram135_run : box27919_7_gram134_left.bind (run row27919Orientation.signs 27 0x412042a992a5a29592a4a574a2745273945392534253a791427153413270a19497839873527391732173975394535371437170313270) = box27919_7_gram135_run0 :=
  box27919_7_gram135_run0_eq

def box27919_7_gram135 : Tree 12 := .close 27 0x412042a992a5a29592a4a574a2745273945392534253a791427153413270a19497839873527391732173975394535371437170313270
private theorem box27919_7_gram135_checked : box27919_7_gram135.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram134_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram135_run (by decide +kernel)

private def box27919_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram134_right.bind (run row27919Orientation.signs 30 0x724042a992a5a29592a4a574a274527394539253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270))).map Grid.toRows)
private def box27919_7_gram136_run0 : Option (Grid 12) := box27919_7_gram136_run0Rows.map Grid.ofRows
private theorem box27919_7_gram136_run0_eq : (box27919_7_gram134_right.bind (run row27919Orientation.signs 30 0x724042a992a5a29592a4a574a274527394539253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270)) = box27919_7_gram136_run0 := by decide +kernel

private theorem box27919_7_gram136_run : box27919_7_gram134_right.bind (run row27919Orientation.signs 30 0x724042a992a5a29592a4a574a274527394539253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270) = box27919_7_gram136_run0 :=
  box27919_7_gram136_run0_eq

def box27919_7_gram136 : Tree 12 := .close 30 0x724042a992a5a29592a4a574a274527394539253a7914271534121803270a19497839873827352739173807397539453425353714371327170313270
private theorem box27919_7_gram136_checked : box27919_7_gram136.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram134_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram136_run (by decide +kernel)

def box27919_7_gram134 : Tree 12 := .split 6 0x978398719173975353717031 3 7 (79145591760653) box27919_7_gram135 box27919_7_gram136
private theorem box27919_7_gram134_checked : box27919_7_gram134.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram133_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram134_run box27919_7_gram134_left_eq box27919_7_gram134_right_eq box27919_7_gram135_checked box27919_7_gram136_checked

private def box27919_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram133_right.bind (run row27919Orientation.signs 7 0x32102130b175b785857181733271))).map Grid.toRows)
private def box27919_7_gram137_run0 : Option (Grid 12) := box27919_7_gram137_run0Rows.map Grid.ofRows
private theorem box27919_7_gram137_run0_eq : (box27919_7_gram133_right.bind (run row27919Orientation.signs 7 0x32102130b175b785857181733271)) = box27919_7_gram137_run0 := by decide +kernel

private theorem box27919_7_gram137_run : box27919_7_gram133_right.bind (run row27919Orientation.signs 7 0x32102130b175b785857181733271) = box27919_7_gram137_run0 :=
  box27919_7_gram137_run0_eq

private def box27919_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram137_run0 0 0 3 7 (102345187875803) false).map Grid.toRows)
private def box27919_7_gram137_left : Option (Grid 12) := box27919_7_gram137_leftRows.map Grid.ofRows
private theorem box27919_7_gram137_left_eq : splitChild? row27919Orientation.signs box27919_7_gram137_run0 0 0 3 7 (102345187875803) false = box27919_7_gram137_left := by decide +kernel

private def box27919_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram137_run0 0 0 3 7 (102345187875803) true).map Grid.toRows)
private def box27919_7_gram137_right : Option (Grid 12) := box27919_7_gram137_rightRows.map Grid.ofRows
private theorem box27919_7_gram137_right_eq : splitChild? row27919Orientation.signs box27919_7_gram137_run0 0 0 3 7 (102345187875803) true = box27919_7_gram137_right := by decide +kernel

private def box27919_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram137_left.bind (run row27919Orientation.signs 12 0x21b6b28561828571827152712180827061b8817380737031))).map Grid.toRows)
private def box27919_7_gram138_run0 : Option (Grid 12) := box27919_7_gram138_run0Rows.map Grid.ofRows
private theorem box27919_7_gram138_run0_eq : (box27919_7_gram137_left.bind (run row27919Orientation.signs 12 0x21b6b28561828571827152712180827061b8817380737031)) = box27919_7_gram138_run0 := by decide +kernel

private theorem box27919_7_gram138_run : box27919_7_gram137_left.bind (run row27919Orientation.signs 12 0x21b6b28561828571827152712180827061b8817380737031) = box27919_7_gram138_run0 :=
  box27919_7_gram138_run0_eq

def box27919_7_gram138 : Tree 12 := .close 12 0x21b6b28561828571827152712180827061b8817380737031
private theorem box27919_7_gram138_checked : box27919_7_gram138.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram137_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram138_run (by decide +kernel)

private def box27919_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram137_right.bind (run row27919Orientation.signs 14 0x21b6b285b1756182857182715271218061b8827381738073b7537031))).map Grid.toRows)
private def box27919_7_gram139_run0 : Option (Grid 12) := box27919_7_gram139_run0Rows.map Grid.ofRows
private theorem box27919_7_gram139_run0_eq : (box27919_7_gram137_right.bind (run row27919Orientation.signs 14 0x21b6b285b1756182857182715271218061b8827381738073b7537031)) = box27919_7_gram139_run0 := by decide +kernel

private theorem box27919_7_gram139_run : box27919_7_gram137_right.bind (run row27919Orientation.signs 14 0x21b6b285b1756182857182715271218061b8827381738073b7537031) = box27919_7_gram139_run0 :=
  box27919_7_gram139_run0_eq

def box27919_7_gram139 : Tree 12 := .close 14 0x21b6b285b1756182857182715271218061b8827381738073b7537031
private theorem box27919_7_gram139_checked : box27919_7_gram139.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram137_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram139_run (by decide +kernel)

def box27919_7_gram137 : Tree 12 := .split 7 0x32102130b175b785857181733271 3 7 (102345187875803) box27919_7_gram138 box27919_7_gram139
private theorem box27919_7_gram137_checked : box27919_7_gram137.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram133_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram137_run box27919_7_gram137_left_eq box27919_7_gram137_right_eq box27919_7_gram138_checked box27919_7_gram139_checked

def box27919_7_gram133 : Tree 12 := .split 14 0x43757154547153717154978354717154547182717154547171545471 3 7 (90745389818228) box27919_7_gram134 box27919_7_gram137
private theorem box27919_7_gram133_checked : box27919_7_gram133.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram129_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram133_run box27919_7_gram133_left_eq box27919_7_gram133_right_eq box27919_7_gram134_checked box27919_7_gram137_checked

def box27919_7_gram129 : Tree 12 := .split 7 0x7154547171545471854171545471 3 7 (67545793703079) box27919_7_gram130 box27919_7_gram133
theorem box27919_7_gram129_checked : box27919_7_gram129.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram129_run box27919_7_gram129_left_eq box27919_7_gram129_right_eq box27919_7_gram130_checked box27919_7_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
