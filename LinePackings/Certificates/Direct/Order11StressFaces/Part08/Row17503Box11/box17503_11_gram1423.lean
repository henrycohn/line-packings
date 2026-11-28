module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1423_run : box17503_11_gram1422_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1422_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1422_left

private def box17503_11_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1422_left 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1423_left : Option (Grid 11) := box17503_11_gram1423_leftRows.map Grid.ofRows
private theorem box17503_11_gram1423_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1422_left 0 0 1 10 (136994537865100) false = box17503_11_gram1423_left := by decide +kernel

private def box17503_11_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1422_left 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1423_right : Option (Grid 11) := box17503_11_gram1423_rightRows.map Grid.ofRows
private theorem box17503_11_gram1423_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1422_left 0 0 1 10 (136994537865100) true = box17503_11_gram1423_right := by decide +kernel

private theorem box17503_11_gram1424_run : box17503_11_gram1423_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1423_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1423_left

private def box17503_11_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1423_left 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1424_left : Option (Grid 11) := box17503_11_gram1424_leftRows.map Grid.ofRows
private theorem box17503_11_gram1424_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1423_left 0 0 8 10 (-62136645636466) false = box17503_11_gram1424_left := by decide +kernel

private def box17503_11_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1423_left 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1424_right : Option (Grid 11) := box17503_11_gram1424_rightRows.map Grid.ofRows
private theorem box17503_11_gram1424_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1423_left 0 0 8 10 (-62136645636466) true = box17503_11_gram1424_right := by decide +kernel

private def box17503_11_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1424_left.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_11_gram1425_run0 : Option (Grid 11) := box17503_11_gram1425_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1425_run0_eq : (box17503_11_gram1424_left.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_11_gram1425_run0 := by decide +kernel

private theorem box17503_11_gram1425_run : box17503_11_gram1424_left.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_11_gram1425_run0 :=
  box17503_11_gram1425_run0_eq

private def box17503_11_gram1425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1425_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1425_left : Option (Grid 11) := box17503_11_gram1425_leftRows.map Grid.ofRows
private theorem box17503_11_gram1425_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1425_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1425_left := by decide +kernel

private def box17503_11_gram1425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1425_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1425_right : Option (Grid 11) := box17503_11_gram1425_rightRows.map Grid.ofRows
private theorem box17503_11_gram1425_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1425_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1425_right := by decide +kernel

private def box17503_11_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1425_left.bind (run row17503Orientation.signs 8 0x841040989052928582a0a285954354a19381438182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1426_run0 : Option (Grid 11) := box17503_11_gram1426_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1426_run0_eq : (box17503_11_gram1425_left.bind (run row17503Orientation.signs 8 0x841040989052928582a0a285954354a19381438182a053a851a850a8918484a1a381a0818031)) = box17503_11_gram1426_run0 := by decide +kernel

private def box17503_11_gram1426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1426_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a0a285954354a19381438182a0))).map Grid.toRows)
private def box17503_11_gram1426_run8 : Option (Grid 11) := box17503_11_gram1426_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1426_run8_eq : (box17503_11_gram1426_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a0a285954354a19381438182a0)) = box17503_11_gram1426_run8 := by decide +kernel

private def box17503_11_gram1426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1426_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_11_gram1426_run16 : Option (Grid 11) := box17503_11_gram1426_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1426_run16_eq : (box17503_11_gram1426_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_11_gram1426_run16 := by decide +kernel

private theorem box17503_11_gram1426_run : box17503_11_gram1425_left.bind (run row17503Orientation.signs 19 0x841040989052928582a0a285954354a19381438182a053a851a850a8918484a1a381a0818031) = box17503_11_gram1426_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x841040989052928582a0a285954354a19381438182a053a851a850a8918484a1a381a0818031 box17503_11_gram1426_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x841040989052928582a0a285954354a19381438182a0 box17503_11_gram1426_run8_eq (box17503_11_gram1426_run16_eq))

def box17503_11_gram1426 : Tree 11 := .close 19 0x841040989052928582a0a285954354a19381438182a053a851a850a8918484a1a381a0818031
private theorem box17503_11_gram1426_checked : box17503_11_gram1426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1425_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1426_run (by decide +kernel)

private def box17503_11_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1425_right.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1427_run0 : Option (Grid 11) := box17503_11_gram1427_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run0_eq : (box17503_11_gram1425_right.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_11_gram1427_run0 := by decide +kernel

private def box17503_11_gram1427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1427_run0.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1938143814081a94182a053a891a851a8))).map Grid.toRows)
private def box17503_11_gram1427_run8 : Option (Grid 11) := box17503_11_gram1427_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run8_eq : (box17503_11_gram1427_run0.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1938143814081a94182a053a891a851a8)) = box17503_11_gram1427_run8 := by decide +kernel

private def box17503_11_gram1427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1427_run8.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1))).map Grid.toRows)
private def box17503_11_gram1427_run16 : Option (Grid 11) := box17503_11_gram1427_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run16_eq : (box17503_11_gram1427_run8.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1)) = box17503_11_gram1427_run16 := by decide +kernel

private def box17503_11_gram1427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1427_run16.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_11_gram1427_run24 : Option (Grid 11) := box17503_11_gram1427_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run24_eq : (box17503_11_gram1427_run16.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8)) = box17503_11_gram1427_run24 := by decide +kernel

private def box17503_11_gram1427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1427_run24.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285))).map Grid.toRows)
private def box17503_11_gram1427_run32 : Option (Grid 11) := box17503_11_gram1427_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run32_eq : (box17503_11_gram1427_run24.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285)) = box17503_11_gram1427_run32 := by decide +kernel

private def box17503_11_gram1427_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1427_run32.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943))).map Grid.toRows)
private def box17503_11_gram1427_run40 : Option (Grid 11) := box17503_11_gram1427_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run40_eq : (box17503_11_gram1427_run32.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943)) = box17503_11_gram1427_run40 := by decide +kernel

private def box17503_11_gram1427_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1427_run40.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381))).map Grid.toRows)
private def box17503_11_gram1427_run48 : Option (Grid 11) := box17503_11_gram1427_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run48_eq : (box17503_11_gram1427_run40.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381)) = box17503_11_gram1427_run48 := by decide +kernel

private def box17503_11_gram1427_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1427_run48.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a8))).map Grid.toRows)
private def box17503_11_gram1427_run56 : Option (Grid 11) := box17503_11_gram1427_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run56_eq : (box17503_11_gram1427_run48.bind (run row17503Orientation.signs 8 0x9084409390a24081a941a0418490a9809180913093a8)) = box17503_11_gram1427_run56 := by decide +kernel

private def box17503_11_gram1427_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1427_run56.bind (run row17503Orientation.signs 3 0x9084409390a2))).map Grid.toRows)
private def box17503_11_gram1427_run64 : Option (Grid 11) := box17503_11_gram1427_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1427_run64_eq : (box17503_11_gram1427_run56.bind (run row17503Orientation.signs 3 0x9084409390a2)) = box17503_11_gram1427_run64 := by decide +kernel

private theorem box17503_11_gram1427_run : box17503_11_gram1425_right.bind (run row17503Orientation.signs 67 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031) = box17503_11_gram1427_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031 box17503_11_gram1427_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1938143814081a94182a053a891a851a8 box17503_11_gram1427_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1 box17503_11_gram1427_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8 box17503_11_gram1427_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285 box17503_11_gram1427_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943 box17503_11_gram1427_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381 box17503_11_gram1427_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x9084409390a24081a941a0418490a9809180913093a8 box17503_11_gram1427_run56_eq (box17503_11_gram1427_run64_eq))))))))

def box17503_11_gram1427 : Tree 11 := .close 67 0x9084409390a24081a941a0418490a9809180913093a84098a28591849084a943905292a14381408182a021a0849093a850a89184a943905243814081a041849093a840989285905295a8a2859285a94382a095a893a8a285a94382a093a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_11_gram1427_checked : box17503_11_gram1427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1425_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1427_run (by decide +kernel)

def box17503_11_gram1425 : Tree 11 := .split 3 0xa25191a851a8 1 8 (163049309957412) box17503_11_gram1426 box17503_11_gram1427
private theorem box17503_11_gram1425_checked : box17503_11_gram1425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1424_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1425_run box17503_11_gram1425_left_eq box17503_11_gram1425_right_eq box17503_11_gram1426_checked box17503_11_gram1427_checked

private def box17503_11_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1424_right.bind (run row17503Orientation.signs 4 0x9041a25151a840a1))).map Grid.toRows)
private def box17503_11_gram1428_run0 : Option (Grid 11) := box17503_11_gram1428_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1428_run0_eq : (box17503_11_gram1424_right.bind (run row17503Orientation.signs 4 0x9041a25151a840a1)) = box17503_11_gram1428_run0 := by decide +kernel

private theorem box17503_11_gram1428_run : box17503_11_gram1424_right.bind (run row17503Orientation.signs 4 0x9041a25151a840a1) = box17503_11_gram1428_run0 :=
  box17503_11_gram1428_run0_eq

private def box17503_11_gram1428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1428_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1428_left : Option (Grid 11) := box17503_11_gram1428_leftRows.map Grid.ofRows
private theorem box17503_11_gram1428_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1428_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1428_left := by decide +kernel

private def box17503_11_gram1428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1428_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1428_right : Option (Grid 11) := box17503_11_gram1428_rightRows.map Grid.ofRows
private theorem box17503_11_gram1428_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1428_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1428_right := by decide +kernel

private def box17503_11_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1428_left.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a285918354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1429_run0 : Option (Grid 11) := box17503_11_gram1429_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1429_run0_eq : (box17503_11_gram1428_left.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a285918354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_11_gram1429_run0 := by decide +kernel

private def box17503_11_gram1429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1429_run0.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a285918354a193814381408182a0))).map Grid.toRows)
private def box17503_11_gram1429_run8 : Option (Grid 11) := box17503_11_gram1429_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1429_run8_eq : (box17503_11_gram1429_run0.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a285918354a193814381408182a0)) = box17503_11_gram1429_run8 := by decide +kernel

private def box17503_11_gram1429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1429_run8.bind (run row17503Orientation.signs 5 0x40989052928595439381))).map Grid.toRows)
private def box17503_11_gram1429_run16 : Option (Grid 11) := box17503_11_gram1429_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1429_run16_eq : (box17503_11_gram1429_run8.bind (run row17503Orientation.signs 5 0x40989052928595439381)) = box17503_11_gram1429_run16 := by decide +kernel

private theorem box17503_11_gram1429_run : box17503_11_gram1428_left.bind (run row17503Orientation.signs 21 0x4098905292859543938182a0a285918354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_11_gram1429_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4098905292859543938182a0a285918354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_11_gram1429_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4098905292859543938182a0a285918354a193814381408182a0 box17503_11_gram1429_run8_eq (box17503_11_gram1429_run16_eq))

def box17503_11_gram1429 : Tree 11 := .close 21 0x4098905292859543938182a0a285918354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_11_gram1429_checked : box17503_11_gram1429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1428_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1429_run (by decide +kernel)

private def box17503_11_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1428_right.bind (run row17503Orientation.signs 8 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1a981938143814081903182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1430_run0 : Option (Grid 11) := box17503_11_gram1430_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1430_run0_eq : (box17503_11_gram1428_right.bind (run row17503Orientation.signs 8 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1a981938143814081903182a053a851a850a89184918384a1a3819381a0818031)) = box17503_11_gram1430_run0 := by decide +kernel

private def box17503_11_gram1430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1430_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1a981938143814081903182a053a851a8))).map Grid.toRows)
private def box17503_11_gram1430_run8 : Option (Grid 11) := box17503_11_gram1430_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1430_run8_eq : (box17503_11_gram1430_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1a981938143814081903182a053a851a8)) = box17503_11_gram1430_run8 := by decide +kernel

private def box17503_11_gram1430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1430_run8.bind (run row17503Orientation.signs 8 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1))).map Grid.toRows)
private def box17503_11_gram1430_run16 : Option (Grid 11) := box17503_11_gram1430_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1430_run16_eq : (box17503_11_gram1430_run8.bind (run row17503Orientation.signs 8 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1)) = box17503_11_gram1430_run16 := by decide +kernel

private def box17503_11_gram1430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1430_run16.bind (run row17503Orientation.signs 8 0x908490a2905292a150a1a041a94084104098a2859052928595439381))).map Grid.toRows)
private def box17503_11_gram1430_run24 : Option (Grid 11) := box17503_11_gram1430_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1430_run24_eq : (box17503_11_gram1430_run16.bind (run row17503Orientation.signs 8 0x908490a2905292a150a1a041a94084104098a2859052928595439381)) = box17503_11_gram1430_run24 := by decide +kernel

private def box17503_11_gram1430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1430_run24.bind (run row17503Orientation.signs 6 0x908490a2905292a150a1a041))).map Grid.toRows)
private def box17503_11_gram1430_run32 : Option (Grid 11) := box17503_11_gram1430_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1430_run32_eq : (box17503_11_gram1430_run24.bind (run row17503Orientation.signs 6 0x908490a2905292a150a1a041)) = box17503_11_gram1430_run32 := by decide +kernel

private theorem box17503_11_gram1430_run : box17503_11_gram1428_right.bind (run row17503Orientation.signs 38 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1a981938143814081903182a053a851a850a89184918384a1a3819381a0818031) = box17503_11_gram1430_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1a981938143814081903182a053a851a850a89184918384a1a3819381a0818031 box17503_11_gram1430_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1a981938143814081903182a053a851a8 box17503_11_gram1430_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1 box17503_11_gram1430_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x908490a2905292a150a1a041a94084104098a2859052928595439381 box17503_11_gram1430_run24_eq (box17503_11_gram1430_run32_eq))))

def box17503_11_gram1430 : Tree 11 := .close 38 0x908490a2905292a150a1a041a94084104098a285905292859543938182a021a0a285918382a0a28554a190a1a981938143814081903182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_11_gram1430_checked : box17503_11_gram1430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1428_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1430_run (by decide +kernel)

def box17503_11_gram1428 : Tree 11 := .split 4 0x9041a25151a840a1 1 8 (163049309957412) box17503_11_gram1429 box17503_11_gram1430
private theorem box17503_11_gram1428_checked : box17503_11_gram1428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1424_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1428_run box17503_11_gram1428_left_eq box17503_11_gram1428_right_eq box17503_11_gram1429_checked box17503_11_gram1430_checked

def box17503_11_gram1424 : Tree 11 := .split 0 0x0 8 10 (-62136645636466) box17503_11_gram1425 box17503_11_gram1428
private theorem box17503_11_gram1424_checked : box17503_11_gram1424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1423_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1424_run box17503_11_gram1424_left_eq box17503_11_gram1424_right_eq box17503_11_gram1425_checked box17503_11_gram1428_checked

private def box17503_11_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1423_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_11_gram1431_run0 : Option (Grid 11) := box17503_11_gram1431_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1431_run0_eq : (box17503_11_gram1423_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_11_gram1431_run0 := by decide +kernel

private theorem box17503_11_gram1431_run : box17503_11_gram1423_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_11_gram1431_run0 :=
  box17503_11_gram1431_run0_eq

private def box17503_11_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1431_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1431_left : Option (Grid 11) := box17503_11_gram1431_leftRows.map Grid.ofRows
private theorem box17503_11_gram1431_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1431_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1431_left := by decide +kernel

private def box17503_11_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1431_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1431_right : Option (Grid 11) := box17503_11_gram1431_rightRows.map Grid.ofRows
private theorem box17503_11_gram1431_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1431_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1431_right := by decide +kernel

private def box17503_11_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1431_left.bind (run row17503Orientation.signs 8 0x84a1903184a554a19381a25191a851a8))).map Grid.toRows)
private def box17503_11_gram1432_run0 : Option (Grid 11) := box17503_11_gram1432_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1432_run0_eq : (box17503_11_gram1431_left.bind (run row17503Orientation.signs 8 0x84a1903184a554a19381a25191a851a8)) = box17503_11_gram1432_run0 := by decide +kernel

private theorem box17503_11_gram1432_run : box17503_11_gram1431_left.bind (run row17503Orientation.signs 8 0x84a1903184a554a19381a25191a851a8) = box17503_11_gram1432_run0 :=
  box17503_11_gram1432_run0_eq

private def box17503_11_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1432_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1432_left : Option (Grid 11) := box17503_11_gram1432_leftRows.map Grid.ofRows
private theorem box17503_11_gram1432_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1432_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1432_left := by decide +kernel

private def box17503_11_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1432_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1432_right : Option (Grid 11) := box17503_11_gram1432_rightRows.map Grid.ofRows
private theorem box17503_11_gram1432_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1432_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1432_right := by decide +kernel

private def box17503_11_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1432_left.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084a94395434381408182a093a853a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1433_run0 : Option (Grid 11) := box17503_11_gram1433_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1433_run0_eq : (box17503_11_gram1432_left.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084a94395434381408182a093a853a850a8a94384a1a981a38193814381a0818031)) = box17503_11_gram1433_run0 := by decide +kernel

private def box17503_11_gram1433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1433_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084a94395434381408182a093a853a850a8))).map Grid.toRows)
private def box17503_11_gram1433_run8 : Option (Grid 11) := box17503_11_gram1433_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1433_run8_eq : (box17503_11_gram1433_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084a94395434381408182a093a853a850a8)) = box17503_11_gram1433_run8 := by decide +kernel

private def box17503_11_gram1433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1433_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084))).map Grid.toRows)
private def box17503_11_gram1433_run16 : Option (Grid 11) := box17503_11_gram1433_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1433_run16_eq : (box17503_11_gram1433_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084)) = box17503_11_gram1433_run16 := by decide +kernel

private def box17503_11_gram1433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1433_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285905282a095a8))).map Grid.toRows)
private def box17503_11_gram1433_run24 : Option (Grid 11) := box17503_11_gram1433_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1433_run24_eq : (box17503_11_gram1433_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285905282a095a8)) = box17503_11_gram1433_run24 := by decide +kernel

private def box17503_11_gram1433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1433_run24.bind (run row17503Orientation.signs 4 0x908490a240a1a041))).map Grid.toRows)
private def box17503_11_gram1433_run32 : Option (Grid 11) := box17503_11_gram1433_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1433_run32_eq : (box17503_11_gram1433_run24.bind (run row17503Orientation.signs 4 0x908490a240a1a041)) = box17503_11_gram1433_run32 := by decide +kernel

private theorem box17503_11_gram1433_run : box17503_11_gram1432_left.bind (run row17503Orientation.signs 36 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084a94395434381408182a093a853a850a8a94384a1a981a38193814381a0818031) = box17503_11_gram1433_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084a94395434381408182a093a853a850a8a94384a1a981a38193814381a0818031 box17503_11_gram1433_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084a94395434381408182a093a853a850a8 box17503_11_gram1433_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084 box17503_11_gram1433_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a240a1a0418490a9404098a2859285905282a095a8 box17503_11_gram1433_run24_eq (box17503_11_gram1433_run32_eq))))

def box17503_11_gram1433 : Tree 11 := .close 36 0x908490a240a1a0418490a9404098a2859285905282a095a8a2859285a94382a095a893a8a2859084a94395434381408182a093a853a850a8a94384a1a981a38193814381a0818031
private theorem box17503_11_gram1433_checked : box17503_11_gram1433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1432_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1433_run (by decide +kernel)

private def box17503_11_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1432_right.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0a28582a095434381a25153a851a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1434_run0 : Option (Grid 11) := box17503_11_gram1434_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1434_run0_eq : (box17503_11_gram1432_right.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0a28582a095434381a25153a851a884a1a981a381a0818031)) = box17503_11_gram1434_run0 := by decide +kernel

private def box17503_11_gram1434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1434_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0a28582a095434381))).map Grid.toRows)
private def box17503_11_gram1434_run8 : Option (Grid 11) := box17503_11_gram1434_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1434_run8_eq : (box17503_11_gram1434_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94382a093a8a285a94382a0a28582a095434381)) = box17503_11_gram1434_run8 := by decide +kernel

private def box17503_11_gram1434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1434_run8.bind (run row17503Orientation.signs 4 0x93a8a285a94382a0))).map Grid.toRows)
private def box17503_11_gram1434_run16 : Option (Grid 11) := box17503_11_gram1434_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1434_run16_eq : (box17503_11_gram1434_run8.bind (run row17503Orientation.signs 4 0x93a8a285a94382a0)) = box17503_11_gram1434_run16 := by decide +kernel

private theorem box17503_11_gram1434_run : box17503_11_gram1432_right.bind (run row17503Orientation.signs 20 0x93a8a285a94382a093a8a285a94382a0a28582a095434381a25153a851a884a1a981a381a0818031) = box17503_11_gram1434_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8a285a94382a093a8a285a94382a0a28582a095434381a25153a851a884a1a981a381a0818031 box17503_11_gram1434_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a285a94382a093a8a285a94382a0a28582a095434381 box17503_11_gram1434_run8_eq (box17503_11_gram1434_run16_eq))

private def box17503_11_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1434_run16 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1434_left : Option (Grid 11) := box17503_11_gram1434_leftRows.map Grid.ofRows
private theorem box17503_11_gram1434_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1434_run16 0 0 1 10 (143232695550819) false = box17503_11_gram1434_left := by decide +kernel

private def box17503_11_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1434_run16 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1434_right : Option (Grid 11) := box17503_11_gram1434_rightRows.map Grid.ofRows
private theorem box17503_11_gram1434_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1434_run16 0 0 1 10 (143232695550819) true = box17503_11_gram1434_right := by decide +kernel

private def box17503_11_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1434_left.bind (run row17503Orientation.signs 8 0x321021a4325442933240213032a993a842988295a2859285a94354a14381425182a095a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1435_run0 : Option (Grid 11) := box17503_11_gram1435_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1435_run0_eq : (box17503_11_gram1434_left.bind (run row17503Orientation.signs 8 0x321021a4325442933240213032a993a842988295a2859285a94354a14381425182a095a8a94384a140a1a381a081)) = box17503_11_gram1435_run0 := by decide +kernel

private def box17503_11_gram1435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1435_run0.bind (run row17503Orientation.signs 8 0x321021a4325442933240213032a993a842988295a2859285a94354a14381))).map Grid.toRows)
private def box17503_11_gram1435_run8 : Option (Grid 11) := box17503_11_gram1435_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1435_run8_eq : (box17503_11_gram1435_run0.bind (run row17503Orientation.signs 8 0x321021a4325442933240213032a993a842988295a2859285a94354a14381)) = box17503_11_gram1435_run8 := by decide +kernel

private def box17503_11_gram1435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1435_run8.bind (run row17503Orientation.signs 7 0x321021a4325442933240213032a9))).map Grid.toRows)
private def box17503_11_gram1435_run16 : Option (Grid 11) := box17503_11_gram1435_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1435_run16_eq : (box17503_11_gram1435_run8.bind (run row17503Orientation.signs 7 0x321021a4325442933240213032a9)) = box17503_11_gram1435_run16 := by decide +kernel

private theorem box17503_11_gram1435_run : box17503_11_gram1434_left.bind (run row17503Orientation.signs 23 0x321021a4325442933240213032a993a842988295a2859285a94354a14381425182a095a8a94384a140a1a381a081) = box17503_11_gram1435_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321021a4325442933240213032a993a842988295a2859285a94354a14381425182a095a8a94384a140a1a381a081 box17503_11_gram1435_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a4325442933240213032a993a842988295a2859285a94354a14381 box17503_11_gram1435_run8_eq (box17503_11_gram1435_run16_eq))

def box17503_11_gram1435 : Tree 11 := .close 23 0x321021a4325442933240213032a993a842988295a2859285a94354a14381425182a095a8a94384a140a1a381a081
private theorem box17503_11_gram1435_checked : box17503_11_gram1435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1434_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1435_run (by decide +kernel)

private def box17503_11_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1434_right.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043905295a882959285a943438182a095a893a891a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1436_run0 : Option (Grid 11) := box17503_11_gram1436_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1436_run0_eq : (box17503_11_gram1434_right.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043905295a882959285a943438182a095a893a891a850a8a94384a140a1a381a081)) = box17503_11_gram1436_run0 := by decide +kernel

private def box17503_11_gram1436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1436_run0.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043905295a882959285a943438182a095a8))).map Grid.toRows)
private def box17503_11_gram1436_run8 : Option (Grid 11) := box17503_11_gram1436_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1436_run8_eq : (box17503_11_gram1436_run0.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043905295a882959285a943438182a095a8)) = box17503_11_gram1436_run8 := by decide +kernel

private def box17503_11_gram1436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1436_run8.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043))).map Grid.toRows)
private def box17503_11_gram1436_run16 : Option (Grid 11) := box17503_11_gram1436_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1436_run16_eq : (box17503_11_gram1436_run8.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043)) = box17503_11_gram1436_run16 := by decide +kernel

private def box17503_11_gram1436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1436_run16.bind (run row17503Orientation.signs 7 0x40988094409390a2a092905292a1))).map Grid.toRows)
private def box17503_11_gram1436_run24 : Option (Grid 11) := box17503_11_gram1436_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1436_run24_eq : (box17503_11_gram1436_run16.bind (run row17503Orientation.signs 7 0x40988094409390a2a092905292a1)) = box17503_11_gram1436_run24 := by decide +kernel

private theorem box17503_11_gram1436_run : box17503_11_gram1434_right.bind (run row17503Orientation.signs 31 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043905295a882959285a943438182a095a893a891a850a8a94384a140a1a381a081) = box17503_11_gram1436_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043905295a882959285a943438182a095a893a891a850a8a94384a140a1a381a081 box17503_11_gram1436_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043905295a882959285a943438182a095a8 box17503_11_gram1436_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043 box17503_11_gram1436_run16_eq (box17503_11_gram1436_run24_eq)))

def box17503_11_gram1436 : Tree 11 := .close 31 0x40988094409390a2a092905292a1a941a2809180213032a88295a2859043905295a882959285a943438182a095a893a891a850a8a94384a140a1a381a081
private theorem box17503_11_gram1436_checked : box17503_11_gram1436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1434_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1436_run (by decide +kernel)

def box17503_11_gram1434 : Tree 11 := .split 20 0x93a8a285a94382a093a8a285a94382a0a28582a095434381a25153a851a884a1a981a381a0818031 1 10 (143232695550819) box17503_11_gram1435 box17503_11_gram1436
private theorem box17503_11_gram1434_checked : box17503_11_gram1434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1432_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1434_run box17503_11_gram1434_left_eq box17503_11_gram1434_right_eq box17503_11_gram1435_checked box17503_11_gram1436_checked

def box17503_11_gram1432 : Tree 11 := .split 8 0x84a1903184a554a19381a25191a851a8 1 8 (163049309957412) box17503_11_gram1433 box17503_11_gram1434
private theorem box17503_11_gram1432_checked : box17503_11_gram1432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1431_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1432_run box17503_11_gram1432_left_eq box17503_11_gram1432_right_eq box17503_11_gram1433_checked box17503_11_gram1434_checked

private def box17503_11_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1431_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_11_gram1437_run0 : Option (Grid 11) := box17503_11_gram1437_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1437_run0_eq : (box17503_11_gram1431_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_11_gram1437_run0 := by decide +kernel

private theorem box17503_11_gram1437_run : box17503_11_gram1431_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_11_gram1437_run0 :=
  box17503_11_gram1437_run0_eq

private def box17503_11_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1437_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1437_left : Option (Grid 11) := box17503_11_gram1437_leftRows.map Grid.ofRows
private theorem box17503_11_gram1437_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1437_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1437_left := by decide +kernel

private def box17503_11_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1437_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1437_right : Option (Grid 11) := box17503_11_gram1437_rightRows.map Grid.ofRows
private theorem box17503_11_gram1437_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1437_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1437_right := by decide +kernel

private def box17503_11_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1437_left.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a2859285905282a0a28592859543938182a0a285908454a1a9814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1438_run0 : Option (Grid 11) := box17503_11_gram1438_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1438_run0_eq : (box17503_11_gram1437_left.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a2859285905282a0a28592859543938182a0a285908454a1a9814381408182a053a851a850a8918484a1a381a0818031)) = box17503_11_gram1438_run0 := by decide +kernel

private def box17503_11_gram1438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1438_run0.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a2859285905282a0a28592859543938182a0a285908454a1a9814381408182a0))).map Grid.toRows)
private def box17503_11_gram1438_run8 : Option (Grid 11) := box17503_11_gram1438_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1438_run8_eq : (box17503_11_gram1438_run0.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a2859285905282a0a28592859543938182a0a285908454a1a9814381408182a0)) = box17503_11_gram1438_run8 := by decide +kernel

private def box17503_11_gram1438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1438_run8.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a2859285905282a0a285928595439381))).map Grid.toRows)
private def box17503_11_gram1438_run16 : Option (Grid 11) := box17503_11_gram1438_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1438_run16_eq : (box17503_11_gram1438_run8.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a2859285905282a0a285928595439381)) = box17503_11_gram1438_run16 := by decide +kernel

private def box17503_11_gram1438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1438_run16.bind (run row17503Orientation.signs 6 0x90a290a1a041a980a9404098))).map Grid.toRows)
private def box17503_11_gram1438_run24 : Option (Grid 11) := box17503_11_gram1438_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1438_run24_eq : (box17503_11_gram1438_run16.bind (run row17503Orientation.signs 6 0x90a290a1a041a980a9404098)) = box17503_11_gram1438_run24 := by decide +kernel

private theorem box17503_11_gram1438_run : box17503_11_gram1437_left.bind (run row17503Orientation.signs 30 0x90a290a1a041a980a9404098a2859285905282a0a28592859543938182a0a285908454a1a9814381408182a053a851a850a8918484a1a381a0818031) = box17503_11_gram1438_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90a290a1a041a980a9404098a2859285905282a0a28592859543938182a0a285908454a1a9814381408182a053a851a850a8918484a1a381a0818031 box17503_11_gram1438_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90a290a1a041a980a9404098a2859285905282a0a28592859543938182a0a285908454a1a9814381408182a0 box17503_11_gram1438_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90a290a1a041a980a9404098a2859285905282a0a285928595439381 box17503_11_gram1438_run16_eq (box17503_11_gram1438_run24_eq)))

def box17503_11_gram1438 : Tree 11 := .close 30 0x90a290a1a041a980a9404098a2859285905282a0a28592859543938182a0a285908454a1a9814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_11_gram1438_checked : box17503_11_gram1438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1437_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1438_run (by decide +kernel)

private def box17503_11_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1437_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285a943954354a193814381408182a053a891a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1439_run0 : Option (Grid 11) := box17503_11_gram1439_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1439_run0_eq : (box17503_11_gram1437_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285a943954354a193814381408182a053a891a851a850a884a1a981a381a0818031)) = box17503_11_gram1439_run0 := by decide +kernel

private def box17503_11_gram1439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1439_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285a943954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_11_gram1439_run8 : Option (Grid 11) := box17503_11_gram1439_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1439_run8_eq : (box17503_11_gram1439_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285a943954354a193814381408182a053a8)) = box17503_11_gram1439_run8 := by decide +kernel

private def box17503_11_gram1439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1439_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_11_gram1439_run16 : Option (Grid 11) := box17503_11_gram1439_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1439_run16_eq : (box17503_11_gram1439_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285)) = box17503_11_gram1439_run16 := by decide +kernel

private def box17503_11_gram1439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1439_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a984918484909052a285))).map Grid.toRows)
private def box17503_11_gram1439_run24 : Option (Grid 11) := box17503_11_gram1439_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1439_run24_eq : (box17503_11_gram1439_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a984918484909052a285)) = box17503_11_gram1439_run24 := by decide +kernel

private def box17503_11_gram1439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1439_run24.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_11_gram1439_run32 : Option (Grid 11) := box17503_11_gram1439_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1439_run32_eq : (box17503_11_gram1439_run24.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_11_gram1439_run32 := by decide +kernel

private theorem box17503_11_gram1439_run : box17503_11_gram1437_right.bind (run row17503Orientation.signs 34 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285a943954354a193814381408182a053a891a851a850a884a1a981a381a0818031) = box17503_11_gram1439_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285a943954354a193814381408182a053a891a851a850a884a1a981a381a0818031 box17503_11_gram1439_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285a943954354a193814381408182a053a8 box17503_11_gram1439_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285 box17503_11_gram1439_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a298a984918484909052a285 box17503_11_gram1439_run24_eq (box17503_11_gram1439_run32_eq))))

def box17503_11_gram1439 : Tree 11 := .close 34 0x321032a921a993a8a298a984918484909052a285928582a095a8a285a94382a093a8a285a943954354a193814381408182a053a891a851a850a884a1a981a381a0818031
private theorem box17503_11_gram1439_checked : box17503_11_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1437_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1439_run (by decide +kernel)

def box17503_11_gram1437 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (163049309957412) box17503_11_gram1438 box17503_11_gram1439
private theorem box17503_11_gram1437_checked : box17503_11_gram1437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1431_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1437_run box17503_11_gram1437_left_eq box17503_11_gram1437_right_eq box17503_11_gram1438_checked box17503_11_gram1439_checked

def box17503_11_gram1431 : Tree 11 := .split 1 0x91a4 8 10 (-62136645636466) box17503_11_gram1432 box17503_11_gram1437
private theorem box17503_11_gram1431_checked : box17503_11_gram1431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1423_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1431_run box17503_11_gram1431_left_eq box17503_11_gram1431_right_eq box17503_11_gram1432_checked box17503_11_gram1437_checked

def box17503_11_gram1423 : Tree 11 := .split 0 0x0 1 10 (136994537865100) box17503_11_gram1424 box17503_11_gram1431
theorem box17503_11_gram1423_checked : box17503_11_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1422_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1423_run box17503_11_gram1423_left_eq box17503_11_gram1423_right_eq box17503_11_gram1424_checked box17503_11_gram1431_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
