module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1352_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1353_run0 : Option (Grid 11) := box17503_10_gram1353_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1353_run0_eq : (box17503_10_gram1352_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1353_run0 := by decide +kernel

private theorem box17503_10_gram1353_run : box17503_10_gram1352_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1353_run0 :=
  box17503_10_gram1353_run0_eq

private def box17503_10_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1353_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1353_left : Option (Grid 11) := box17503_10_gram1353_leftRows.map Grid.ofRows
private theorem box17503_10_gram1353_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1353_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1353_left := by decide +kernel

private def box17503_10_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1353_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1353_right : Option (Grid 11) := box17503_10_gram1353_rightRows.map Grid.ofRows
private theorem box17503_10_gram1353_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1353_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1353_right := by decide +kernel

private theorem box17503_10_gram1354_run : box17503_10_gram1353_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1353_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1353_left

private def box17503_10_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1353_left 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1354_left : Option (Grid 11) := box17503_10_gram1354_leftRows.map Grid.ofRows
private theorem box17503_10_gram1354_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1353_left 0 0 8 10 (-61167687849078) false = box17503_10_gram1354_left := by decide +kernel

private def box17503_10_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1353_left 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1354_right : Option (Grid 11) := box17503_10_gram1354_rightRows.map Grid.ofRows
private theorem box17503_10_gram1354_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1353_left 0 0 8 10 (-61167687849078) true = box17503_10_gram1354_right := by decide +kernel

private def box17503_10_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1354_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_10_gram1355_run0 : Option (Grid 11) := box17503_10_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1355_run0_eq : (box17503_10_gram1354_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_10_gram1355_run0 := by decide +kernel

private theorem box17503_10_gram1355_run : box17503_10_gram1354_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_10_gram1355_run0 :=
  box17503_10_gram1355_run0_eq

private def box17503_10_gram1355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1355_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1355_left : Option (Grid 11) := box17503_10_gram1355_leftRows.map Grid.ofRows
private theorem box17503_10_gram1355_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1355_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1355_left := by decide +kernel

private def box17503_10_gram1355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1355_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1355_right : Option (Grid 11) := box17503_10_gram1355_rightRows.map Grid.ofRows
private theorem box17503_10_gram1355_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1355_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1355_right := by decide +kernel

private def box17503_10_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1355_left.bind (run row17503Orientation.signs 8 0x8094905292859543938182a0a28554a14381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1356_run0 : Option (Grid 11) := box17503_10_gram1356_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1356_run0_eq : (box17503_10_gram1355_left.bind (run row17503Orientation.signs 8 0x8094905292859543938182a0a28554a14381408182a053a851a850a8918484a1a381a0818031)) = box17503_10_gram1356_run0 := by decide +kernel

private def box17503_10_gram1356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1356_run0.bind (run row17503Orientation.signs 8 0x8094905292859543938182a0a28554a14381408182a0))).map Grid.toRows)
private def box17503_10_gram1356_run8 : Option (Grid 11) := box17503_10_gram1356_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1356_run8_eq : (box17503_10_gram1356_run0.bind (run row17503Orientation.signs 8 0x8094905292859543938182a0a28554a14381408182a0)) = box17503_10_gram1356_run8 := by decide +kernel

private def box17503_10_gram1356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1356_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_10_gram1356_run16 : Option (Grid 11) := box17503_10_gram1356_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1356_run16_eq : (box17503_10_gram1356_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_10_gram1356_run16 := by decide +kernel

private theorem box17503_10_gram1356_run : box17503_10_gram1355_left.bind (run row17503Orientation.signs 19 0x8094905292859543938182a0a28554a14381408182a053a851a850a8918484a1a381a0818031) = box17503_10_gram1356_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094905292859543938182a0a28554a14381408182a053a851a850a8918484a1a381a0818031 box17503_10_gram1356_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292859543938182a0a28554a14381408182a0 box17503_10_gram1356_run8_eq (box17503_10_gram1356_run16_eq))

def box17503_10_gram1356 : Tree 11 := .close 19 0x8094905292859543938182a0a28554a14381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1356_checked : box17503_10_gram1356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1355_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1356_run (by decide +kernel)

private def box17503_10_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1355_right.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1357_run0 : Option (Grid 11) := box17503_10_gram1357_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1357_run0_eq : (box17503_10_gram1355_right.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_10_gram1357_run0 := by decide +kernel

private def box17503_10_gram1357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1357_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1938143814081a94182a053a891a851a8))).map Grid.toRows)
private def box17503_10_gram1357_run8 : Option (Grid 11) := box17503_10_gram1357_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1357_run8_eq : (box17503_10_gram1357_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1938143814081a94182a053a891a851a8)) = box17503_10_gram1357_run8 := by decide +kernel

private def box17503_10_gram1357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1357_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1))).map Grid.toRows)
private def box17503_10_gram1357_run16 : Option (Grid 11) := box17503_10_gram1357_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1357_run16_eq : (box17503_10_gram1357_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1)) = box17503_10_gram1357_run16 := by decide +kernel

private def box17503_10_gram1357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1357_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285))).map Grid.toRows)
private def box17503_10_gram1357_run24 : Option (Grid 11) := box17503_10_gram1357_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1357_run24_eq : (box17503_10_gram1357_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285)) = box17503_10_gram1357_run24 := by decide +kernel

private def box17503_10_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1357_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a0418490))).map Grid.toRows)
private def box17503_10_gram1357_run32 : Option (Grid 11) := box17503_10_gram1357_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1357_run32_eq : (box17503_10_gram1357_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a94121a09180a920918490845043905240a14381a0418490)) = box17503_10_gram1357_run32 := by decide +kernel

private def box17503_10_gram1357_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1357_run32.bind (run row17503Orientation.signs 7 0x905292a190a1a94121a09180a920))).map Grid.toRows)
private def box17503_10_gram1357_run40 : Option (Grid 11) := box17503_10_gram1357_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1357_run40_eq : (box17503_10_gram1357_run32.bind (run row17503Orientation.signs 7 0x905292a190a1a94121a09180a920)) = box17503_10_gram1357_run40 := by decide +kernel

private theorem box17503_10_gram1357_run : box17503_10_gram1355_right.bind (run row17503Orientation.signs 47 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031) = box17503_10_gram1357_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031 box17503_10_gram1357_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1938143814081a94182a053a891a851a8 box17503_10_gram1357_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1 box17503_10_gram1357_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285 box17503_10_gram1357_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a190a1a94121a09180a920918490845043905240a14381a0418490 box17503_10_gram1357_run32_eq (box17503_10_gram1357_run40_eq)))))

def box17503_10_gram1357 : Tree 11 := .close 47 0x905292a190a1a94121a09180a920918490845043905240a14381a04184904098a2859285905282a095a8a2859285a94382a095a893a8a285a943954354a1938143814081a94182a053a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_10_gram1357_checked : box17503_10_gram1357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1355_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1357_run (by decide +kernel)

def box17503_10_gram1355 : Tree 11 := .split 2 0xa25151a8 1 8 (162490318342379) box17503_10_gram1356 box17503_10_gram1357
private theorem box17503_10_gram1355_checked : box17503_10_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1354_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1355_run box17503_10_gram1355_left_eq box17503_10_gram1355_right_eq box17503_10_gram1356_checked box17503_10_gram1357_checked

private def box17503_10_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1354_right.bind (run row17503Orientation.signs 6 0x90414081a25151a884a140a1))).map Grid.toRows)
private def box17503_10_gram1358_run0 : Option (Grid 11) := box17503_10_gram1358_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1358_run0_eq : (box17503_10_gram1354_right.bind (run row17503Orientation.signs 6 0x90414081a25151a884a140a1)) = box17503_10_gram1358_run0 := by decide +kernel

private theorem box17503_10_gram1358_run : box17503_10_gram1354_right.bind (run row17503Orientation.signs 6 0x90414081a25151a884a140a1) = box17503_10_gram1358_run0 :=
  box17503_10_gram1358_run0_eq

private def box17503_10_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1358_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1358_left : Option (Grid 11) := box17503_10_gram1358_leftRows.map Grid.ofRows
private theorem box17503_10_gram1358_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1358_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1358_left := by decide +kernel

private def box17503_10_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1358_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1358_right : Option (Grid 11) := box17503_10_gram1358_rightRows.map Grid.ofRows
private theorem box17503_10_gram1358_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1358_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1358_right := by decide +kernel

private def box17503_10_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1358_left.bind (run row17503Orientation.signs 8 0x809490529285954382a0a28554a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1359_run0 : Option (Grid 11) := box17503_10_gram1359_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1359_run0_eq : (box17503_10_gram1358_left.bind (run row17503Orientation.signs 8 0x809490529285954382a0a28554a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_10_gram1359_run0 := by decide +kernel

private def box17503_10_gram1359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1359_run0.bind (run row17503Orientation.signs 8 0x809490529285954382a0a28554a193814381408182a0))).map Grid.toRows)
private def box17503_10_gram1359_run8 : Option (Grid 11) := box17503_10_gram1359_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1359_run8_eq : (box17503_10_gram1359_run0.bind (run row17503Orientation.signs 8 0x809490529285954382a0a28554a193814381408182a0)) = box17503_10_gram1359_run8 := by decide +kernel

private def box17503_10_gram1359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1359_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_10_gram1359_run16 : Option (Grid 11) := box17503_10_gram1359_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1359_run16_eq : (box17503_10_gram1359_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_10_gram1359_run16 := by decide +kernel

private theorem box17503_10_gram1359_run : box17503_10_gram1358_left.bind (run row17503Orientation.signs 19 0x809490529285954382a0a28554a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_10_gram1359_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490529285954382a0a28554a193814381408182a053a851a850a8918484a1a381a0818031 box17503_10_gram1359_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490529285954382a0a28554a193814381408182a0 box17503_10_gram1359_run8_eq (box17503_10_gram1359_run16_eq))

def box17503_10_gram1359 : Tree 11 := .close 19 0x809490529285954382a0a28554a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1359_checked : box17503_10_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1358_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1359_run (by decide +kernel)

private def box17503_10_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1358_right.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0a2859084918354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1360_run0 : Option (Grid 11) := box17503_10_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1360_run0_eq : (box17503_10_gram1358_right.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0a2859084918354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_10_gram1360_run0 := by decide +kernel

private def box17503_10_gram1360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1360_run0.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0a2859084918354a193814381408182a0))).map Grid.toRows)
private def box17503_10_gram1360_run8 : Option (Grid 11) := box17503_10_gram1360_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1360_run8_eq : (box17503_10_gram1360_run0.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0a2859084918354a193814381408182a0)) = box17503_10_gram1360_run8 := by decide +kernel

private def box17503_10_gram1360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1360_run8.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0))).map Grid.toRows)
private def box17503_10_gram1360_run16 : Option (Grid 11) := box17503_10_gram1360_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1360_run16_eq : (box17503_10_gram1360_run8.bind (run row17503Orientation.signs 8 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0)) = box17503_10_gram1360_run16 := by decide +kernel

private def box17503_10_gram1360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1360_run16.bind (run row17503Orientation.signs 7 0x90a290a1a041a980a9404098a285))).map Grid.toRows)
private def box17503_10_gram1360_run24 : Option (Grid 11) := box17503_10_gram1360_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1360_run24_eq : (box17503_10_gram1360_run16.bind (run row17503Orientation.signs 7 0x90a290a1a041a980a9404098a285)) = box17503_10_gram1360_run24 := by decide +kernel

private theorem box17503_10_gram1360_run : box17503_10_gram1358_right.bind (run row17503Orientation.signs 31 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0a2859084918354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_10_gram1360_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0a2859084918354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_10_gram1360_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0a2859084918354a193814381408182a0 box17503_10_gram1360_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0 box17503_10_gram1360_run16_eq (box17503_10_gram1360_run24_eq)))

def box17503_10_gram1360 : Tree 11 := .close 31 0x90a290a1a041a980a9404098a285905282a0a285928595439381a94182a0a2859084918354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1360_checked : box17503_10_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1358_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1360_run (by decide +kernel)

def box17503_10_gram1358 : Tree 11 := .split 6 0x90414081a25151a884a140a1 1 8 (162490318342379) box17503_10_gram1359 box17503_10_gram1360
private theorem box17503_10_gram1358_checked : box17503_10_gram1358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1354_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1358_run box17503_10_gram1358_left_eq box17503_10_gram1358_right_eq box17503_10_gram1359_checked box17503_10_gram1360_checked

def box17503_10_gram1354 : Tree 11 := .split 0 0x0 8 10 (-61167687849078) box17503_10_gram1355 box17503_10_gram1358
private theorem box17503_10_gram1354_checked : box17503_10_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1353_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1354_run box17503_10_gram1354_left_eq box17503_10_gram1354_right_eq box17503_10_gram1355_checked box17503_10_gram1358_checked

private def box17503_10_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1353_right.bind (run row17503Orientation.signs 3 0x9031938191a4))).map Grid.toRows)
private def box17503_10_gram1361_run0 : Option (Grid 11) := box17503_10_gram1361_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1361_run0_eq : (box17503_10_gram1353_right.bind (run row17503Orientation.signs 3 0x9031938191a4)) = box17503_10_gram1361_run0 := by decide +kernel

private theorem box17503_10_gram1361_run : box17503_10_gram1353_right.bind (run row17503Orientation.signs 3 0x9031938191a4) = box17503_10_gram1361_run0 :=
  box17503_10_gram1361_run0_eq

private def box17503_10_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1361_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1361_left : Option (Grid 11) := box17503_10_gram1361_leftRows.map Grid.ofRows
private theorem box17503_10_gram1361_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1361_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1361_left := by decide +kernel

private def box17503_10_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1361_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1361_right : Option (Grid 11) := box17503_10_gram1361_rightRows.map Grid.ofRows
private theorem box17503_10_gram1361_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1361_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1361_right := by decide +kernel

private def box17503_10_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1361_left.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_10_gram1362_run0 : Option (Grid 11) := box17503_10_gram1362_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1362_run0_eq : (box17503_10_gram1361_left.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_10_gram1362_run0 := by decide +kernel

private theorem box17503_10_gram1362_run : box17503_10_gram1361_left.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_10_gram1362_run0 :=
  box17503_10_gram1362_run0_eq

private def box17503_10_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1362_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1362_left : Option (Grid 11) := box17503_10_gram1362_leftRows.map Grid.ofRows
private theorem box17503_10_gram1362_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1362_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1362_left := by decide +kernel

private def box17503_10_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1362_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1362_right : Option (Grid 11) := box17503_10_gram1362_rightRows.map Grid.ofRows
private theorem box17503_10_gram1362_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1362_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1362_right := by decide +kernel

private def box17503_10_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1362_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1363_run0 : Option (Grid 11) := box17503_10_gram1363_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1363_run0_eq : (box17503_10_gram1362_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031)) = box17503_10_gram1363_run0 := by decide +kernel

private def box17503_10_gram1363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1363_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285a943954354a1438182a053a851a8))).map Grid.toRows)
private def box17503_10_gram1363_run8 : Option (Grid 11) := box17503_10_gram1363_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1363_run8_eq : (box17503_10_gram1363_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8a285a943954354a1438182a053a851a8)) = box17503_10_gram1363_run8 := by decide +kernel

private def box17503_10_gram1363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1363_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_10_gram1363_run16 : Option (Grid 11) := box17503_10_gram1363_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1363_run16_eq : (box17503_10_gram1363_run8.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a893a8)) = box17503_10_gram1363_run16 := by decide +kernel

private def box17503_10_gram1363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1363_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1363_run24 : Option (Grid 11) := box17503_10_gram1363_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1363_run24_eq : (box17503_10_gram1363_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1363_run24 := by decide +kernel

private theorem box17503_10_gram1363_run : box17503_10_gram1362_left.bind (run row17503Orientation.signs 25 0x809490a29052a2859285a94382a095a893a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031) = box17503_10_gram1363_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a29052a2859285a94382a095a893a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031 box17503_10_gram1363_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a29052a2859285a94382a095a893a8a285a943954354a1438182a053a851a8 box17503_10_gram1363_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a29052a2859285a94382a095a893a8 box17503_10_gram1363_run16_eq (box17503_10_gram1363_run24_eq)))

def box17503_10_gram1363 : Tree 11 := .close 25 0x809490a29052a2859285a94382a095a893a8a285a943954354a1438182a053a851a850a884a140a1a981a3819381a0818031
private theorem box17503_10_gram1363_checked : box17503_10_gram1363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1362_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1363_run (by decide +kernel)

private def box17503_10_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1362_right.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a093a8a943954354a14381a25153a851a850a884a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1364_run0 : Option (Grid 11) := box17503_10_gram1364_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1364_run0_eq : (box17503_10_gram1362_right.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a093a8a943954354a14381a25153a851a850a884a140a1a981a3819381a0818031)) = box17503_10_gram1364_run0 := by decide +kernel

private def box17503_10_gram1364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1364_run0.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a093a8a943954354a14381a25153a851a8))).map Grid.toRows)
private def box17503_10_gram1364_run8 : Option (Grid 11) := box17503_10_gram1364_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1364_run8_eq : (box17503_10_gram1364_run0.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a093a8a943954354a14381a25153a851a8)) = box17503_10_gram1364_run8 := by decide +kernel

private def box17503_10_gram1364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1364_run8.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a0))).map Grid.toRows)
private def box17503_10_gram1364_run16 : Option (Grid 11) := box17503_10_gram1364_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1364_run16_eq : (box17503_10_gram1364_run8.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a0)) = box17503_10_gram1364_run16 := by decide +kernel

private def box17503_10_gram1364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1364_run16.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a8))).map Grid.toRows)
private def box17503_10_gram1364_run24 : Option (Grid 11) := box17503_10_gram1364_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1364_run24_eq : (box17503_10_gram1364_run16.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a8)) = box17503_10_gram1364_run24 := by decide +kernel

private def box17503_10_gram1364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1364_run24.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a8))).map Grid.toRows)
private def box17503_10_gram1364_run32 : Option (Grid 11) := box17503_10_gram1364_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1364_run32_eq : (box17503_10_gram1364_run24.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a8)) = box17503_10_gram1364_run32 := by decide +kernel

private def box17503_10_gram1364_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1364_run32.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a94390439052438140818490))).map Grid.toRows)
private def box17503_10_gram1364_run40 : Option (Grid 11) := box17503_10_gram1364_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1364_run40_eq : (box17503_10_gram1364_run32.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a94390439052438140818490)) = box17503_10_gram1364_run40 := by decide +kernel

private def box17503_10_gram1364_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1364_run40.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295))).map Grid.toRows)
private def box17503_10_gram1364_run48 : Option (Grid 11) := box17503_10_gram1364_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1364_run48_eq : (box17503_10_gram1364_run40.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295)) = box17503_10_gram1364_run48 := by decide +kernel

private def box17503_10_gram1364_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1364_run48.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a2859285))).map Grid.toRows)
private def box17503_10_gram1364_run56 : Option (Grid 11) := box17503_10_gram1364_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1364_run56_eq : (box17503_10_gram1364_run48.bind (run row17503Orientation.signs 8 0x809490a2a28082a940988295a2859285)) = box17503_10_gram1364_run56 := by decide +kernel

private theorem box17503_10_gram1364_run : box17503_10_gram1362_right.bind (run row17503Orientation.signs 64 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a093a8a943954354a14381a25153a851a850a884a140a1a981a3819381a0818031) = box17503_10_gram1364_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a093a8a943954354a14381a25153a851a850a884a140a1a981a3819381a0818031 box17503_10_gram1364_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a093a8a943954354a14381a25153a851a8 box17503_10_gram1364_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a0 box17503_10_gram1364_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a8 box17503_10_gram1364_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a8 box17503_10_gram1364_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a94390439052438140818490 box17503_10_gram1364_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295 box17503_10_gram1364_run48_eq (box17503_10_gram1364_run56_eq)))))))

def box17503_10_gram1364 : Tree 11 := .close 64 0x809490a2a28082a940988295a28592859052a94182a09180913095a893a88295a2859285a9439043905243814081849095a882959285a94390524381849095a893a8a9439052438184909285905295a89285a94382a095a893a8a285a94382a093a8a943954354a14381a25153a851a850a884a140a1a981a3819381a0818031
private theorem box17503_10_gram1364_checked : box17503_10_gram1364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1362_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1364_run (by decide +kernel)

def box17503_10_gram1362 : Tree 11 := .split 3 0xa25191a851a8 1 8 (162490318342379) box17503_10_gram1363 box17503_10_gram1364
private theorem box17503_10_gram1362_checked : box17503_10_gram1362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1361_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1362_run box17503_10_gram1362_left_eq box17503_10_gram1362_right_eq box17503_10_gram1363_checked box17503_10_gram1364_checked

private def box17503_10_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1361_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_10_gram1365_run0 : Option (Grid 11) := box17503_10_gram1365_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1365_run0_eq : (box17503_10_gram1361_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_10_gram1365_run0 := by decide +kernel

private theorem box17503_10_gram1365_run : box17503_10_gram1361_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_10_gram1365_run0 :=
  box17503_10_gram1365_run0_eq

private def box17503_10_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1365_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1365_left : Option (Grid 11) := box17503_10_gram1365_leftRows.map Grid.ofRows
private theorem box17503_10_gram1365_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1365_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1365_left := by decide +kernel

private def box17503_10_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1365_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1365_right : Option (Grid 11) := box17503_10_gram1365_rightRows.map Grid.ofRows
private theorem box17503_10_gram1365_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1365_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1365_right := by decide +kernel

private def box17503_10_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1365_left.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1366_run0 : Option (Grid 11) := box17503_10_gram1366_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1366_run0_eq : (box17503_10_gram1365_left.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a381a0818031)) = box17503_10_gram1366_run0 := by decide +kernel

private def box17503_10_gram1366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1366_run0.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a285918354a14381408182a0))).map Grid.toRows)
private def box17503_10_gram1366_run8 : Option (Grid 11) := box17503_10_gram1366_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1366_run8_eq : (box17503_10_gram1366_run0.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a285918354a14381408182a0)) = box17503_10_gram1366_run8 := by decide +kernel

private def box17503_10_gram1366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1366_run8.bind (run row17503Orientation.signs 4 0x4098905292859543))).map Grid.toRows)
private def box17503_10_gram1366_run16 : Option (Grid 11) := box17503_10_gram1366_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1366_run16_eq : (box17503_10_gram1366_run8.bind (run row17503Orientation.signs 4 0x4098905292859543)) = box17503_10_gram1366_run16 := by decide +kernel

private theorem box17503_10_gram1366_run : box17503_10_gram1365_left.bind (run row17503Orientation.signs 20 0x4098905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a381a0818031) = box17503_10_gram1366_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4098905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a381a0818031 box17503_10_gram1366_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4098905292859543938182a0a285918354a14381408182a0 box17503_10_gram1366_run8_eq (box17503_10_gram1366_run16_eq))

def box17503_10_gram1366 : Tree 11 := .close 20 0x4098905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1366_checked : box17503_10_gram1366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1365_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1366_run (by decide +kernel)

private def box17503_10_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1365_right.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1367_run0 : Option (Grid 11) := box17503_10_gram1367_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1367_run0_eq : (box17503_10_gram1365_right.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031)) = box17503_10_gram1367_run0 := by decide +kernel

private def box17503_10_gram1367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1367_run0.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8a285a943954354a193814381a94182a0))).map Grid.toRows)
private def box17503_10_gram1367_run8 : Option (Grid 11) := box17503_10_gram1367_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1367_run8_eq : (box17503_10_gram1367_run0.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8a285a943954354a193814381a94182a0)) = box17503_10_gram1367_run8 := by decide +kernel

private def box17503_10_gram1367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1367_run8.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_10_gram1367_run16 : Option (Grid 11) := box17503_10_gram1367_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1367_run16_eq : (box17503_10_gram1367_run8.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8)) = box17503_10_gram1367_run16 := by decide +kernel

private def box17503_10_gram1367_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1367_run16.bind (run row17503Orientation.signs 8 0x40988094905240a1a041409892859052))).map Grid.toRows)
private def box17503_10_gram1367_run24 : Option (Grid 11) := box17503_10_gram1367_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1367_run24_eq : (box17503_10_gram1367_run16.bind (run row17503Orientation.signs 8 0x40988094905240a1a041409892859052)) = box17503_10_gram1367_run24 := by decide +kernel

private theorem box17503_10_gram1367_run : box17503_10_gram1365_right.bind (run row17503Orientation.signs 32 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031) = box17503_10_gram1367_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031 box17503_10_gram1367_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8a285a943954354a193814381a94182a0 box17503_10_gram1367_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8 box17503_10_gram1367_run16_eq (box17503_10_gram1367_run24_eq)))

def box17503_10_gram1367 : Tree 11 := .close 32 0x40988094905240a1a04140989285905282a095a8a2859285a94382a095a893a8a285a943954354a193814381a94182a053a891a851a850a884a1a381a0818031
private theorem box17503_10_gram1367_checked : box17503_10_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1365_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1367_run (by decide +kernel)

def box17503_10_gram1365 : Tree 11 := .split 2 0xa25151a8 1 8 (162490318342379) box17503_10_gram1366 box17503_10_gram1367
private theorem box17503_10_gram1365_checked : box17503_10_gram1365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1361_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1365_run box17503_10_gram1365_left_eq box17503_10_gram1365_right_eq box17503_10_gram1366_checked box17503_10_gram1367_checked

def box17503_10_gram1361 : Tree 11 := .split 3 0x9031938191a4 8 10 (-61167687849078) box17503_10_gram1362 box17503_10_gram1365
private theorem box17503_10_gram1361_checked : box17503_10_gram1361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1353_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1361_run box17503_10_gram1361_left_eq box17503_10_gram1361_right_eq box17503_10_gram1362_checked box17503_10_gram1365_checked

def box17503_10_gram1353 : Tree 11 := .split 1 0x8031 1 10 (136319630653016) box17503_10_gram1354 box17503_10_gram1361
theorem box17503_10_gram1353_checked : box17503_10_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1352_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1353_run box17503_10_gram1353_left_eq box17503_10_gram1353_right_eq box17503_10_gram1354_checked box17503_10_gram1361_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
