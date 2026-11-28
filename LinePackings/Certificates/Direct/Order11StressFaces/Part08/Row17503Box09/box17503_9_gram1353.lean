module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1352_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
private def box17503_9_gram1353_run0 : Option (Grid 11) := box17503_9_gram1353_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1353_run0_eq : (box17503_9_gram1352_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_9_gram1353_run0 := by decide +kernel

private theorem box17503_9_gram1353_run : box17503_9_gram1352_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_9_gram1353_run0 :=
  box17503_9_gram1353_run0_eq

private def box17503_9_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1353_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1353_left : Option (Grid 11) := box17503_9_gram1353_leftRows.map Grid.ofRows
private theorem box17503_9_gram1353_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1353_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1353_left := by decide +kernel

private def box17503_9_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1353_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1353_right : Option (Grid 11) := box17503_9_gram1353_rightRows.map Grid.ofRows
private theorem box17503_9_gram1353_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1353_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1353_right := by decide +kernel

private def box17503_9_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1353_left.bind (run row17503Orientation.signs 5 0x91839041918484a1a081))).map Grid.toRows)
private def box17503_9_gram1354_run0 : Option (Grid 11) := box17503_9_gram1354_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1354_run0_eq : (box17503_9_gram1353_left.bind (run row17503Orientation.signs 5 0x91839041918484a1a081)) = box17503_9_gram1354_run0 := by decide +kernel

private theorem box17503_9_gram1354_run : box17503_9_gram1353_left.bind (run row17503Orientation.signs 5 0x91839041918484a1a081) = box17503_9_gram1354_run0 :=
  box17503_9_gram1354_run0_eq

private def box17503_9_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1354_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1354_left : Option (Grid 11) := box17503_9_gram1354_leftRows.map Grid.ofRows
private theorem box17503_9_gram1354_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1354_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1354_left := by decide +kernel

private def box17503_9_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1354_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1354_right : Option (Grid 11) := box17503_9_gram1354_rightRows.map Grid.ofRows
private theorem box17503_9_gram1354_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1354_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1354_right := by decide +kernel

private def box17503_9_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1354_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381))).map Grid.toRows)
private def box17503_9_gram1355_run0 : Option (Grid 11) := box17503_9_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1355_run0_eq : (box17503_9_gram1354_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381)) = box17503_9_gram1355_run0 := by decide +kernel

private def box17503_9_gram1355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1355_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1355_run8 : Option (Grid 11) := box17503_9_gram1355_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1355_run8_eq : (box17503_9_gram1355_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_9_gram1355_run8 := by decide +kernel

private def box17503_9_gram1355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1355_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1355_run16 : Option (Grid 11) := box17503_9_gram1355_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1355_run16_eq : (box17503_9_gram1355_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_9_gram1355_run16 := by decide +kernel

private def box17503_9_gram1355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1355_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram1355_run24 : Option (Grid 11) := box17503_9_gram1355_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1355_run24_eq : (box17503_9_gram1355_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram1355_run24 := by decide +kernel

private theorem box17503_9_gram1355_run : box17503_9_gram1354_left.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381) = box17503_9_gram1355_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381 box17503_9_gram1355_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_9_gram1355_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_9_gram1355_run16_eq (box17503_9_gram1355_run24_eq)))

private def box17503_9_gram1355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1355_run24 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1355_left : Option (Grid 11) := box17503_9_gram1355_leftRows.map Grid.ofRows
private theorem box17503_9_gram1355_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1355_run24 0 0 1 8 (161932018082701) false = box17503_9_gram1355_left := by decide +kernel

private def box17503_9_gram1355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1355_run24 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1355_right : Option (Grid 11) := box17503_9_gram1355_rightRows.map Grid.ofRows
private theorem box17503_9_gram1355_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1355_run24 0 0 1 8 (161932018082701) true = box17503_9_gram1355_right := by decide +kernel

private def box17503_9_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1355_left.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381725182a021a075a853a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1356_run0 : Option (Grid 11) := box17503_9_gram1356_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1356_run0_eq : (box17503_9_gram1355_left.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381725182a021a075a853a89184918387a184a1a3819381a0818031)) = box17503_9_gram1356_run0 := by decide +kernel

private def box17503_9_gram1356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1356_run0.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381725182a021a075a853a8))).map Grid.toRows)
private def box17503_9_gram1356_run8 : Option (Grid 11) := box17503_9_gram1356_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1356_run8_eq : (box17503_9_gram1356_run0.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381725182a021a075a853a8)) = box17503_9_gram1356_run8 := by decide +kernel

private def box17503_9_gram1356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1356_run8.bind (run row17503Orientation.signs 7 0x32a772969276a2859285954354a1))).map Grid.toRows)
private def box17503_9_gram1356_run16 : Option (Grid 11) := box17503_9_gram1356_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1356_run16_eq : (box17503_9_gram1356_run8.bind (run row17503Orientation.signs 7 0x32a772969276a2859285954354a1)) = box17503_9_gram1356_run16 := by decide +kernel

private theorem box17503_9_gram1356_run : box17503_9_gram1355_left.bind (run row17503Orientation.signs 23 0x32a772969276a2859285954354a1978193814381725182a021a075a853a89184918387a184a1a3819381a0818031) = box17503_9_gram1356_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x32a772969276a2859285954354a1978193814381725182a021a075a853a89184918387a184a1a3819381a0818031 box17503_9_gram1356_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x32a772969276a2859285954354a1978193814381725182a021a075a853a8 box17503_9_gram1356_run8_eq (box17503_9_gram1356_run16_eq))

def box17503_9_gram1356 : Tree 11 := .close 23 0x32a772969276a2859285954354a1978193814381725182a021a075a853a89184918387a184a1a3819381a0818031
private theorem box17503_9_gram1356_checked : box17503_9_gram1356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1355_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1356_run (by decide +kernel)

private def box17503_9_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1355_right.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_9_gram1357_run0 : Option (Grid 11) := box17503_9_gram1357_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1357_run0_eq : (box17503_9_gram1355_right.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0)) = box17503_9_gram1357_run0 := by decide +kernel

private def box17503_9_gram1357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1357_run0.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a851a850a8a285))).map Grid.toRows)
private def box17503_9_gram1357_run8 : Option (Grid 11) := box17503_9_gram1357_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1357_run8_eq : (box17503_9_gram1357_run0.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a851a850a8a285)) = box17503_9_gram1357_run8 := by decide +kernel

private def box17503_9_gram1357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1357_run8.bind (run row17503Orientation.signs 7 0xa8408410409890529285954354a1))).map Grid.toRows)
private def box17503_9_gram1357_run16 : Option (Grid 11) := box17503_9_gram1357_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1357_run16_eq : (box17503_9_gram1357_run8.bind (run row17503Orientation.signs 7 0xa8408410409890529285954354a1)) = box17503_9_gram1357_run16 := by decide +kernel

private theorem box17503_9_gram1357_run : box17503_9_gram1355_right.bind (run row17503Orientation.signs 23 0xa8408410409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0) = box17503_9_gram1357_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa8408410409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0 box17503_9_gram1357_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa8408410409890529285954354a193814381408182a053a851a850a8a285 box17503_9_gram1357_run8_eq (box17503_9_gram1357_run16_eq))

def box17503_9_gram1357 : Tree 11 := .close 23 0xa8408410409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0
private theorem box17503_9_gram1357_checked : box17503_9_gram1357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1355_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1357_run (by decide +kernel)

def box17503_9_gram1355 : Tree 11 := .split 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381 1 8 (161932018082701) box17503_9_gram1356 box17503_9_gram1357
private theorem box17503_9_gram1355_checked : box17503_9_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1354_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1355_run box17503_9_gram1355_left_eq box17503_9_gram1355_right_eq box17503_9_gram1356_checked box17503_9_gram1357_checked

private def box17503_9_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1354_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a075a8a08787a187a575a1a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1358_run0 : Option (Grid 11) := box17503_9_gram1358_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1358_run0_eq : (box17503_9_gram1354_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a075a8a08787a187a575a1a25175a851a8918487a384a1a381a081)) = box17503_9_gram1358_run0 := by decide +kernel

private def box17503_9_gram1358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1358_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a075a8a08787a187a575a1))).map Grid.toRows)
private def box17503_9_gram1358_run8 : Option (Grid 11) := box17503_9_gram1358_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1358_run8_eq : (box17503_9_gram1358_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a075a8a08787a187a575a1)) = box17503_9_gram1358_run8 := by decide +kernel

private def box17503_9_gram1358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1358_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_9_gram1358_run16 : Option (Grid 11) := box17503_9_gram1358_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1358_run16_eq : (box17503_9_gram1358_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285)) = box17503_9_gram1358_run16 := by decide +kernel

private def box17503_9_gram1358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1358_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1358_run24 : Option (Grid 11) := box17503_9_gram1358_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1358_run24_eq : (box17503_9_gram1358_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_9_gram1358_run24 := by decide +kernel

private def box17503_9_gram1358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1358_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram1358_run32 : Option (Grid 11) := box17503_9_gram1358_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1358_run32_eq : (box17503_9_gram1358_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram1358_run32 := by decide +kernel

private theorem box17503_9_gram1358_run : box17503_9_gram1354_right.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a075a8a08787a187a575a1a25175a851a8918487a384a1a381a081) = box17503_9_gram1358_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a075a8a08787a187a575a1a25175a851a8918487a384a1a381a081 box17503_9_gram1358_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a075a8a08787a187a575a1 box17503_9_gram1358_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285 box17503_9_gram1358_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_9_gram1358_run24_eq (box17503_9_gram1358_run32_eq))))

private def box17503_9_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1358_run32 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1358_left : Option (Grid 11) := box17503_9_gram1358_leftRows.map Grid.ofRows
private theorem box17503_9_gram1358_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1358_run32 0 0 1 8 (161932018082701) false = box17503_9_gram1358_left := by decide +kernel

private def box17503_9_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1358_run32 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1358_right : Option (Grid 11) := box17503_9_gram1358_rightRows.map Grid.ofRows
private theorem box17503_9_gram1358_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1358_run32 0 0 1 8 (161932018082701) true = box17503_9_gram1358_right := by decide +kernel

private def box17503_9_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1358_left.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a075a853a871a851a8918487a184a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1359_run0 : Option (Grid 11) := box17503_9_gram1359_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1359_run0_eq : (box17503_9_gram1358_left.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a075a853a871a851a8918487a184a140a1a381a0818031)) = box17503_9_gram1359_run0 := by decide +kernel

private def box17503_9_gram1359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1359_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a075a853a871a8))).map Grid.toRows)
private def box17503_9_gram1359_run8 : Option (Grid 11) := box17503_9_gram1359_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1359_run8_eq : (box17503_9_gram1359_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a075a853a871a8)) = box17503_9_gram1359_run8 := by decide +kernel

private def box17503_9_gram1359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1359_run8.bind (run row17503Orientation.signs 5 0x927692857285954354a1))).map Grid.toRows)
private def box17503_9_gram1359_run16 : Option (Grid 11) := box17503_9_gram1359_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1359_run16_eq : (box17503_9_gram1359_run8.bind (run row17503Orientation.signs 5 0x927692857285954354a1)) = box17503_9_gram1359_run16 := by decide +kernel

private theorem box17503_9_gram1359_run : box17503_9_gram1358_left.bind (run row17503Orientation.signs 21 0x927692857285954354a197819381438184a082a075a853a871a851a8918487a184a140a1a381a0818031) = box17503_9_gram1359_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927692857285954354a197819381438184a082a075a853a871a851a8918487a184a140a1a381a0818031 box17503_9_gram1359_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927692857285954354a197819381438184a082a075a853a871a8 box17503_9_gram1359_run8_eq (box17503_9_gram1359_run16_eq))

def box17503_9_gram1359 : Tree 11 := .close 21 0x927692857285954354a197819381438184a082a075a853a871a851a8918487a184a140a1a381a0818031
private theorem box17503_9_gram1359_checked : box17503_9_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1358_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1359_run (by decide +kernel)

private def box17503_9_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1358_right.bind (run row17503Orientation.signs 8 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a1978193814381a94182a053a851a8a087a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_9_gram1360_run0 : Option (Grid 11) := box17503_9_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1360_run0_eq : (box17503_9_gram1358_right.bind (run row17503Orientation.signs 8 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a1978193814381a94182a053a851a8a087a2859184918384a1a3819381a081803182a0)) = box17503_9_gram1360_run0 := by decide +kernel

private def box17503_9_gram1360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1360_run0.bind (run row17503Orientation.signs 8 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a1978193814381a94182a053a851a8a087a285))).map Grid.toRows)
private def box17503_9_gram1360_run8 : Option (Grid 11) := box17503_9_gram1360_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1360_run8_eq : (box17503_9_gram1360_run0.bind (run row17503Orientation.signs 8 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a1978193814381a94182a053a851a8a087a285)) = box17503_9_gram1360_run8 := by decide +kernel

private def box17503_9_gram1360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1360_run8.bind (run row17503Orientation.signs 8 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a19781))).map Grid.toRows)
private def box17503_9_gram1360_run16 : Option (Grid 11) := box17503_9_gram1360_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1360_run16_eq : (box17503_9_gram1360_run8.bind (run row17503Orientation.signs 8 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a19781)) = box17503_9_gram1360_run16 := by decide +kernel

private def box17503_9_gram1360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1360_run16.bind (run row17503Orientation.signs 8 0xa194a9839183a372937297627251213092a832a772969276))).map Grid.toRows)
private def box17503_9_gram1360_run24 : Option (Grid 11) := box17503_9_gram1360_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1360_run24_eq : (box17503_9_gram1360_run16.bind (run row17503Orientation.signs 8 0xa194a9839183a372937297627251213092a832a772969276)) = box17503_9_gram1360_run24 := by decide +kernel

private def box17503_9_gram1360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1360_run24.bind (run row17503Orientation.signs 4 0xa194a9839183a372))).map Grid.toRows)
private def box17503_9_gram1360_run32 : Option (Grid 11) := box17503_9_gram1360_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1360_run32_eq : (box17503_9_gram1360_run24.bind (run row17503Orientation.signs 4 0xa194a9839183a372)) = box17503_9_gram1360_run32 := by decide +kernel

private theorem box17503_9_gram1360_run : box17503_9_gram1358_right.bind (run row17503Orientation.signs 36 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a1978193814381a94182a053a851a8a087a2859184918384a1a3819381a081803182a0) = box17503_9_gram1360_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a1978193814381a94182a053a851a8a087a2859184918384a1a3819381a081803182a0 box17503_9_gram1360_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a1978193814381a94182a053a851a8a087a285 box17503_9_gram1360_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a19781 box17503_9_gram1360_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa194a9839183a372937297627251213092a832a772969276 box17503_9_gram1360_run24_eq (box17503_9_gram1360_run32_eq))))

def box17503_9_gram1360 : Tree 11 := .close 36 0xa194a9839183a372937297627251213092a832a772969276a285928572853285954375a154a1978193814381a94182a053a851a8a087a2859184918384a1a3819381a081803182a0
private theorem box17503_9_gram1360_checked : box17503_9_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1358_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1360_run (by decide +kernel)

def box17503_9_gram1358 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a075a8a08787a187a575a1a25175a851a8918487a384a1a381a081 1 8 (161932018082701) box17503_9_gram1359 box17503_9_gram1360
private theorem box17503_9_gram1358_checked : box17503_9_gram1358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1354_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1358_run box17503_9_gram1358_left_eq box17503_9_gram1358_right_eq box17503_9_gram1359_checked box17503_9_gram1360_checked

def box17503_9_gram1354 : Tree 11 := .split 5 0x91839041918484a1a081 8 10 (-35052199176745) box17503_9_gram1355 box17503_9_gram1358
private theorem box17503_9_gram1354_checked : box17503_9_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1353_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1354_run box17503_9_gram1354_left_eq box17503_9_gram1354_right_eq box17503_9_gram1355_checked box17503_9_gram1358_checked

private def box17503_9_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1353_right.bind (run row17503Orientation.signs 5 0x90319183938191a4a041))).map Grid.toRows)
private def box17503_9_gram1361_run0 : Option (Grid 11) := box17503_9_gram1361_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1361_run0_eq : (box17503_9_gram1353_right.bind (run row17503Orientation.signs 5 0x90319183938191a4a041)) = box17503_9_gram1361_run0 := by decide +kernel

private theorem box17503_9_gram1361_run : box17503_9_gram1353_right.bind (run row17503Orientation.signs 5 0x90319183938191a4a041) = box17503_9_gram1361_run0 :=
  box17503_9_gram1361_run0_eq

private def box17503_9_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1361_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1361_left : Option (Grid 11) := box17503_9_gram1361_leftRows.map Grid.ofRows
private theorem box17503_9_gram1361_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1361_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1361_left := by decide +kernel

private def box17503_9_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1361_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1361_right : Option (Grid 11) := box17503_9_gram1361_rightRows.map Grid.ofRows
private theorem box17503_9_gram1361_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1361_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1361_right := by decide +kernel

private def box17503_9_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1361_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_9_gram1362_run0 : Option (Grid 11) := box17503_9_gram1362_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1362_run0_eq : (box17503_9_gram1361_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_9_gram1362_run0 := by decide +kernel

private theorem box17503_9_gram1362_run : box17503_9_gram1361_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_9_gram1362_run0 :=
  box17503_9_gram1362_run0_eq

private def box17503_9_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1362_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1362_left : Option (Grid 11) := box17503_9_gram1362_leftRows.map Grid.ofRows
private theorem box17503_9_gram1362_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1362_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1362_left := by decide +kernel

private def box17503_9_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1362_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1362_right : Option (Grid 11) := box17503_9_gram1362_rightRows.map Grid.ofRows
private theorem box17503_9_gram1362_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1362_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1362_right := by decide +kernel

private def box17503_9_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1362_left.bind (run row17503Orientation.signs 8 0x40988094905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1363_run0 : Option (Grid 11) := box17503_9_gram1363_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1363_run0_eq : (box17503_9_gram1362_left.bind (run row17503Orientation.signs 8 0x40988094905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a3819381a0818031)) = box17503_9_gram1363_run0 := by decide +kernel

private def box17503_9_gram1363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1363_run0.bind (run row17503Orientation.signs 8 0x40988094905292859543938182a0a285918354a14381408182a053a8))).map Grid.toRows)
private def box17503_9_gram1363_run8 : Option (Grid 11) := box17503_9_gram1363_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1363_run8_eq : (box17503_9_gram1363_run0.bind (run row17503Orientation.signs 8 0x40988094905292859543938182a0a285918354a14381408182a053a8)) = box17503_9_gram1363_run8 := by decide +kernel

private def box17503_9_gram1363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1363_run8.bind (run row17503Orientation.signs 6 0x409880949052928595439381))).map Grid.toRows)
private def box17503_9_gram1363_run16 : Option (Grid 11) := box17503_9_gram1363_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1363_run16_eq : (box17503_9_gram1363_run8.bind (run row17503Orientation.signs 6 0x409880949052928595439381)) = box17503_9_gram1363_run16 := by decide +kernel

private theorem box17503_9_gram1363_run : box17503_9_gram1362_left.bind (run row17503Orientation.signs 22 0x40988094905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a3819381a0818031) = box17503_9_gram1363_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x40988094905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a3819381a0818031 box17503_9_gram1363_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905292859543938182a0a285918354a14381408182a053a8 box17503_9_gram1363_run8_eq (box17503_9_gram1363_run16_eq))

def box17503_9_gram1363 : Tree 11 := .close 22 0x40988094905292859543938182a0a285918354a14381408182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_9_gram1363_checked : box17503_9_gram1363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1362_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1363_run (by decide +kernel)

private def box17503_9_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1362_right.bind (run row17503Orientation.signs 8 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1364_run0 : Option (Grid 11) := box17503_9_gram1364_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1364_run0_eq : (box17503_9_gram1362_right.bind (run row17503Orientation.signs 8 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_9_gram1364_run0 := by decide +kernel

private def box17503_9_gram1364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1364_run0.bind (run row17503Orientation.signs 8 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8a28554a143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_9_gram1364_run8 : Option (Grid 11) := box17503_9_gram1364_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1364_run8_eq : (box17503_9_gram1364_run0.bind (run row17503Orientation.signs 8 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8a28554a143814081a94182a053a851a8)) = box17503_9_gram1364_run8 := by decide +kernel

private def box17503_9_gram1364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1364_run8.bind (run row17503Orientation.signs 8 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8))).map Grid.toRows)
private def box17503_9_gram1364_run16 : Option (Grid 11) := box17503_9_gram1364_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1364_run16_eq : (box17503_9_gram1364_run8.bind (run row17503Orientation.signs 8 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8)) = box17503_9_gram1364_run16 := by decide +kernel

private def box17503_9_gram1364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1364_run16.bind (run row17503Orientation.signs 8 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a0))).map Grid.toRows)
private def box17503_9_gram1364_run24 : Option (Grid 11) := box17503_9_gram1364_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1364_run24_eq : (box17503_9_gram1364_run16.bind (run row17503Orientation.signs 8 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a0)) = box17503_9_gram1364_run24 := by decide +kernel

private def box17503_9_gram1364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1364_run24.bind (run row17503Orientation.signs 6 0x90a2905290a1a041a980a940))).map Grid.toRows)
private def box17503_9_gram1364_run32 : Option (Grid 11) := box17503_9_gram1364_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1364_run32_eq : (box17503_9_gram1364_run24.bind (run row17503Orientation.signs 6 0x90a2905290a1a041a980a940)) = box17503_9_gram1364_run32 := by decide +kernel

private theorem box17503_9_gram1364_run : box17503_9_gram1362_right.bind (run row17503Orientation.signs 38 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_9_gram1364_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031 box17503_9_gram1364_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8a28554a143814081a94182a053a851a8 box17503_9_gram1364_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8 box17503_9_gram1364_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a0 box17503_9_gram1364_run24_eq (box17503_9_gram1364_run32_eq))))

def box17503_9_gram1364 : Tree 11 := .close 38 0x90a2905290a1a041a980a940913093a84098a2859285a943905282a093a890a8a2859285a943954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_9_gram1364_checked : box17503_9_gram1364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1362_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1364_run (by decide +kernel)

def box17503_9_gram1362 : Tree 11 := .split 2 0xa25151a8 1 8 (161932018082701) box17503_9_gram1363 box17503_9_gram1364
private theorem box17503_9_gram1362_checked : box17503_9_gram1362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1361_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1362_run box17503_9_gram1362_left_eq box17503_9_gram1362_right_eq box17503_9_gram1363_checked box17503_9_gram1364_checked

private def box17503_9_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1361_right.bind (run row17503Orientation.signs 3 0x54a1a25151a8))).map Grid.toRows)
private def box17503_9_gram1365_run0 : Option (Grid 11) := box17503_9_gram1365_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1365_run0_eq : (box17503_9_gram1361_right.bind (run row17503Orientation.signs 3 0x54a1a25151a8)) = box17503_9_gram1365_run0 := by decide +kernel

private theorem box17503_9_gram1365_run : box17503_9_gram1361_right.bind (run row17503Orientation.signs 3 0x54a1a25151a8) = box17503_9_gram1365_run0 :=
  box17503_9_gram1365_run0_eq

private def box17503_9_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1365_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1365_left : Option (Grid 11) := box17503_9_gram1365_leftRows.map Grid.ofRows
private theorem box17503_9_gram1365_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1365_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1365_left := by decide +kernel

private def box17503_9_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1365_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1365_right : Option (Grid 11) := box17503_9_gram1365_rightRows.map Grid.ofRows
private theorem box17503_9_gram1365_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1365_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1365_right := by decide +kernel

private def box17503_9_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1365_left.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1366_run0 : Option (Grid 11) := box17503_9_gram1366_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1366_run0_eq : (box17503_9_gram1365_left.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031)) = box17503_9_gram1366_run0 := by decide +kernel

private def box17503_9_gram1366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1366_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a1938143814081745182a075a853a851a850a8))).map Grid.toRows)
private def box17503_9_gram1366_run8 : Option (Grid 11) := box17503_9_gram1366_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1366_run8_eq : (box17503_9_gram1366_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a1938143814081745182a075a853a851a850a8)) = box17503_9_gram1366_run8 := by decide +kernel

private def box17503_9_gram1366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1366_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a19381))).map Grid.toRows)
private def box17503_9_gram1366_run16 : Option (Grid 11) := box17503_9_gram1366_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1366_run16_eq : (box17503_9_gram1366_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a19381)) = box17503_9_gram1366_run16 := by decide +kernel

private def box17503_9_gram1366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1366_run16.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a0))).map Grid.toRows)
private def box17503_9_gram1366_run24 : Option (Grid 11) := box17503_9_gram1366_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1366_run24_eq : (box17503_9_gram1366_run16.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a0)) = box17503_9_gram1366_run24 := by decide +kernel

private def box17503_9_gram1366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1366_run24.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a2859285))).map Grid.toRows)
private def box17503_9_gram1366_run32 : Option (Grid 11) := box17503_9_gram1366_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1366_run32_eq : (box17503_9_gram1366_run24.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a2859285)) = box17503_9_gram1366_run32 := by decide +kernel

private def box17503_9_gram1366_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1366_run32.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a0))).map Grid.toRows)
private def box17503_9_gram1366_run40 : Option (Grid 11) := box17503_9_gram1366_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1366_run40_eq : (box17503_9_gram1366_run32.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28597a472a421a4429382a0)) = box17503_9_gram1366_run40 := by decide +kernel

private def box17503_9_gram1366_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1366_run40.bind (run row17503Orientation.signs 2 0x21a7a287))).map Grid.toRows)
private def box17503_9_gram1366_run48 : Option (Grid 11) := box17503_9_gram1366_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1366_run48_eq : (box17503_9_gram1366_run40.bind (run row17503Orientation.signs 2 0x21a7a287)) = box17503_9_gram1366_run48 := by decide +kernel

private theorem box17503_9_gram1366_run : box17503_9_gram1365_left.bind (run row17503Orientation.signs 50 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031) = box17503_9_gram1366_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031 box17503_9_gram1366_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a1938143814081745182a075a853a851a850a8 box17503_9_gram1366_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a19381 box17503_9_gram1366_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a0 box17503_9_gram1366_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a2859285 box17503_9_gram1366_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7a28772969276a28597a472a421a4429382a0 box17503_9_gram1366_run40_eq (box17503_9_gram1366_run48_eq))))))

def box17503_9_gram1366 : Tree 11 := .close 50 0x21a7a28772969276a28597a472a421a4429382a042a021a0a980324093a84298a28592859052a94182a0a2859285918484a082a042a0a2859183954387a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031
private theorem box17503_9_gram1366_checked : box17503_9_gram1366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1365_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1366_run (by decide +kernel)

private def box17503_9_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1365_right.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1367_run0 : Option (Grid 11) := box17503_9_gram1367_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1367_run0_eq : (box17503_9_gram1365_right.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_9_gram1367_run0 := by decide +kernel

private def box17503_9_gram1367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1367_run0.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a285918354a1938143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_9_gram1367_run8 : Option (Grid 11) := box17503_9_gram1367_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1367_run8_eq : (box17503_9_gram1367_run0.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a285918354a1938143814081a94182a053a851a8)) = box17503_9_gram1367_run8 := by decide +kernel

private def box17503_9_gram1367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1367_run8.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a2859183))).map Grid.toRows)
private def box17503_9_gram1367_run16 : Option (Grid 11) := box17503_9_gram1367_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1367_run16_eq : (box17503_9_gram1367_run8.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a2859183)) = box17503_9_gram1367_run16 := by decide +kernel

private def box17503_9_gram1367_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1367_run16.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8))).map Grid.toRows)
private def box17503_9_gram1367_run24 : Option (Grid 11) := box17503_9_gram1367_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1367_run24_eq : (box17503_9_gram1367_run16.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8)) = box17503_9_gram1367_run24 := by decide +kernel

private def box17503_9_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1367_run24.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a941))).map Grid.toRows)
private def box17503_9_gram1367_run32 : Option (Grid 11) := box17503_9_gram1367_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1367_run32_eq : (box17503_9_gram1367_run24.bind (run row17503Orientation.signs 8 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a941)) = box17503_9_gram1367_run32 := by decide +kernel

private def box17503_9_gram1367_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1367_run32.bind (run row17503Orientation.signs 7 0x319091809130931093a890a891a4))).map Grid.toRows)
private def box17503_9_gram1367_run40 : Option (Grid 11) := box17503_9_gram1367_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1367_run40_eq : (box17503_9_gram1367_run32.bind (run row17503Orientation.signs 7 0x319091809130931093a890a891a4)) = box17503_9_gram1367_run40 := by decide +kernel

private theorem box17503_9_gram1367_run : box17503_9_gram1365_right.bind (run row17503Orientation.signs 47 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_9_gram1367_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031 box17503_9_gram1367_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a285918354a1938143814081a94182a053a851a8 box17503_9_gram1367_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a2859183 box17503_9_gram1367_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8 box17503_9_gram1367_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a941 box17503_9_gram1367_run32_eq (box17503_9_gram1367_run40_eq)))))

def box17503_9_gram1367 : Tree 11 := .close 47 0x319091809130931093a890a891a49052a980a94092a890a8a2859052a94182a092a8a28592859183a94182a093a8a28591839543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_9_gram1367_checked : box17503_9_gram1367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1365_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1367_run (by decide +kernel)

def box17503_9_gram1365 : Tree 11 := .split 3 0x54a1a25151a8 1 8 (161932018082701) box17503_9_gram1366 box17503_9_gram1367
private theorem box17503_9_gram1365_checked : box17503_9_gram1365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1361_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1365_run box17503_9_gram1365_left_eq box17503_9_gram1365_right_eq box17503_9_gram1366_checked box17503_9_gram1367_checked

def box17503_9_gram1361 : Tree 11 := .split 5 0x90319183938191a4a041 8 10 (-35052199176745) box17503_9_gram1362 box17503_9_gram1365
private theorem box17503_9_gram1361_checked : box17503_9_gram1361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1353_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1361_run box17503_9_gram1361_left_eq box17503_9_gram1361_right_eq box17503_9_gram1362_checked box17503_9_gram1365_checked

def box17503_9_gram1353 : Tree 11 := .split 2 0xa0838031 1 10 (135645544046627) box17503_9_gram1354 box17503_9_gram1361
theorem box17503_9_gram1353_checked : box17503_9_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1352_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1353_run box17503_9_gram1353_left_eq box17503_9_gram1353_right_eq box17503_9_gram1354_checked box17503_9_gram1361_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
