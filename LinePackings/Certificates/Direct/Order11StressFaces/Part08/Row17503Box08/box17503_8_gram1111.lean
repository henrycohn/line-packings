module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1110_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram1111_run0 : Option (Grid 11) := box17503_8_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1111_run0_eq : (box17503_8_gram1110_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram1111_run0 := by decide +kernel

private theorem box17503_8_gram1111_run : box17503_8_gram1110_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram1111_run0 :=
  box17503_8_gram1111_run0_eq

private def box17503_8_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1111_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1111_left : Option (Grid 11) := box17503_8_gram1111_leftRows.map Grid.ofRows
private theorem box17503_8_gram1111_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1111_run0 0 0 1 10 (134972278045933) false = box17503_8_gram1111_left := by decide +kernel

private def box17503_8_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1111_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1111_right : Option (Grid 11) := box17503_8_gram1111_rightRows.map Grid.ofRows
private theorem box17503_8_gram1111_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1111_run0 0 0 1 10 (134972278045933) true = box17503_8_gram1111_right := by decide +kernel

private def box17503_8_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1111_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_8_gram1112_run0 : Option (Grid 11) := box17503_8_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1112_run0_eq : (box17503_8_gram1111_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_8_gram1112_run0 := by decide +kernel

private theorem box17503_8_gram1112_run : box17503_8_gram1111_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_8_gram1112_run0 :=
  box17503_8_gram1112_run0_eq

private def box17503_8_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1112_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1112_left : Option (Grid 11) := box17503_8_gram1112_leftRows.map Grid.ofRows
private theorem box17503_8_gram1112_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1112_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram1112_left := by decide +kernel

private def box17503_8_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1112_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1112_right : Option (Grid 11) := box17503_8_gram1112_rightRows.map Grid.ofRows
private theorem box17503_8_gram1112_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1112_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram1112_right := by decide +kernel

private def box17503_8_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1112_left.bind (run row17503Orientation.signs 4 0x9041a25151a840a1))).map Grid.toRows)
private def box17503_8_gram1113_run0 : Option (Grid 11) := box17503_8_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1113_run0_eq : (box17503_8_gram1112_left.bind (run row17503Orientation.signs 4 0x9041a25151a840a1)) = box17503_8_gram1113_run0 := by decide +kernel

private theorem box17503_8_gram1113_run : box17503_8_gram1112_left.bind (run row17503Orientation.signs 4 0x9041a25151a840a1) = box17503_8_gram1113_run0 :=
  box17503_8_gram1113_run0_eq

private def box17503_8_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1113_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1113_left : Option (Grid 11) := box17503_8_gram1113_leftRows.map Grid.ofRows
private theorem box17503_8_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1113_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1113_left := by decide +kernel

private def box17503_8_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1113_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1113_right : Option (Grid 11) := box17503_8_gram1113_rightRows.map Grid.ofRows
private theorem box17503_8_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1113_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1113_right := by decide +kernel

private def box17503_8_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1113_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1114_run0 : Option (Grid 11) := box17503_8_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1114_run0_eq : (box17503_8_gram1113_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_8_gram1114_run0 := by decide +kernel

private def box17503_8_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1114_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1114_run8 : Option (Grid 11) := box17503_8_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1114_run8_eq : (box17503_8_gram1114_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381408182a053a851a8)) = box17503_8_gram1114_run8 := by decide +kernel

private def box17503_8_gram1114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1114_run8.bind (run row17503Orientation.signs 4 0x8410409890529285))).map Grid.toRows)
private def box17503_8_gram1114_run16 : Option (Grid 11) := box17503_8_gram1114_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1114_run16_eq : (box17503_8_gram1114_run8.bind (run row17503Orientation.signs 4 0x8410409890529285)) = box17503_8_gram1114_run16 := by decide +kernel

private theorem box17503_8_gram1114_run : box17503_8_gram1113_left.bind (run row17503Orientation.signs 20 0x8410409890529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_8_gram1114_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8410409890529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_8_gram1114_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8410409890529285954354a193814381408182a053a851a8 box17503_8_gram1114_run8_eq (box17503_8_gram1114_run16_eq))

def box17503_8_gram1114 : Tree 11 := .close 20 0x8410409890529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_8_gram1114_checked : box17503_8_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1113_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1114_run (by decide +kernel)

private def box17503_8_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1113_right.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381408182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1115_run0 : Option (Grid 11) := box17503_8_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1115_run0_eq : (box17503_8_gram1113_right.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381408182a053a891a851a850a8918484a1a381a0818031)) = box17503_8_gram1115_run0 := by decide +kernel

private def box17503_8_gram1115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1115_run0.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_8_gram1115_run8 : Option (Grid 11) := box17503_8_gram1115_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1115_run8_eq : (box17503_8_gram1115_run0.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381408182a053a8)) = box17503_8_gram1115_run8 := by decide +kernel

private def box17503_8_gram1115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1115_run8.bind (run row17503Orientation.signs 6 0xa840841040989052928582a0))).map Grid.toRows)
private def box17503_8_gram1115_run16 : Option (Grid 11) := box17503_8_gram1115_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1115_run16_eq : (box17503_8_gram1115_run8.bind (run row17503Orientation.signs 6 0xa840841040989052928582a0)) = box17503_8_gram1115_run16 := by decide +kernel

private theorem box17503_8_gram1115_run : box17503_8_gram1113_right.bind (run row17503Orientation.signs 22 0xa840841040989052928582a0a285954354a193814381408182a053a891a851a850a8918484a1a381a0818031) = box17503_8_gram1115_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa840841040989052928582a0a285954354a193814381408182a053a891a851a850a8918484a1a381a0818031 box17503_8_gram1115_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa840841040989052928582a0a285954354a193814381408182a053a8 box17503_8_gram1115_run8_eq (box17503_8_gram1115_run16_eq))

def box17503_8_gram1115 : Tree 11 := .close 22 0xa840841040989052928582a0a285954354a193814381408182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_8_gram1115_checked : box17503_8_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1113_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1115_run (by decide +kernel)

def box17503_8_gram1113 : Tree 11 := .split 4 0x9041a25151a840a1 1 8 (161374410411196) box17503_8_gram1114 box17503_8_gram1115
private theorem box17503_8_gram1113_checked : box17503_8_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1112_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1113_run box17503_8_gram1113_left_eq box17503_8_gram1113_right_eq box17503_8_gram1114_checked box17503_8_gram1115_checked

private def box17503_8_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1112_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081))).map Grid.toRows)
private def box17503_8_gram1116_run0 : Option (Grid 11) := box17503_8_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1116_run0_eq : (box17503_8_gram1112_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081)) = box17503_8_gram1116_run0 := by decide +kernel

private def box17503_8_gram1116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1116_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_8_gram1116_run8 : Option (Grid 11) := box17503_8_gram1116_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1116_run8_eq : (box17503_8_gram1116_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_8_gram1116_run8 := by decide +kernel

private def box17503_8_gram1116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1116_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_8_gram1116_run16 : Option (Grid 11) := box17503_8_gram1116_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1116_run16_eq : (box17503_8_gram1116_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_8_gram1116_run16 := by decide +kernel

private theorem box17503_8_gram1116_run : box17503_8_gram1112_right.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081) = box17503_8_gram1116_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081 box17503_8_gram1116_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_8_gram1116_run8_eq (box17503_8_gram1116_run16_eq))

private def box17503_8_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1116_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1116_left : Option (Grid 11) := box17503_8_gram1116_leftRows.map Grid.ofRows
private theorem box17503_8_gram1116_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1116_run16 0 0 1 8 (161374410411196) false = box17503_8_gram1116_left := by decide +kernel

private def box17503_8_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1116_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1116_right : Option (Grid 11) := box17503_8_gram1116_rightRows.map Grid.ofRows
private theorem box17503_8_gram1116_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1116_run16 0 0 1 8 (161374410411196) true = box17503_8_gram1116_right := by decide +kernel

private def box17503_8_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1116_left.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_8_gram1117_run0 : Option (Grid 11) := box17503_8_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1117_run0_eq : (box17503_8_gram1116_left.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a3819381a081803182a0)) = box17503_8_gram1117_run0 := by decide +kernel

private def box17503_8_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1117_run0.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381725182a021a075a853a851a8a2859184))).map Grid.toRows)
private def box17503_8_gram1117_run8 : Option (Grid 11) := box17503_8_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1117_run8_eq : (box17503_8_gram1117_run0.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381725182a021a075a853a851a8a2859184)) = box17503_8_gram1117_run8 := by decide +kernel

private def box17503_8_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1117_run8.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381))).map Grid.toRows)
private def box17503_8_gram1117_run16 : Option (Grid 11) := box17503_8_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1117_run16_eq : (box17503_8_gram1117_run8.bind (run row17503Orientation.signs 8 0x32a772969276a2859285954354a1978193814381)) = box17503_8_gram1117_run16 := by decide +kernel

private def box17503_8_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1117_run16.bind (run row17503Orientation.signs 2 0x32a77296))).map Grid.toRows)
private def box17503_8_gram1117_run24 : Option (Grid 11) := box17503_8_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1117_run24_eq : (box17503_8_gram1117_run16.bind (run row17503Orientation.signs 2 0x32a77296)) = box17503_8_gram1117_run24 := by decide +kernel

private theorem box17503_8_gram1117_run : box17503_8_gram1116_left.bind (run row17503Orientation.signs 26 0x32a772969276a2859285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a3819381a081803182a0) = box17503_8_gram1117_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x32a772969276a2859285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a3819381a081803182a0 box17503_8_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x32a772969276a2859285954354a1978193814381725182a021a075a853a851a8a2859184 box17503_8_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x32a772969276a2859285954354a1978193814381 box17503_8_gram1117_run16_eq (box17503_8_gram1117_run24_eq)))

def box17503_8_gram1117 : Tree 11 := .close 26 0x32a772969276a2859285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a3819381a081803182a0
private theorem box17503_8_gram1117_checked : box17503_8_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1116_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1117_run (by decide +kernel)

private def box17503_8_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1116_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1118_run0 : Option (Grid 11) := box17503_8_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1118_run0_eq : (box17503_8_gram1116_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_8_gram1118_run0 := by decide +kernel

private def box17503_8_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1118_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1118_run8 : Option (Grid 11) := box17503_8_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1118_run8_eq : (box17503_8_gram1118_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a8)) = box17503_8_gram1118_run8 := by decide +kernel

private def box17503_8_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1118_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_8_gram1118_run16 : Option (Grid 11) := box17503_8_gram1118_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1118_run16_eq : (box17503_8_gram1118_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_8_gram1118_run16 := by decide +kernel

private theorem box17503_8_gram1118_run : box17503_8_gram1116_right.bind (run row17503Orientation.signs 19 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_8_gram1118_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_8_gram1118_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490529285954354a193814381408182a053a851a8 box17503_8_gram1118_run8_eq (box17503_8_gram1118_run16_eq))

def box17503_8_gram1118 : Tree 11 := .close 19 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_8_gram1118_checked : box17503_8_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1116_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1118_run (by decide +kernel)

def box17503_8_gram1116 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081 1 8 (161374410411196) box17503_8_gram1117 box17503_8_gram1118
private theorem box17503_8_gram1116_checked : box17503_8_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1112_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1116_run box17503_8_gram1116_left_eq box17503_8_gram1116_right_eq box17503_8_gram1117_checked box17503_8_gram1118_checked

def box17503_8_gram1112 : Tree 11 := .split 2 0xa083a381 8 10 (-59235188271883) box17503_8_gram1113 box17503_8_gram1116
private theorem box17503_8_gram1112_checked : box17503_8_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1111_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1112_run box17503_8_gram1112_left_eq box17503_8_gram1112_right_eq box17503_8_gram1113_checked box17503_8_gram1116_checked

private def box17503_8_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1111_right.bind (run row17503Orientation.signs 4 0x90319381918391a4))).map Grid.toRows)
private def box17503_8_gram1119_run0 : Option (Grid 11) := box17503_8_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1119_run0_eq : (box17503_8_gram1111_right.bind (run row17503Orientation.signs 4 0x90319381918391a4)) = box17503_8_gram1119_run0 := by decide +kernel

private theorem box17503_8_gram1119_run : box17503_8_gram1111_right.bind (run row17503Orientation.signs 4 0x90319381918391a4) = box17503_8_gram1119_run0 :=
  box17503_8_gram1119_run0_eq

private def box17503_8_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1119_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1119_left : Option (Grid 11) := box17503_8_gram1119_leftRows.map Grid.ofRows
private theorem box17503_8_gram1119_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1119_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram1119_left := by decide +kernel

private def box17503_8_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1119_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1119_right : Option (Grid 11) := box17503_8_gram1119_rightRows.map Grid.ofRows
private theorem box17503_8_gram1119_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1119_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram1119_right := by decide +kernel

private def box17503_8_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1119_left.bind (run row17503Orientation.signs 4 0xa25191a851a884a1))).map Grid.toRows)
private def box17503_8_gram1120_run0 : Option (Grid 11) := box17503_8_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1120_run0_eq : (box17503_8_gram1119_left.bind (run row17503Orientation.signs 4 0xa25191a851a884a1)) = box17503_8_gram1120_run0 := by decide +kernel

private theorem box17503_8_gram1120_run : box17503_8_gram1119_left.bind (run row17503Orientation.signs 4 0xa25191a851a884a1) = box17503_8_gram1120_run0 :=
  box17503_8_gram1120_run0_eq

private def box17503_8_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1120_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1120_left : Option (Grid 11) := box17503_8_gram1120_leftRows.map Grid.ofRows
private theorem box17503_8_gram1120_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1120_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1120_left := by decide +kernel

private def box17503_8_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1120_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1120_right : Option (Grid 11) := box17503_8_gram1120_rightRows.map Grid.ofRows
private theorem box17503_8_gram1120_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1120_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1120_right := by decide +kernel

private def box17503_8_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1120_left.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1121_run0 : Option (Grid 11) := box17503_8_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1121_run0_eq : (box17503_8_gram1120_left.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_8_gram1121_run0 := by decide +kernel

private def box17503_8_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1121_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a193814381408182a0))).map Grid.toRows)
private def box17503_8_gram1121_run8 : Option (Grid 11) := box17503_8_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1121_run8_eq : (box17503_8_gram1121_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a193814381408182a0)) = box17503_8_gram1121_run8 := by decide +kernel

private def box17503_8_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1121_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_8_gram1121_run16 : Option (Grid 11) := box17503_8_gram1121_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1121_run16_eq : (box17503_8_gram1121_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_8_gram1121_run16 := by decide +kernel

private theorem box17503_8_gram1121_run : box17503_8_gram1120_left.bind (run row17503Orientation.signs 19 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_8_gram1121_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_8_gram1121_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052928582a0a285954354a193814381408182a0 box17503_8_gram1121_run8_eq (box17503_8_gram1121_run16_eq))

def box17503_8_gram1121 : Tree 11 := .close 19 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_8_gram1121_checked : box17503_8_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1120_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1121_run (by decide +kernel)

private def box17503_8_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1120_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1122_run0 : Option (Grid 11) := box17503_8_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1122_run0_eq : (box17503_8_gram1120_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031)) = box17503_8_gram1122_run0 := by decide +kernel

private def box17503_8_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1122_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943954354a1438182a093a853a850a8a943))).map Grid.toRows)
private def box17503_8_gram1122_run8 : Option (Grid 11) := box17503_8_gram1122_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1122_run8_eq : (box17503_8_gram1122_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943954354a1438182a093a853a850a8a943)) = box17503_8_gram1122_run8 := by decide +kernel

private def box17503_8_gram1122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1122_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943))).map Grid.toRows)
private def box17503_8_gram1122_run16 : Option (Grid 11) := box17503_8_gram1122_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1122_run16_eq : (box17503_8_gram1122_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943)) = box17503_8_gram1122_run16 := by decide +kernel

private def box17503_8_gram1122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1122_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a285))).map Grid.toRows)
private def box17503_8_gram1122_run24 : Option (Grid 11) := box17503_8_gram1122_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1122_run24_eq : (box17503_8_gram1122_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a285)) = box17503_8_gram1122_run24 := by decide +kernel

private def box17503_8_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1122_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a941))).map Grid.toRows)
private def box17503_8_gram1122_run32 : Option (Grid 11) := box17503_8_gram1122_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1122_run32_eq : (box17503_8_gram1122_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882959184a941)) = box17503_8_gram1122_run32 := by decide +kernel

private theorem box17503_8_gram1122_run : box17503_8_gram1120_right.bind (run row17503Orientation.signs 40 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031) = box17503_8_gram1122_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031 box17503_8_gram1122_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943954354a1438182a093a853a850a8a943 box17503_8_gram1122_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943 box17503_8_gram1122_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a285 box17503_8_gram1122_run24_eq (box17503_8_gram1122_run32_eq))))

def box17503_8_gram1122 : Tree 11 := .close 40 0x321032a921a993a8a29882959184a9418490918091309043905295a893a8a2859285a94382a021a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031
private theorem box17503_8_gram1122_checked : box17503_8_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1120_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1122_run (by decide +kernel)

def box17503_8_gram1120 : Tree 11 := .split 4 0xa25191a851a884a1 1 8 (161374410411196) box17503_8_gram1121 box17503_8_gram1122
private theorem box17503_8_gram1120_checked : box17503_8_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1119_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1120_run box17503_8_gram1120_left_eq box17503_8_gram1120_right_eq box17503_8_gram1121_checked box17503_8_gram1122_checked

private def box17503_8_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1119_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_8_gram1123_run0 : Option (Grid 11) := box17503_8_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1123_run0_eq : (box17503_8_gram1119_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_8_gram1123_run0 := by decide +kernel

private theorem box17503_8_gram1123_run : box17503_8_gram1119_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_8_gram1123_run0 :=
  box17503_8_gram1123_run0_eq

private def box17503_8_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1123_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1123_left : Option (Grid 11) := box17503_8_gram1123_leftRows.map Grid.ofRows
private theorem box17503_8_gram1123_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1123_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1123_left := by decide +kernel

private def box17503_8_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1123_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1123_right : Option (Grid 11) := box17503_8_gram1123_rightRows.map Grid.ofRows
private theorem box17503_8_gram1123_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1123_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1123_right := by decide +kernel

private def box17503_8_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1123_left.bind (run row17503Orientation.signs 8 0x80949052928582a0954354a1938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1124_run0 : Option (Grid 11) := box17503_8_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1124_run0_eq : (box17503_8_gram1123_left.bind (run row17503Orientation.signs 8 0x80949052928582a0954354a1938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_8_gram1124_run0 := by decide +kernel

private def box17503_8_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1124_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0954354a1938143814081a2512150))).map Grid.toRows)
private def box17503_8_gram1124_run8 : Option (Grid 11) := box17503_8_gram1124_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1124_run8_eq : (box17503_8_gram1124_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0954354a1938143814081a2512150)) = box17503_8_gram1124_run8 := by decide +kernel

private def box17503_8_gram1124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1124_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_8_gram1124_run16 : Option (Grid 11) := box17503_8_gram1124_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1124_run16_eq : (box17503_8_gram1124_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_8_gram1124_run16 := by decide +kernel

private theorem box17503_8_gram1124_run : box17503_8_gram1123_left.bind (run row17503Orientation.signs 19 0x80949052928582a0954354a1938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_8_gram1124_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80949052928582a0954354a1938143814081a251215053a851a850a8918484a1a381a0818031 box17503_8_gram1124_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052928582a0954354a1938143814081a2512150 box17503_8_gram1124_run8_eq (box17503_8_gram1124_run16_eq))

def box17503_8_gram1124 : Tree 11 := .close 19 0x80949052928582a0954354a1938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_8_gram1124_checked : box17503_8_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1123_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1124_run (by decide +kernel)

private def box17503_8_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1123_right.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a94382a095a893a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1125_run0 : Option (Grid 11) := box17503_8_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1125_run0_eq : (box17503_8_gram1123_right.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a94382a095a893a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_8_gram1125_run0 := by decide +kernel

private def box17503_8_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1125_run0.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a94382a095a893a8a285a943954354a1938143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1125_run8 : Option (Grid 11) := box17503_8_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1125_run8_eq : (box17503_8_gram1125_run0.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a94382a095a893a8a285a943954354a1938143814081a94182a053a851a8)) = box17503_8_gram1125_run8 := by decide +kernel

private def box17503_8_gram1125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1125_run8.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a94382a095a893a8a285a9439543))).map Grid.toRows)
private def box17503_8_gram1125_run16 : Option (Grid 11) := box17503_8_gram1125_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1125_run16_eq : (box17503_8_gram1125_run8.bind (run row17503Orientation.signs 8 0x809440939043905293a89285a94382a095a893a8a285a9439543)) = box17503_8_gram1125_run16 := by decide +kernel

private def box17503_8_gram1125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1125_run16.bind (run row17503Orientation.signs 5 0x809440939043905293a8))).map Grid.toRows)
private def box17503_8_gram1125_run24 : Option (Grid 11) := box17503_8_gram1125_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1125_run24_eq : (box17503_8_gram1125_run16.bind (run row17503Orientation.signs 5 0x809440939043905293a8)) = box17503_8_gram1125_run24 := by decide +kernel

private theorem box17503_8_gram1125_run : box17503_8_gram1123_right.bind (run row17503Orientation.signs 29 0x809440939043905293a89285a94382a095a893a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_8_gram1125_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809440939043905293a89285a94382a095a893a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031 box17503_8_gram1125_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809440939043905293a89285a94382a095a893a8a285a943954354a1938143814081a94182a053a851a8 box17503_8_gram1125_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809440939043905293a89285a94382a095a893a8a285a9439543 box17503_8_gram1125_run16_eq (box17503_8_gram1125_run24_eq)))

def box17503_8_gram1125 : Tree 11 := .close 29 0x809440939043905293a89285a94382a095a893a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_8_gram1125_checked : box17503_8_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1123_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1125_run (by decide +kernel)

def box17503_8_gram1123 : Tree 11 := .split 2 0xa25151a8 1 8 (161374410411196) box17503_8_gram1124 box17503_8_gram1125
private theorem box17503_8_gram1123_checked : box17503_8_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1119_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1123_run box17503_8_gram1123_left_eq box17503_8_gram1123_right_eq box17503_8_gram1124_checked box17503_8_gram1125_checked

def box17503_8_gram1119 : Tree 11 := .split 4 0x90319381918391a4 8 10 (-59235188271883) box17503_8_gram1120 box17503_8_gram1123
private theorem box17503_8_gram1119_checked : box17503_8_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1111_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1119_run box17503_8_gram1119_left_eq box17503_8_gram1119_right_eq box17503_8_gram1120_checked box17503_8_gram1123_checked

def box17503_8_gram1111 : Tree 11 := .split 1 0x8031 1 10 (134972278045933) box17503_8_gram1112 box17503_8_gram1119
theorem box17503_8_gram1111_checked : box17503_8_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1110_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1111_run box17503_8_gram1111_left_eq box17503_8_gram1111_right_eq box17503_8_gram1112_checked box17503_8_gram1119_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
