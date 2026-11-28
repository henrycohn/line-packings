module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1381_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_12_gram1382_run0 : Option (Grid 11) := box17503_12_gram1382_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1382_run0_eq : (box17503_12_gram1381_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_12_gram1382_run0 := by decide +kernel

private theorem box17503_12_gram1382_run : box17503_12_gram1381_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_12_gram1382_run0 :=
  box17503_12_gram1382_run0_eq

private def box17503_12_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1382_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1382_left : Option (Grid 11) := box17503_12_gram1382_leftRows.map Grid.ofRows
private theorem box17503_12_gram1382_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1382_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1382_left := by decide +kernel

private def box17503_12_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1382_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1382_right : Option (Grid 11) := box17503_12_gram1382_rightRows.map Grid.ofRows
private theorem box17503_12_gram1382_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1382_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1382_right := by decide +kernel

private def box17503_12_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1382_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_12_gram1383_run0 : Option (Grid 11) := box17503_12_gram1383_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1383_run0_eq : (box17503_12_gram1382_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_12_gram1383_run0 := by decide +kernel

private theorem box17503_12_gram1383_run : box17503_12_gram1382_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_12_gram1383_run0 :=
  box17503_12_gram1383_run0_eq

private def box17503_12_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1383_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1383_left : Option (Grid 11) := box17503_12_gram1383_leftRows.map Grid.ofRows
private theorem box17503_12_gram1383_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1383_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1383_left := by decide +kernel

private def box17503_12_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1383_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1383_right : Option (Grid 11) := box17503_12_gram1383_rightRows.map Grid.ofRows
private theorem box17503_12_gram1383_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1383_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1383_right := by decide +kernel

private def box17503_12_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1383_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08787a1904187a575a14081a25151a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram1384_run0 : Option (Grid 11) := box17503_12_gram1384_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1384_run0_eq : (box17503_12_gram1383_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08787a1904187a575a14081a25151a8918484a1a081)) = box17503_12_gram1384_run0 := by decide +kernel

private def box17503_12_gram1384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1384_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08787a19041))).map Grid.toRows)
private def box17503_12_gram1384_run8 : Option (Grid 11) := box17503_12_gram1384_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1384_run8_eq : (box17503_12_gram1384_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08787a19041)) = box17503_12_gram1384_run8 := by decide +kernel

private def box17503_12_gram1384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1384_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1384_run16 : Option (Grid 11) := box17503_12_gram1384_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1384_run16_eq : (box17503_12_gram1384_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_12_gram1384_run16 := by decide +kernel

private theorem box17503_12_gram1384_run : box17503_12_gram1383_left.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08787a1904187a575a14081a25151a8918484a1a081) = box17503_12_gram1384_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08787a1904187a575a14081a25151a8918484a1a081 box17503_12_gram1384_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08787a19041 box17503_12_gram1384_run8_eq (box17503_12_gram1384_run16_eq))

private def box17503_12_gram1384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1384_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1384_left : Option (Grid 11) := box17503_12_gram1384_leftRows.map Grid.ofRows
private theorem box17503_12_gram1384_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1384_run16 0 0 1 8 (163608991697155) false = box17503_12_gram1384_left := by decide +kernel

private def box17503_12_gram1384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1384_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1384_right : Option (Grid 11) := box17503_12_gram1384_rightRows.map Grid.ofRows
private theorem box17503_12_gram1384_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1384_run16 0 0 1 8 (163608991697155) true = box17503_12_gram1384_right := by decide +kernel

private def box17503_12_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1384_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a1a3819381a0814081803182a0))).map Grid.toRows)
private def box17503_12_gram1385_run0 : Option (Grid 11) := box17503_12_gram1385_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1385_run0_eq : (box17503_12_gram1384_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a1a3819381a0814081803182a0)) = box17503_12_gram1385_run0 := by decide +kernel

private def box17503_12_gram1385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1385_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a053a851a8a28591849183))).map Grid.toRows)
private def box17503_12_gram1385_run8 : Option (Grid 11) := box17503_12_gram1385_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1385_run8_eq : (box17503_12_gram1385_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a053a851a8a28591849183)) = box17503_12_gram1385_run8 := by decide +kernel

private def box17503_12_gram1385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1385_run8.bind (run row17503Orientation.signs 8 0x92769285954354a19781938143817251))).map Grid.toRows)
private def box17503_12_gram1385_run16 : Option (Grid 11) := box17503_12_gram1385_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1385_run16_eq : (box17503_12_gram1385_run8.bind (run row17503Orientation.signs 8 0x92769285954354a19781938143817251)) = box17503_12_gram1385_run16 := by decide +kernel

private theorem box17503_12_gram1385_run : box17503_12_gram1384_left.bind (run row17503Orientation.signs 24 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a1a3819381a0814081803182a0) = box17503_12_gram1385_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a1a3819381a0814081803182a0 box17503_12_gram1385_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x92769285954354a1978193814381725184a082a021a053a851a8a28591849183 box17503_12_gram1385_run8_eq (box17503_12_gram1385_run16_eq))

def box17503_12_gram1385 : Tree 11 := .close 24 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a1a3819381a0814081803182a0
private theorem box17503_12_gram1385_checked : box17503_12_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1384_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1385_run (by decide +kernel)

private def box17503_12_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1384_right.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a98193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_12_gram1386_run0 : Option (Grid 11) := box17503_12_gram1386_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1386_run0_eq : (box17503_12_gram1384_right.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a98193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0)) = box17503_12_gram1386_run0 := by decide +kernel

private def box17503_12_gram1386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1386_run0.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a98193814381408182a053a851a850a8a285))).map Grid.toRows)
private def box17503_12_gram1386_run8 : Option (Grid 11) := box17503_12_gram1386_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1386_run8_eq : (box17503_12_gram1386_run0.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a98193814381408182a053a851a850a8a285)) = box17503_12_gram1386_run8 := by decide +kernel

private def box17503_12_gram1386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1386_run8.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a981))).map Grid.toRows)
private def box17503_12_gram1386_run16 : Option (Grid 11) := box17503_12_gram1386_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1386_run16_eq : (box17503_12_gram1386_run8.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a981)) = box17503_12_gram1386_run16 := by decide +kernel

private def box17503_12_gram1386_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1386_run16.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a0))).map Grid.toRows)
private def box17503_12_gram1386_run24 : Option (Grid 11) := box17503_12_gram1386_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1386_run24_eq : (box17503_12_gram1386_run16.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a0)) = box17503_12_gram1386_run24 := by decide +kernel

private def box17503_12_gram1386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1386_run24.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276))).map Grid.toRows)
private def box17503_12_gram1386_run32 : Option (Grid 11) := box17503_12_gram1386_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1386_run32_eq : (box17503_12_gram1386_run24.bind (run row17503Orientation.signs 8 0x976297a192a121a0a940a92072969276)) = box17503_12_gram1386_run32 := by decide +kernel

private theorem box17503_12_gram1386_run : box17503_12_gram1384_right.bind (run row17503Orientation.signs 40 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a98193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0) = box17503_12_gram1386_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a98193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0 box17503_12_gram1386_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a98193814381408182a053a851a850a8a285 box17503_12_gram1386_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a981 box17503_12_gram1386_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a0 box17503_12_gram1386_run24_eq (box17503_12_gram1386_run32_eq))))

def box17503_12_gram1386 : Tree 11 := .close 40 0x976297a192a121a0a940a92072969276a28592859543905297819381725182a021a0a285928590849183954354a1a98193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0
private theorem box17503_12_gram1386_checked : box17503_12_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1384_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1386_run (by decide +kernel)

def box17503_12_gram1384 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a08787a1904187a575a14081a25151a8918484a1a081 1 8 (163608991697155) box17503_12_gram1385 box17503_12_gram1386
private theorem box17503_12_gram1384_checked : box17503_12_gram1384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1383_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1384_run box17503_12_gram1384_left_eq box17503_12_gram1384_right_eq box17503_12_gram1385_checked box17503_12_gram1386_checked

private def box17503_12_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1383_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a075a8a087918387a175a19381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1387_run0 : Option (Grid 11) := box17503_12_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1387_run0_eq : (box17503_12_gram1383_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a075a8a087918387a175a19381a25151a8918487a384a1a381a081)) = box17503_12_gram1387_run0 := by decide +kernel

private def box17503_12_gram1387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1387_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a075a8a087918387a175a1))).map Grid.toRows)
private def box17503_12_gram1387_run8 : Option (Grid 11) := box17503_12_gram1387_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1387_run8_eq : (box17503_12_gram1387_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a075a8a087918387a175a1)) = box17503_12_gram1387_run8 := by decide +kernel

private def box17503_12_gram1387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1387_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1387_run16 : Option (Grid 11) := box17503_12_gram1387_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1387_run16_eq : (box17503_12_gram1387_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_12_gram1387_run16 := by decide +kernel

private theorem box17503_12_gram1387_run : box17503_12_gram1383_right.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a28582a075a8a087918387a175a19381a25151a8918487a384a1a381a081) = box17503_12_gram1387_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a075a8a087918387a175a19381a25151a8918487a384a1a381a081 box17503_12_gram1387_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a075a8a087918387a175a1 box17503_12_gram1387_run8_eq (box17503_12_gram1387_run16_eq))

private def box17503_12_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1387_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1387_left : Option (Grid 11) := box17503_12_gram1387_leftRows.map Grid.ofRows
private theorem box17503_12_gram1387_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1387_run16 0 0 1 8 (163608991697155) false = box17503_12_gram1387_left := by decide +kernel

private def box17503_12_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1387_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1387_right : Option (Grid 11) := box17503_12_gram1387_rightRows.map Grid.ofRows
private theorem box17503_12_gram1387_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1387_run16 0 0 1 8 (163608991697155) true = box17503_12_gram1387_right := by decide +kernel

private def box17503_12_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1387_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184708387a184a1a98197819381a081803182a0))).map Grid.toRows)
private def box17503_12_gram1388_run0 : Option (Grid 11) := box17503_12_gram1388_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1388_run0_eq : (box17503_12_gram1387_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a28572859184708387a184a1a98197819381a081803182a0)) = box17503_12_gram1388_run0 := by decide +kernel

private def box17503_12_gram1388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1388_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a285728591847083))).map Grid.toRows)
private def box17503_12_gram1388_run8 : Option (Grid 11) := box17503_12_gram1388_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1388_run8_eq : (box17503_12_gram1388_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a0879276a285728591847083)) = box17503_12_gram1388_run8 := by decide +kernel

private def box17503_12_gram1388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1388_run8.bind (run row17503Orientation.signs 3 0x9231932121a0))).map Grid.toRows)
private def box17503_12_gram1388_run16 : Option (Grid 11) := box17503_12_gram1388_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1388_run16_eq : (box17503_12_gram1388_run8.bind (run row17503Orientation.signs 3 0x9231932121a0)) = box17503_12_gram1388_run16 := by decide +kernel

private theorem box17503_12_gram1388_run : box17503_12_gram1387_left.bind (run row17503Orientation.signs 19 0x9231932121a0321021a9a0879276a28572859184708387a184a1a98197819381a081803182a0) = box17503_12_gram1388_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9231932121a0321021a9a0879276a28572859184708387a184a1a98197819381a081803182a0 box17503_12_gram1388_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9231932121a0321021a9a0879276a285728591847083 box17503_12_gram1388_run8_eq (box17503_12_gram1388_run16_eq))

def box17503_12_gram1388 : Tree 11 := .close 19 0x9231932121a0321021a9a0879276a28572859184708387a184a1a98197819381a081803182a0
private theorem box17503_12_gram1388_checked : box17503_12_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1387_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1388_run (by decide +kernel)

private def box17503_12_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1387_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8a0879184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1389_run0 : Option (Grid 11) := box17503_12_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1389_run0_eq : (box17503_12_gram1387_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8a0879184918384a1a3819381a0818031)) = box17503_12_gram1389_run0 := by decide +kernel

private def box17503_12_gram1389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1389_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8))).map Grid.toRows)
private def box17503_12_gram1389_run8 : Option (Grid 11) := box17503_12_gram1389_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1389_run8_eq : (box17503_12_gram1389_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8)) = box17503_12_gram1389_run8 := by decide +kernel

private def box17503_12_gram1389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1389_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981))).map Grid.toRows)
private def box17503_12_gram1389_run16 : Option (Grid 11) := box17503_12_gram1389_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1389_run16_eq : (box17503_12_gram1389_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a981)) = box17503_12_gram1389_run16 := by decide +kernel

private def box17503_12_gram1389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1389_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_12_gram1389_run24 : Option (Grid 11) := box17503_12_gram1389_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1389_run24_eq : (box17503_12_gram1389_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_12_gram1389_run24 := by decide +kernel

private theorem box17503_12_gram1389_run : box17503_12_gram1387_right.bind (run row17503Orientation.signs 27 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8a0879184918384a1a3819381a0818031) = box17503_12_gram1389_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8a0879184918384a1a3819381a0818031 box17503_12_gram1389_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8 box17503_12_gram1389_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a28592859543976254a192a1a981 box17503_12_gram1389_run16_eq (box17503_12_gram1389_run24_eq)))

def box17503_12_gram1389 : Tree 11 := .close 27 0x21a7219772969276a28592859543976254a192a1a981978193814381725182a021a053a851a8a0879184918384a1a3819381a0818031
private theorem box17503_12_gram1389_checked : box17503_12_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1387_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1389_run (by decide +kernel)

def box17503_12_gram1387 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a28582a075a8a087918387a175a19381a25151a8918487a384a1a381a081 1 8 (163608991697155) box17503_12_gram1388 box17503_12_gram1389
private theorem box17503_12_gram1387_checked : box17503_12_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1383_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1387_run box17503_12_gram1387_left_eq box17503_12_gram1387_right_eq box17503_12_gram1388_checked box17503_12_gram1389_checked

def box17503_12_gram1383 : Tree 11 := .split 1 0xa371 8 10 (-63107408756384) box17503_12_gram1384 box17503_12_gram1387
private theorem box17503_12_gram1383_checked : box17503_12_gram1383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1382_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1383_run box17503_12_gram1383_left_eq box17503_12_gram1383_right_eq box17503_12_gram1384_checked box17503_12_gram1387_checked

private def box17503_12_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1382_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram1390_run0 : Option (Grid 11) := box17503_12_gram1390_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1390_run0_eq : (box17503_12_gram1382_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram1390_run0 := by decide +kernel

private theorem box17503_12_gram1390_run : box17503_12_gram1382_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram1390_run0 :=
  box17503_12_gram1390_run0_eq

private def box17503_12_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1390_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1390_left : Option (Grid 11) := box17503_12_gram1390_leftRows.map Grid.ofRows
private theorem box17503_12_gram1390_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1390_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1390_left := by decide +kernel

private def box17503_12_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1390_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1390_right : Option (Grid 11) := box17503_12_gram1390_rightRows.map Grid.ofRows
private theorem box17503_12_gram1390_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1390_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1390_right := by decide +kernel

private def box17503_12_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1390_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_12_gram1391_run0 : Option (Grid 11) := box17503_12_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1391_run0_eq : (box17503_12_gram1390_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_12_gram1391_run0 := by decide +kernel

private theorem box17503_12_gram1391_run : box17503_12_gram1390_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_12_gram1391_run0 :=
  box17503_12_gram1391_run0_eq

private def box17503_12_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1391_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1391_left : Option (Grid 11) := box17503_12_gram1391_leftRows.map Grid.ofRows
private theorem box17503_12_gram1391_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1391_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1391_left := by decide +kernel

private def box17503_12_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1391_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1391_right : Option (Grid 11) := box17503_12_gram1391_rightRows.map Grid.ofRows
private theorem box17503_12_gram1391_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1391_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1391_right := by decide +kernel

private def box17503_12_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1391_left.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285918354a143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1392_run0 : Option (Grid 11) := box17503_12_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1392_run0_eq : (box17503_12_gram1391_left.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285918354a143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_12_gram1392_run0 := by decide +kernel

private def box17503_12_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1392_run0.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285918354a143814081903182a053a8))).map Grid.toRows)
private def box17503_12_gram1392_run8 : Option (Grid 11) := box17503_12_gram1392_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1392_run8_eq : (box17503_12_gram1392_run0.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285918354a143814081903182a053a8)) = box17503_12_gram1392_run8 := by decide +kernel

private def box17503_12_gram1392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1392_run8.bind (run row17503Orientation.signs 7 0x84104098905292859543938182a0))).map Grid.toRows)
private def box17503_12_gram1392_run16 : Option (Grid 11) := box17503_12_gram1392_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1392_run16_eq : (box17503_12_gram1392_run8.bind (run row17503Orientation.signs 7 0x84104098905292859543938182a0)) = box17503_12_gram1392_run16 := by decide +kernel

private theorem box17503_12_gram1392_run : box17503_12_gram1391_left.bind (run row17503Orientation.signs 23 0x84104098905292859543938182a0a285918354a143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_12_gram1392_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x84104098905292859543938182a0a285918354a143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_12_gram1392_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x84104098905292859543938182a0a285918354a143814081903182a053a8 box17503_12_gram1392_run8_eq (box17503_12_gram1392_run16_eq))

def box17503_12_gram1392 : Tree 11 := .close 23 0x84104098905292859543938182a0a285918354a143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_12_gram1392_checked : box17503_12_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1391_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1392_run (by decide +kernel)

private def box17503_12_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1391_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1393_run0 : Option (Grid 11) := box17503_12_gram1393_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1393_run0_eq : (box17503_12_gram1391_right.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031)) = box17503_12_gram1393_run0 := by decide +kernel

private def box17503_12_gram1393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1393_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a891a8))).map Grid.toRows)
private def box17503_12_gram1393_run8 : Option (Grid 11) := box17503_12_gram1393_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1393_run8_eq : (box17503_12_gram1393_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a891a8)) = box17503_12_gram1393_run8 := by decide +kernel

private def box17503_12_gram1393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1393_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1))).map Grid.toRows)
private def box17503_12_gram1393_run16 : Option (Grid 11) := box17503_12_gram1393_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1393_run16_eq : (box17503_12_gram1393_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1)) = box17503_12_gram1393_run16 := by decide +kernel

private def box17503_12_gram1393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1393_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a0418490a9404098905221a0a285))).map Grid.toRows)
private def box17503_12_gram1393_run24 : Option (Grid 11) := box17503_12_gram1393_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1393_run24_eq : (box17503_12_gram1393_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a0418490a9404098905221a0a285)) = box17503_12_gram1393_run24 := by decide +kernel

private def box17503_12_gram1393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1393_run24.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_12_gram1393_run32 : Option (Grid 11) := box17503_12_gram1393_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1393_run32_eq : (box17503_12_gram1393_run24.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_12_gram1393_run32 := by decide +kernel

private theorem box17503_12_gram1393_run : box17503_12_gram1391_right.bind (run row17503Orientation.signs 36 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031) = box17503_12_gram1393_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031 box17503_12_gram1393_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a891a8 box17503_12_gram1393_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1 box17503_12_gram1393_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a14081a0418490a9404098905221a0a285 box17503_12_gram1393_run24_eq (box17503_12_gram1393_run32_eq))))

def box17503_12_gram1393 : Tree 11 := .close 36 0x809490a2905292a14081a0418490a9404098905221a0a285928582a0a28582a0a2859084954354a1a981938143814081903182a053a891a851a850a8918484a1a3819381a0818031
private theorem box17503_12_gram1393_checked : box17503_12_gram1393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1391_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1393_run (by decide +kernel)

def box17503_12_gram1391 : Tree 11 := .split 2 0xa25151a8 1 8 (163608991697155) box17503_12_gram1392 box17503_12_gram1393
private theorem box17503_12_gram1391_checked : box17503_12_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1390_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1391_run box17503_12_gram1391_left_eq box17503_12_gram1391_right_eq box17503_12_gram1392_checked box17503_12_gram1393_checked

private def box17503_12_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1390_right.bind (run row17503Orientation.signs 8 0x74a1745187a575a154a1a251904175a851a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1394_run0 : Option (Grid 11) := box17503_12_gram1394_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1394_run0_eq : (box17503_12_gram1390_right.bind (run row17503Orientation.signs 8 0x74a1745187a575a154a1a251904175a851a8918487a384a140a1a381a081)) = box17503_12_gram1394_run0 := by decide +kernel

private def box17503_12_gram1394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1394_run0.bind (run row17503Orientation.signs 7 0x74a1745187a575a154a1a2519041))).map Grid.toRows)
private def box17503_12_gram1394_run8 : Option (Grid 11) := box17503_12_gram1394_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1394_run8_eq : (box17503_12_gram1394_run0.bind (run row17503Orientation.signs 7 0x74a1745187a575a154a1a2519041)) = box17503_12_gram1394_run8 := by decide +kernel

private theorem box17503_12_gram1394_run : box17503_12_gram1390_right.bind (run row17503Orientation.signs 15 0x74a1745187a575a154a1a251904175a851a8918487a384a140a1a381a081) = box17503_12_gram1394_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x74a1745187a575a154a1a251904175a851a8918487a384a140a1a381a081 box17503_12_gram1394_run0_eq (box17503_12_gram1394_run8_eq)

private def box17503_12_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1394_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1394_left : Option (Grid 11) := box17503_12_gram1394_leftRows.map Grid.ofRows
private theorem box17503_12_gram1394_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1394_run8 0 0 1 8 (163608991697155) false = box17503_12_gram1394_left := by decide +kernel

private def box17503_12_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1394_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1394_right : Option (Grid 11) := box17503_12_gram1394_rightRows.map Grid.ofRows
private theorem box17503_12_gram1394_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1394_run8 0 0 1 8 (163608991697155) true = box17503_12_gram1394_right := by decide +kernel

private def box17503_12_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1394_left.bind (run row17503Orientation.signs 8 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a154a19381408184a082a053a851a89184918387a184a1a3819381a08140818031))).map Grid.toRows)
private def box17503_12_gram1395_run0 : Option (Grid 11) := box17503_12_gram1395_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1395_run0_eq : (box17503_12_gram1394_left.bind (run row17503Orientation.signs 8 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a154a19381408184a082a053a851a89184918387a184a1a3819381a08140818031)) = box17503_12_gram1395_run0 := by decide +kernel

private def box17503_12_gram1395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1395_run0.bind (run row17503Orientation.signs 8 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a154a19381408184a082a053a851a89184))).map Grid.toRows)
private def box17503_12_gram1395_run8 : Option (Grid 11) := box17503_12_gram1395_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1395_run8_eq : (box17503_12_gram1395_run0.bind (run row17503Orientation.signs 8 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a154a19381408184a082a053a851a89184)) = box17503_12_gram1395_run8 := by decide +kernel

private def box17503_12_gram1395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1395_run8.bind (run row17503Orientation.signs 8 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a1))).map Grid.toRows)
private def box17503_12_gram1395_run16 : Option (Grid 11) := box17503_12_gram1395_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1395_run16_eq : (box17503_12_gram1395_run8.bind (run row17503Orientation.signs 8 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a1)) = box17503_12_gram1395_run16 := by decide +kernel

private def box17503_12_gram1395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1395_run16.bind (run row17503Orientation.signs 8 0x932121a932a721a772969276a285928591849543a981978193814381))).map Grid.toRows)
private def box17503_12_gram1395_run24 : Option (Grid 11) := box17503_12_gram1395_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1395_run24_eq : (box17503_12_gram1395_run16.bind (run row17503Orientation.signs 8 0x932121a932a721a772969276a285928591849543a981978193814381)) = box17503_12_gram1395_run24 := by decide +kernel

private def box17503_12_gram1395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1395_run24.bind (run row17503Orientation.signs 6 0x932121a932a721a772969276))).map Grid.toRows)
private def box17503_12_gram1395_run32 : Option (Grid 11) := box17503_12_gram1395_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1395_run32_eq : (box17503_12_gram1395_run24.bind (run row17503Orientation.signs 6 0x932121a932a721a772969276)) = box17503_12_gram1395_run32 := by decide +kernel

private theorem box17503_12_gram1395_run : box17503_12_gram1394_left.bind (run row17503Orientation.signs 38 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a154a19381408184a082a053a851a89184918387a184a1a3819381a08140818031) = box17503_12_gram1395_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a154a19381408184a082a053a851a89184918387a184a1a3819381a08140818031 box17503_12_gram1395_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a154a19381408184a082a053a851a89184 box17503_12_gram1395_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a1 box17503_12_gram1395_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x932121a932a721a772969276a285928591849543a981978193814381 box17503_12_gram1395_run24_eq (box17503_12_gram1395_run32_eq))))

def box17503_12_gram1395 : Tree 11 := .close 38 0x932121a932a721a772969276a285928591849543a981978193814381725184a082a021a0a2859184918375a154a19381408184a082a053a851a89184918387a184a1a3819381a08140818031
private theorem box17503_12_gram1395_checked : box17503_12_gram1395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1394_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1395_run (by decide +kernel)

private def box17503_12_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1394_right.bind (run row17503Orientation.signs 8 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1396_run0 : Option (Grid 11) := box17503_12_gram1396_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1396_run0_eq : (box17503_12_gram1394_right.bind (run row17503Orientation.signs 8 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_12_gram1396_run0 := by decide +kernel

private def box17503_12_gram1396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1396_run0.bind (run row17503Orientation.signs 8 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a2859084918375a154a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_12_gram1396_run8 : Option (Grid 11) := box17503_12_gram1396_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1396_run8_eq : (box17503_12_gram1396_run0.bind (run row17503Orientation.signs 8 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a2859084918375a154a193814381408182a053a851a8)) = box17503_12_gram1396_run8 := by decide +kernel

private def box17503_12_gram1396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1396_run8.bind (run row17503Orientation.signs 8 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a28590849183))).map Grid.toRows)
private def box17503_12_gram1396_run16 : Option (Grid 11) := box17503_12_gram1396_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1396_run16_eq : (box17503_12_gram1396_run8.bind (run row17503Orientation.signs 8 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a28590849183)) = box17503_12_gram1396_run16 := by decide +kernel

private def box17503_12_gram1396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1396_run16.bind (run row17503Orientation.signs 8 0x9276928597a495434381725182a021a08490a980a285905282a0a2859285))).map Grid.toRows)
private def box17503_12_gram1396_run24 : Option (Grid 11) := box17503_12_gram1396_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1396_run24_eq : (box17503_12_gram1396_run16.bind (run row17503Orientation.signs 8 0x9276928597a495434381725182a021a08490a980a285905282a0a2859285)) = box17503_12_gram1396_run24 := by decide +kernel

private def box17503_12_gram1396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1396_run24.bind (run row17503Orientation.signs 7 0x9276928597a495434381725182a0))).map Grid.toRows)
private def box17503_12_gram1396_run32 : Option (Grid 11) := box17503_12_gram1396_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1396_run32_eq : (box17503_12_gram1396_run24.bind (run row17503Orientation.signs 7 0x9276928597a495434381725182a0)) = box17503_12_gram1396_run32 := by decide +kernel

private theorem box17503_12_gram1396_run : box17503_12_gram1394_right.bind (run row17503Orientation.signs 39 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_12_gram1396_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_12_gram1396_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a2859084918375a154a193814381408182a053a851a8 box17503_12_gram1396_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a28590849183 box17503_12_gram1396_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9276928597a495434381725182a021a08490a980a285905282a0a2859285 box17503_12_gram1396_run24_eq (box17503_12_gram1396_run32_eq))))

def box17503_12_gram1396 : Tree 11 := .close 39 0x9276928597a495434381725182a021a08490a980a285905282a0a28592859543938182a0a28582a0a2859084918375a154a193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_12_gram1396_checked : box17503_12_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1394_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1396_run (by decide +kernel)

def box17503_12_gram1394 : Tree 11 := .split 15 0x74a1745187a575a154a1a251904175a851a8918487a384a140a1a381a081 1 8 (163608991697155) box17503_12_gram1395 box17503_12_gram1396
private theorem box17503_12_gram1394_checked : box17503_12_gram1394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1390_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1394_run box17503_12_gram1394_left_eq box17503_12_gram1394_right_eq box17503_12_gram1395_checked box17503_12_gram1396_checked

def box17503_12_gram1390 : Tree 11 := .split 1 0x51a4 8 10 (-63107408756384) box17503_12_gram1391 box17503_12_gram1394
private theorem box17503_12_gram1390_checked : box17503_12_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1382_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1390_run box17503_12_gram1390_left_eq box17503_12_gram1390_right_eq box17503_12_gram1391_checked box17503_12_gram1394_checked

def box17503_12_gram1382 : Tree 11 := .split 3 0xa083a3818031 1 10 (112815980040712) box17503_12_gram1383 box17503_12_gram1390
theorem box17503_12_gram1382_checked : box17503_12_gram1382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1381_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1382_run box17503_12_gram1382_left_eq box17503_12_gram1382_right_eq box17503_12_gram1383_checked box17503_12_gram1390_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
