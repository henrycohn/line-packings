module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram315_left.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_15_gram316_run0 : Option (Grid 11) := box17503_15_gram316_run0Rows.map Grid.ofRows
private theorem box17503_15_gram316_run0_eq : (box17503_15_gram315_left.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_15_gram316_run0 := by decide +kernel

private theorem box17503_15_gram316_run : box17503_15_gram315_left.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_15_gram316_run0 :=
  box17503_15_gram316_run0_eq

private def box17503_15_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram316_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram316_left : Option (Grid 11) := box17503_15_gram316_leftRows.map Grid.ofRows
private theorem box17503_15_gram316_left_eq : splitChild? row17503Orientation.signs box17503_15_gram316_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram316_left := by decide +kernel

private def box17503_15_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram316_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram316_right : Option (Grid 11) := box17503_15_gram316_rightRows.map Grid.ofRows
private theorem box17503_15_gram316_right_eq : splitChild? row17503Orientation.signs box17503_15_gram316_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram316_right := by decide +kernel

private def box17503_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram316_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_15_gram317_run0 : Option (Grid 11) := box17503_15_gram317_run0Rows.map Grid.ofRows
private theorem box17503_15_gram317_run0_eq : (box17503_15_gram316_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_15_gram317_run0 := by decide +kernel

private theorem box17503_15_gram317_run : box17503_15_gram316_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_15_gram317_run0 :=
  box17503_15_gram317_run0_eq

private def box17503_15_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram317_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram317_left : Option (Grid 11) := box17503_15_gram317_leftRows.map Grid.ofRows
private theorem box17503_15_gram317_left_eq : splitChild? row17503Orientation.signs box17503_15_gram317_run0 0 0 1 8 (129488755795221) false = box17503_15_gram317_left := by decide +kernel

private def box17503_15_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram317_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram317_right : Option (Grid 11) := box17503_15_gram317_rightRows.map Grid.ofRows
private theorem box17503_15_gram317_right_eq : splitChild? row17503Orientation.signs box17503_15_gram317_run0 0 0 1 8 (129488755795221) true = box17503_15_gram317_right := by decide +kernel

private def box17503_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram317_left.bind (run row17503Orientation.signs 5 0x75a851a8518387318031))).map Grid.toRows)
private def box17503_15_gram318_run0 : Option (Grid 11) := box17503_15_gram318_run0Rows.map Grid.ofRows
private theorem box17503_15_gram318_run0_eq : (box17503_15_gram317_left.bind (run row17503Orientation.signs 5 0x75a851a8518387318031)) = box17503_15_gram318_run0 := by decide +kernel

private theorem box17503_15_gram318_run : box17503_15_gram317_left.bind (run row17503Orientation.signs 5 0x75a851a8518387318031) = box17503_15_gram318_run0 :=
  box17503_15_gram318_run0_eq

private def box17503_15_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram318_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram318_left : Option (Grid 11) := box17503_15_gram318_leftRows.map Grid.ofRows
private theorem box17503_15_gram318_left_eq : splitChild? row17503Orientation.signs box17503_15_gram318_run0 0 0 1 10 (66030530111298) false = box17503_15_gram318_left := by decide +kernel

private def box17503_15_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram318_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram318_right : Option (Grid 11) := box17503_15_gram318_rightRows.map Grid.ofRows
private theorem box17503_15_gram318_right_eq : splitChild? row17503Orientation.signs box17503_15_gram318_run0 0 0 1 10 (66030530111298) true = box17503_15_gram318_right := by decide +kernel

private def box17503_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram318_left.bind (run row17503Orientation.signs 8 0x9281924182a042a021a021a94298a08792769785a285728575a1978140818731703182a0a9805187a087a28591847183708387a175a184a182a1a081))).map Grid.toRows)
private def box17503_15_gram319_run0 : Option (Grid 11) := box17503_15_gram319_run0Rows.map Grid.ofRows
private theorem box17503_15_gram319_run0_eq : (box17503_15_gram318_left.bind (run row17503Orientation.signs 8 0x9281924182a042a021a021a94298a08792769785a285728575a1978140818731703182a0a9805187a087a28591847183708387a175a184a182a1a081)) = box17503_15_gram319_run0 := by decide +kernel

private def box17503_15_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram319_run0.bind (run row17503Orientation.signs 8 0x9281924182a042a021a021a94298a08792769785a285728575a1978140818731703182a0a9805187a087a285))).map Grid.toRows)
private def box17503_15_gram319_run8 : Option (Grid 11) := box17503_15_gram319_run8Rows.map Grid.ofRows
private theorem box17503_15_gram319_run8_eq : (box17503_15_gram319_run0.bind (run row17503Orientation.signs 8 0x9281924182a042a021a021a94298a08792769785a285728575a1978140818731703182a0a9805187a087a285)) = box17503_15_gram319_run8 := by decide +kernel

private def box17503_15_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram319_run8.bind (run row17503Orientation.signs 8 0x9281924182a042a021a021a94298a08792769785a285728575a19781))).map Grid.toRows)
private def box17503_15_gram319_run16 : Option (Grid 11) := box17503_15_gram319_run16Rows.map Grid.ofRows
private theorem box17503_15_gram319_run16_eq : (box17503_15_gram319_run8.bind (run row17503Orientation.signs 8 0x9281924182a042a021a021a94298a08792769785a285728575a19781)) = box17503_15_gram319_run16 := by decide +kernel

private def box17503_15_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram319_run16.bind (run row17503Orientation.signs 6 0x9281924182a042a021a021a9))).map Grid.toRows)
private def box17503_15_gram319_run24 : Option (Grid 11) := box17503_15_gram319_run24Rows.map Grid.ofRows
private theorem box17503_15_gram319_run24_eq : (box17503_15_gram319_run16.bind (run row17503Orientation.signs 6 0x9281924182a042a021a021a9)) = box17503_15_gram319_run24 := by decide +kernel

private theorem box17503_15_gram319_run : box17503_15_gram318_left.bind (run row17503Orientation.signs 30 0x9281924182a042a021a021a94298a08792769785a285728575a1978140818731703182a0a9805187a087a28591847183708387a175a184a182a1a081) = box17503_15_gram319_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9281924182a042a021a021a94298a08792769785a285728575a1978140818731703182a0a9805187a087a28591847183708387a175a184a182a1a081 box17503_15_gram319_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9281924182a042a021a021a94298a08792769785a285728575a1978140818731703182a0a9805187a087a285 box17503_15_gram319_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9281924182a042a021a021a94298a08792769785a285728575a19781 box17503_15_gram319_run16_eq (box17503_15_gram319_run24_eq)))

def box17503_15_gram319 : Tree 11 := .close 30 0x9281924182a042a021a021a94298a08792769785a285728575a1978140818731703182a0a9805187a087a28591847183708387a175a184a182a1a081
private theorem box17503_15_gram319_checked : box17503_15_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram318_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram319_run (by decide +kernel)

private def box17503_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram318_right.bind (run row17503Orientation.signs 8 0xa42142a021a042989276a2857285a082978182a0a285918484a082a0a087a28575a182a14081a2518731703151877183708387a175a184a1a081))).map Grid.toRows)
private def box17503_15_gram320_run0 : Option (Grid 11) := box17503_15_gram320_run0Rows.map Grid.ofRows
private theorem box17503_15_gram320_run0_eq : (box17503_15_gram318_right.bind (run row17503Orientation.signs 8 0xa42142a021a042989276a2857285a082978182a0a285918484a082a0a087a28575a182a14081a2518731703151877183708387a175a184a1a081)) = box17503_15_gram320_run0 := by decide +kernel

private def box17503_15_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram320_run0.bind (run row17503Orientation.signs 8 0xa42142a021a042989276a2857285a082978182a0a285918484a082a0a087a28575a182a14081a2518731))).map Grid.toRows)
private def box17503_15_gram320_run8 : Option (Grid 11) := box17503_15_gram320_run8Rows.map Grid.ofRows
private theorem box17503_15_gram320_run8_eq : (box17503_15_gram320_run0.bind (run row17503Orientation.signs 8 0xa42142a021a042989276a2857285a082978182a0a285918484a082a0a087a28575a182a14081a2518731)) = box17503_15_gram320_run8 := by decide +kernel

private def box17503_15_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram320_run8.bind (run row17503Orientation.signs 8 0xa42142a021a042989276a2857285a082978182a0a285918484a0))).map Grid.toRows)
private def box17503_15_gram320_run16 : Option (Grid 11) := box17503_15_gram320_run16Rows.map Grid.ofRows
private theorem box17503_15_gram320_run16_eq : (box17503_15_gram320_run8.bind (run row17503Orientation.signs 8 0xa42142a021a042989276a2857285a082978182a0a285918484a0)) = box17503_15_gram320_run16 := by decide +kernel

private def box17503_15_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram320_run16.bind (run row17503Orientation.signs 5 0xa42142a021a042989276))).map Grid.toRows)
private def box17503_15_gram320_run24 : Option (Grid 11) := box17503_15_gram320_run24Rows.map Grid.ofRows
private theorem box17503_15_gram320_run24_eq : (box17503_15_gram320_run16.bind (run row17503Orientation.signs 5 0xa42142a021a042989276)) = box17503_15_gram320_run24 := by decide +kernel

private theorem box17503_15_gram320_run : box17503_15_gram318_right.bind (run row17503Orientation.signs 29 0xa42142a021a042989276a2857285a082978182a0a285918484a082a0a087a28575a182a14081a2518731703151877183708387a175a184a1a081) = box17503_15_gram320_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa42142a021a042989276a2857285a082978182a0a285918484a082a0a087a28575a182a14081a2518731703151877183708387a175a184a1a081 box17503_15_gram320_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa42142a021a042989276a2857285a082978182a0a285918484a082a0a087a28575a182a14081a2518731 box17503_15_gram320_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa42142a021a042989276a2857285a082978182a0a285918484a0 box17503_15_gram320_run16_eq (box17503_15_gram320_run24_eq)))

def box17503_15_gram320 : Tree 11 := .close 29 0xa42142a021a042989276a2857285a082978182a0a285918484a082a0a087a28575a182a14081a2518731703151877183708387a175a184a1a081
private theorem box17503_15_gram320_checked : box17503_15_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram318_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram320_run (by decide +kernel)

def box17503_15_gram318 : Tree 11 := .split 5 0x75a851a8518387318031 1 10 (66030530111298) box17503_15_gram319 box17503_15_gram320
private theorem box17503_15_gram318_checked : box17503_15_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram317_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram318_run box17503_15_gram318_left_eq box17503_15_gram318_right_eq box17503_15_gram319_checked box17503_15_gram320_checked

private def box17503_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram317_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram321_run0 : Option (Grid 11) := box17503_15_gram321_run0Rows.map Grid.ofRows
private theorem box17503_15_gram321_run0_eq : (box17503_15_gram317_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram321_run0 := by decide +kernel

private theorem box17503_15_gram321_run : box17503_15_gram317_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram321_run0 :=
  box17503_15_gram321_run0_eq

private def box17503_15_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram321_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram321_left : Option (Grid 11) := box17503_15_gram321_leftRows.map Grid.ofRows
private theorem box17503_15_gram321_left_eq : splitChild? row17503Orientation.signs box17503_15_gram321_run0 0 0 1 10 (66030530111298) false = box17503_15_gram321_left := by decide +kernel

private def box17503_15_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram321_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram321_right : Option (Grid 11) := box17503_15_gram321_rightRows.map Grid.ofRows
private theorem box17503_15_gram321_right_eq : splitChild? row17503Orientation.signs box17503_15_gram321_run0 0 0 1 10 (66030530111298) true = box17503_15_gram321_right := by decide +kernel

private def box17503_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram321_left.bind (run row17503Orientation.signs 3 0x51a050a8a081))).map Grid.toRows)
private def box17503_15_gram322_run0 : Option (Grid 11) := box17503_15_gram322_run0Rows.map Grid.ofRows
private theorem box17503_15_gram322_run0_eq : (box17503_15_gram321_left.bind (run row17503Orientation.signs 3 0x51a050a8a081)) = box17503_15_gram322_run0 := by decide +kernel

private theorem box17503_15_gram322_run : box17503_15_gram321_left.bind (run row17503Orientation.signs 3 0x51a050a8a081) = box17503_15_gram322_run0 :=
  box17503_15_gram322_run0_eq

private def box17503_15_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram322_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram322_left : Option (Grid 11) := box17503_15_gram322_leftRows.map Grid.ofRows
private theorem box17503_15_gram322_left_eq : splitChild? row17503Orientation.signs box17503_15_gram322_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram322_left := by decide +kernel

private def box17503_15_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram322_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram322_right : Option (Grid 11) := box17503_15_gram322_rightRows.map Grid.ofRows
private theorem box17503_15_gram322_right_eq : splitChild? row17503Orientation.signs box17503_15_gram322_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram322_right := by decide +kernel

private def box17503_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram322_left.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a172a142a182a042a021a0a28597a182a0a980904374a174814381a251904151a882a5918487a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram323_run0 : Option (Grid 11) := box17503_15_gram323_run0Rows.map Grid.ofRows
private theorem box17503_15_gram323_run0_eq : (box17503_15_gram322_left.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a172a142a182a042a021a0a28597a182a0a980904374a174814381a251904151a882a5918487a184a140a1a081)) = box17503_15_gram323_run0 := by decide +kernel

private def box17503_15_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram323_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a172a142a182a042a021a0a28597a182a0a980904374a174814381a251))).map Grid.toRows)
private def box17503_15_gram323_run8 : Option (Grid 11) := box17503_15_gram323_run8Rows.map Grid.ofRows
private theorem box17503_15_gram323_run8_eq : (box17503_15_gram323_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a172a142a182a042a021a0a28597a182a0a980904374a174814381a251)) = box17503_15_gram323_run8 := by decide +kernel

private def box17503_15_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram323_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a172a142a182a042a021a0a285))).map Grid.toRows)
private def box17503_15_gram323_run16 : Option (Grid 11) := box17503_15_gram323_run16Rows.map Grid.ofRows
private theorem box17503_15_gram323_run16_eq : (box17503_15_gram323_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a28592a172a142a182a042a021a0a285)) = box17503_15_gram323_run16 := by decide +kernel

private def box17503_15_gram323_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram323_run16.bind (run row17503Orientation.signs 4 0x429842a772969276))).map Grid.toRows)
private def box17503_15_gram323_run24 : Option (Grid 11) := box17503_15_gram323_run24Rows.map Grid.ofRows
private theorem box17503_15_gram323_run24_eq : (box17503_15_gram323_run16.bind (run row17503Orientation.signs 4 0x429842a772969276)) = box17503_15_gram323_run24 := by decide +kernel

private theorem box17503_15_gram323_run : box17503_15_gram322_left.bind (run row17503Orientation.signs 28 0x429842a772969276a28592a172a142a182a042a021a0a28597a182a0a980904374a174814381a251904151a882a5918487a184a140a1a081) = box17503_15_gram323_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x429842a772969276a28592a172a142a182a042a021a0a28597a182a0a980904374a174814381a251904151a882a5918487a184a140a1a081 box17503_15_gram323_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x429842a772969276a28592a172a142a182a042a021a0a28597a182a0a980904374a174814381a251 box17503_15_gram323_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x429842a772969276a28592a172a142a182a042a021a0a285 box17503_15_gram323_run16_eq (box17503_15_gram323_run24_eq)))

def box17503_15_gram323 : Tree 11 := .close 28 0x429842a772969276a28592a172a142a182a042a021a0a28597a182a0a980904374a174814381a251904151a882a5918487a184a140a1a081
private theorem box17503_15_gram323_checked : box17503_15_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram322_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram323_run (by decide +kernel)

private def box17503_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram322_right.bind (run row17503Orientation.signs 8 0x429892767285976292a142a182a042a021a09276a285728575a182a097814081a25151a8a087a98491847183708387a184a1a081))).map Grid.toRows)
private def box17503_15_gram324_run0 : Option (Grid 11) := box17503_15_gram324_run0Rows.map Grid.ofRows
private theorem box17503_15_gram324_run0_eq : (box17503_15_gram322_right.bind (run row17503Orientation.signs 8 0x429892767285976292a142a182a042a021a09276a285728575a182a097814081a25151a8a087a98491847183708387a184a1a081)) = box17503_15_gram324_run0 := by decide +kernel

private def box17503_15_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram324_run0.bind (run row17503Orientation.signs 8 0x429892767285976292a142a182a042a021a09276a285728575a182a097814081a25151a8))).map Grid.toRows)
private def box17503_15_gram324_run8 : Option (Grid 11) := box17503_15_gram324_run8Rows.map Grid.ofRows
private theorem box17503_15_gram324_run8_eq : (box17503_15_gram324_run0.bind (run row17503Orientation.signs 8 0x429892767285976292a142a182a042a021a09276a285728575a182a097814081a25151a8)) = box17503_15_gram324_run8 := by decide +kernel

private def box17503_15_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram324_run8.bind (run row17503Orientation.signs 8 0x429892767285976292a142a182a042a021a09276))).map Grid.toRows)
private def box17503_15_gram324_run16 : Option (Grid 11) := box17503_15_gram324_run16Rows.map Grid.ofRows
private theorem box17503_15_gram324_run16_eq : (box17503_15_gram324_run8.bind (run row17503Orientation.signs 8 0x429892767285976292a142a182a042a021a09276)) = box17503_15_gram324_run16 := by decide +kernel

private def box17503_15_gram324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram324_run16.bind (run row17503Orientation.signs 2 0x42989276))).map Grid.toRows)
private def box17503_15_gram324_run24 : Option (Grid 11) := box17503_15_gram324_run24Rows.map Grid.ofRows
private theorem box17503_15_gram324_run24_eq : (box17503_15_gram324_run16.bind (run row17503Orientation.signs 2 0x42989276)) = box17503_15_gram324_run24 := by decide +kernel

private theorem box17503_15_gram324_run : box17503_15_gram322_right.bind (run row17503Orientation.signs 26 0x429892767285976292a142a182a042a021a09276a285728575a182a097814081a25151a8a087a98491847183708387a184a1a081) = box17503_15_gram324_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x429892767285976292a142a182a042a021a09276a285728575a182a097814081a25151a8a087a98491847183708387a184a1a081 box17503_15_gram324_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x429892767285976292a142a182a042a021a09276a285728575a182a097814081a25151a8 box17503_15_gram324_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x429892767285976292a142a182a042a021a09276 box17503_15_gram324_run16_eq (box17503_15_gram324_run24_eq)))

def box17503_15_gram324 : Tree 11 := .close 26 0x429892767285976292a142a182a042a021a09276a285728575a182a097814081a25151a8a087a98491847183708387a184a1a081
private theorem box17503_15_gram324_checked : box17503_15_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram322_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram324_run (by decide +kernel)

def box17503_15_gram322 : Tree 11 := .split 3 0x51a050a8a081 8 10 (-139702372770378) box17503_15_gram323 box17503_15_gram324
private theorem box17503_15_gram322_checked : box17503_15_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram321_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram322_run box17503_15_gram322_left_eq box17503_15_gram322_right_eq box17503_15_gram323_checked box17503_15_gram324_checked

private theorem box17503_15_gram325_run : box17503_15_gram321_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram321_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram321_right

private def box17503_15_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram321_right 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram325_left : Option (Grid 11) := box17503_15_gram325_leftRows.map Grid.ofRows
private theorem box17503_15_gram325_left_eq : splitChild? row17503Orientation.signs box17503_15_gram321_right 0 0 8 10 (-139702372770378) false = box17503_15_gram325_left := by decide +kernel

private def box17503_15_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram321_right 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram325_right : Option (Grid 11) := box17503_15_gram325_rightRows.map Grid.ofRows
private theorem box17503_15_gram325_right_eq : splitChild? row17503Orientation.signs box17503_15_gram321_right 0 0 8 10 (-139702372770378) true = box17503_15_gram325_right := by decide +kernel

private def box17503_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram325_left.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a182a042a0a28582a097a1a251a98051a89041512050a882a5918484a140a1a081))).map Grid.toRows)
private def box17503_15_gram326_run0 : Option (Grid 11) := box17503_15_gram326_run0Rows.map Grid.ofRows
private theorem box17503_15_gram326_run0_eq : (box17503_15_gram325_left.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a182a042a0a28582a097a1a251a98051a89041512050a882a5918484a140a1a081)) = box17503_15_gram326_run0 := by decide +kernel

private def box17503_15_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram326_run0.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a182a042a0a28582a097a1a251a98051a8))).map Grid.toRows)
private def box17503_15_gram326_run8 : Option (Grid 11) := box17503_15_gram326_run8Rows.map Grid.ofRows
private theorem box17503_15_gram326_run8_eq : (box17503_15_gram326_run0.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a182a042a0a28582a097a1a251a98051a8)) = box17503_15_gram326_run8 := by decide +kernel

private def box17503_15_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram326_run8.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a1))).map Grid.toRows)
private def box17503_15_gram326_run16 : Option (Grid 11) := box17503_15_gram326_run16Rows.map Grid.ofRows
private theorem box17503_15_gram326_run16_eq : (box17503_15_gram326_run8.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a1)) = box17503_15_gram326_run16 := by decide +kernel

private def box17503_15_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram326_run16.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a2a0829762))).map Grid.toRows)
private def box17503_15_gram326_run24 : Option (Grid 11) := box17503_15_gram326_run24Rows.map Grid.ofRows
private theorem box17503_15_gram326_run24_eq : (box17503_15_gram326_run16.bind (run row17503Orientation.signs 8 0x924121a021a942989276a28591a2a0829762)) = box17503_15_gram326_run24 := by decide +kernel

private def box17503_15_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram326_run24.bind (run row17503Orientation.signs 1 0x9241))).map Grid.toRows)
private def box17503_15_gram326_run32 : Option (Grid 11) := box17503_15_gram326_run32Rows.map Grid.ofRows
private theorem box17503_15_gram326_run32_eq : (box17503_15_gram326_run24.bind (run row17503Orientation.signs 1 0x9241)) = box17503_15_gram326_run32 := by decide +kernel

private theorem box17503_15_gram326_run : box17503_15_gram325_left.bind (run row17503Orientation.signs 33 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a182a042a0a28582a097a1a251a98051a89041512050a882a5918484a140a1a081) = box17503_15_gram326_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a182a042a0a28582a097a1a251a98051a89041512050a882a5918484a140a1a081 box17503_15_gram326_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a182a042a0a28582a097a1a251a98051a8 box17503_15_gram326_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a1 box17503_15_gram326_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x924121a021a942989276a28591a2a0829762 box17503_15_gram326_run24_eq (box17503_15_gram326_run32_eq))))

def box17503_15_gram326 : Tree 11 := .close 33 0x924121a021a942989276a28591a2a082976292a172a142a182a021a09276a28572a182a042a0a28582a097a1a251a98051a89041512050a882a5918484a140a1a081
private theorem box17503_15_gram326_checked : box17503_15_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram325_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram326_run (by decide +kernel)

private def box17503_15_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram325_right.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0a98075a1a25151a851875183904387a143814081904175a887a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram327_run0 : Option (Grid 11) := box17503_15_gram327_run0Rows.map Grid.ofRows
private theorem box17503_15_gram327_run0_eq : (box17503_15_gram325_right.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0a98075a1a25151a851875183904387a143814081904175a887a384a1a381a081)) = box17503_15_gram327_run0 := by decide +kernel

private def box17503_15_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram327_run0.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0a98075a1a25151a851875183904387a1))).map Grid.toRows)
private def box17503_15_gram327_run8 : Option (Grid 11) := box17503_15_gram327_run8Rows.map Grid.ofRows
private theorem box17503_15_gram327_run8_eq : (box17503_15_gram327_run0.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0a98075a1a25151a851875183904387a1)) = box17503_15_gram327_run8 := by decide +kernel

private def box17503_15_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram327_run8.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0))).map Grid.toRows)
private def box17503_15_gram327_run16 : Option (Grid 11) := box17503_15_gram327_run16Rows.map Grid.ofRows
private theorem box17503_15_gram327_run16_eq : (box17503_15_gram327_run8.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0)) = box17503_15_gram327_run16 := by decide +kernel

private def box17503_15_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram327_run16.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a0))).map Grid.toRows)
private def box17503_15_gram327_run24 : Option (Grid 11) := box17503_15_gram327_run24Rows.map Grid.ofRows
private theorem box17503_15_gram327_run24_eq : (box17503_15_gram327_run16.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a0)) = box17503_15_gram327_run24 := by decide +kernel

private def box17503_15_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram327_run24.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a941))).map Grid.toRows)
private def box17503_15_gram327_run32 : Option (Grid 11) := box17503_15_gram327_run32Rows.map Grid.ofRows
private theorem box17503_15_gram327_run32_eq : (box17503_15_gram327_run24.bind (run row17503Orientation.signs 8 0x908490a240a28492a94292a142a190a1a941)) = box17503_15_gram327_run32 := by decide +kernel

private def box17503_15_gram327_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram327_run32.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_15_gram327_run40 : Option (Grid 11) := box17503_15_gram327_run40Rows.map Grid.ofRows
private theorem box17503_15_gram327_run40_eq : (box17503_15_gram327_run32.bind (run row17503Orientation.signs 1 0x9084)) = box17503_15_gram327_run40 := by decide +kernel

private theorem box17503_15_gram327_run : box17503_15_gram325_right.bind (run row17503Orientation.signs 41 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0a98075a1a25151a851875183904387a143814081904175a887a384a1a381a081) = box17503_15_gram327_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0a98075a1a25151a851875183904387a143814081904175a887a384a1a381a081 box17503_15_gram327_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0a98075a1a25151a851875183904387a1 box17503_15_gram327_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0 box17503_15_gram327_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a0 box17503_15_gram327_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a240a28492a94292a142a190a1a941 box17503_15_gram327_run32_eq (box17503_15_gram327_run40_eq)))))

def box17503_15_gram327 : Tree 11 := .close 41 0x908490a240a28492a94292a142a190a1a9414298927691a2a082976292a172a182a021a09276a285728582a042a0a28582a0a98075a1a25151a851875183904387a143814081904175a887a384a1a381a081
private theorem box17503_15_gram327_checked : box17503_15_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram325_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram327_run (by decide +kernel)

def box17503_15_gram325 : Tree 11 := .split 0 0x0 8 10 (-139702372770378) box17503_15_gram326 box17503_15_gram327
private theorem box17503_15_gram325_checked : box17503_15_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram321_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram325_run box17503_15_gram325_left_eq box17503_15_gram325_right_eq box17503_15_gram326_checked box17503_15_gram327_checked

def box17503_15_gram321 : Tree 11 := .split 1 0x8031 1 10 (66030530111298) box17503_15_gram322 box17503_15_gram325
private theorem box17503_15_gram321_checked : box17503_15_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram317_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram321_run box17503_15_gram321_left_eq box17503_15_gram321_right_eq box17503_15_gram322_checked box17503_15_gram325_checked

def box17503_15_gram317 : Tree 11 := .split 3 0x53a882a5a285 1 8 (129488755795221) box17503_15_gram318 box17503_15_gram321
private theorem box17503_15_gram317_checked : box17503_15_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram316_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram317_run box17503_15_gram317_left_eq box17503_15_gram317_right_eq box17503_15_gram318_checked box17503_15_gram321_checked

private theorem box17503_15_gram328_run : box17503_15_gram316_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram316_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram316_right

private def box17503_15_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram316_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram328_left : Option (Grid 11) := box17503_15_gram328_leftRows.map Grid.ofRows
private theorem box17503_15_gram328_left_eq : splitChild? row17503Orientation.signs box17503_15_gram316_right 0 0 1 8 (129488755795221) false = box17503_15_gram328_left := by decide +kernel

private def box17503_15_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram316_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram328_right : Option (Grid 11) := box17503_15_gram328_rightRows.map Grid.ofRows
private theorem box17503_15_gram328_right_eq : splitChild? row17503Orientation.signs box17503_15_gram316_right 0 0 1 8 (129488755795221) true = box17503_15_gram328_right := by decide +kernel

private def box17503_15_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram328_left.bind (run row17503Orientation.signs 8 0x521021a951879276a28572859184a97497817481873184a082a0a25075a850a8a08771837083817387a1408187a350a284a1a381a08187318031))).map Grid.toRows)
private def box17503_15_gram329_run0 : Option (Grid 11) := box17503_15_gram329_run0Rows.map Grid.ofRows
private theorem box17503_15_gram329_run0_eq : (box17503_15_gram328_left.bind (run row17503Orientation.signs 8 0x521021a951879276a28572859184a97497817481873184a082a0a25075a850a8a08771837083817387a1408187a350a284a1a381a08187318031)) = box17503_15_gram329_run0 := by decide +kernel

private def box17503_15_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram329_run0.bind (run row17503Orientation.signs 8 0x521021a951879276a28572859184a97497817481873184a082a0a25075a850a8a08771837083817387a1))).map Grid.toRows)
private def box17503_15_gram329_run8 : Option (Grid 11) := box17503_15_gram329_run8Rows.map Grid.ofRows
private theorem box17503_15_gram329_run8_eq : (box17503_15_gram329_run0.bind (run row17503Orientation.signs 8 0x521021a951879276a28572859184a97497817481873184a082a0a25075a850a8a08771837083817387a1)) = box17503_15_gram329_run8 := by decide +kernel

private def box17503_15_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram329_run8.bind (run row17503Orientation.signs 8 0x521021a951879276a28572859184a97497817481873184a082a0))).map Grid.toRows)
private def box17503_15_gram329_run16 : Option (Grid 11) := box17503_15_gram329_run16Rows.map Grid.ofRows
private theorem box17503_15_gram329_run16_eq : (box17503_15_gram329_run8.bind (run row17503Orientation.signs 8 0x521021a951879276a28572859184a97497817481873184a082a0)) = box17503_15_gram329_run16 := by decide +kernel

private def box17503_15_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram329_run16.bind (run row17503Orientation.signs 5 0x521021a951879276a285))).map Grid.toRows)
private def box17503_15_gram329_run24 : Option (Grid 11) := box17503_15_gram329_run24Rows.map Grid.ofRows
private theorem box17503_15_gram329_run24_eq : (box17503_15_gram329_run16.bind (run row17503Orientation.signs 5 0x521021a951879276a285)) = box17503_15_gram329_run24 := by decide +kernel

private theorem box17503_15_gram329_run : box17503_15_gram328_left.bind (run row17503Orientation.signs 29 0x521021a951879276a28572859184a97497817481873184a082a0a25075a850a8a08771837083817387a1408187a350a284a1a381a08187318031) = box17503_15_gram329_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x521021a951879276a28572859184a97497817481873184a082a0a25075a850a8a08771837083817387a1408187a350a284a1a381a08187318031 box17503_15_gram329_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x521021a951879276a28572859184a97497817481873184a082a0a25075a850a8a08771837083817387a1 box17503_15_gram329_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x521021a951879276a28572859184a97497817481873184a082a0 box17503_15_gram329_run16_eq (box17503_15_gram329_run24_eq)))

def box17503_15_gram329 : Tree 11 := .close 29 0x521021a951879276a28572859184a97497817481873184a082a0a25075a850a8a08771837083817387a1408187a350a284a1a381a08187318031
private theorem box17503_15_gram329_checked : box17503_15_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram328_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram329_run (by decide +kernel)

private def box17503_15_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram328_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031))).map Grid.toRows)
private def box17503_15_gram330_run0 : Option (Grid 11) := box17503_15_gram330_run0Rows.map Grid.ofRows
private theorem box17503_15_gram330_run0_eq : (box17503_15_gram328_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031)) = box17503_15_gram330_run0 := by decide +kernel

private theorem box17503_15_gram330_run : box17503_15_gram328_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031) = box17503_15_gram330_run0 :=
  box17503_15_gram330_run0_eq

private def box17503_15_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram330_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram330_left : Option (Grid 11) := box17503_15_gram330_leftRows.map Grid.ofRows
private theorem box17503_15_gram330_left_eq : splitChild? row17503Orientation.signs box17503_15_gram330_run0 0 0 1 10 (66030530111298) false = box17503_15_gram330_left := by decide +kernel

private def box17503_15_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram330_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram330_right : Option (Grid 11) := box17503_15_gram330_rightRows.map Grid.ofRows
private theorem box17503_15_gram330_right_eq : splitChild? row17503Orientation.signs box17503_15_gram330_run0 0 0 1 10 (66030530111298) true = box17503_15_gram330_right := by decide +kernel

private def box17503_15_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram330_left.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a05187a087a2857183708387a175a182a17481a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram331_run0 : Option (Grid 11) := box17503_15_gram331_run0Rows.map Grid.ofRows
private theorem box17503_15_gram331_run0_eq : (box17503_15_gram330_left.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a05187a087a2857183708387a175a182a17481a25151a8918487a384a1a381a081)) = box17503_15_gram331_run0 := by decide +kernel

private def box17503_15_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram331_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a05187a087a2857183708387a175a182a1))).map Grid.toRows)
private def box17503_15_gram331_run8 : Option (Grid 11) := box17503_15_gram331_run8Rows.map Grid.ofRows
private theorem box17503_15_gram331_run8_eq : (box17503_15_gram331_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a05187a087a2857183708387a175a182a1)) = box17503_15_gram331_run8 := by decide +kernel

private def box17503_15_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram331_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a0))).map Grid.toRows)
private def box17503_15_gram331_run16 : Option (Grid 11) := box17503_15_gram331_run16Rows.map Grid.ofRows
private theorem box17503_15_gram331_run16_eq : (box17503_15_gram331_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a0)) = box17503_15_gram331_run16 := by decide +kernel

private def box17503_15_gram331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram331_run16.bind (run row17503Orientation.signs 7 0x92a1a251a92121a0512021a95087))).map Grid.toRows)
private def box17503_15_gram331_run24 : Option (Grid 11) := box17503_15_gram331_run24Rows.map Grid.ofRows
private theorem box17503_15_gram331_run24_eq : (box17503_15_gram331_run16.bind (run row17503Orientation.signs 7 0x92a1a251a92121a0512021a95087)) = box17503_15_gram331_run24 := by decide +kernel

private theorem box17503_15_gram331_run : box17503_15_gram330_left.bind (run row17503Orientation.signs 31 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a05187a087a2857183708387a175a182a17481a25151a8918487a384a1a381a081) = box17503_15_gram331_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a05187a087a2857183708387a175a182a17481a25151a8918487a384a1a381a081 box17503_15_gram331_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a05187a087a2857183708387a175a182a1 box17503_15_gram331_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a0 box17503_15_gram331_run16_eq (box17503_15_gram331_run24_eq)))

def box17503_15_gram331 : Tree 11 := .close 31 0x92a1a251a92121a0512021a950879276a2857285a97475a174a1978182a05187a087a2857183708387a175a182a17481a25151a8918487a384a1a381a081
private theorem box17503_15_gram331_checked : box17503_15_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram330_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram331_run (by decide +kernel)

private def box17503_15_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram330_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a28582a09781a2515187a0877183708387a175a1408151a8918487a384a1a081a371))).map Grid.toRows)
private def box17503_15_gram332_run0 : Option (Grid 11) := box17503_15_gram332_run0Rows.map Grid.ofRows
private theorem box17503_15_gram332_run0_eq : (box17503_15_gram330_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a28582a09781a2515187a0877183708387a175a1408151a8918487a384a1a081a371)) = box17503_15_gram332_run0 := by decide +kernel

private def box17503_15_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram332_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a28582a09781a2515187a0877183708387a1))).map Grid.toRows)
private def box17503_15_gram332_run8 : Option (Grid 11) := box17503_15_gram332_run8Rows.map Grid.ofRows
private theorem box17503_15_gram332_run8_eq : (box17503_15_gram332_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a28582a09781a2515187a0877183708387a1)) = box17503_15_gram332_run8 := by decide +kernel

private def box17503_15_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram332_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a285))).map Grid.toRows)
private def box17503_15_gram332_run16 : Option (Grid 11) := box17503_15_gram332_run16Rows.map Grid.ofRows
private theorem box17503_15_gram332_run16_eq : (box17503_15_gram332_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a285)) = box17503_15_gram332_run16 := by decide +kernel

private def box17503_15_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram332_run16.bind (run row17503Orientation.signs 6 0xa94292a142a1a92121a0a980))).map Grid.toRows)
private def box17503_15_gram332_run24 : Option (Grid 11) := box17503_15_gram332_run24Rows.map Grid.ofRows
private theorem box17503_15_gram332_run24_eq : (box17503_15_gram332_run16.bind (run row17503Orientation.signs 6 0xa94292a142a1a92121a0a980)) = box17503_15_gram332_run24 := by decide +kernel

private theorem box17503_15_gram332_run : box17503_15_gram330_right.bind (run row17503Orientation.signs 30 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a28582a09781a2515187a0877183708387a175a1408151a8918487a384a1a081a371) = box17503_15_gram332_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a28582a09781a2515187a0877183708387a175a1408151a8918487a384a1a081a371 box17503_15_gram332_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a28582a09781a2515187a0877183708387a1 box17503_15_gram332_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a285 box17503_15_gram332_run16_eq (box17503_15_gram332_run24_eq)))

def box17503_15_gram332 : Tree 11 := .close 30 0xa94292a142a1a92121a0a98042989276a285728575a182a042a0a28582a09781a2515187a0877183708387a175a1408151a8918487a384a1a081a371
private theorem box17503_15_gram332_checked : box17503_15_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram330_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram332_run (by decide +kernel)

def box17503_15_gram330 : Tree 11 := .split 4 0x518353a8a3818031 1 10 (66030530111298) box17503_15_gram331 box17503_15_gram332
private theorem box17503_15_gram330_checked : box17503_15_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram328_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram330_run box17503_15_gram330_left_eq box17503_15_gram330_right_eq box17503_15_gram331_checked box17503_15_gram332_checked

def box17503_15_gram328 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram329 box17503_15_gram330
private theorem box17503_15_gram328_checked : box17503_15_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram316_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram328_run box17503_15_gram328_left_eq box17503_15_gram328_right_eq box17503_15_gram329_checked box17503_15_gram330_checked

def box17503_15_gram316 : Tree 11 := .split 2 0xa371a041 8 10 (-127423732327198) box17503_15_gram317 box17503_15_gram328
theorem box17503_15_gram316_checked : box17503_15_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram315_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram316_run box17503_15_gram316_left_eq box17503_15_gram316_right_eq box17503_15_gram317_checked box17503_15_gram328_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
