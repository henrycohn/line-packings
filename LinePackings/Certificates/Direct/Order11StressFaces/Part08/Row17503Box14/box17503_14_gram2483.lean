module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2482_left.bind (run row17503Orientation.signs 3 0x9041918484a1))).map Grid.toRows)
private def box17503_14_gram2483_run0 : Option (Grid 11) := box17503_14_gram2483_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2483_run0_eq : (box17503_14_gram2482_left.bind (run row17503Orientation.signs 3 0x9041918484a1)) = box17503_14_gram2483_run0 := by decide +kernel

private theorem box17503_14_gram2483_run : box17503_14_gram2482_left.bind (run row17503Orientation.signs 3 0x9041918484a1) = box17503_14_gram2483_run0 :=
  box17503_14_gram2483_run0_eq

private def box17503_14_gram2483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2483_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2483_left : Option (Grid 11) := box17503_14_gram2483_leftRows.map Grid.ofRows
private theorem box17503_14_gram2483_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2483_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2483_left := by decide +kernel

private def box17503_14_gram2483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2483_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2483_right : Option (Grid 11) := box17503_14_gram2483_rightRows.map Grid.ofRows
private theorem box17503_14_gram2483_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2483_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2483_right := by decide +kernel

private def box17503_14_gram2484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2483_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2484_run0 : Option (Grid 11) := box17503_14_gram2484_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2484_run0_eq : (box17503_14_gram2483_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2484_run0 := by decide +kernel

private theorem box17503_14_gram2484_run : box17503_14_gram2483_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_14_gram2484_run0 :=
  box17503_14_gram2484_run0_eq

private def box17503_14_gram2484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2484_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2484_left : Option (Grid 11) := box17503_14_gram2484_leftRows.map Grid.ofRows
private theorem box17503_14_gram2484_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2484_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2484_left := by decide +kernel

private def box17503_14_gram2484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2484_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2484_right : Option (Grid 11) := box17503_14_gram2484_rightRows.map Grid.ofRows
private theorem box17503_14_gram2484_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2484_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2484_right := by decide +kernel

private def box17503_14_gram2485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2484_left.bind (run row17503Orientation.signs 8 0x51a4918354a151a8918484a19381a0818031))).map Grid.toRows)
private def box17503_14_gram2485_run0 : Option (Grid 11) := box17503_14_gram2485_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2485_run0_eq : (box17503_14_gram2484_left.bind (run row17503Orientation.signs 8 0x51a4918354a151a8918484a19381a0818031)) = box17503_14_gram2485_run0 := by decide +kernel

private def box17503_14_gram2485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2485_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram2485_run8 : Option (Grid 11) := box17503_14_gram2485_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2485_run8_eq : (box17503_14_gram2485_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram2485_run8 := by decide +kernel

private theorem box17503_14_gram2485_run : box17503_14_gram2484_left.bind (run row17503Orientation.signs 9 0x51a4918354a151a8918484a19381a0818031) = box17503_14_gram2485_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a4918354a151a8918484a19381a0818031 box17503_14_gram2485_run0_eq (box17503_14_gram2485_run8_eq)

private def box17503_14_gram2485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2485_run8 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2485_left : Option (Grid 11) := box17503_14_gram2485_leftRows.map Grid.ofRows
private theorem box17503_14_gram2485_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2485_run8 0 0 1 10 (157516641170946) false = box17503_14_gram2485_left := by decide +kernel

private def box17503_14_gram2485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2485_run8 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2485_right : Option (Grid 11) := box17503_14_gram2485_rightRows.map Grid.ofRows
private theorem box17503_14_gram2485_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2485_run8 0 0 1 10 (157516641170946) true = box17503_14_gram2485_right := by decide +kernel

private def box17503_14_gram2486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2485_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a884a1a381a081a251a941))).map Grid.toRows)
private def box17503_14_gram2486_run0 : Option (Grid 11) := box17503_14_gram2486_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2486_run0_eq : (box17503_14_gram2485_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a884a1a381a081a251a941)) = box17503_14_gram2486_run0 := by decide +kernel

private def box17503_14_gram2486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2486_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a28582a0a28582a0a285954354a1438182a0))).map Grid.toRows)
private def box17503_14_gram2486_run8 : Option (Grid 11) := box17503_14_gram2486_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2486_run8_eq : (box17503_14_gram2486_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a28582a0a28582a0a285954354a1438182a0)) = box17503_14_gram2486_run8 := by decide +kernel

private def box17503_14_gram2486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2486_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2486_run16 : Option (Grid 11) := box17503_14_gram2486_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2486_run16_eq : (box17503_14_gram2486_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a285)) = box17503_14_gram2486_run16 := by decide +kernel

private def box17503_14_gram2486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2486_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2486_run24 : Option (Grid 11) := box17503_14_gram2486_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2486_run24_eq : (box17503_14_gram2486_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2486_run24 := by decide +kernel

private def box17503_14_gram2486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2486_run24.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_14_gram2486_run32 : Option (Grid 11) := box17503_14_gram2486_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2486_run32_eq : (box17503_14_gram2486_run24.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_14_gram2486_run32 := by decide +kernel

private theorem box17503_14_gram2486_run : box17503_14_gram2485_left.bind (run row17503Orientation.signs 34 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a884a1a381a081a251a941) = box17503_14_gram2486_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a884a1a381a081a251a941 box17503_14_gram2486_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a28582a0a28582a0a285954354a1438182a0 box17503_14_gram2486_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a285 box17503_14_gram2486_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_14_gram2486_run24_eq (box17503_14_gram2486_run32_eq))))

private def box17503_14_gram2486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2486_run32 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2486_left : Option (Grid 11) := box17503_14_gram2486_leftRows.map Grid.ofRows
private theorem box17503_14_gram2486_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2486_run32 0 0 8 10 (-21905282244464) false = box17503_14_gram2486_left := by decide +kernel

private def box17503_14_gram2486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2486_run32 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2486_right : Option (Grid 11) := box17503_14_gram2486_rightRows.map Grid.ofRows
private theorem box17503_14_gram2486_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2486_run32 0 0 8 10 (-21905282244464) true = box17503_14_gram2486_right := by decide +kernel

private def box17503_14_gram2487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2486_left.bind (run row17503Orientation.signs 8 0x8094905240518490958090a89285a9439543905254a19581438182a095a893a853a892a851a850a8a2859184a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2487_run0 : Option (Grid 11) := box17503_14_gram2487_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2487_run0_eq : (box17503_14_gram2486_left.bind (run row17503Orientation.signs 8 0x8094905240518490958090a89285a9439543905254a19581438182a095a893a853a892a851a850a8a2859184a94384a140a1a381a08182a0)) = box17503_14_gram2487_run0 := by decide +kernel

private def box17503_14_gram2487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2487_run0.bind (run row17503Orientation.signs 8 0x8094905240518490958090a89285a9439543905254a19581438182a095a893a853a892a851a850a8))).map Grid.toRows)
private def box17503_14_gram2487_run8 : Option (Grid 11) := box17503_14_gram2487_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2487_run8_eq : (box17503_14_gram2487_run0.bind (run row17503Orientation.signs 8 0x8094905240518490958090a89285a9439543905254a19581438182a095a893a853a892a851a850a8)) = box17503_14_gram2487_run8 := by decide +kernel

private def box17503_14_gram2487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2487_run8.bind (run row17503Orientation.signs 8 0x8094905240518490958090a89285a9439543905254a19581))).map Grid.toRows)
private def box17503_14_gram2487_run16 : Option (Grid 11) := box17503_14_gram2487_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2487_run16_eq : (box17503_14_gram2487_run8.bind (run row17503Orientation.signs 8 0x8094905240518490958090a89285a9439543905254a19581)) = box17503_14_gram2487_run16 := by decide +kernel

private def box17503_14_gram2487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2487_run16.bind (run row17503Orientation.signs 4 0x8094905240518490))).map Grid.toRows)
private def box17503_14_gram2487_run24 : Option (Grid 11) := box17503_14_gram2487_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2487_run24_eq : (box17503_14_gram2487_run16.bind (run row17503Orientation.signs 4 0x8094905240518490)) = box17503_14_gram2487_run24 := by decide +kernel

private theorem box17503_14_gram2487_run : box17503_14_gram2486_left.bind (run row17503Orientation.signs 28 0x8094905240518490958090a89285a9439543905254a19581438182a095a893a853a892a851a850a8a2859184a94384a140a1a381a08182a0) = box17503_14_gram2487_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094905240518490958090a89285a9439543905254a19581438182a095a893a853a892a851a850a8a2859184a94384a140a1a381a08182a0 box17503_14_gram2487_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905240518490958090a89285a9439543905254a19581438182a095a893a853a892a851a850a8 box17503_14_gram2487_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905240518490958090a89285a9439543905254a19581 box17503_14_gram2487_run16_eq (box17503_14_gram2487_run24_eq)))

def box17503_14_gram2487 : Tree 11 := .close 28 0x8094905240518490958090a89285a9439543905254a19581438182a095a893a853a892a851a850a8a2859184a94384a140a1a381a08182a0
private theorem box17503_14_gram2487_checked : box17503_14_gram2487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2486_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2487_run (by decide +kernel)

private def box17503_14_gram2488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2486_right.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a032a0213095a893a853a832a851a890a850a8a2859184a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2488_run0 : Option (Grid 11) := box17503_14_gram2488_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2488_run0_eq : (box17503_14_gram2486_right.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a032a0213095a893a853a832a851a890a850a8a2859184a94384a1a381a08182a0)) = box17503_14_gram2488_run0 := by decide +kernel

private def box17503_14_gram2488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2488_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a032a0213095a893a853a832a851a890a8))).map Grid.toRows)
private def box17503_14_gram2488_run8 : Option (Grid 11) := box17503_14_gram2488_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2488_run8_eq : (box17503_14_gram2488_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a032a0213095a893a853a832a851a890a8)) = box17503_14_gram2488_run8 := by decide +kernel

private def box17503_14_gram2488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2488_run8.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a0))).map Grid.toRows)
private def box17503_14_gram2488_run16 : Option (Grid 11) := box17503_14_gram2488_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2488_run16_eq : (box17503_14_gram2488_run8.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a0)) = box17503_14_gram2488_run16 := by decide +kernel

private def box17503_14_gram2488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2488_run16.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a94021305120321021a44293905242514051923121303210))).map Grid.toRows)
private def box17503_14_gram2488_run24 : Option (Grid 11) := box17503_14_gram2488_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2488_run24_eq : (box17503_14_gram2488_run16.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a94021305120321021a44293905242514051923121303210)) = box17503_14_gram2488_run24 := by decide +kernel

private def box17503_14_gram2488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2488_run24.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a940213051203210))).map Grid.toRows)
private def box17503_14_gram2488_run32 : Option (Grid 11) := box17503_14_gram2488_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2488_run32_eq : (box17503_14_gram2488_run24.bind (run row17503Orientation.signs 8 0x9142913292a142a1a251a241a980a940213051203210)) = box17503_14_gram2488_run32 := by decide +kernel

private def box17503_14_gram2488_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2488_run32.bind (run row17503Orientation.signs 3 0x9142913292a1))).map Grid.toRows)
private def box17503_14_gram2488_run40 : Option (Grid 11) := box17503_14_gram2488_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2488_run40_eq : (box17503_14_gram2488_run32.bind (run row17503Orientation.signs 3 0x9142913292a1)) = box17503_14_gram2488_run40 := by decide +kernel

private theorem box17503_14_gram2488_run : box17503_14_gram2486_right.bind (run row17503Orientation.signs 43 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a032a0213095a893a853a832a851a890a850a8a2859184a94384a1a381a08182a0) = box17503_14_gram2488_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a032a0213095a893a853a832a851a890a850a8a2859184a94384a1a381a08182a0 box17503_14_gram2488_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a032a0213095a893a853a832a851a890a8 box17503_14_gram2488_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a0 box17503_14_gram2488_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9142913292a142a1a251a241a980a94021305120321021a44293905242514051923121303210 box17503_14_gram2488_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9142913292a142a1a251a241a980a940213051203210 box17503_14_gram2488_run32_eq (box17503_14_gram2488_run40_eq)))))

def box17503_14_gram2488 : Tree 11 := .close 43 0x9142913292a142a1a251a241a980a94021305120321021a442939052425140519231213032104298a28521939183954354a1438182a032a0213095a893a853a832a851a890a850a8a2859184a94384a1a381a08182a0
private theorem box17503_14_gram2488_checked : box17503_14_gram2488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2486_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2488_run (by decide +kernel)

def box17503_14_gram2486 : Tree 11 := .split 34 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a884a1a381a081a251a941 8 10 (-21905282244464) box17503_14_gram2487 box17503_14_gram2488
private theorem box17503_14_gram2486_checked : box17503_14_gram2486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2485_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2486_run box17503_14_gram2486_left_eq box17503_14_gram2486_right_eq box17503_14_gram2487_checked box17503_14_gram2488_checked

private def box17503_14_gram2489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2485_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0a28582a0a28582a0a28582a093a84381a25153a851a851a484a1a381a941a041))).map Grid.toRows)
private def box17503_14_gram2489_run0 : Option (Grid 11) := box17503_14_gram2489_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2489_run0_eq : (box17503_14_gram2485_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0a28582a0a28582a0a28582a093a84381a25153a851a851a484a1a381a941a041)) = box17503_14_gram2489_run0 := by decide +kernel

private def box17503_14_gram2489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2489_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0a28582a0a28582a0a28582a093a84381))).map Grid.toRows)
private def box17503_14_gram2489_run8 : Option (Grid 11) := box17503_14_gram2489_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2489_run8_eq : (box17503_14_gram2489_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0a28582a0a28582a0a28582a093a84381)) = box17503_14_gram2489_run8 := by decide +kernel

private def box17503_14_gram2489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2489_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0))).map Grid.toRows)
private def box17503_14_gram2489_run16 : Option (Grid 11) := box17503_14_gram2489_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2489_run16_eq : (box17503_14_gram2489_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0)) = box17503_14_gram2489_run16 := by decide +kernel

private def box17503_14_gram2489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2489_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859543))).map Grid.toRows)
private def box17503_14_gram2489_run24 : Option (Grid 11) := box17503_14_gram2489_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2489_run24_eq : (box17503_14_gram2489_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859543)) = box17503_14_gram2489_run24 := by decide +kernel

private def box17503_14_gram2489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2489_run24.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2489_run32 : Option (Grid 11) := box17503_14_gram2489_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2489_run32_eq : (box17503_14_gram2489_run24.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram2489_run32 := by decide +kernel

private theorem box17503_14_gram2489_run : box17503_14_gram2485_right.bind (run row17503Orientation.signs 36 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0a28582a0a28582a0a28582a093a84381a25153a851a851a484a1a381a941a041) = box17503_14_gram2489_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0a28582a0a28582a0a28582a093a84381a25153a851a851a484a1a381a941a041 box17503_14_gram2489_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0a28582a0a28582a0a28582a093a84381 box17503_14_gram2489_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0 box17503_14_gram2489_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859543 box17503_14_gram2489_run24_eq (box17503_14_gram2489_run32_eq))))

private def box17503_14_gram2489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2489_run32 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2489_left : Option (Grid 11) := box17503_14_gram2489_leftRows.map Grid.ofRows
private theorem box17503_14_gram2489_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2489_run32 0 0 8 10 (-21905282244464) false = box17503_14_gram2489_left := by decide +kernel

private def box17503_14_gram2489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2489_run32 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2489_right : Option (Grid 11) := box17503_14_gram2489_rightRows.map Grid.ofRows
private theorem box17503_14_gram2489_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2489_run32 0 0 8 10 (-21905282244464) true = box17503_14_gram2489_right := by decide +kernel

private def box17503_14_gram2490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2489_left.bind (run row17503Orientation.signs 8 0x84104098905295a892a850a8a285a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2490_run0 : Option (Grid 11) := box17503_14_gram2490_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2490_run0_eq : (box17503_14_gram2489_left.bind (run row17503Orientation.signs 8 0x84104098905295a892a850a8a285a94384a140a1a381a08182a0)) = box17503_14_gram2490_run0 := by decide +kernel

private def box17503_14_gram2490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2490_run0.bind (run row17503Orientation.signs 5 0x84104098905295a892a8))).map Grid.toRows)
private def box17503_14_gram2490_run8 : Option (Grid 11) := box17503_14_gram2490_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2490_run8_eq : (box17503_14_gram2490_run0.bind (run row17503Orientation.signs 5 0x84104098905295a892a8)) = box17503_14_gram2490_run8 := by decide +kernel

private theorem box17503_14_gram2490_run : box17503_14_gram2489_left.bind (run row17503Orientation.signs 13 0x84104098905295a892a850a8a285a94384a140a1a381a08182a0) = box17503_14_gram2490_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x84104098905295a892a850a8a285a94384a140a1a381a08182a0 box17503_14_gram2490_run0_eq (box17503_14_gram2490_run8_eq)

def box17503_14_gram2490 : Tree 11 := .close 13 0x84104098905295a892a850a8a285a94384a140a1a381a08182a0
private theorem box17503_14_gram2490_checked : box17503_14_gram2490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2489_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2490_run (by decide +kernel)

private def box17503_14_gram2491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2489_right.bind (run row17503Orientation.signs 8 0x409880949052405195419580918091835092905254a195a893a892a851a890a850a8a2859184a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2491_run0 : Option (Grid 11) := box17503_14_gram2491_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2491_run0_eq : (box17503_14_gram2489_right.bind (run row17503Orientation.signs 8 0x409880949052405195419580918091835092905254a195a893a892a851a890a850a8a2859184a94384a1a381a08182a0)) = box17503_14_gram2491_run0 := by decide +kernel

private def box17503_14_gram2491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2491_run0.bind (run row17503Orientation.signs 8 0x409880949052405195419580918091835092905254a195a893a892a851a890a8))).map Grid.toRows)
private def box17503_14_gram2491_run8 : Option (Grid 11) := box17503_14_gram2491_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2491_run8_eq : (box17503_14_gram2491_run0.bind (run row17503Orientation.signs 8 0x409880949052405195419580918091835092905254a195a893a892a851a890a8)) = box17503_14_gram2491_run8 := by decide +kernel

private def box17503_14_gram2491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2491_run8.bind (run row17503Orientation.signs 8 0x40988094905240519541958091809183))).map Grid.toRows)
private def box17503_14_gram2491_run16 : Option (Grid 11) := box17503_14_gram2491_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2491_run16_eq : (box17503_14_gram2491_run8.bind (run row17503Orientation.signs 8 0x40988094905240519541958091809183)) = box17503_14_gram2491_run16 := by decide +kernel

private theorem box17503_14_gram2491_run : box17503_14_gram2489_right.bind (run row17503Orientation.signs 24 0x409880949052405195419580918091835092905254a195a893a892a851a890a850a8a2859184a94384a1a381a08182a0) = box17503_14_gram2491_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x409880949052405195419580918091835092905254a195a893a892a851a890a850a8a2859184a94384a1a381a08182a0 box17503_14_gram2491_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x409880949052405195419580918091835092905254a195a893a892a851a890a8 box17503_14_gram2491_run8_eq (box17503_14_gram2491_run16_eq))

def box17503_14_gram2491 : Tree 11 := .close 24 0x409880949052405195419580918091835092905254a195a893a892a851a890a850a8a2859184a94384a1a381a08182a0
private theorem box17503_14_gram2491_checked : box17503_14_gram2491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2489_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2491_run (by decide +kernel)

def box17503_14_gram2489 : Tree 11 := .split 36 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285954354a182a0a285928551a4954354a182a0a28582a0a28582a0a28582a093a84381a25153a851a851a484a1a381a941a041 8 10 (-21905282244464) box17503_14_gram2490 box17503_14_gram2491
private theorem box17503_14_gram2489_checked : box17503_14_gram2489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2485_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2489_run box17503_14_gram2489_left_eq box17503_14_gram2489_right_eq box17503_14_gram2490_checked box17503_14_gram2491_checked

def box17503_14_gram2485 : Tree 11 := .split 9 0x51a4918354a151a8918484a19381a0818031 1 10 (157516641170946) box17503_14_gram2486 box17503_14_gram2489
private theorem box17503_14_gram2485_checked : box17503_14_gram2485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2484_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2485_run box17503_14_gram2485_left_eq box17503_14_gram2485_right_eq box17503_14_gram2486_checked box17503_14_gram2489_checked

private def box17503_14_gram2492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2484_right.bind (run row17503Orientation.signs 4 0xa941918393818031))).map Grid.toRows)
private def box17503_14_gram2492_run0 : Option (Grid 11) := box17503_14_gram2492_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2492_run0_eq : (box17503_14_gram2484_right.bind (run row17503Orientation.signs 4 0xa941918393818031)) = box17503_14_gram2492_run0 := by decide +kernel

private theorem box17503_14_gram2492_run : box17503_14_gram2484_right.bind (run row17503Orientation.signs 4 0xa941918393818031) = box17503_14_gram2492_run0 :=
  box17503_14_gram2492_run0_eq

private def box17503_14_gram2492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2492_run0 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2492_left : Option (Grid 11) := box17503_14_gram2492_leftRows.map Grid.ofRows
private theorem box17503_14_gram2492_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2492_run0 0 0 1 10 (157516641170946) false = box17503_14_gram2492_left := by decide +kernel

private def box17503_14_gram2492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2492_run0 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2492_right : Option (Grid 11) := box17503_14_gram2492_rightRows.map Grid.ofRows
private theorem box17503_14_gram2492_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2492_run0 0 0 1 10 (157516641170946) true = box17503_14_gram2492_right := by decide +kernel

private def box17503_14_gram2493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2492_left.bind (run row17503Orientation.signs 8 0x82a0a25121303254425121303254425154a151a454a1438193a853a851a851a484a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram2493_run0 : Option (Grid 11) := box17503_14_gram2493_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2493_run0_eq : (box17503_14_gram2492_left.bind (run row17503Orientation.signs 8 0x82a0a25121303254425121303254425154a151a454a1438193a853a851a851a484a154a1a381a081)) = box17503_14_gram2493_run0 := by decide +kernel

private def box17503_14_gram2493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2493_run0.bind (run row17503Orientation.signs 8 0x82a0a25121303254425121303254425154a151a454a14381))).map Grid.toRows)
private def box17503_14_gram2493_run8 : Option (Grid 11) := box17503_14_gram2493_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2493_run8_eq : (box17503_14_gram2493_run0.bind (run row17503Orientation.signs 8 0x82a0a25121303254425121303254425154a151a454a14381)) = box17503_14_gram2493_run8 := by decide +kernel

private def box17503_14_gram2493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2493_run8.bind (run row17503Orientation.signs 4 0x82a0a25121303254))).map Grid.toRows)
private def box17503_14_gram2493_run16 : Option (Grid 11) := box17503_14_gram2493_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2493_run16_eq : (box17503_14_gram2493_run8.bind (run row17503Orientation.signs 4 0x82a0a25121303254)) = box17503_14_gram2493_run16 := by decide +kernel

private theorem box17503_14_gram2493_run : box17503_14_gram2492_left.bind (run row17503Orientation.signs 20 0x82a0a25121303254425121303254425154a151a454a1438193a853a851a851a484a154a1a381a081) = box17503_14_gram2493_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a0a25121303254425121303254425154a151a454a1438193a853a851a851a484a154a1a381a081 box17503_14_gram2493_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a0a25121303254425121303254425154a151a454a14381 box17503_14_gram2493_run8_eq (box17503_14_gram2493_run16_eq))

private def box17503_14_gram2493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2493_run16 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2493_left : Option (Grid 11) := box17503_14_gram2493_leftRows.map Grid.ofRows
private theorem box17503_14_gram2493_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2493_run16 0 0 8 10 (-21905282244464) false = box17503_14_gram2493_left := by decide +kernel

private def box17503_14_gram2493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2493_run16 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2493_right : Option (Grid 11) := box17503_14_gram2493_rightRows.map Grid.ofRows
private theorem box17503_14_gram2493_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2493_run16 0 0 8 10 (-21905282244464) true = box17503_14_gram2493_right := by decide +kernel

private def box17503_14_gram2494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2493_left.bind (run row17503Orientation.signs 8 0xa8418490905290a89285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2494_run0 : Option (Grid 11) := box17503_14_gram2494_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2494_run0_eq : (box17503_14_gram2493_left.bind (run row17503Orientation.signs 8 0xa8418490905290a89285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081)) = box17503_14_gram2494_run0 := by decide +kernel

private def box17503_14_gram2494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2494_run0.bind (run row17503Orientation.signs 8 0xa8418490905290a89285954354a1438182a095a893a853a8))).map Grid.toRows)
private def box17503_14_gram2494_run8 : Option (Grid 11) := box17503_14_gram2494_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2494_run8_eq : (box17503_14_gram2494_run0.bind (run row17503Orientation.signs 8 0xa8418490905290a89285954354a1438182a095a893a853a8)) = box17503_14_gram2494_run8 := by decide +kernel

private def box17503_14_gram2494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2494_run8.bind (run row17503Orientation.signs 4 0xa8418490905290a8))).map Grid.toRows)
private def box17503_14_gram2494_run16 : Option (Grid 11) := box17503_14_gram2494_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2494_run16_eq : (box17503_14_gram2494_run8.bind (run row17503Orientation.signs 4 0xa8418490905290a8)) = box17503_14_gram2494_run16 := by decide +kernel

private theorem box17503_14_gram2494_run : box17503_14_gram2493_left.bind (run row17503Orientation.signs 20 0xa8418490905290a89285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081) = box17503_14_gram2494_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa8418490905290a89285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081 box17503_14_gram2494_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa8418490905290a89285954354a1438182a095a893a853a8 box17503_14_gram2494_run8_eq (box17503_14_gram2494_run16_eq))

def box17503_14_gram2494 : Tree 11 := .close 20 0xa8418490905290a89285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081
private theorem box17503_14_gram2494_checked : box17503_14_gram2494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2493_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2494_run (by decide +kernel)

private def box17503_14_gram2495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2493_right.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a2859285325495434251405182a054a14381a251215095a893a853a851a890a850a8a285a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram2495_run0 : Option (Grid 11) := box17503_14_gram2495_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run0_eq : (box17503_14_gram2493_right.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a2859285325495434251405182a054a14381a251215095a893a853a851a890a850a8a285a94384a1a381a081)) = box17503_14_gram2495_run0 := by decide +kernel

private def box17503_14_gram2495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2495_run0.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a2859285325495434251405182a054a14381a251215095a893a853a8))).map Grid.toRows)
private def box17503_14_gram2495_run8 : Option (Grid 11) := box17503_14_gram2495_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run8_eq : (box17503_14_gram2495_run0.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a2859285325495434251405182a054a14381a251215095a893a853a8)) = box17503_14_gram2495_run8 := by decide +kernel

private def box17503_14_gram2495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2495_run8.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a28592853254954342514051))).map Grid.toRows)
private def box17503_14_gram2495_run16 : Option (Grid 11) := box17503_14_gram2495_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run16_eq : (box17503_14_gram2495_run8.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a28592853254954342514051)) = box17503_14_gram2495_run16 := by decide +kernel

private def box17503_14_gram2495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2495_run16.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a49052))).map Grid.toRows)
private def box17503_14_gram2495_run24 : Option (Grid 11) := box17503_14_gram2495_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run24_eq : (box17503_14_gram2495_run16.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a49052)) = box17503_14_gram2495_run24 := by decide +kernel

private def box17503_14_gram2495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2495_run24.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251))).map Grid.toRows)
private def box17503_14_gram2495_run32 : Option (Grid 11) := box17503_14_gram2495_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run32_eq : (box17503_14_gram2495_run24.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251)) = box17503_14_gram2495_run32 := by decide +kernel

private def box17503_14_gram2495_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2495_run32.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a892859052))).map Grid.toRows)
private def box17503_14_gram2495_run40 : Option (Grid 11) := box17503_14_gram2495_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run40_eq : (box17503_14_gram2495_run32.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a892859052)) = box17503_14_gram2495_run40 := by decide +kernel

private def box17503_14_gram2495_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2495_run40.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a4))).map Grid.toRows)
private def box17503_14_gram2495_run48 : Option (Grid 11) := box17503_14_gram2495_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run48_eq : (box17503_14_gram2495_run40.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a4)) = box17503_14_gram2495_run48 := by decide +kernel

private def box17503_14_gram2495_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2495_run48.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a42193))).map Grid.toRows)
private def box17503_14_gram2495_run56 : Option (Grid 11) := box17503_14_gram2495_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run56_eq : (box17503_14_gram2495_run48.bind (run row17503Orientation.signs 8 0x905292519541903191802130321095a893a891a42193)) = box17503_14_gram2495_run56 := by decide +kernel

private def box17503_14_gram2495_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2495_run56.bind (run row17503Orientation.signs 3 0x905292519541))).map Grid.toRows)
private def box17503_14_gram2495_run64 : Option (Grid 11) := box17503_14_gram2495_run64Rows.map Grid.ofRows
private theorem box17503_14_gram2495_run64_eq : (box17503_14_gram2495_run56.bind (run row17503Orientation.signs 3 0x905292519541)) = box17503_14_gram2495_run64 := by decide +kernel

private theorem box17503_14_gram2495_run : box17503_14_gram2493_right.bind (run row17503Orientation.signs 67 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a2859285325495434251405182a054a14381a251215095a893a853a851a890a850a8a285a94384a1a381a081) = box17503_14_gram2495_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a2859285325495434251405182a054a14381a251215095a893a853a851a890a850a8a285a94384a1a381a081 box17503_14_gram2495_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a2859285325495434251405182a054a14381a251215095a893a853a8 box17503_14_gram2495_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a28592853254954342514051 box17503_14_gram2495_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a49052 box17503_14_gram2495_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251 box17503_14_gram2495_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a892859052 box17503_14_gram2495_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a4 box17503_14_gram2495_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x905292519541903191802130321095a893a891a42193 box17503_14_gram2495_run56_eq (box17503_14_gram2495_run64_eq))))))))

def box17503_14_gram2495 : Tree 11 := .close 67 0x905292519541903191802130321095a893a891a4219390529251a9419031a980213095a891a491839052a980a940324095a89285905282a0a98095a892859543905254a1a251405182a0a9802130a285928551a4905282a03240a2859285325495434251405182a054a14381a251215095a893a853a851a890a850a8a285a94384a1a381a081
private theorem box17503_14_gram2495_checked : box17503_14_gram2495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2493_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2495_run (by decide +kernel)

def box17503_14_gram2493 : Tree 11 := .split 20 0x82a0a25121303254425121303254425154a151a454a1438193a853a851a851a484a154a1a381a081 8 10 (-21905282244464) box17503_14_gram2494 box17503_14_gram2495
private theorem box17503_14_gram2493_checked : box17503_14_gram2493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2492_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2493_run box17503_14_gram2493_left_eq box17503_14_gram2493_right_eq box17503_14_gram2494_checked box17503_14_gram2495_checked

private def box17503_14_gram2496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2492_right.bind (run row17503Orientation.signs 8 0x82a0a2512130325442512130325454a15081425151a454a151a454a1438193a853a851a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram2496_run0 : Option (Grid 11) := box17503_14_gram2496_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2496_run0_eq : (box17503_14_gram2492_right.bind (run row17503Orientation.signs 8 0x82a0a2512130325442512130325454a15081425151a454a151a454a1438193a853a851a884a1a381a081)) = box17503_14_gram2496_run0 := by decide +kernel

private def box17503_14_gram2496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2496_run0.bind (run row17503Orientation.signs 8 0x82a0a2512130325442512130325454a15081425151a454a151a4))).map Grid.toRows)
private def box17503_14_gram2496_run8 : Option (Grid 11) := box17503_14_gram2496_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2496_run8_eq : (box17503_14_gram2496_run0.bind (run row17503Orientation.signs 8 0x82a0a2512130325442512130325454a15081425151a454a151a4)) = box17503_14_gram2496_run8 := by decide +kernel

private def box17503_14_gram2496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2496_run8.bind (run row17503Orientation.signs 5 0x82a0a251213032544251))).map Grid.toRows)
private def box17503_14_gram2496_run16 : Option (Grid 11) := box17503_14_gram2496_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2496_run16_eq : (box17503_14_gram2496_run8.bind (run row17503Orientation.signs 5 0x82a0a251213032544251)) = box17503_14_gram2496_run16 := by decide +kernel

private theorem box17503_14_gram2496_run : box17503_14_gram2492_right.bind (run row17503Orientation.signs 21 0x82a0a2512130325442512130325454a15081425151a454a151a454a1438193a853a851a884a1a381a081) = box17503_14_gram2496_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x82a0a2512130325442512130325454a15081425151a454a151a454a1438193a853a851a884a1a381a081 box17503_14_gram2496_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x82a0a2512130325442512130325454a15081425151a454a151a4 box17503_14_gram2496_run8_eq (box17503_14_gram2496_run16_eq))

private def box17503_14_gram2496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2496_run16 0 0 8 10 (-21905282244464) false).map Grid.toRows)
private def box17503_14_gram2496_left : Option (Grid 11) := box17503_14_gram2496_leftRows.map Grid.ofRows
private theorem box17503_14_gram2496_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2496_run16 0 0 8 10 (-21905282244464) false = box17503_14_gram2496_left := by decide +kernel

private def box17503_14_gram2496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2496_run16 0 0 8 10 (-21905282244464) true).map Grid.toRows)
private def box17503_14_gram2496_right : Option (Grid 11) := box17503_14_gram2496_rightRows.map Grid.ofRows
private theorem box17503_14_gram2496_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2496_run16 0 0 8 10 (-21905282244464) true = box17503_14_gram2496_right := by decide +kernel

private def box17503_14_gram2497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2496_left.bind (run row17503Orientation.signs 8 0x105440935092905254a195a893a890a8928551a4a943954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2497_run0 : Option (Grid 11) := box17503_14_gram2497_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2497_run0_eq : (box17503_14_gram2496_left.bind (run row17503Orientation.signs 8 0x105440935092905254a195a893a890a8928551a4a943954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081)) = box17503_14_gram2497_run0 := by decide +kernel

private def box17503_14_gram2497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2497_run0.bind (run row17503Orientation.signs 8 0x105440935092905254a195a893a890a8928551a4a943954354a1438182a095a893a853a8))).map Grid.toRows)
private def box17503_14_gram2497_run8 : Option (Grid 11) := box17503_14_gram2497_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2497_run8_eq : (box17503_14_gram2497_run0.bind (run row17503Orientation.signs 8 0x105440935092905254a195a893a890a8928551a4a943954354a1438182a095a893a853a8)) = box17503_14_gram2497_run8 := by decide +kernel

private def box17503_14_gram2497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2497_run8.bind (run row17503Orientation.signs 8 0x105440935092905254a195a893a890a8928551a4))).map Grid.toRows)
private def box17503_14_gram2497_run16 : Option (Grid 11) := box17503_14_gram2497_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2497_run16_eq : (box17503_14_gram2497_run8.bind (run row17503Orientation.signs 8 0x105440935092905254a195a893a890a8928551a4)) = box17503_14_gram2497_run16 := by decide +kernel

private def box17503_14_gram2497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2497_run16.bind (run row17503Orientation.signs 2 0x10544093))).map Grid.toRows)
private def box17503_14_gram2497_run24 : Option (Grid 11) := box17503_14_gram2497_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2497_run24_eq : (box17503_14_gram2497_run16.bind (run row17503Orientation.signs 2 0x10544093)) = box17503_14_gram2497_run24 := by decide +kernel

private theorem box17503_14_gram2497_run : box17503_14_gram2496_left.bind (run row17503Orientation.signs 26 0x105440935092905254a195a893a890a8928551a4a943954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081) = box17503_14_gram2497_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x105440935092905254a195a893a890a8928551a4a943954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081 box17503_14_gram2497_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x105440935092905254a195a893a890a8928551a4a943954354a1438182a095a893a853a8 box17503_14_gram2497_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x105440935092905254a195a893a890a8928551a4 box17503_14_gram2497_run16_eq (box17503_14_gram2497_run24_eq)))

def box17503_14_gram2497 : Tree 11 := .close 26 0x105440935092905254a195a893a890a8928551a4a943954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081
private theorem box17503_14_gram2497_checked : box17503_14_gram2497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2496_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2497_run (by decide +kernel)

private def box17503_14_gram2498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2496_right.bind (run row17503Orientation.signs 8 0x905250a19541a0419580918040985092905292859183954354a182a095a893a853a851a890a850a89184a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram2498_run0 : Option (Grid 11) := box17503_14_gram2498_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2498_run0_eq : (box17503_14_gram2496_right.bind (run row17503Orientation.signs 8 0x905250a19541a0419580918040985092905292859183954354a182a095a893a853a851a890a850a89184a94384a1a381a081)) = box17503_14_gram2498_run0 := by decide +kernel

private def box17503_14_gram2498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2498_run0.bind (run row17503Orientation.signs 8 0x905250a19541a0419580918040985092905292859183954354a182a095a893a853a8))).map Grid.toRows)
private def box17503_14_gram2498_run8 : Option (Grid 11) := box17503_14_gram2498_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2498_run8_eq : (box17503_14_gram2498_run0.bind (run row17503Orientation.signs 8 0x905250a19541a0419580918040985092905292859183954354a182a095a893a853a8)) = box17503_14_gram2498_run8 := by decide +kernel

private def box17503_14_gram2498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2498_run8.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409850929052))).map Grid.toRows)
private def box17503_14_gram2498_run16 : Option (Grid 11) := box17503_14_gram2498_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2498_run16_eq : (box17503_14_gram2498_run8.bind (run row17503Orientation.signs 8 0x905250a19541a04195809180409850929052)) = box17503_14_gram2498_run16 := by decide +kernel

private def box17503_14_gram2498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2498_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_14_gram2498_run24 : Option (Grid 11) := box17503_14_gram2498_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2498_run24_eq : (box17503_14_gram2498_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_14_gram2498_run24 := by decide +kernel

private theorem box17503_14_gram2498_run : box17503_14_gram2496_right.bind (run row17503Orientation.signs 25 0x905250a19541a0419580918040985092905292859183954354a182a095a893a853a851a890a850a89184a94384a1a381a081) = box17503_14_gram2498_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905250a19541a0419580918040985092905292859183954354a182a095a893a853a851a890a850a89184a94384a1a381a081 box17503_14_gram2498_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905250a19541a0419580918040985092905292859183954354a182a095a893a853a8 box17503_14_gram2498_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905250a19541a04195809180409850929052 box17503_14_gram2498_run16_eq (box17503_14_gram2498_run24_eq)))

def box17503_14_gram2498 : Tree 11 := .close 25 0x905250a19541a0419580918040985092905292859183954354a182a095a893a853a851a890a850a89184a94384a1a381a081
private theorem box17503_14_gram2498_checked : box17503_14_gram2498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2496_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2498_run (by decide +kernel)

def box17503_14_gram2496 : Tree 11 := .split 21 0x82a0a2512130325442512130325454a15081425151a454a151a454a1438193a853a851a884a1a381a081 8 10 (-21905282244464) box17503_14_gram2497 box17503_14_gram2498
private theorem box17503_14_gram2496_checked : box17503_14_gram2496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2492_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2496_run box17503_14_gram2496_left_eq box17503_14_gram2496_right_eq box17503_14_gram2497_checked box17503_14_gram2498_checked

def box17503_14_gram2492 : Tree 11 := .split 4 0xa941918393818031 1 10 (157516641170946) box17503_14_gram2493 box17503_14_gram2496
private theorem box17503_14_gram2492_checked : box17503_14_gram2492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2484_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2492_run box17503_14_gram2492_left_eq box17503_14_gram2492_right_eq box17503_14_gram2493_checked box17503_14_gram2496_checked

def box17503_14_gram2484 : Tree 11 := .split 1 0xa285 1 8 (164730420639040) box17503_14_gram2485 box17503_14_gram2492
private theorem box17503_14_gram2484_checked : box17503_14_gram2484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2483_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2484_run box17503_14_gram2484_left_eq box17503_14_gram2484_right_eq box17503_14_gram2485_checked box17503_14_gram2492_checked

private def box17503_14_gram2499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2483_right.bind (run row17503Orientation.signs 6 0x54a151a454a1938153a851a8))).map Grid.toRows)
private def box17503_14_gram2499_run0 : Option (Grid 11) := box17503_14_gram2499_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2499_run0_eq : (box17503_14_gram2483_right.bind (run row17503Orientation.signs 6 0x54a151a454a1938153a851a8)) = box17503_14_gram2499_run0 := by decide +kernel

private theorem box17503_14_gram2499_run : box17503_14_gram2483_right.bind (run row17503Orientation.signs 6 0x54a151a454a1938153a851a8) = box17503_14_gram2499_run0 :=
  box17503_14_gram2499_run0_eq

private def box17503_14_gram2499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2499_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2499_left : Option (Grid 11) := box17503_14_gram2499_leftRows.map Grid.ofRows
private theorem box17503_14_gram2499_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2499_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2499_left := by decide +kernel

private def box17503_14_gram2499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2499_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2499_right : Option (Grid 11) := box17503_14_gram2499_rightRows.map Grid.ofRows
private theorem box17503_14_gram2499_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2499_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2499_right := by decide +kernel

private def box17503_14_gram2500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2499_left.bind (run row17503Orientation.signs 8 0x32544251213032544251a94153a89184918384a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2500_run0 : Option (Grid 11) := box17503_14_gram2500_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2500_run0_eq : (box17503_14_gram2499_left.bind (run row17503Orientation.signs 8 0x32544251213032544251a94153a89184918384a1a3814381a0818031)) = box17503_14_gram2500_run0 := by decide +kernel

private def box17503_14_gram2500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2500_run0.bind (run row17503Orientation.signs 6 0x32544251213032544251a941))).map Grid.toRows)
private def box17503_14_gram2500_run8 : Option (Grid 11) := box17503_14_gram2500_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2500_run8_eq : (box17503_14_gram2500_run0.bind (run row17503Orientation.signs 6 0x32544251213032544251a941)) = box17503_14_gram2500_run8 := by decide +kernel

private theorem box17503_14_gram2500_run : box17503_14_gram2499_left.bind (run row17503Orientation.signs 14 0x32544251213032544251a94153a89184918384a1a3814381a0818031) = box17503_14_gram2500_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x32544251213032544251a94153a89184918384a1a3814381a0818031 box17503_14_gram2500_run0_eq (box17503_14_gram2500_run8_eq)

private def box17503_14_gram2500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2500_run8 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2500_left : Option (Grid 11) := box17503_14_gram2500_leftRows.map Grid.ofRows
private theorem box17503_14_gram2500_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2500_run8 0 0 1 10 (157516641170946) false = box17503_14_gram2500_left := by decide +kernel

private def box17503_14_gram2500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2500_run8 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2500_right : Option (Grid 11) := box17503_14_gram2500_rightRows.map Grid.ofRows
private theorem box17503_14_gram2500_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2500_run8 0 0 1 10 (157516641170946) true = box17503_14_gram2500_right := by decide +kernel

private def box17503_14_gram2501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2500_left.bind (run row17503Orientation.signs 8 0x80949062405192312130605454a16571405132a0612075a893a851a850a8918487a384a1a081a251))).map Grid.toRows)
private def box17503_14_gram2501_run0 : Option (Grid 11) := box17503_14_gram2501_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2501_run0_eq : (box17503_14_gram2500_left.bind (run row17503Orientation.signs 8 0x80949062405192312130605454a16571405132a0612075a893a851a850a8918487a384a1a081a251)) = box17503_14_gram2501_run0 := by decide +kernel

private def box17503_14_gram2501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2501_run0.bind (run row17503Orientation.signs 8 0x80949062405192312130605454a16571405132a0612075a8))).map Grid.toRows)
private def box17503_14_gram2501_run8 : Option (Grid 11) := box17503_14_gram2501_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2501_run8_eq : (box17503_14_gram2501_run0.bind (run row17503Orientation.signs 8 0x80949062405192312130605454a16571405132a0612075a8)) = box17503_14_gram2501_run8 := by decide +kernel

private def box17503_14_gram2501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2501_run8.bind (run row17503Orientation.signs 4 0x8094906240519231))).map Grid.toRows)
private def box17503_14_gram2501_run16 : Option (Grid 11) := box17503_14_gram2501_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2501_run16_eq : (box17503_14_gram2501_run8.bind (run row17503Orientation.signs 4 0x8094906240519231)) = box17503_14_gram2501_run16 := by decide +kernel

private theorem box17503_14_gram2501_run : box17503_14_gram2500_left.bind (run row17503Orientation.signs 20 0x80949062405192312130605454a16571405132a0612075a893a851a850a8918487a384a1a081a251) = box17503_14_gram2501_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80949062405192312130605454a16571405132a0612075a893a851a850a8918487a384a1a081a251 box17503_14_gram2501_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80949062405192312130605454a16571405132a0612075a8 box17503_14_gram2501_run8_eq (box17503_14_gram2501_run16_eq))

def box17503_14_gram2501 : Tree 11 := .close 20 0x80949062405192312130605454a16571405132a0612075a893a851a850a8918487a384a1a081a251
private theorem box17503_14_gram2501_checked : box17503_14_gram2501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2500_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2501_run (by decide +kernel)

private def box17503_14_gram2502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2500_right.bind (run row17503Orientation.signs 8 0x8094906240519231213093a851a46054a94354a1508165714051612075a893a851a850a851a4918487a384a154a1a381))).map Grid.toRows)
private def box17503_14_gram2502_run0 : Option (Grid 11) := box17503_14_gram2502_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2502_run0_eq : (box17503_14_gram2500_right.bind (run row17503Orientation.signs 8 0x8094906240519231213093a851a46054a94354a1508165714051612075a893a851a850a851a4918487a384a154a1a381)) = box17503_14_gram2502_run0 := by decide +kernel

private def box17503_14_gram2502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2502_run0.bind (run row17503Orientation.signs 8 0x8094906240519231213093a851a46054a94354a1508165714051612075a893a8))).map Grid.toRows)
private def box17503_14_gram2502_run8 : Option (Grid 11) := box17503_14_gram2502_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2502_run8_eq : (box17503_14_gram2502_run0.bind (run row17503Orientation.signs 8 0x8094906240519231213093a851a46054a94354a1508165714051612075a893a8)) = box17503_14_gram2502_run8 := by decide +kernel

private def box17503_14_gram2502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2502_run8.bind (run row17503Orientation.signs 8 0x8094906240519231213093a851a46054))).map Grid.toRows)
private def box17503_14_gram2502_run16 : Option (Grid 11) := box17503_14_gram2502_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2502_run16_eq : (box17503_14_gram2502_run8.bind (run row17503Orientation.signs 8 0x8094906240519231213093a851a46054)) = box17503_14_gram2502_run16 := by decide +kernel

private theorem box17503_14_gram2502_run : box17503_14_gram2500_right.bind (run row17503Orientation.signs 24 0x8094906240519231213093a851a46054a94354a1508165714051612075a893a851a850a851a4918487a384a154a1a381) = box17503_14_gram2502_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094906240519231213093a851a46054a94354a1508165714051612075a893a851a850a851a4918487a384a154a1a381 box17503_14_gram2502_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094906240519231213093a851a46054a94354a1508165714051612075a893a8 box17503_14_gram2502_run8_eq (box17503_14_gram2502_run16_eq))

def box17503_14_gram2502 : Tree 11 := .close 24 0x8094906240519231213093a851a46054a94354a1508165714051612075a893a851a850a851a4918487a384a154a1a381
private theorem box17503_14_gram2502_checked : box17503_14_gram2502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2500_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2502_run (by decide +kernel)

def box17503_14_gram2500 : Tree 11 := .split 14 0x32544251213032544251a94153a89184918384a1a3814381a0818031 1 10 (157516641170946) box17503_14_gram2501 box17503_14_gram2502
private theorem box17503_14_gram2500_checked : box17503_14_gram2500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2499_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2500_run box17503_14_gram2500_left_eq box17503_14_gram2500_right_eq box17503_14_gram2501_checked box17503_14_gram2502_checked

private def box17503_14_gram2503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2499_right.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031))).map Grid.toRows)
private def box17503_14_gram2503_run0 : Option (Grid 11) := box17503_14_gram2503_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2503_run0_eq : (box17503_14_gram2499_right.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031)) = box17503_14_gram2503_run0 := by decide +kernel

private def box17503_14_gram2503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_run0.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251a941213075a853a851a850a891843254))).map Grid.toRows)
private def box17503_14_gram2503_run8 : Option (Grid 11) := box17503_14_gram2503_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2503_run8_eq : (box17503_14_gram2503_run0.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251a941213075a853a851a850a891843254)) = box17503_14_gram2503_run8 := by decide +kernel

private def box17503_14_gram2503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_run8.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251))).map Grid.toRows)
private def box17503_14_gram2503_run16 : Option (Grid 11) := box17503_14_gram2503_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2503_run16_eq : (box17503_14_gram2503_run8.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251)) = box17503_14_gram2503_run16 := by decide +kernel

private def box17503_14_gram2503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_run16.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a1))).map Grid.toRows)
private def box17503_14_gram2503_run24 : Option (Grid 11) := box17503_14_gram2503_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2503_run24_eq : (box17503_14_gram2503_run16.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a1)) = box17503_14_gram2503_run24 := by decide +kernel

private def box17503_14_gram2503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_run24.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a1))).map Grid.toRows)
private def box17503_14_gram2503_run32 : Option (Grid 11) := box17503_14_gram2503_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2503_run32_eq : (box17503_14_gram2503_run24.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a1)) = box17503_14_gram2503_run32 := by decide +kernel

private def box17503_14_gram2503_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_run32.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a4))).map Grid.toRows)
private def box17503_14_gram2503_run40 : Option (Grid 11) := box17503_14_gram2503_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2503_run40_eq : (box17503_14_gram2503_run32.bind (run row17503Orientation.signs 8 0x42969243923132402130429692313240429692853254425140519541645082a551a4)) = box17503_14_gram2503_run40 := by decide +kernel

private def box17503_14_gram2503_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_run40.bind (run row17503Orientation.signs 8 0x429692439231324021304296923132404296))).map Grid.toRows)
private def box17503_14_gram2503_run48 : Option (Grid 11) := box17503_14_gram2503_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2503_run48_eq : (box17503_14_gram2503_run40.bind (run row17503Orientation.signs 8 0x429692439231324021304296923132404296)) = box17503_14_gram2503_run48 := by decide +kernel

private def box17503_14_gram2503_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_run48.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_14_gram2503_run56 : Option (Grid 11) := box17503_14_gram2503_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2503_run56_eq : (box17503_14_gram2503_run48.bind (run row17503Orientation.signs 1 0x4296)) = box17503_14_gram2503_run56 := by decide +kernel

private theorem box17503_14_gram2503_run : box17503_14_gram2499_right.bind (run row17503Orientation.signs 57 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031) = box17503_14_gram2503_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031 box17503_14_gram2503_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251a941213075a853a851a850a891843254 box17503_14_gram2503_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251 box17503_14_gram2503_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a1 box17503_14_gram2503_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a1 box17503_14_gram2503_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x42969243923132402130429692313240429692853254425140519541645082a551a4 box17503_14_gram2503_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x429692439231324021304296923132404296 box17503_14_gram2503_run48_eq (box17503_14_gram2503_run56_eq)))))))

private def box17503_14_gram2503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2503_run56 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2503_left : Option (Grid 11) := box17503_14_gram2503_leftRows.map Grid.ofRows
private theorem box17503_14_gram2503_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2503_run56 0 0 1 10 (157516641170946) false = box17503_14_gram2503_left := by decide +kernel

private def box17503_14_gram2503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2503_run56 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2503_right : Option (Grid 11) := box17503_14_gram2503_rightRows.map Grid.ofRows
private theorem box17503_14_gram2503_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2503_run56 0 0 1 10 (157516641170946) true = box17503_14_gram2503_right := by decide +kernel

private def box17503_14_gram2504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_left.bind (run row17503Orientation.signs 8 0x8094906240516054924384a154a13240))).map Grid.toRows)
private def box17503_14_gram2504_run0 : Option (Grid 11) := box17503_14_gram2504_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2504_run0_eq : (box17503_14_gram2503_left.bind (run row17503Orientation.signs 8 0x8094906240516054924384a154a13240)) = box17503_14_gram2504_run0 := by decide +kernel

private theorem box17503_14_gram2504_run : box17503_14_gram2503_left.bind (run row17503Orientation.signs 8 0x8094906240516054924384a154a13240) = box17503_14_gram2504_run0 :=
  box17503_14_gram2504_run0_eq

def box17503_14_gram2504 : Tree 11 := .close 8 0x8094906240516054924384a154a13240
private theorem box17503_14_gram2504_checked : box17503_14_gram2504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2503_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2504_run (by decide +kernel)

private def box17503_14_gram2505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2503_right.bind (run row17503Orientation.signs 8 0x809490626051405151a4619491846054924384a154a13240))).map Grid.toRows)
private def box17503_14_gram2505_run0 : Option (Grid 11) := box17503_14_gram2505_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2505_run0_eq : (box17503_14_gram2503_right.bind (run row17503Orientation.signs 8 0x809490626051405151a4619491846054924384a154a13240)) = box17503_14_gram2505_run0 := by decide +kernel

private def box17503_14_gram2505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2505_run0.bind (run row17503Orientation.signs 4 0x8094906260514051))).map Grid.toRows)
private def box17503_14_gram2505_run8 : Option (Grid 11) := box17503_14_gram2505_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2505_run8_eq : (box17503_14_gram2505_run0.bind (run row17503Orientation.signs 4 0x8094906260514051)) = box17503_14_gram2505_run8 := by decide +kernel

private theorem box17503_14_gram2505_run : box17503_14_gram2503_right.bind (run row17503Orientation.signs 12 0x809490626051405151a4619491846054924384a154a13240) = box17503_14_gram2505_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490626051405151a4619491846054924384a154a13240 box17503_14_gram2505_run0_eq (box17503_14_gram2505_run8_eq)

def box17503_14_gram2505 : Tree 11 := .close 12 0x809490626051405151a4619491846054924384a154a13240
private theorem box17503_14_gram2505_checked : box17503_14_gram2505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2503_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2505_run (by decide +kernel)

def box17503_14_gram2503 : Tree 11 := .split 57 0x42969243923132402130429692313240429692853254425140519541645082a551a46571a2514051213061203254918354a150814251213093a851a43254a94354a14251213093a851a4325454a143814251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031 1 10 (157516641170946) box17503_14_gram2504 box17503_14_gram2505
private theorem box17503_14_gram2503_checked : box17503_14_gram2503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2499_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2503_run box17503_14_gram2503_left_eq box17503_14_gram2503_right_eq box17503_14_gram2504_checked box17503_14_gram2505_checked

def box17503_14_gram2499 : Tree 11 := .split 6 0x54a151a454a1938153a851a8 1 8 (164730420639040) box17503_14_gram2500 box17503_14_gram2503
private theorem box17503_14_gram2499_checked : box17503_14_gram2499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2483_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2499_run box17503_14_gram2499_left_eq box17503_14_gram2499_right_eq box17503_14_gram2500_checked box17503_14_gram2503_checked

def box17503_14_gram2483 : Tree 11 := .split 3 0x9041918484a1 8 10 (-15741129565987) box17503_14_gram2484 box17503_14_gram2499
theorem box17503_14_gram2483_checked : box17503_14_gram2483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2482_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2483_run box17503_14_gram2483_left_eq box17503_14_gram2483_right_eq box17503_14_gram2484_checked box17503_14_gram2499_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
