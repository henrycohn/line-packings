module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram746_run : box17503_2_gram720_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram720_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram720_right

private def box17503_2_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram720_right 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram746_left : Option (Grid 11) := box17503_2_gram746_leftRows.map Grid.ofRows
private theorem box17503_2_gram746_left_eq : splitChild? row17503Orientation.signs box17503_2_gram720_right 0 0 1 8 (170531361739392) false = box17503_2_gram746_left := by decide +kernel

private def box17503_2_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram720_right 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram746_right : Option (Grid 11) := box17503_2_gram746_rightRows.map Grid.ofRows
private theorem box17503_2_gram746_right_eq : splitChild? row17503Orientation.signs box17503_2_gram720_right 0 0 1 8 (170531361739392) true = box17503_2_gram746_right := by decide +kernel

private def box17503_2_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram746_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_2_gram747_run0 : Option (Grid 11) := box17503_2_gram747_run0Rows.map Grid.ofRows
private theorem box17503_2_gram747_run0_eq : (box17503_2_gram746_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_2_gram747_run0 := by decide +kernel

private theorem box17503_2_gram747_run : box17503_2_gram746_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_2_gram747_run0 :=
  box17503_2_gram747_run0_eq

private def box17503_2_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram747_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram747_left : Option (Grid 11) := box17503_2_gram747_leftRows.map Grid.ofRows
private theorem box17503_2_gram747_left_eq : splitChild? row17503Orientation.signs box17503_2_gram747_run0 0 0 1 10 (130949914761344) false = box17503_2_gram747_left := by decide +kernel

private def box17503_2_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram747_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram747_right : Option (Grid 11) := box17503_2_gram747_rightRows.map Grid.ofRows
private theorem box17503_2_gram747_right_eq : splitChild? row17503Orientation.signs box17503_2_gram747_run0 0 0 1 10 (130949914761344) true = box17503_2_gram747_right := by decide +kernel

private def box17503_2_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram747_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a2859183938182a0a285425182a054a1a25151a8a081a371))).map Grid.toRows)
private def box17503_2_gram748_run0 : Option (Grid 11) := box17503_2_gram748_run0Rows.map Grid.ofRows
private theorem box17503_2_gram748_run0_eq : (box17503_2_gram747_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a2859183938182a0a285425182a054a1a25151a8a081a371)) = box17503_2_gram748_run0 := by decide +kernel

private def box17503_2_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram748_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a2859183938182a0))).map Grid.toRows)
private def box17503_2_gram748_run8 : Option (Grid 11) := box17503_2_gram748_run8Rows.map Grid.ofRows
private theorem box17503_2_gram748_run8_eq : (box17503_2_gram748_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a2859183938182a0)) = box17503_2_gram748_run8 := by decide +kernel

private def box17503_2_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram748_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_2_gram748_run16 : Option (Grid 11) := box17503_2_gram748_run16Rows.map Grid.ofRows
private theorem box17503_2_gram748_run16_eq : (box17503_2_gram748_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_2_gram748_run16 := by decide +kernel

private theorem box17503_2_gram748_run : box17503_2_gram747_left.bind (run row17503Orientation.signs 17 0x82a0a28582a0a28582a0a2859183938182a0a285425182a054a1a25151a8a081a371) = box17503_2_gram748_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a0a28582a0a28582a0a2859183938182a0a285425182a054a1a25151a8a081a371 box17503_2_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a0a28582a0a28582a0a2859183938182a0 box17503_2_gram748_run8_eq (box17503_2_gram748_run16_eq))

private def box17503_2_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram748_run16 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram748_left : Option (Grid 11) := box17503_2_gram748_leftRows.map Grid.ofRows
private theorem box17503_2_gram748_left_eq : splitChild? row17503Orientation.signs box17503_2_gram748_run16 0 0 8 10 (-53481017520957) false = box17503_2_gram748_left := by decide +kernel

private def box17503_2_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram748_run16 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram748_right : Option (Grid 11) := box17503_2_gram748_rightRows.map Grid.ofRows
private theorem box17503_2_gram748_right_eq : splitChild? row17503Orientation.signs box17503_2_gram748_run16 0 0 8 10 (-53481017520957) true = box17503_2_gram748_right := by decide +kernel

private def box17503_2_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram748_left.bind (run row17503Orientation.signs 8 0x91839342324042989276928572a142a140a1978171a4954387a174a154a193814381745121a075a853a851a8a285918487a384a1a381))).map Grid.toRows)
private def box17503_2_gram749_run0 : Option (Grid 11) := box17503_2_gram749_run0Rows.map Grid.ofRows
private theorem box17503_2_gram749_run0_eq : (box17503_2_gram748_left.bind (run row17503Orientation.signs 8 0x91839342324042989276928572a142a140a1978171a4954387a174a154a193814381745121a075a853a851a8a285918487a384a1a381)) = box17503_2_gram749_run0 := by decide +kernel

private def box17503_2_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram749_run0.bind (run row17503Orientation.signs 8 0x91839342324042989276928572a142a140a1978171a4954387a174a154a193814381745121a0))).map Grid.toRows)
private def box17503_2_gram749_run8 : Option (Grid 11) := box17503_2_gram749_run8Rows.map Grid.ofRows
private theorem box17503_2_gram749_run8_eq : (box17503_2_gram749_run0.bind (run row17503Orientation.signs 8 0x91839342324042989276928572a142a140a1978171a4954387a174a154a193814381745121a0)) = box17503_2_gram749_run8 := by decide +kernel

private def box17503_2_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram749_run8.bind (run row17503Orientation.signs 8 0x91839342324042989276928572a142a140a1978171a4))).map Grid.toRows)
private def box17503_2_gram749_run16 : Option (Grid 11) := box17503_2_gram749_run16Rows.map Grid.ofRows
private theorem box17503_2_gram749_run16_eq : (box17503_2_gram749_run8.bind (run row17503Orientation.signs 8 0x91839342324042989276928572a142a140a1978171a4)) = box17503_2_gram749_run16 := by decide +kernel

private def box17503_2_gram749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram749_run16.bind (run row17503Orientation.signs 3 0x918393423240))).map Grid.toRows)
private def box17503_2_gram749_run24 : Option (Grid 11) := box17503_2_gram749_run24Rows.map Grid.ofRows
private theorem box17503_2_gram749_run24_eq : (box17503_2_gram749_run16.bind (run row17503Orientation.signs 3 0x918393423240)) = box17503_2_gram749_run24 := by decide +kernel

private theorem box17503_2_gram749_run : box17503_2_gram748_left.bind (run row17503Orientation.signs 27 0x91839342324042989276928572a142a140a1978171a4954387a174a154a193814381745121a075a853a851a8a285918487a384a1a381) = box17503_2_gram749_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x91839342324042989276928572a142a140a1978171a4954387a174a154a193814381745121a075a853a851a8a285918487a384a1a381 box17503_2_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x91839342324042989276928572a142a140a1978171a4954387a174a154a193814381745121a0 box17503_2_gram749_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x91839342324042989276928572a142a140a1978171a4 box17503_2_gram749_run16_eq (box17503_2_gram749_run24_eq)))

def box17503_2_gram749 : Tree 11 := .close 27 0x91839342324042989276928572a142a140a1978171a4954387a174a154a193814381745121a075a853a851a8a285918487a384a1a381
private theorem box17503_2_gram749_checked : box17503_2_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram748_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram749_run (by decide +kernel)

private def box17503_2_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram748_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a471a4a98274a192a172a17451a94182a021a075a8a285918487a384a1a381a08182a0))).map Grid.toRows)
private def box17503_2_gram750_run0 : Option (Grid 11) := box17503_2_gram750_run0Rows.map Grid.ofRows
private theorem box17503_2_gram750_run0_eq : (box17503_2_gram748_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a471a4a98274a192a172a17451a94182a021a075a8a285918487a384a1a381a08182a0)) = box17503_2_gram750_run0 := by decide +kernel

private def box17503_2_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram750_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a471a4a98274a192a172a17451a94182a021a0))).map Grid.toRows)
private def box17503_2_gram750_run8 : Option (Grid 11) := box17503_2_gram750_run8Rows.map Grid.ofRows
private theorem box17503_2_gram750_run8_eq : (box17503_2_gram750_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a471a4a98274a192a172a17451a94182a021a0)) = box17503_2_gram750_run8 := by decide +kernel

private def box17503_2_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram750_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a471a4))).map Grid.toRows)
private def box17503_2_gram750_run16 : Option (Grid 11) := box17503_2_gram750_run16Rows.map Grid.ofRows
private theorem box17503_2_gram750_run16_eq : (box17503_2_gram750_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a471a4)) = box17503_2_gram750_run16 := by decide +kernel

private theorem box17503_2_gram750_run : box17503_2_gram748_right.bind (run row17503Orientation.signs 24 0x21a7219772969276a28597a491a471a4a98274a192a172a17451a94182a021a075a8a285918487a384a1a381a08182a0) = box17503_2_gram750_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a28597a491a471a4a98274a192a172a17451a94182a021a075a8a285918487a384a1a381a08182a0 box17503_2_gram750_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a28597a491a471a4a98274a192a172a17451a94182a021a0 box17503_2_gram750_run8_eq (box17503_2_gram750_run16_eq))

def box17503_2_gram750 : Tree 11 := .close 24 0x21a7219772969276a28597a491a471a4a98274a192a172a17451a94182a021a075a8a285918487a384a1a381a08182a0
private theorem box17503_2_gram750_checked : box17503_2_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram748_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram750_run (by decide +kernel)

def box17503_2_gram748 : Tree 11 := .split 17 0x82a0a28582a0a28582a0a2859183938182a0a285425182a054a1a25151a8a081a371 8 10 (-53481017520957) box17503_2_gram749 box17503_2_gram750
private theorem box17503_2_gram748_checked : box17503_2_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram747_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram748_run box17503_2_gram748_left_eq box17503_2_gram748_right_eq box17503_2_gram749_checked box17503_2_gram750_checked

private def box17503_2_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram747_right.bind (run row17503Orientation.signs 7 0x90319183938191a4a081a371a041))).map Grid.toRows)
private def box17503_2_gram751_run0 : Option (Grid 11) := box17503_2_gram751_run0Rows.map Grid.ofRows
private theorem box17503_2_gram751_run0_eq : (box17503_2_gram747_right.bind (run row17503Orientation.signs 7 0x90319183938191a4a081a371a041)) = box17503_2_gram751_run0 := by decide +kernel

private theorem box17503_2_gram751_run : box17503_2_gram747_right.bind (run row17503Orientation.signs 7 0x90319183938191a4a081a371a041) = box17503_2_gram751_run0 :=
  box17503_2_gram751_run0_eq

private def box17503_2_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram751_run0 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram751_left : Option (Grid 11) := box17503_2_gram751_leftRows.map Grid.ofRows
private theorem box17503_2_gram751_left_eq : splitChild? row17503Orientation.signs box17503_2_gram751_run0 0 0 8 10 (-53481017520957) false = box17503_2_gram751_left := by decide +kernel

private def box17503_2_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram751_run0 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram751_right : Option (Grid 11) := box17503_2_gram751_rightRows.map Grid.ofRows
private theorem box17503_2_gram751_right_eq : splitChild? row17503Orientation.signs box17503_2_gram751_run0 0 0 8 10 (-53481017520957) true = box17503_2_gram751_right := by decide +kernel

private def box17503_2_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram751_left.bind (run row17503Orientation.signs 8 0x87a5a28582a053a8a28575a1a37182a0a28571a474a1745182a075a154a1a25175a851a887a384a1a381))).map Grid.toRows)
private def box17503_2_gram752_run0 : Option (Grid 11) := box17503_2_gram752_run0Rows.map Grid.ofRows
private theorem box17503_2_gram752_run0_eq : (box17503_2_gram751_left.bind (run row17503Orientation.signs 8 0x87a5a28582a053a8a28575a1a37182a0a28571a474a1745182a075a154a1a25175a851a887a384a1a381)) = box17503_2_gram752_run0 := by decide +kernel

private def box17503_2_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram752_run0.bind (run row17503Orientation.signs 8 0x87a5a28582a053a8a28575a1a37182a0a28571a474a1745182a0))).map Grid.toRows)
private def box17503_2_gram752_run8 : Option (Grid 11) := box17503_2_gram752_run8Rows.map Grid.ofRows
private theorem box17503_2_gram752_run8_eq : (box17503_2_gram752_run0.bind (run row17503Orientation.signs 8 0x87a5a28582a053a8a28575a1a37182a0a28571a474a1745182a0)) = box17503_2_gram752_run8 := by decide +kernel

private def box17503_2_gram752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram752_run8.bind (run row17503Orientation.signs 5 0x87a5a28582a053a8a285))).map Grid.toRows)
private def box17503_2_gram752_run16 : Option (Grid 11) := box17503_2_gram752_run16Rows.map Grid.ofRows
private theorem box17503_2_gram752_run16_eq : (box17503_2_gram752_run8.bind (run row17503Orientation.signs 5 0x87a5a28582a053a8a285)) = box17503_2_gram752_run16 := by decide +kernel

private theorem box17503_2_gram752_run : box17503_2_gram751_left.bind (run row17503Orientation.signs 21 0x87a5a28582a053a8a28575a1a37182a0a28571a474a1745182a075a154a1a25175a851a887a384a1a381) = box17503_2_gram752_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x87a5a28582a053a8a28575a1a37182a0a28571a474a1745182a075a154a1a25175a851a887a384a1a381 box17503_2_gram752_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x87a5a28582a053a8a28575a1a37182a0a28571a474a1745182a0 box17503_2_gram752_run8_eq (box17503_2_gram752_run16_eq))

private def box17503_2_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram752_run16 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram752_left : Option (Grid 11) := box17503_2_gram752_leftRows.map Grid.ofRows
private theorem box17503_2_gram752_left_eq : splitChild? row17503Orientation.signs box17503_2_gram752_run16 0 0 1 8 (158043378044919) false = box17503_2_gram752_left := by decide +kernel

private def box17503_2_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram752_run16 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram752_right : Option (Grid 11) := box17503_2_gram752_rightRows.map Grid.ofRows
private theorem box17503_2_gram752_right_eq : splitChild? row17503Orientation.signs box17503_2_gram752_run16 0 0 1 8 (158043378044919) true = box17503_2_gram752_right := by decide +kernel

private def box17503_2_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram752_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a075a851a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_2_gram753_run0 : Option (Grid 11) := box17503_2_gram753_run0Rows.map Grid.ofRows
private theorem box17503_2_gram753_run0_eq : (box17503_2_gram752_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a075a851a8918487a184a1a0818031)) = box17503_2_gram753_run0 := by decide +kernel

private def box17503_2_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram753_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a0))).map Grid.toRows)
private def box17503_2_gram753_run8 : Option (Grid 11) := box17503_2_gram753_run8Rows.map Grid.ofRows
private theorem box17503_2_gram753_run8_eq : (box17503_2_gram753_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a0)) = box17503_2_gram753_run8 := by decide +kernel

private def box17503_2_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram753_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_2_gram753_run16 : Option (Grid 11) := box17503_2_gram753_run16Rows.map Grid.ofRows
private theorem box17503_2_gram753_run16_eq : (box17503_2_gram753_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_2_gram753_run16 := by decide +kernel

private theorem box17503_2_gram753_run : box17503_2_gram752_left.bind (run row17503Orientation.signs 17 0x92769285954354a1978193814381725182a021a075a851a8918487a184a1a0818031) = box17503_2_gram753_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x92769285954354a1978193814381725182a021a075a851a8918487a184a1a0818031 box17503_2_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x92769285954354a1978193814381725182a0 box17503_2_gram753_run8_eq (box17503_2_gram753_run16_eq))

def box17503_2_gram753 : Tree 11 := .close 17 0x92769285954354a1978193814381725182a021a075a851a8918487a184a1a0818031
private theorem box17503_2_gram753_checked : box17503_2_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram752_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram753_run (by decide +kernel)

private def box17503_2_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram752_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976254a192a193817251a94182a021a051a87296a985928591849183954384a193814381a0818031))).map Grid.toRows)
private def box17503_2_gram754_run0 : Option (Grid 11) := box17503_2_gram754_run0Rows.map Grid.ofRows
private theorem box17503_2_gram754_run0_eq : (box17503_2_gram752_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976254a192a193817251a94182a021a051a87296a985928591849183954384a193814381a0818031)) = box17503_2_gram754_run0 := by decide +kernel

private def box17503_2_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram754_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976254a192a193817251a94182a021a051a87296a9859285))).map Grid.toRows)
private def box17503_2_gram754_run8 : Option (Grid 11) := box17503_2_gram754_run8Rows.map Grid.ofRows
private theorem box17503_2_gram754_run8_eq : (box17503_2_gram754_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976254a192a193817251a94182a021a051a87296a9859285)) = box17503_2_gram754_run8 := by decide +kernel

private def box17503_2_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram754_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976254a192a19381))).map Grid.toRows)
private def box17503_2_gram754_run16 : Option (Grid 11) := box17503_2_gram754_run16Rows.map Grid.ofRows
private theorem box17503_2_gram754_run16_eq : (box17503_2_gram754_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976254a192a19381)) = box17503_2_gram754_run16 := by decide +kernel

private def box17503_2_gram754_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram754_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_2_gram754_run24 : Option (Grid 11) := box17503_2_gram754_run24Rows.map Grid.ofRows
private theorem box17503_2_gram754_run24_eq : (box17503_2_gram754_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_2_gram754_run24 := by decide +kernel

private theorem box17503_2_gram754_run : box17503_2_gram752_right.bind (run row17503Orientation.signs 29 0x21a7219772969276a285928597a491a49543976254a192a193817251a94182a021a051a87296a985928591849183954384a193814381a0818031) = box17503_2_gram754_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a285928597a491a49543976254a192a193817251a94182a021a051a87296a985928591849183954384a193814381a0818031 box17503_2_gram754_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285928597a491a49543976254a192a193817251a94182a021a051a87296a9859285 box17503_2_gram754_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285928597a491a49543976254a192a19381 box17503_2_gram754_run16_eq (box17503_2_gram754_run24_eq)))

def box17503_2_gram754 : Tree 11 := .close 29 0x21a7219772969276a285928597a491a49543976254a192a193817251a94182a021a051a87296a985928591849183954384a193814381a0818031
private theorem box17503_2_gram754_checked : box17503_2_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram752_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram754_run (by decide +kernel)

def box17503_2_gram752 : Tree 11 := .split 21 0x87a5a28582a053a8a28575a1a37182a0a28571a474a1745182a075a154a1a25175a851a887a384a1a381 1 8 (158043378044919) box17503_2_gram753 box17503_2_gram754
private theorem box17503_2_gram752_checked : box17503_2_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram751_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram752_run box17503_2_gram752_left_eq box17503_2_gram752_right_eq box17503_2_gram753_checked box17503_2_gram754_checked

private def box17503_2_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram751_right.bind (run row17503Orientation.signs 8 0xa285725182a021a0a28582a0a285918387a182a087a575a154a19381a25175a853a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram755_run0 : Option (Grid 11) := box17503_2_gram755_run0Rows.map Grid.ofRows
private theorem box17503_2_gram755_run0_eq : (box17503_2_gram751_right.bind (run row17503Orientation.signs 8 0xa285725182a021a0a28582a0a285918387a182a087a575a154a19381a25175a853a851a8918487a384a1a381a081)) = box17503_2_gram755_run0 := by decide +kernel

private def box17503_2_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram755_run0.bind (run row17503Orientation.signs 8 0xa285725182a021a0a28582a0a285918387a182a087a575a154a19381a251))).map Grid.toRows)
private def box17503_2_gram755_run8 : Option (Grid 11) := box17503_2_gram755_run8Rows.map Grid.ofRows
private theorem box17503_2_gram755_run8_eq : (box17503_2_gram755_run0.bind (run row17503Orientation.signs 8 0xa285725182a021a0a28582a0a285918387a182a087a575a154a19381a251)) = box17503_2_gram755_run8 := by decide +kernel

private def box17503_2_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram755_run8.bind (run row17503Orientation.signs 7 0xa285725182a021a0a28582a0a285))).map Grid.toRows)
private def box17503_2_gram755_run16 : Option (Grid 11) := box17503_2_gram755_run16Rows.map Grid.ofRows
private theorem box17503_2_gram755_run16_eq : (box17503_2_gram755_run8.bind (run row17503Orientation.signs 7 0xa285725182a021a0a28582a0a285)) = box17503_2_gram755_run16 := by decide +kernel

private theorem box17503_2_gram755_run : box17503_2_gram751_right.bind (run row17503Orientation.signs 23 0xa285725182a021a0a28582a0a285918387a182a087a575a154a19381a25175a853a851a8918487a384a1a381a081) = box17503_2_gram755_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa285725182a021a0a28582a0a285918387a182a087a575a154a19381a25175a853a851a8918487a384a1a381a081 box17503_2_gram755_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa285725182a021a0a28582a0a285918387a182a087a575a154a19381a251 box17503_2_gram755_run8_eq (box17503_2_gram755_run16_eq))

private def box17503_2_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram755_run16 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram755_left : Option (Grid 11) := box17503_2_gram755_leftRows.map Grid.ofRows
private theorem box17503_2_gram755_left_eq : splitChild? row17503Orientation.signs box17503_2_gram755_run16 0 0 1 8 (158043378044919) false = box17503_2_gram755_left := by decide +kernel

private def box17503_2_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram755_run16 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram755_right : Option (Grid 11) := box17503_2_gram755_rightRows.map Grid.ofRows
private theorem box17503_2_gram755_right_eq : splitChild? row17503Orientation.signs box17503_2_gram755_run16 0 0 1 8 (158043378044919) true = box17503_2_gram755_right := by decide +kernel

private def box17503_2_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram755_left.bind (run row17503Orientation.signs 8 0x97627251972121a075a872a87296927692859184954387a184a1978193814381a0818031))).map Grid.toRows)
private def box17503_2_gram756_run0 : Option (Grid 11) := box17503_2_gram756_run0Rows.map Grid.ofRows
private theorem box17503_2_gram756_run0_eq : (box17503_2_gram755_left.bind (run row17503Orientation.signs 8 0x97627251972121a075a872a87296927692859184954387a184a1978193814381a0818031)) = box17503_2_gram756_run0 := by decide +kernel

private def box17503_2_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram756_run0.bind (run row17503Orientation.signs 8 0x97627251972121a075a872a87296927692859184))).map Grid.toRows)
private def box17503_2_gram756_run8 : Option (Grid 11) := box17503_2_gram756_run8Rows.map Grid.ofRows
private theorem box17503_2_gram756_run8_eq : (box17503_2_gram756_run0.bind (run row17503Orientation.signs 8 0x97627251972121a075a872a87296927692859184)) = box17503_2_gram756_run8 := by decide +kernel

private def box17503_2_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram756_run8.bind (run row17503Orientation.signs 2 0x97627251))).map Grid.toRows)
private def box17503_2_gram756_run16 : Option (Grid 11) := box17503_2_gram756_run16Rows.map Grid.ofRows
private theorem box17503_2_gram756_run16_eq : (box17503_2_gram756_run8.bind (run row17503Orientation.signs 2 0x97627251)) = box17503_2_gram756_run16 := by decide +kernel

private theorem box17503_2_gram756_run : box17503_2_gram755_left.bind (run row17503Orientation.signs 18 0x97627251972121a075a872a87296927692859184954387a184a1978193814381a0818031) = box17503_2_gram756_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x97627251972121a075a872a87296927692859184954387a184a1978193814381a0818031 box17503_2_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x97627251972121a075a872a87296927692859184 box17503_2_gram756_run8_eq (box17503_2_gram756_run16_eq))

def box17503_2_gram756 : Tree 11 := .close 18 0x97627251972121a075a872a87296927692859184954387a184a1978193814381a0818031
private theorem box17503_2_gram756_checked : box17503_2_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram755_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram756_run (by decide +kernel)

private def box17503_2_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram755_right.bind (run row17503Orientation.signs 8 0x8094905292a14081a94121a050a891849183954384a193814381a0818031))).map Grid.toRows)
private def box17503_2_gram757_run0 : Option (Grid 11) := box17503_2_gram757_run0Rows.map Grid.ofRows
private theorem box17503_2_gram757_run0_eq : (box17503_2_gram755_right.bind (run row17503Orientation.signs 8 0x8094905292a14081a94121a050a891849183954384a193814381a0818031)) = box17503_2_gram757_run0 := by decide +kernel

private def box17503_2_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram757_run0.bind (run row17503Orientation.signs 7 0x8094905292a14081a94121a050a8))).map Grid.toRows)
private def box17503_2_gram757_run8 : Option (Grid 11) := box17503_2_gram757_run8Rows.map Grid.ofRows
private theorem box17503_2_gram757_run8_eq : (box17503_2_gram757_run0.bind (run row17503Orientation.signs 7 0x8094905292a14081a94121a050a8)) = box17503_2_gram757_run8 := by decide +kernel

private theorem box17503_2_gram757_run : box17503_2_gram755_right.bind (run row17503Orientation.signs 15 0x8094905292a14081a94121a050a891849183954384a193814381a0818031) = box17503_2_gram757_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a14081a94121a050a891849183954384a193814381a0818031 box17503_2_gram757_run0_eq (box17503_2_gram757_run8_eq)

def box17503_2_gram757 : Tree 11 := .close 15 0x8094905292a14081a94121a050a891849183954384a193814381a0818031
private theorem box17503_2_gram757_checked : box17503_2_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram755_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram757_run (by decide +kernel)

def box17503_2_gram755 : Tree 11 := .split 23 0xa285725182a021a0a28582a0a285918387a182a087a575a154a19381a25175a853a851a8918487a384a1a381a081 1 8 (158043378044919) box17503_2_gram756 box17503_2_gram757
private theorem box17503_2_gram755_checked : box17503_2_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram751_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram755_run box17503_2_gram755_left_eq box17503_2_gram755_right_eq box17503_2_gram756_checked box17503_2_gram757_checked

def box17503_2_gram751 : Tree 11 := .split 7 0x90319183938191a4a081a371a041 8 10 (-53481017520957) box17503_2_gram752 box17503_2_gram755
private theorem box17503_2_gram751_checked : box17503_2_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram747_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram751_run box17503_2_gram751_left_eq box17503_2_gram751_right_eq box17503_2_gram752_checked box17503_2_gram755_checked

def box17503_2_gram747 : Tree 11 := .split 3 0xa083a3818031 1 10 (130949914761344) box17503_2_gram748 box17503_2_gram751
private theorem box17503_2_gram747_checked : box17503_2_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram746_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram747_run box17503_2_gram747_left_eq box17503_2_gram747_right_eq box17503_2_gram748_checked box17503_2_gram751_checked

private def box17503_2_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram746_right.bind (run row17503Orientation.signs 8 0x91839381918393819183938191839381918384318031))).map Grid.toRows)
private def box17503_2_gram758_run0 : Option (Grid 11) := box17503_2_gram758_run0Rows.map Grid.ofRows
private theorem box17503_2_gram758_run0_eq : (box17503_2_gram746_right.bind (run row17503Orientation.signs 8 0x91839381918393819183938191839381918384318031)) = box17503_2_gram758_run0 := by decide +kernel

private def box17503_2_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram758_run0.bind (run row17503Orientation.signs 3 0x918393819183))).map Grid.toRows)
private def box17503_2_gram758_run8 : Option (Grid 11) := box17503_2_gram758_run8Rows.map Grid.ofRows
private theorem box17503_2_gram758_run8_eq : (box17503_2_gram758_run0.bind (run row17503Orientation.signs 3 0x918393819183)) = box17503_2_gram758_run8 := by decide +kernel

private theorem box17503_2_gram758_run : box17503_2_gram746_right.bind (run row17503Orientation.signs 11 0x91839381918393819183938191839381918384318031) = box17503_2_gram758_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91839381918393819183938191839381918384318031 box17503_2_gram758_run0_eq (box17503_2_gram758_run8_eq)

private def box17503_2_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram758_run8 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram758_left : Option (Grid 11) := box17503_2_gram758_leftRows.map Grid.ofRows
private theorem box17503_2_gram758_left_eq : splitChild? row17503Orientation.signs box17503_2_gram758_run8 0 0 1 10 (130949914761344) false = box17503_2_gram758_left := by decide +kernel

private def box17503_2_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram758_run8 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram758_right : Option (Grid 11) := box17503_2_gram758_rightRows.map Grid.ofRows
private theorem box17503_2_gram758_right_eq : splitChild? row17503Orientation.signs box17503_2_gram758_run8 0 0 1 10 (130949914761344) true = box17503_2_gram758_right := by decide +kernel

private def box17503_2_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram758_left.bind (run row17503Orientation.signs 3 0x54a151a8a941))).map Grid.toRows)
private def box17503_2_gram759_run0 : Option (Grid 11) := box17503_2_gram759_run0Rows.map Grid.ofRows
private theorem box17503_2_gram759_run0_eq : (box17503_2_gram758_left.bind (run row17503Orientation.signs 3 0x54a151a8a941)) = box17503_2_gram759_run0 := by decide +kernel

private theorem box17503_2_gram759_run : box17503_2_gram758_left.bind (run row17503Orientation.signs 3 0x54a151a8a941) = box17503_2_gram759_run0 :=
  box17503_2_gram759_run0_eq

private def box17503_2_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram759_run0 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram759_left : Option (Grid 11) := box17503_2_gram759_leftRows.map Grid.ofRows
private theorem box17503_2_gram759_left_eq : splitChild? row17503Orientation.signs box17503_2_gram759_run0 0 0 8 10 (-53481017520957) false = box17503_2_gram759_left := by decide +kernel

private def box17503_2_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram759_run0 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram759_right : Option (Grid 11) := box17503_2_gram759_rightRows.map Grid.ofRows
private theorem box17503_2_gram759_right_eq : splitChild? row17503Orientation.signs box17503_2_gram759_run0 0 0 8 10 (-53481017520957) true = box17503_2_gram759_right := by decide +kernel

private def box17503_2_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram759_left.bind (run row17503Orientation.signs 8 0x53a887a575a174a1a37171a474a154a17451a25151a884a1))).map Grid.toRows)
private def box17503_2_gram760_run0 : Option (Grid 11) := box17503_2_gram760_run0Rows.map Grid.ofRows
private theorem box17503_2_gram760_run0_eq : (box17503_2_gram759_left.bind (run row17503Orientation.signs 8 0x53a887a575a174a1a37171a474a154a17451a25151a884a1)) = box17503_2_gram760_run0 := by decide +kernel

private def box17503_2_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram760_run0.bind (run row17503Orientation.signs 4 0x53a887a575a174a1))).map Grid.toRows)
private def box17503_2_gram760_run8 : Option (Grid 11) := box17503_2_gram760_run8Rows.map Grid.ofRows
private theorem box17503_2_gram760_run8_eq : (box17503_2_gram760_run0.bind (run row17503Orientation.signs 4 0x53a887a575a174a1)) = box17503_2_gram760_run8 := by decide +kernel

private theorem box17503_2_gram760_run : box17503_2_gram759_left.bind (run row17503Orientation.signs 12 0x53a887a575a174a1a37171a474a154a17451a25151a884a1) = box17503_2_gram760_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x53a887a575a174a1a37171a474a154a17451a25151a884a1 box17503_2_gram760_run0_eq (box17503_2_gram760_run8_eq)

private def box17503_2_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram760_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram760_left : Option (Grid 11) := box17503_2_gram760_leftRows.map Grid.ofRows
private theorem box17503_2_gram760_left_eq : splitChild? row17503Orientation.signs box17503_2_gram760_run8 0 0 1 8 (183019345433864) false = box17503_2_gram760_left := by decide +kernel

private def box17503_2_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram760_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram760_right : Option (Grid 11) := box17503_2_gram760_rightRows.map Grid.ofRows
private theorem box17503_2_gram760_right_eq : splitChild? row17503Orientation.signs box17503_2_gram760_run8 0 0 1 8 (183019345433864) true = box17503_2_gram760_right := by decide +kernel

private def box17503_2_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram760_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1438172514251873182a0215075a893a853a851a850a8a985954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram761_run0 : Option (Grid 11) := box17503_2_gram761_run0Rows.map Grid.ofRows
private theorem box17503_2_gram761_run0_eq : (box17503_2_gram760_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1438172514251873182a0215075a893a853a851a850a8a985954387a184a1a38193814381a0818031)) = box17503_2_gram761_run0 := by decide +kernel

private def box17503_2_gram761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram761_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1438172514251873182a0215075a893a853a851a850a8a985))).map Grid.toRows)
private def box17503_2_gram761_run8 : Option (Grid 11) := box17503_2_gram761_run8Rows.map Grid.ofRows
private theorem box17503_2_gram761_run8_eq : (box17503_2_gram761_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a1438172514251873182a0215075a893a853a851a850a8a985)) = box17503_2_gram761_run8 := by decide +kernel

private def box17503_2_gram761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram761_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a14381725142518731))).map Grid.toRows)
private def box17503_2_gram761_run16 : Option (Grid 11) := box17503_2_gram761_run16Rows.map Grid.ofRows
private theorem box17503_2_gram761_run16_eq : (box17503_2_gram761_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954354a14381725142518731)) = box17503_2_gram761_run16 := by decide +kernel

private def box17503_2_gram761_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram761_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285))).map Grid.toRows)
private def box17503_2_gram761_run24 : Option (Grid 11) := box17503_2_gram761_run24Rows.map Grid.ofRows
private theorem box17503_2_gram761_run24_eq : (box17503_2_gram761_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285)) = box17503_2_gram761_run24 := by decide +kernel

private theorem box17503_2_gram761_run : box17503_2_gram760_left.bind (run row17503Orientation.signs 30 0x429882a742a772969276a285928597a4954354a1438172514251873182a0215075a893a853a851a850a8a985954387a184a1a38193814381a0818031) = box17503_2_gram761_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a742a772969276a285928597a4954354a1438172514251873182a0215075a893a853a851a850a8a985954387a184a1a38193814381a0818031 box17503_2_gram761_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a742a772969276a285928597a4954354a1438172514251873182a0215075a893a853a851a850a8a985 box17503_2_gram761_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a772969276a285928597a4954354a14381725142518731 box17503_2_gram761_run16_eq (box17503_2_gram761_run24_eq)))

def box17503_2_gram761 : Tree 11 := .close 30 0x429882a742a772969276a285928597a4954354a1438172514251873182a0215075a893a853a851a850a8a985954387a184a1a38193814381a0818031
private theorem box17503_2_gram761_checked : box17503_2_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram760_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram761_run (by decide +kernel)

private def box17503_2_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram760_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a943954343817251a94182a0215051a850a8a9859183954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_2_gram762_run0 : Option (Grid 11) := box17503_2_gram762_run0Rows.map Grid.ofRows
private theorem box17503_2_gram762_run0_eq : (box17503_2_gram760_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a943954343817251a94182a0215051a850a8a9859183954384a1a38193814381a08140818031)) = box17503_2_gram762_run0 := by decide +kernel

private def box17503_2_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram762_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a943954343817251a94182a0215051a850a8a9859183))).map Grid.toRows)
private def box17503_2_gram762_run8 : Option (Grid 11) := box17503_2_gram762_run8Rows.map Grid.ofRows
private theorem box17503_2_gram762_run8_eq : (box17503_2_gram762_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a943954343817251a94182a0215051a850a8a9859183)) = box17503_2_gram762_run8 := by decide +kernel

private def box17503_2_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram762_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a94395434381))).map Grid.toRows)
private def box17503_2_gram762_run16 : Option (Grid 11) := box17503_2_gram762_run16Rows.map Grid.ofRows
private theorem box17503_2_gram762_run16_eq : (box17503_2_gram762_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a94395434381)) = box17503_2_gram762_run16 := by decide +kernel

private def box17503_2_gram762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram762_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a941903121a095a893a8))).map Grid.toRows)
private def box17503_2_gram762_run24 : Option (Grid 11) := box17503_2_gram762_run24Rows.map Grid.ofRows
private theorem box17503_2_gram762_run24_eq : (box17503_2_gram762_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a941903121a095a893a8)) = box17503_2_gram762_run24 := by decide +kernel

private def box17503_2_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram762_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_2_gram762_run32 : Option (Grid 11) := box17503_2_gram762_run32Rows.map Grid.ofRows
private theorem box17503_2_gram762_run32_eq : (box17503_2_gram762_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_2_gram762_run32 := by decide +kernel

private theorem box17503_2_gram762_run : box17503_2_gram760_right.bind (run row17503Orientation.signs 33 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a943954343817251a94182a0215051a850a8a9859183954384a1a38193814381a08140818031) = box17503_2_gram762_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a943954343817251a94182a0215051a850a8a9859183954384a1a38193814381a08140818031 box17503_2_gram762_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a943954343817251a94182a0215051a850a8a9859183 box17503_2_gram762_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a94395434381 box17503_2_gram762_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905292a1a941903121a095a893a8 box17503_2_gram762_run24_eq (box17503_2_gram762_run32_eq))))

def box17503_2_gram762 : Tree 11 := .close 33 0x80944093905292a1a941903121a095a893a891a89276a28597a491a4a943954343817251a94182a0215051a850a8a9859183954384a1a38193814381a08140818031
private theorem box17503_2_gram762_checked : box17503_2_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram760_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram762_run (by decide +kernel)

def box17503_2_gram760 : Tree 11 := .split 12 0x53a887a575a174a1a37171a474a154a17451a25151a884a1 1 8 (183019345433864) box17503_2_gram761 box17503_2_gram762
private theorem box17503_2_gram760_checked : box17503_2_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram759_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram760_run box17503_2_gram760_left_eq box17503_2_gram760_right_eq box17503_2_gram761_checked box17503_2_gram762_checked

private def box17503_2_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram759_right.bind (run row17503Orientation.signs 6 0x87a575a174a17451a25151a8))).map Grid.toRows)
private def box17503_2_gram763_run0 : Option (Grid 11) := box17503_2_gram763_run0Rows.map Grid.ofRows
private theorem box17503_2_gram763_run0_eq : (box17503_2_gram759_right.bind (run row17503Orientation.signs 6 0x87a575a174a17451a25151a8)) = box17503_2_gram763_run0 := by decide +kernel

private theorem box17503_2_gram763_run : box17503_2_gram759_right.bind (run row17503Orientation.signs 6 0x87a575a174a17451a25151a8) = box17503_2_gram763_run0 :=
  box17503_2_gram763_run0_eq

private def box17503_2_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram763_run0 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram763_left : Option (Grid 11) := box17503_2_gram763_leftRows.map Grid.ofRows
private theorem box17503_2_gram763_left_eq : splitChild? row17503Orientation.signs box17503_2_gram763_run0 0 0 1 8 (183019345433864) false = box17503_2_gram763_left := by decide +kernel

private def box17503_2_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram763_run0 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram763_right : Option (Grid 11) := box17503_2_gram763_rightRows.map Grid.ofRows
private theorem box17503_2_gram763_right_eq : splitChild? row17503Orientation.signs box17503_2_gram763_run0 0 0 1 8 (183019345433864) true = box17503_2_gram763_right := by decide +kernel

private def box17503_2_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram763_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_2_gram764_run0 : Option (Grid 11) := box17503_2_gram764_run0Rows.map Grid.ofRows
private theorem box17503_2_gram764_run0_eq : (box17503_2_gram763_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_2_gram764_run0 := by decide +kernel

private def box17503_2_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram764_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a8))).map Grid.toRows)
private def box17503_2_gram764_run8 : Option (Grid 11) := box17503_2_gram764_run8Rows.map Grid.ofRows
private theorem box17503_2_gram764_run8_eq : (box17503_2_gram764_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a8)) = box17503_2_gram764_run8 := by decide +kernel

private def box17503_2_gram764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram764_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a19781438172514251))).map Grid.toRows)
private def box17503_2_gram764_run16 : Option (Grid 11) := box17503_2_gram764_run16Rows.map Grid.ofRows
private theorem box17503_2_gram764_run16_eq : (box17503_2_gram764_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a19781438172514251)) = box17503_2_gram764_run16 := by decide +kernel

private def box17503_2_gram764_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram764_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285))).map Grid.toRows)
private def box17503_2_gram764_run24 : Option (Grid 11) := box17503_2_gram764_run24Rows.map Grid.ofRows
private theorem box17503_2_gram764_run24_eq : (box17503_2_gram764_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285)) = box17503_2_gram764_run24 := by decide +kernel

private theorem box17503_2_gram764_run : box17503_2_gram763_left.bind (run row17503Orientation.signs 30 0x429882a742a772969276a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031) = box17503_2_gram764_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a742a772969276a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031 box17503_2_gram764_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a742a772969276a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a8 box17503_2_gram764_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a772969276a2859285954397a154a19781438172514251 box17503_2_gram764_run16_eq (box17503_2_gram764_run24_eq)))

def box17503_2_gram764 : Tree 11 := .close 30 0x429882a742a772969276a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_2_gram764_checked : box17503_2_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram763_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram764_run (by decide +kernel)

private def box17503_2_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram763_right.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a095a8a985a285954354a1a94182a093a853a851a89183a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram765_run0 : Option (Grid 11) := box17503_2_gram765_run0Rows.map Grid.ofRows
private theorem box17503_2_gram765_run0_eq : (box17503_2_gram763_right.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a095a8a985a285954354a1a94182a093a853a851a89183a38193814381a0818031)) = box17503_2_gram765_run0 := by decide +kernel

private def box17503_2_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram765_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a095a8a985a285954354a1a94182a093a8))).map Grid.toRows)
private def box17503_2_gram765_run8 : Option (Grid 11) := box17503_2_gram765_run8Rows.map Grid.ofRows
private theorem box17503_2_gram765_run8_eq : (box17503_2_gram765_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a095a8a985a285954354a1a94182a093a8)) = box17503_2_gram765_run8 := by decide +kernel

private def box17503_2_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram765_run8.bind (run row17503Orientation.signs 6 0x9276928597a4725182a021a0))).map Grid.toRows)
private def box17503_2_gram765_run16 : Option (Grid 11) := box17503_2_gram765_run16Rows.map Grid.ofRows
private theorem box17503_2_gram765_run16_eq : (box17503_2_gram765_run8.bind (run row17503Orientation.signs 6 0x9276928597a4725182a021a0)) = box17503_2_gram765_run16 := by decide +kernel

private theorem box17503_2_gram765_run : box17503_2_gram763_right.bind (run row17503Orientation.signs 22 0x9276928597a4725182a021a095a8a985a285954354a1a94182a093a853a851a89183a38193814381a0818031) = box17503_2_gram765_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276928597a4725182a021a095a8a985a285954354a1a94182a093a853a851a89183a38193814381a0818031 box17503_2_gram765_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276928597a4725182a021a095a8a985a285954354a1a94182a093a8 box17503_2_gram765_run8_eq (box17503_2_gram765_run16_eq))

def box17503_2_gram765 : Tree 11 := .close 22 0x9276928597a4725182a021a095a8a985a285954354a1a94182a093a853a851a89183a38193814381a0818031
private theorem box17503_2_gram765_checked : box17503_2_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram763_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram765_run (by decide +kernel)

def box17503_2_gram763 : Tree 11 := .split 6 0x87a575a174a17451a25151a8 1 8 (183019345433864) box17503_2_gram764 box17503_2_gram765
private theorem box17503_2_gram763_checked : box17503_2_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram759_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram763_run box17503_2_gram763_left_eq box17503_2_gram763_right_eq box17503_2_gram764_checked box17503_2_gram765_checked

def box17503_2_gram759 : Tree 11 := .split 3 0x54a151a8a941 8 10 (-53481017520957) box17503_2_gram760 box17503_2_gram763
private theorem box17503_2_gram759_checked : box17503_2_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram758_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram759_run box17503_2_gram759_left_eq box17503_2_gram759_right_eq box17503_2_gram760_checked box17503_2_gram763_checked

private def box17503_2_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram758_right.bind (run row17503Orientation.signs 7 0x918393a89381a94191a451a4a371))).map Grid.toRows)
private def box17503_2_gram766_run0 : Option (Grid 11) := box17503_2_gram766_run0Rows.map Grid.ofRows
private theorem box17503_2_gram766_run0_eq : (box17503_2_gram758_right.bind (run row17503Orientation.signs 7 0x918393a89381a94191a451a4a371)) = box17503_2_gram766_run0 := by decide +kernel

private theorem box17503_2_gram766_run : box17503_2_gram758_right.bind (run row17503Orientation.signs 7 0x918393a89381a94191a451a4a371) = box17503_2_gram766_run0 :=
  box17503_2_gram766_run0_eq

private def box17503_2_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram766_run0 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram766_left : Option (Grid 11) := box17503_2_gram766_leftRows.map Grid.ofRows
private theorem box17503_2_gram766_left_eq : splitChild? row17503Orientation.signs box17503_2_gram766_run0 0 0 8 10 (-53481017520957) false = box17503_2_gram766_left := by decide +kernel

private def box17503_2_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram766_run0 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram766_right : Option (Grid 11) := box17503_2_gram766_rightRows.map Grid.ofRows
private theorem box17503_2_gram766_right_eq : splitChild? row17503Orientation.signs box17503_2_gram766_run0 0 0 8 10 (-53481017520957) true = box17503_2_gram766_right := by decide +kernel

private def box17503_2_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram766_left.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a94193a891a8a985954354a14381a251a941503193a853a891a851a884a1a081a941))).map Grid.toRows)
private def box17503_2_gram767_run0 : Option (Grid 11) := box17503_2_gram767_run0Rows.map Grid.ofRows
private theorem box17503_2_gram767_run0_eq : (box17503_2_gram766_left.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a94193a891a8a985954354a14381a251a941503193a853a891a851a884a1a081a941)) = box17503_2_gram767_run0 := by decide +kernel

private def box17503_2_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram767_run0.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a94193a891a8a985954354a14381a251a941))).map Grid.toRows)
private def box17503_2_gram767_run8 : Option (Grid 11) := box17503_2_gram767_run8Rows.map Grid.ofRows
private theorem box17503_2_gram767_run8_eq : (box17503_2_gram767_run0.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a94193a891a8a985954354a14381a251a941)) = box17503_2_gram767_run8 := by decide +kernel

private def box17503_2_gram767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram767_run8.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a941))).map Grid.toRows)
private def box17503_2_gram767_run16 : Option (Grid 11) := box17503_2_gram767_run16Rows.map Grid.ofRows
private theorem box17503_2_gram767_run16_eq : (box17503_2_gram767_run8.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a941)) = box17503_2_gram767_run16 := by decide +kernel

private def box17503_2_gram767_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram767_run16.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a4))).map Grid.toRows)
private def box17503_2_gram767_run24 : Option (Grid 11) := box17503_2_gram767_run24Rows.map Grid.ofRows
private theorem box17503_2_gram767_run24_eq : (box17503_2_gram767_run16.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a4)) = box17503_2_gram767_run24 := by decide +kernel

private def box17503_2_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram767_run24.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a8))).map Grid.toRows)
private def box17503_2_gram767_run32 : Option (Grid 11) := box17503_2_gram767_run32Rows.map Grid.ofRows
private theorem box17503_2_gram767_run32_eq : (box17503_2_gram767_run24.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a8)) = box17503_2_gram767_run32 := by decide +kernel

private def box17503_2_gram767_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram767_run32.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391))).map Grid.toRows)
private def box17503_2_gram767_run40 : Option (Grid 11) := box17503_2_gram767_run40Rows.map Grid.ofRows
private theorem box17503_2_gram767_run40_eq : (box17503_2_gram767_run32.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391)) = box17503_2_gram767_run40 := by decide +kernel

private def box17503_2_gram767_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram767_run40.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a8))).map Grid.toRows)
private def box17503_2_gram767_run48 : Option (Grid 11) := box17503_2_gram767_run48Rows.map Grid.ofRows
private theorem box17503_2_gram767_run48_eq : (box17503_2_gram767_run40.bind (run row17503Orientation.signs 8 0x931093a89052a3919271a941903195a850a8)) = box17503_2_gram767_run48 := by decide +kernel

private def box17503_2_gram767_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram767_run48.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_2_gram767_run56 : Option (Grid 11) := box17503_2_gram767_run56Rows.map Grid.ofRows
private theorem box17503_2_gram767_run56_eq : (box17503_2_gram767_run48.bind (run row17503Orientation.signs 1 0x9310)) = box17503_2_gram767_run56 := by decide +kernel

private theorem box17503_2_gram767_run : box17503_2_gram766_left.bind (run row17503Orientation.signs 57 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a94193a891a8a985954354a14381a251a941503193a853a891a851a884a1a081a941) = box17503_2_gram767_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a94193a891a8a985954354a14381a251a941503193a853a891a851a884a1a081a941 box17503_2_gram767_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a94193a891a8a985954354a14381a251a941 box17503_2_gram767_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a941 box17503_2_gram767_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a4 box17503_2_gram767_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a8 box17503_2_gram767_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391 box17503_2_gram767_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x931093a89052a3919271a941903195a850a8 box17503_2_gram767_run48_eq (box17503_2_gram767_run56_eq)))))))

def box17503_2_gram767 : Tree 11 := .close 57 0x931093a89052a3919271a941903195a850a85098729691a4a083905297a192a1a391a941903195a891a8a98591a4a94195a891a8a98591a49543a94193a8a98591a49543a94193a891a8a98591a49543a94193a891a8a985954354a14381a251a941503193a853a891a851a884a1a081a941
private theorem box17503_2_gram767_checked : box17503_2_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram766_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram767_run (by decide +kernel)

private def box17503_2_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram766_right.bind (run row17503Orientation.signs 8 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a89183a37193a871a474a17451a941918354a14381a25193a851a884a1a381a941))).map Grid.toRows)
private def box17503_2_gram768_run0 : Option (Grid 11) := box17503_2_gram768_run0Rows.map Grid.ofRows
private theorem box17503_2_gram768_run0_eq : (box17503_2_gram766_right.bind (run row17503Orientation.signs 8 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a89183a37193a871a474a17451a941918354a14381a25193a851a884a1a381a941)) = box17503_2_gram768_run0 := by decide +kernel

private def box17503_2_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram768_run0.bind (run row17503Orientation.signs 8 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a89183a37193a871a474a17451a9419183))).map Grid.toRows)
private def box17503_2_gram768_run8 : Option (Grid 11) := box17503_2_gram768_run8Rows.map Grid.ofRows
private theorem box17503_2_gram768_run8_eq : (box17503_2_gram768_run0.bind (run row17503Orientation.signs 8 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a89183a37193a871a474a17451a9419183)) = box17503_2_gram768_run8 := by decide +kernel

private def box17503_2_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram768_run8.bind (run row17503Orientation.signs 8 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a8))).map Grid.toRows)
private def box17503_2_gram768_run16 : Option (Grid 11) := box17503_2_gram768_run16Rows.map Grid.ofRows
private theorem box17503_2_gram768_run16_eq : (box17503_2_gram768_run8.bind (run row17503Orientation.signs 8 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a8)) = box17503_2_gram768_run16 := by decide +kernel

private def box17503_2_gram768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram768_run16.bind (run row17503Orientation.signs 7 0x93a891a4a941a9859183954393a8))).map Grid.toRows)
private def box17503_2_gram768_run24 : Option (Grid 11) := box17503_2_gram768_run24Rows.map Grid.ofRows
private theorem box17503_2_gram768_run24_eq : (box17503_2_gram768_run16.bind (run row17503Orientation.signs 7 0x93a891a4a941a9859183954393a8)) = box17503_2_gram768_run24 := by decide +kernel

private theorem box17503_2_gram768_run : box17503_2_gram766_right.bind (run row17503Orientation.signs 31 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a89183a37193a871a474a17451a941918354a14381a25193a851a884a1a381a941) = box17503_2_gram768_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a89183a37193a871a474a17451a941918354a14381a25193a851a884a1a381a941 box17503_2_gram768_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a89183a37193a871a474a17451a9419183 box17503_2_gram768_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a8 box17503_2_gram768_run16_eq (box17503_2_gram768_run24_eq)))

private def box17503_2_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram768_run24 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram768_left : Option (Grid 11) := box17503_2_gram768_leftRows.map Grid.ofRows
private theorem box17503_2_gram768_left_eq : splitChild? row17503Orientation.signs box17503_2_gram768_run24 0 0 1 8 (183019345433864) false = box17503_2_gram768_left := by decide +kernel

private def box17503_2_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram768_run24 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram768_right : Option (Grid 11) := box17503_2_gram768_rightRows.map Grid.ofRows
private theorem box17503_2_gram768_right_eq : splitChild? row17503Orientation.signs box17503_2_gram768_run24 0 0 1 8 (183019345433864) true = box17503_2_gram768_right := by decide +kernel

private def box17503_2_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram768_left.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a875a893a851a850a8a98587a39183954397a184a140a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_2_gram769_run0 : Option (Grid 11) := box17503_2_gram769_run0Rows.map Grid.ofRows
private theorem box17503_2_gram769_run0_eq : (box17503_2_gram768_left.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a875a893a851a850a8a98587a39183954397a184a140a1a3814381a081a9418031)) = box17503_2_gram769_run0 := by decide +kernel

private def box17503_2_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram769_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a875a893a851a850a8a98587a391839543))).map Grid.toRows)
private def box17503_2_gram769_run8 : Option (Grid 11) := box17503_2_gram769_run8Rows.map Grid.ofRows
private theorem box17503_2_gram769_run8_eq : (box17503_2_gram769_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a875a893a851a850a8a98587a391839543)) = box17503_2_gram769_run8 := by decide +kernel

private def box17503_2_gram769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram769_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a8))).map Grid.toRows)
private def box17503_2_gram769_run16 : Option (Grid 11) := box17503_2_gram769_run16Rows.map Grid.ofRows
private theorem box17503_2_gram769_run16_eq : (box17503_2_gram769_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a8)) = box17503_2_gram769_run16 := by decide +kernel

private def box17503_2_gram769_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram769_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381))).map Grid.toRows)
private def box17503_2_gram769_run24 : Option (Grid 11) := box17503_2_gram769_run24Rows.map Grid.ofRows
private theorem box17503_2_gram769_run24_eq : (box17503_2_gram769_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381)) = box17503_2_gram769_run24 := by decide +kernel

private def box17503_2_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram769_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a840987296))).map Grid.toRows)
private def box17503_2_gram769_run32 : Option (Grid 11) := box17503_2_gram769_run32Rows.map Grid.ofRows
private theorem box17503_2_gram769_run32_eq : (box17503_2_gram769_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a271a941a041a980913095a840987296)) = box17503_2_gram769_run32 := by decide +kernel

private def box17503_2_gram769_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram769_run32.bind (run row17503Orientation.signs 3 0x905292a190a1))).map Grid.toRows)
private def box17503_2_gram769_run40 : Option (Grid 11) := box17503_2_gram769_run40Rows.map Grid.ofRows
private theorem box17503_2_gram769_run40_eq : (box17503_2_gram769_run32.bind (run row17503Orientation.signs 3 0x905292a190a1)) = box17503_2_gram769_run40 := by decide +kernel

private theorem box17503_2_gram769_run : box17503_2_gram768_left.bind (run row17503Orientation.signs 43 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a875a893a851a850a8a98587a39183954397a184a140a1a3814381a081a9418031) = box17503_2_gram769_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a875a893a851a850a8a98587a39183954397a184a140a1a3814381a081a9418031 box17503_2_gram769_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a875a893a851a850a8a98587a391839543 box17503_2_gram769_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a8 box17503_2_gram769_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381 box17503_2_gram769_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190a1a271a941a041a980913095a840987296 box17503_2_gram769_run32_eq (box17503_2_gram769_run40_eq)))))

def box17503_2_gram769 : Tree 11 := .close 43 0x905292a190a1a271a941a041a980913095a8409872969276a285928591a49043905292a14381a2517251a941903182a0215097a895a875a893a851a850a8a98587a39183954397a184a140a1a3814381a081a9418031
private theorem box17503_2_gram769_checked : box17503_2_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram768_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram769_run (by decide +kernel)

private def box17503_2_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram768_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94150a8a98591839543504340a14381a0818031))).map Grid.toRows)
private def box17503_2_gram770_run0 : Option (Grid 11) := box17503_2_gram770_run0Rows.map Grid.ofRows
private theorem box17503_2_gram770_run0_eq : (box17503_2_gram768_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94150a8a98591839543504340a14381a0818031)) = box17503_2_gram770_run0 := by decide +kernel

private def box17503_2_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram770_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94150a8))).map Grid.toRows)
private def box17503_2_gram770_run8 : Option (Grid 11) := box17503_2_gram770_run8Rows.map Grid.ofRows
private theorem box17503_2_gram770_run8_eq : (box17503_2_gram770_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94150a8)) = box17503_2_gram770_run8 := by decide +kernel

private def box17503_2_gram770_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram770_run8.bind (run row17503Orientation.signs 3 0x931093a89052))).map Grid.toRows)
private def box17503_2_gram770_run16 : Option (Grid 11) := box17503_2_gram770_run16Rows.map Grid.ofRows
private theorem box17503_2_gram770_run16_eq : (box17503_2_gram770_run8.bind (run row17503Orientation.signs 3 0x931093a89052)) = box17503_2_gram770_run16 := by decide +kernel

private theorem box17503_2_gram770_run : box17503_2_gram768_right.bind (run row17503Orientation.signs 19 0x931093a8905292a1a391a941903195a891a4a94150a8a98591839543504340a14381a0818031) = box17503_2_gram770_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x931093a8905292a1a391a941903195a891a4a94150a8a98591839543504340a14381a0818031 box17503_2_gram770_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a8905292a1a391a941903195a891a4a94150a8 box17503_2_gram770_run8_eq (box17503_2_gram770_run16_eq))

def box17503_2_gram770 : Tree 11 := .close 19 0x931093a8905292a1a391a941903195a891a4a94150a8a98591839543504340a14381a0818031
private theorem box17503_2_gram770_checked : box17503_2_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram768_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram770_run (by decide +kernel)

def box17503_2_gram768 : Tree 11 := .split 31 0x93a891a4a941a9859183954393a8a94191a49183a985954393a8a94153a89183a37193a871a474a17451a941918354a14381a25193a851a884a1a381a941 1 8 (183019345433864) box17503_2_gram769 box17503_2_gram770
private theorem box17503_2_gram768_checked : box17503_2_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram766_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram768_run box17503_2_gram768_left_eq box17503_2_gram768_right_eq box17503_2_gram769_checked box17503_2_gram770_checked

def box17503_2_gram766 : Tree 11 := .split 7 0x918393a89381a94191a451a4a371 8 10 (-53481017520957) box17503_2_gram767 box17503_2_gram768
private theorem box17503_2_gram766_checked : box17503_2_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram758_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram766_run box17503_2_gram766_left_eq box17503_2_gram766_right_eq box17503_2_gram767_checked box17503_2_gram768_checked

def box17503_2_gram758 : Tree 11 := .split 11 0x91839381918393819183938191839381918384318031 1 10 (130949914761344) box17503_2_gram759 box17503_2_gram766
private theorem box17503_2_gram758_checked : box17503_2_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram746_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram758_run box17503_2_gram758_left_eq box17503_2_gram758_right_eq box17503_2_gram759_checked box17503_2_gram766_checked

def box17503_2_gram746 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram747 box17503_2_gram758
theorem box17503_2_gram746_checked : box17503_2_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram720_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram746_run box17503_2_gram746_left_eq box17503_2_gram746_right_eq box17503_2_gram747_checked box17503_2_gram758_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
