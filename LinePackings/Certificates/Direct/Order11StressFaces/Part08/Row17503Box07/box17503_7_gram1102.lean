module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1084_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_7_gram1102_run0 : Option (Grid 11) := box17503_7_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1102_run0_eq : (box17503_7_gram1084_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_7_gram1102_run0 := by decide +kernel

private theorem box17503_7_gram1102_run : box17503_7_gram1084_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_7_gram1102_run0 :=
  box17503_7_gram1102_run0_eq

private def box17503_7_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1102_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1102_left : Option (Grid 11) := box17503_7_gram1102_leftRows.map Grid.ofRows
private theorem box17503_7_gram1102_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1102_run0 0 0 1 8 (173097215861337) false = box17503_7_gram1102_left := by decide +kernel

private def box17503_7_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1102_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1102_right : Option (Grid 11) := box17503_7_gram1102_rightRows.map Grid.ofRows
private theorem box17503_7_gram1102_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1102_run0 0 0 1 8 (173097215861337) true = box17503_7_gram1102_right := by decide +kernel

private def box17503_7_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1102_left.bind (run row17503Orientation.signs 7 0x438184a040a1a081a083a3818031))).map Grid.toRows)
private def box17503_7_gram1103_run0 : Option (Grid 11) := box17503_7_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1103_run0_eq : (box17503_7_gram1102_left.bind (run row17503Orientation.signs 7 0x438184a040a1a081a083a3818031)) = box17503_7_gram1103_run0 := by decide +kernel

private theorem box17503_7_gram1103_run : box17503_7_gram1102_left.bind (run row17503Orientation.signs 7 0x438184a040a1a081a083a3818031) = box17503_7_gram1103_run0 :=
  box17503_7_gram1103_run0_eq

private def box17503_7_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1103_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram1103_left : Option (Grid 11) := box17503_7_gram1103_leftRows.map Grid.ofRows
private theorem box17503_7_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1103_run0 0 0 1 10 (134299832650932) false = box17503_7_gram1103_left := by decide +kernel

private def box17503_7_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1103_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram1103_right : Option (Grid 11) := box17503_7_gram1103_rightRows.map Grid.ofRows
private theorem box17503_7_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1103_run0 0 0 1 10 (134299832650932) true = box17503_7_gram1103_right := by decide +kernel

private def box17503_7_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1103_left.bind (run row17503Orientation.signs 8 0x9183938191839381918484a1a081a371))).map Grid.toRows)
private def box17503_7_gram1104_run0 : Option (Grid 11) := box17503_7_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1104_run0_eq : (box17503_7_gram1103_left.bind (run row17503Orientation.signs 8 0x9183938191839381918484a1a081a371)) = box17503_7_gram1104_run0 := by decide +kernel

private theorem box17503_7_gram1104_run : box17503_7_gram1103_left.bind (run row17503Orientation.signs 8 0x9183938191839381918484a1a081a371) = box17503_7_gram1104_run0 :=
  box17503_7_gram1104_run0_eq

private def box17503_7_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1104_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1104_left : Option (Grid 11) := box17503_7_gram1104_leftRows.map Grid.ofRows
private theorem box17503_7_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1104_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1104_left := by decide +kernel

private def box17503_7_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1104_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1104_right : Option (Grid 11) := box17503_7_gram1104_rightRows.map Grid.ofRows
private theorem box17503_7_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1104_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1104_right := by decide +kernel

private def box17503_7_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1104_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28542a040a182a075a8a08787a187a575a154a1a25175a853a851a887a3a381))).map Grid.toRows)
private def box17503_7_gram1105_run0 : Option (Grid 11) := box17503_7_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1105_run0_eq : (box17503_7_gram1104_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28542a040a182a075a8a08787a187a575a154a1a25175a853a851a887a3a381)) = box17503_7_gram1105_run0 := by decide +kernel

private def box17503_7_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1105_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28542a040a182a075a8a08787a187a5))).map Grid.toRows)
private def box17503_7_gram1105_run8 : Option (Grid 11) := box17503_7_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1105_run8_eq : (box17503_7_gram1105_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28542a040a182a075a8a08787a187a5)) = box17503_7_gram1105_run8 := by decide +kernel

private def box17503_7_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1105_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1105_run16 : Option (Grid 11) := box17503_7_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1105_run16_eq : (box17503_7_gram1105_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_7_gram1105_run16 := by decide +kernel

private def box17503_7_gram1105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1105_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1105_run24 : Option (Grid 11) := box17503_7_gram1105_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1105_run24_eq : (box17503_7_gram1105_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_7_gram1105_run24 := by decide +kernel

private theorem box17503_7_gram1105_run : box17503_7_gram1104_left.bind (run row17503Orientation.signs 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28542a040a182a075a8a08787a187a575a154a1a25175a853a851a887a3a381) = box17503_7_gram1105_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28542a040a182a075a8a08787a187a575a154a1a25175a853a851a887a3a381 box17503_7_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28542a040a182a075a8a08787a187a5 box17503_7_gram1105_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_7_gram1105_run16_eq (box17503_7_gram1105_run24_eq)))

private def box17503_7_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1105_run24 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1105_left : Option (Grid 11) := box17503_7_gram1105_leftRows.map Grid.ofRows
private theorem box17503_7_gram1105_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1105_run24 0 0 1 8 (160817496562848) false = box17503_7_gram1105_left := by decide +kernel

private def box17503_7_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1105_run24 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1105_right : Option (Grid 11) := box17503_7_gram1105_rightRows.map Grid.ofRows
private theorem box17503_7_gram1105_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1105_run24 0 0 1 8 (160817496562848) true = box17503_7_gram1105_right := by decide +kernel

private def box17503_7_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1105_left.bind (run row17503Orientation.signs 8 0x943242a193814381923184a021a0a24032404298a0879276a28592857285918491837083954387a184a142a140a1978193814381a081803182a021a0))).map Grid.toRows)
private def box17503_7_gram1106_run0 : Option (Grid 11) := box17503_7_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1106_run0_eq : (box17503_7_gram1105_left.bind (run row17503Orientation.signs 8 0x943242a193814381923184a021a0a24032404298a0879276a28592857285918491837083954387a184a142a140a1978193814381a081803182a021a0)) = box17503_7_gram1106_run0 := by decide +kernel

private def box17503_7_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1106_run0.bind (run row17503Orientation.signs 8 0x943242a193814381923184a021a0a24032404298a0879276a28592857285918491837083954387a184a142a1))).map Grid.toRows)
private def box17503_7_gram1106_run8 : Option (Grid 11) := box17503_7_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1106_run8_eq : (box17503_7_gram1106_run0.bind (run row17503Orientation.signs 8 0x943242a193814381923184a021a0a24032404298a0879276a28592857285918491837083954387a184a142a1)) = box17503_7_gram1106_run8 := by decide +kernel

private def box17503_7_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1106_run8.bind (run row17503Orientation.signs 8 0x943242a193814381923184a021a0a24032404298a0879276a2859285))).map Grid.toRows)
private def box17503_7_gram1106_run16 : Option (Grid 11) := box17503_7_gram1106_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1106_run16_eq : (box17503_7_gram1106_run8.bind (run row17503Orientation.signs 8 0x943242a193814381923184a021a0a24032404298a0879276a2859285)) = box17503_7_gram1106_run16 := by decide +kernel

private def box17503_7_gram1106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1106_run16.bind (run row17503Orientation.signs 6 0x943242a193814381923184a0))).map Grid.toRows)
private def box17503_7_gram1106_run24 : Option (Grid 11) := box17503_7_gram1106_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1106_run24_eq : (box17503_7_gram1106_run16.bind (run row17503Orientation.signs 6 0x943242a193814381923184a0)) = box17503_7_gram1106_run24 := by decide +kernel

private theorem box17503_7_gram1106_run : box17503_7_gram1105_left.bind (run row17503Orientation.signs 30 0x943242a193814381923184a021a0a24032404298a0879276a28592857285918491837083954387a184a142a140a1978193814381a081803182a021a0) = box17503_7_gram1106_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x943242a193814381923184a021a0a24032404298a0879276a28592857285918491837083954387a184a142a140a1978193814381a081803182a021a0 box17503_7_gram1106_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x943242a193814381923184a021a0a24032404298a0879276a28592857285918491837083954387a184a142a1 box17503_7_gram1106_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a193814381923184a021a0a24032404298a0879276a2859285 box17503_7_gram1106_run16_eq (box17503_7_gram1106_run24_eq)))

def box17503_7_gram1106 : Tree 11 := .close 30 0x943242a193814381923184a021a0a24032404298a0879276a28592857285918491837083954387a184a142a140a1978193814381a081803182a021a0
private theorem box17503_7_gram1106_checked : box17503_7_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1105_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1106_run (by decide +kernel)

private def box17503_7_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1105_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_7_gram1107_run0 : Option (Grid 11) := box17503_7_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1107_run0_eq : (box17503_7_gram1105_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031)) = box17503_7_gram1107_run0 := by decide +kernel

private def box17503_7_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1107_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a19781938143817251a94182a0))).map Grid.toRows)
private def box17503_7_gram1107_run8 : Option (Grid 11) := box17503_7_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1107_run8_eq : (box17503_7_gram1107_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a19781938143817251a94182a0)) = box17503_7_gram1107_run8 := by decide +kernel

private def box17503_7_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1107_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928595439762))).map Grid.toRows)
private def box17503_7_gram1107_run16 : Option (Grid 11) := box17503_7_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1107_run16_eq : (box17503_7_gram1107_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928595439762)) = box17503_7_gram1107_run16 := by decide +kernel

private theorem box17503_7_gram1107_run : box17503_7_gram1105_right.bind (run row17503Orientation.signs 24 0x21a7219772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031) = box17503_7_gram1107_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031 box17503_7_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a28592859543976254a192a19781938143817251a94182a0 box17503_7_gram1107_run8_eq (box17503_7_gram1107_run16_eq))

def box17503_7_gram1107 : Tree 11 := .close 24 0x21a7219772969276a28592859543976254a192a19781938143817251a94182a021a051a89184918384a19381a0818031
private theorem box17503_7_gram1107_checked : box17503_7_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1105_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1107_run (by decide +kernel)

def box17503_7_gram1105 : Tree 11 := .split 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28542a040a182a075a8a08787a187a575a154a1a25175a853a851a887a3a381 1 8 (160817496562848) box17503_7_gram1106 box17503_7_gram1107
private theorem box17503_7_gram1105_checked : box17503_7_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1104_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1105_run box17503_7_gram1105_left_eq box17503_7_gram1105_right_eq box17503_7_gram1106_checked box17503_7_gram1107_checked

private def box17503_7_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1104_right.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a182a0a28582a075a871a8a08787a19381a25151a84398918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram1108_run0 : Option (Grid 11) := box17503_7_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1108_run0_eq : (box17503_7_gram1104_right.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a182a0a28582a075a871a8a08787a19381a25151a84398918487a384a1a381a081)) = box17503_7_gram1108_run0 := by decide +kernel

private def box17503_7_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1108_run0.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a182a0a28582a075a871a8a08787a19381))).map Grid.toRows)
private def box17503_7_gram1108_run8 : Option (Grid 11) := box17503_7_gram1108_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1108_run8_eq : (box17503_7_gram1108_run0.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a182a0a28582a075a871a8a08787a19381)) = box17503_7_gram1108_run8 := by decide +kernel

private def box17503_7_gram1108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1108_run8.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a1))).map Grid.toRows)
private def box17503_7_gram1108_run16 : Option (Grid 11) := box17503_7_gram1108_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1108_run16_eq : (box17503_7_gram1108_run8.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a1)) = box17503_7_gram1108_run16 := by decide +kernel

private def box17503_7_gram1108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1108_run16.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a285728592a1))).map Grid.toRows)
private def box17503_7_gram1108_run24 : Option (Grid 11) := box17503_7_gram1108_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1108_run24_eq : (box17503_7_gram1108_run16.bind (run row17503Orientation.signs 8 0x81434392934242a1923121a0324042989276a285728592a1)) = box17503_7_gram1108_run24 := by decide +kernel

private def box17503_7_gram1108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1108_run24.bind (run row17503Orientation.signs 4 0x81434392934242a1))).map Grid.toRows)
private def box17503_7_gram1108_run32 : Option (Grid 11) := box17503_7_gram1108_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1108_run32_eq : (box17503_7_gram1108_run24.bind (run row17503Orientation.signs 4 0x81434392934242a1)) = box17503_7_gram1108_run32 := by decide +kernel

private theorem box17503_7_gram1108_run : box17503_7_gram1104_right.bind (run row17503Orientation.signs 36 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a182a0a28582a075a871a8a08787a19381a25151a84398918487a384a1a381a081) = box17503_7_gram1108_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a182a0a28582a075a871a8a08787a19381a25151a84398918487a384a1a381a081 box17503_7_gram1108_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a182a0a28582a075a871a8a08787a19381 box17503_7_gram1108_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a1 box17503_7_gram1108_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x81434392934242a1923121a0324042989276a285728592a1 box17503_7_gram1108_run24_eq (box17503_7_gram1108_run32_eq))))

def box17503_7_gram1108 : Tree 11 := .close 36 0x81434392934242a1923121a0324042989276a285728592a19781a94182a042a021a0a285918340a182a0a28582a075a871a8a08787a19381a25151a84398918487a384a1a381a081
private theorem box17503_7_gram1108_checked : box17503_7_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1104_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1108_run (by decide +kernel)

def box17503_7_gram1104 : Tree 11 := .split 8 0x9183938191839381918484a1a081a371 8 10 (-32928917759124) box17503_7_gram1105 box17503_7_gram1108
private theorem box17503_7_gram1104_checked : box17503_7_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1103_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1104_run box17503_7_gram1104_left_eq box17503_7_gram1104_right_eq box17503_7_gram1105_checked box17503_7_gram1108_checked

private def box17503_7_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1103_right.bind (run row17503Orientation.signs 2 0x9041a041))).map Grid.toRows)
private def box17503_7_gram1109_run0 : Option (Grid 11) := box17503_7_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1109_run0_eq : (box17503_7_gram1103_right.bind (run row17503Orientation.signs 2 0x9041a041)) = box17503_7_gram1109_run0 := by decide +kernel

private theorem box17503_7_gram1109_run : box17503_7_gram1103_right.bind (run row17503Orientation.signs 2 0x9041a041) = box17503_7_gram1109_run0 :=
  box17503_7_gram1109_run0_eq

private def box17503_7_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1109_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1109_left : Option (Grid 11) := box17503_7_gram1109_leftRows.map Grid.ofRows
private theorem box17503_7_gram1109_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1109_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1109_left := by decide +kernel

private def box17503_7_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1109_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1109_right : Option (Grid 11) := box17503_7_gram1109_rightRows.map Grid.ofRows
private theorem box17503_7_gram1109_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1109_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1109_right := by decide +kernel

private def box17503_7_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1109_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_7_gram1110_run0 : Option (Grid 11) := box17503_7_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1110_run0_eq : (box17503_7_gram1109_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_7_gram1110_run0 := by decide +kernel

private def box17503_7_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1110_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_7_gram1110_run8 : Option (Grid 11) := box17503_7_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1110_run8_eq : (box17503_7_gram1110_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_7_gram1110_run8 := by decide +kernel

private theorem box17503_7_gram1110_run : box17503_7_gram1109_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_7_gram1110_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a25151a8 box17503_7_gram1110_run0_eq (box17503_7_gram1110_run8_eq)

private def box17503_7_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1110_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1110_left : Option (Grid 11) := box17503_7_gram1110_leftRows.map Grid.ofRows
private theorem box17503_7_gram1110_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1110_run8 0 0 1 8 (160817496562848) false = box17503_7_gram1110_left := by decide +kernel

private def box17503_7_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1110_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1110_right : Option (Grid 11) := box17503_7_gram1110_rightRows.map Grid.ofRows
private theorem box17503_7_gram1110_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1110_run8 0 0 1 8 (160817496562848) true = box17503_7_gram1110_right := by decide +kernel

private def box17503_7_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1110_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1111_run0 : Option (Grid 11) := box17503_7_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1111_run0_eq : (box17503_7_gram1110_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_7_gram1111_run0 := by decide +kernel

private def box17503_7_gram1111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1111_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_7_gram1111_run8 : Option (Grid 11) := box17503_7_gram1111_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1111_run8_eq : (box17503_7_gram1111_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_7_gram1111_run8 := by decide +kernel

private def box17503_7_gram1111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1111_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram1111_run16 : Option (Grid 11) := box17503_7_gram1111_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1111_run16_eq : (box17503_7_gram1111_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram1111_run16 := by decide +kernel

private theorem box17503_7_gram1111_run : box17503_7_gram1110_left.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_7_gram1111_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_7_gram1111_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_7_gram1111_run8_eq (box17503_7_gram1111_run16_eq))

def box17503_7_gram1111 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_7_gram1111_checked : box17503_7_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1110_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1111_run (by decide +kernel)

private def box17503_7_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1110_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_7_gram1112_run0 : Option (Grid 11) := box17503_7_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1112_run0_eq : (box17503_7_gram1110_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0)) = box17503_7_gram1112_run0 := by decide +kernel

private def box17503_7_gram1112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1112_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8a285))).map Grid.toRows)
private def box17503_7_gram1112_run8 : Option (Grid 11) := box17503_7_gram1112_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1112_run8_eq : (box17503_7_gram1112_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8a285)) = box17503_7_gram1112_run8 := by decide +kernel

private def box17503_7_gram1112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1112_run8.bind (run row17503Orientation.signs 5 0x809490529285954354a1))).map Grid.toRows)
private def box17503_7_gram1112_run16 : Option (Grid 11) := box17503_7_gram1112_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1112_run16_eq : (box17503_7_gram1112_run8.bind (run row17503Orientation.signs 5 0x809490529285954354a1)) = box17503_7_gram1112_run16 := by decide +kernel

private theorem box17503_7_gram1112_run : box17503_7_gram1110_right.bind (run row17503Orientation.signs 21 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0) = box17503_7_gram1112_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0 box17503_7_gram1112_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490529285954354a193814381408182a053a851a850a8a285 box17503_7_gram1112_run8_eq (box17503_7_gram1112_run16_eq))

def box17503_7_gram1112 : Tree 11 := .close 21 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0
private theorem box17503_7_gram1112_checked : box17503_7_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1110_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1112_run (by decide +kernel)

def box17503_7_gram1110 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (160817496562848) box17503_7_gram1111 box17503_7_gram1112
private theorem box17503_7_gram1110_checked : box17503_7_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1109_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1110_run box17503_7_gram1110_left_eq box17503_7_gram1110_right_eq box17503_7_gram1111_checked box17503_7_gram1112_checked

private def box17503_7_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1109_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a25151a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram1113_run0 : Option (Grid 11) := box17503_7_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1113_run0_eq : (box17503_7_gram1109_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a25151a8918484a1a081)) = box17503_7_gram1113_run0 := by decide +kernel

private def box17503_7_gram1113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1113_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_7_gram1113_run8 : Option (Grid 11) := box17503_7_gram1113_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1113_run8_eq : (box17503_7_gram1113_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285)) = box17503_7_gram1113_run8 := by decide +kernel

private def box17503_7_gram1113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1113_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_7_gram1113_run16 : Option (Grid 11) := box17503_7_gram1113_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1113_run16_eq : (box17503_7_gram1113_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_7_gram1113_run16 := by decide +kernel

private def box17503_7_gram1113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1113_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_7_gram1113_run24 : Option (Grid 11) := box17503_7_gram1113_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1113_run24_eq : (box17503_7_gram1113_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_7_gram1113_run24 := by decide +kernel

private theorem box17503_7_gram1113_run : box17503_7_gram1109_right.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a25151a8918484a1a081) = box17503_7_gram1113_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a25151a8918484a1a081 box17503_7_gram1113_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a285 box17503_7_gram1113_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_7_gram1113_run16_eq (box17503_7_gram1113_run24_eq)))

private def box17503_7_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1113_run24 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1113_left : Option (Grid 11) := box17503_7_gram1113_leftRows.map Grid.ofRows
private theorem box17503_7_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1113_run24 0 0 1 8 (160817496562848) false = box17503_7_gram1113_left := by decide +kernel

private def box17503_7_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1113_run24 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1113_right : Option (Grid 11) := box17503_7_gram1113_rightRows.map Grid.ofRows
private theorem box17503_7_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1113_run24 0 0 1 8 (160817496562848) true = box17503_7_gram1113_right := by decide +kernel

private def box17503_7_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1113_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1114_run0 : Option (Grid 11) := box17503_7_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1114_run0_eq : (box17503_7_gram1113_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031)) = box17503_7_gram1114_run0 := by decide +kernel

private def box17503_7_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1114_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081))).map Grid.toRows)
private def box17503_7_gram1114_run8 : Option (Grid 11) := box17503_7_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1114_run8_eq : (box17503_7_gram1114_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1938143814081)) = box17503_7_gram1114_run8 := by decide +kernel

private theorem box17503_7_gram1114_run : box17503_7_gram1113_left.bind (run row17503Orientation.signs 16 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031) = box17503_7_gram1114_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031 box17503_7_gram1114_run0_eq (box17503_7_gram1114_run8_eq)

def box17503_7_gram1114 : Tree 11 := .close 16 0x809490529285954354a193814381408182a053a851a850a884a1a381a0818031
private theorem box17503_7_gram1114_checked : box17503_7_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1113_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1114_run (by decide +kernel)

private def box17503_7_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1113_right.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285954354a1938143814081a94182a053a851a850a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_7_gram1115_run0 : Option (Grid 11) := box17503_7_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1115_run0_eq : (box17503_7_gram1113_right.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285954354a1938143814081a94182a053a851a850a8a2859184918384a1a3819381a081803182a0)) = box17503_7_gram1115_run0 := by decide +kernel

private def box17503_7_gram1115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1115_run0.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285954354a1938143814081a94182a053a851a850a8a285))).map Grid.toRows)
private def box17503_7_gram1115_run8 : Option (Grid 11) := box17503_7_gram1115_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1115_run8_eq : (box17503_7_gram1115_run0.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285954354a1938143814081a94182a053a851a850a8a285)) = box17503_7_gram1115_run8 := by decide +kernel

private def box17503_7_gram1115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1115_run8.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285954354a19381))).map Grid.toRows)
private def box17503_7_gram1115_run16 : Option (Grid 11) := box17503_7_gram1115_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1115_run16_eq : (box17503_7_gram1115_run8.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285954354a19381)) = box17503_7_gram1115_run16 := by decide +kernel

private def box17503_7_gram1115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1115_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_7_gram1115_run24 : Option (Grid 11) := box17503_7_gram1115_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1115_run24_eq : (box17503_7_gram1115_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_7_gram1115_run24 := by decide +kernel

private theorem box17503_7_gram1115_run : box17503_7_gram1113_right.bind (run row17503Orientation.signs 25 0x40988094905292a8a2859285954354a1938143814081a94182a053a851a850a8a2859184918384a1a3819381a081803182a0) = box17503_7_gram1115_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x40988094905292a8a2859285954354a1938143814081a94182a053a851a850a8a2859184918384a1a3819381a081803182a0 box17503_7_gram1115_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x40988094905292a8a2859285954354a1938143814081a94182a053a851a850a8a285 box17503_7_gram1115_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x40988094905292a8a2859285954354a19381 box17503_7_gram1115_run16_eq (box17503_7_gram1115_run24_eq)))

def box17503_7_gram1115 : Tree 11 := .close 25 0x40988094905292a8a2859285954354a1938143814081a94182a053a851a850a8a2859184918384a1a3819381a081803182a0
private theorem box17503_7_gram1115_checked : box17503_7_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1113_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1115_run (by decide +kernel)

def box17503_7_gram1113 : Tree 11 := .split 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a25151a8918484a1a081 1 8 (160817496562848) box17503_7_gram1114 box17503_7_gram1115
private theorem box17503_7_gram1113_checked : box17503_7_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1109_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1113_run box17503_7_gram1113_left_eq box17503_7_gram1113_right_eq box17503_7_gram1114_checked box17503_7_gram1115_checked

def box17503_7_gram1109 : Tree 11 := .split 2 0x9041a041 8 10 (-32928917759124) box17503_7_gram1110 box17503_7_gram1113
private theorem box17503_7_gram1109_checked : box17503_7_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1103_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1109_run box17503_7_gram1109_left_eq box17503_7_gram1109_right_eq box17503_7_gram1110_checked box17503_7_gram1113_checked

def box17503_7_gram1103 : Tree 11 := .split 7 0x438184a040a1a081a083a3818031 1 10 (134299832650932) box17503_7_gram1104 box17503_7_gram1109
private theorem box17503_7_gram1103_checked : box17503_7_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1102_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1103_run box17503_7_gram1103_left_eq box17503_7_gram1103_right_eq box17503_7_gram1104_checked box17503_7_gram1109_checked

private def box17503_7_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1102_right.bind (run row17503Orientation.signs 4 0x9183938191838431))).map Grid.toRows)
private def box17503_7_gram1116_run0 : Option (Grid 11) := box17503_7_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1116_run0_eq : (box17503_7_gram1102_right.bind (run row17503Orientation.signs 4 0x9183938191838431)) = box17503_7_gram1116_run0 := by decide +kernel

private theorem box17503_7_gram1116_run : box17503_7_gram1102_right.bind (run row17503Orientation.signs 4 0x9183938191838431) = box17503_7_gram1116_run0 :=
  box17503_7_gram1116_run0_eq

private def box17503_7_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1116_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram1116_left : Option (Grid 11) := box17503_7_gram1116_leftRows.map Grid.ofRows
private theorem box17503_7_gram1116_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1116_run0 0 0 1 10 (134299832650932) false = box17503_7_gram1116_left := by decide +kernel

private def box17503_7_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1116_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram1116_right : Option (Grid 11) := box17503_7_gram1116_rightRows.map Grid.ofRows
private theorem box17503_7_gram1116_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1116_run0 0 0 1 10 (134299832650932) true = box17503_7_gram1116_right := by decide +kernel

private def box17503_7_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1116_left.bind (run row17503Orientation.signs 4 0x91839381a9419031))).map Grid.toRows)
private def box17503_7_gram1117_run0 : Option (Grid 11) := box17503_7_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1117_run0_eq : (box17503_7_gram1116_left.bind (run row17503Orientation.signs 4 0x91839381a9419031)) = box17503_7_gram1117_run0 := by decide +kernel

private theorem box17503_7_gram1117_run : box17503_7_gram1116_left.bind (run row17503Orientation.signs 4 0x91839381a9419031) = box17503_7_gram1117_run0 :=
  box17503_7_gram1117_run0_eq

private def box17503_7_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1117_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1117_left : Option (Grid 11) := box17503_7_gram1117_leftRows.map Grid.ofRows
private theorem box17503_7_gram1117_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1117_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1117_left := by decide +kernel

private def box17503_7_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1117_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1117_right : Option (Grid 11) := box17503_7_gram1117_rightRows.map Grid.ofRows
private theorem box17503_7_gram1117_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1117_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1117_right := by decide +kernel

private theorem box17503_7_gram1118_run : box17503_7_gram1117_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1117_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1117_left

private def box17503_7_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1117_left 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1118_left : Option (Grid 11) := box17503_7_gram1118_leftRows.map Grid.ofRows
private theorem box17503_7_gram1118_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1117_left 0 0 1 8 (185376935159826) false = box17503_7_gram1118_left := by decide +kernel

private def box17503_7_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1117_left 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1118_right : Option (Grid 11) := box17503_7_gram1118_rightRows.map Grid.ofRows
private theorem box17503_7_gram1118_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1117_left 0 0 1 8 (185376935159826) true = box17503_7_gram1118_right := by decide +kernel

private def box17503_7_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1118_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0918354a143814081a251215093a853a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1119_run0 : Option (Grid 11) := box17503_7_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1119_run0_eq : (box17503_7_gram1118_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0918354a143814081a251215093a853a851a850a8918484a1a3819381a0818031)) = box17503_7_gram1119_run0 := by decide +kernel

private def box17503_7_gram1119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1119_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0918354a143814081a251215093a853a8))).map Grid.toRows)
private def box17503_7_gram1119_run8 : Option (Grid 11) := box17503_7_gram1119_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1119_run8_eq : (box17503_7_gram1119_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0918354a143814081a251215093a853a8)) = box17503_7_gram1119_run8 := by decide +kernel

private def box17503_7_gram1119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1119_run8.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0))).map Grid.toRows)
private def box17503_7_gram1119_run16 : Option (Grid 11) := box17503_7_gram1119_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1119_run16_eq : (box17503_7_gram1119_run8.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0)) = box17503_7_gram1119_run16 := by decide +kernel

private def box17503_7_gram1119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1119_run16.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_7_gram1119_run24 : Option (Grid 11) := box17503_7_gram1119_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1119_run24_eq : (box17503_7_gram1119_run16.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_7_gram1119_run24 := by decide +kernel

private theorem box17503_7_gram1119_run : box17503_7_gram1118_left.bind (run row17503Orientation.signs 26 0x8410409890529285954382a093a8a285a94182a0918354a143814081a251215093a853a851a850a8918484a1a3819381a0818031) = box17503_7_gram1119_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8410409890529285954382a093a8a285a94182a0918354a143814081a251215093a853a851a850a8918484a1a3819381a0818031 box17503_7_gram1119_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8410409890529285954382a093a8a285a94182a0918354a143814081a251215093a853a8 box17503_7_gram1119_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890529285954382a093a8a285a94182a0 box17503_7_gram1119_run16_eq (box17503_7_gram1119_run24_eq)))

def box17503_7_gram1119 : Tree 11 := .close 26 0x8410409890529285954382a093a8a285a94182a0918354a143814081a251215093a853a851a850a8918484a1a3819381a0818031
private theorem box17503_7_gram1119_checked : box17503_7_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1118_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1119_run (by decide +kernel)

private def box17503_7_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1118_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1120_run0 : Option (Grid 11) := box17503_7_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run0_eq : (box17503_7_gram1118_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031)) = box17503_7_gram1120_run0 := by decide +kernel

private def box17503_7_gram1120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1120_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a175a154a14381a251a941215053a851a8))).map Grid.toRows)
private def box17503_7_gram1120_run8 : Option (Grid 11) := box17503_7_gram1120_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run8_eq : (box17503_7_gram1120_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a175a154a14381a251a941215053a851a8)) = box17503_7_gram1120_run8 := by decide +kernel

private def box17503_7_gram1120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1120_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a1))).map Grid.toRows)
private def box17503_7_gram1120_run16 : Option (Grid 11) := box17503_7_gram1120_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run16_eq : (box17503_7_gram1120_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a1)) = box17503_7_gram1120_run16 := by decide +kernel

private def box17503_7_gram1120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1120_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a0))).map Grid.toRows)
private def box17503_7_gram1120_run24 : Option (Grid 11) := box17503_7_gram1120_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run24_eq : (box17503_7_gram1120_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a0)) = box17503_7_gram1120_run24 := by decide +kernel

private def box17503_7_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1120_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a941))).map Grid.toRows)
private def box17503_7_gram1120_run32 : Option (Grid 11) := box17503_7_gram1120_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run32_eq : (box17503_7_gram1120_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a941)) = box17503_7_gram1120_run32 := by decide +kernel

private def box17503_7_gram1120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1120_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a2859285))).map Grid.toRows)
private def box17503_7_gram1120_run40 : Option (Grid 11) := box17503_7_gram1120_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run40_eq : (box17503_7_gram1120_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a2859285)) = box17503_7_gram1120_run40 := by decide +kernel

private def box17503_7_gram1120_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1120_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1))).map Grid.toRows)
private def box17503_7_gram1120_run48 : Option (Grid 11) := box17503_7_gram1120_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run48_eq : (box17503_7_gram1120_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1)) = box17503_7_gram1120_run48 := by decide +kernel

private def box17503_7_gram1120_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1120_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a941))).map Grid.toRows)
private def box17503_7_gram1120_run56 : Option (Grid 11) := box17503_7_gram1120_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run56_eq : (box17503_7_gram1120_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28591a4a9847251a941)) = box17503_7_gram1120_run56 := by decide +kernel

private def box17503_7_gram1120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1120_run56.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_7_gram1120_run64 : Option (Grid 11) := box17503_7_gram1120_run64Rows.map Grid.ofRows
private theorem box17503_7_gram1120_run64_eq : (box17503_7_gram1120_run56.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_7_gram1120_run64 := by decide +kernel

private theorem box17503_7_gram1120_run : box17503_7_gram1118_right.bind (run row17503Orientation.signs 66 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031) = box17503_7_gram1120_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031 box17503_7_gram1120_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a175a154a14381a251a941215053a851a8 box17503_7_gram1120_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a1 box17503_7_gram1120_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a0 box17503_7_gram1120_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a941 box17503_7_gram1120_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a2859285 box17503_7_gram1120_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1 box17503_7_gram1120_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a89276a28591a4a9847251a941 box17503_7_gram1120_run56_eq (box17503_7_gram1120_run64_eq))))))))

def box17503_7_gram1120 : Tree 11 := .close 66 0x321032a921a993a89276a28591a4a9847251a94182a021a08490a980a28591a4905240a1a04182a0a98097a895a84098a28592859052a94182a095a8a28592859183a94182a095a893a890a8a2859183a94182a093a8a2859183a943954382a093a887a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031
private theorem box17503_7_gram1120_checked : box17503_7_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1118_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1120_run (by decide +kernel)

def box17503_7_gram1118 : Tree 11 := .split 0 0x0 1 8 (185376935159826) box17503_7_gram1119 box17503_7_gram1120
private theorem box17503_7_gram1118_checked : box17503_7_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1117_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1118_run box17503_7_gram1118_left_eq box17503_7_gram1118_right_eq box17503_7_gram1119_checked box17503_7_gram1120_checked

private def box17503_7_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1117_right.bind (run row17503Orientation.signs 8 0xa941918387a1938187a575a151a8918484a1))).map Grid.toRows)
private def box17503_7_gram1121_run0 : Option (Grid 11) := box17503_7_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1121_run0_eq : (box17503_7_gram1117_right.bind (run row17503Orientation.signs 8 0xa941918387a1938187a575a151a8918484a1)) = box17503_7_gram1121_run0 := by decide +kernel

private def box17503_7_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1121_run0.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_7_gram1121_run8 : Option (Grid 11) := box17503_7_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1121_run8_eq : (box17503_7_gram1121_run0.bind (run row17503Orientation.signs 1 0xa941)) = box17503_7_gram1121_run8 := by decide +kernel

private theorem box17503_7_gram1121_run : box17503_7_gram1117_right.bind (run row17503Orientation.signs 9 0xa941918387a1938187a575a151a8918484a1) = box17503_7_gram1121_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa941918387a1938187a575a151a8918484a1 box17503_7_gram1121_run0_eq (box17503_7_gram1121_run8_eq)

private def box17503_7_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1121_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1121_left : Option (Grid 11) := box17503_7_gram1121_leftRows.map Grid.ofRows
private theorem box17503_7_gram1121_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1121_run8 0 0 1 8 (185376935159826) false = box17503_7_gram1121_left := by decide +kernel

private def box17503_7_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1121_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1121_right : Option (Grid 11) := box17503_7_gram1121_rightRows.map Grid.ofRows
private theorem box17503_7_gram1121_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1121_run8 0 0 1 8 (185376935159826) true = box17503_7_gram1121_right := by decide +kernel

private def box17503_7_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1121_left.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a154a1a251a94193a853a851a843989184918387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1122_run0 : Option (Grid 11) := box17503_7_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1122_run0_eq : (box17503_7_gram1121_left.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a154a1a251a94193a853a851a843989184918387a184a1a38193814381a0818031)) = box17503_7_gram1122_run0 := by decide +kernel

private def box17503_7_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1122_run0.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a154a1a251a94193a853a851a843989184))).map Grid.toRows)
private def box17503_7_gram1122_run8 : Option (Grid 11) := box17503_7_gram1122_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1122_run8_eq : (box17503_7_gram1122_run0.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a154a1a251a94193a853a851a843989184)) = box17503_7_gram1122_run8 := by decide +kernel

private def box17503_7_gram1122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1122_run8.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a1))).map Grid.toRows)
private def box17503_7_gram1122_run16 : Option (Grid 11) := box17503_7_gram1122_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1122_run16_eq : (box17503_7_gram1122_run8.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a1)) = box17503_7_gram1122_run16 := by decide +kernel

private def box17503_7_gram1122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1122_run16.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285))).map Grid.toRows)
private def box17503_7_gram1122_run24 : Option (Grid 11) := box17503_7_gram1122_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1122_run24_eq : (box17503_7_gram1122_run16.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285)) = box17503_7_gram1122_run24 := by decide +kernel

private def box17503_7_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1122_run24.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276))).map Grid.toRows)
private def box17503_7_gram1122_run32 : Option (Grid 11) := box17503_7_gram1122_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1122_run32_eq : (box17503_7_gram1122_run24.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276)) = box17503_7_gram1122_run32 := by decide +kernel

private def box17503_7_gram1122_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1122_run32.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a94121303210))).map Grid.toRows)
private def box17503_7_gram1122_run40 : Option (Grid 11) := box17503_7_gram1122_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1122_run40_eq : (box17503_7_gram1122_run32.bind (run row17503Orientation.signs 8 0x9143439293729172976292a1a27172514251a94121303210)) = box17503_7_gram1122_run40 := by decide +kernel

private def box17503_7_gram1122_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1122_run40.bind (run row17503Orientation.signs 4 0x9143439293729172))).map Grid.toRows)
private def box17503_7_gram1122_run48 : Option (Grid 11) := box17503_7_gram1122_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1122_run48_eq : (box17503_7_gram1122_run40.bind (run row17503Orientation.signs 4 0x9143439293729172)) = box17503_7_gram1122_run48 := by decide +kernel

private theorem box17503_7_gram1122_run : box17503_7_gram1121_left.bind (run row17503Orientation.signs 52 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a154a1a251a94193a853a851a843989184918387a184a1a38193814381a0818031) = box17503_7_gram1122_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a154a1a251a94193a853a851a843989184918387a184a1a38193814381a0818031 box17503_7_gram1122_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a154a1a251a94193a853a851a843989184 box17503_7_gram1122_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a1 box17503_7_gram1122_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285 box17503_7_gram1122_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276 box17503_7_gram1122_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x9143439293729172976292a1a27172514251a94121303210 box17503_7_gram1122_run40_eq (box17503_7_gram1122_run48_eq))))))

def box17503_7_gram1122 : Tree 11 := .close 52 0x9143439293729172976292a1a27172514251a9412130321021a993a892a891a84298a28772969276a28592859183a94182a097a893a8a285918395437251a94182a093a8918375a154a1a251a94193a853a851a843989184918387a184a1a38193814381a0818031
private theorem box17503_7_gram1122_checked : box17503_7_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1121_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1122_run (by decide +kernel)

private def box17503_7_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1121_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a38193818031))).map Grid.toRows)
private def box17503_7_gram1123_run0 : Option (Grid 11) := box17503_7_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1123_run0_eq : (box17503_7_gram1121_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a38193818031)) = box17503_7_gram1123_run0 := by decide +kernel

private def box17503_7_gram1123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1123_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8))).map Grid.toRows)
private def box17503_7_gram1123_run8 : Option (Grid 11) := box17503_7_gram1123_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1123_run8_eq : (box17503_7_gram1123_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8)) = box17503_7_gram1123_run8 := by decide +kernel

private def box17503_7_gram1123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1123_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_7_gram1123_run16 : Option (Grid 11) := box17503_7_gram1123_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1123_run16_eq : (box17503_7_gram1123_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a941)) = box17503_7_gram1123_run16 := by decide +kernel

private theorem box17503_7_gram1123_run : box17503_7_gram1121_right.bind (run row17503Orientation.signs 24 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a38193818031) = box17503_7_gram1123_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a38193818031 box17503_7_gram1123_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8 box17503_7_gram1123_run8_eq (box17503_7_gram1123_run16_eq))

private def box17503_7_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1123_run16 0 0 8 10 (-26593235578386) false).map Grid.toRows)
private def box17503_7_gram1123_left : Option (Grid 11) := box17503_7_gram1123_leftRows.map Grid.ofRows
private theorem box17503_7_gram1123_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1123_run16 0 0 8 10 (-26593235578386) false = box17503_7_gram1123_left := by decide +kernel

private def box17503_7_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1123_run16 0 0 8 10 (-26593235578386) true).map Grid.toRows)
private def box17503_7_gram1123_right : Option (Grid 11) := box17503_7_gram1123_rightRows.map Grid.ofRows
private theorem box17503_7_gram1123_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1123_run16 0 0 8 10 (-26593235578386) true = box17503_7_gram1123_right := by decide +kernel

private def box17503_7_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1123_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a7a2877296927692a1a2517251215097a875a851a850a8a081a941))).map Grid.toRows)
private def box17503_7_gram1124_run0 : Option (Grid 11) := box17503_7_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1124_run0_eq : (box17503_7_gram1123_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a7a2877296927692a1a2517251215097a875a851a850a8a081a941)) = box17503_7_gram1124_run0 := by decide +kernel

private def box17503_7_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1124_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a7a2877296927692a1a251))).map Grid.toRows)
private def box17503_7_gram1124_run8 : Option (Grid 11) := box17503_7_gram1124_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1124_run8_eq : (box17503_7_gram1124_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a7a2877296927692a1a251)) = box17503_7_gram1124_run8 := by decide +kernel

private def box17503_7_gram1124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1124_run8.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_7_gram1124_run16 : Option (Grid 11) := box17503_7_gram1124_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1124_run16_eq : (box17503_7_gram1124_run8.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_7_gram1124_run16 := by decide +kernel

private theorem box17503_7_gram1124_run : box17503_7_gram1123_left.bind (run row17503Orientation.signs 17 0x21a9a29882a721a7a2877296927692a1a2517251215097a875a851a850a8a081a941) = box17503_7_gram1124_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a9a29882a721a7a2877296927692a1a2517251215097a875a851a850a8a081a941 box17503_7_gram1124_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a9a29882a721a7a2877296927692a1a251 box17503_7_gram1124_run8_eq (box17503_7_gram1124_run16_eq))

def box17503_7_gram1124 : Tree 11 := .close 17 0x21a9a29882a721a7a2877296927692a1a2517251215097a875a851a850a8a081a941
private theorem box17503_7_gram1124_checked : box17503_7_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1123_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1124_run (by decide +kernel)

private def box17503_7_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1123_right.bind (run row17503Orientation.signs 8 0xa29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941))).map Grid.toRows)
private def box17503_7_gram1125_run0 : Option (Grid 11) := box17503_7_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1125_run0_eq : (box17503_7_gram1123_right.bind (run row17503Orientation.signs 8 0xa29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941)) = box17503_7_gram1125_run0 := by decide +kernel

private def box17503_7_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1125_run0.bind (run row17503Orientation.signs 8 0xa29882a77296927692a1a2517251a941215097a8))).map Grid.toRows)
private def box17503_7_gram1125_run8 : Option (Grid 11) := box17503_7_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1125_run8_eq : (box17503_7_gram1125_run0.bind (run row17503Orientation.signs 8 0xa29882a77296927692a1a2517251a941215097a8)) = box17503_7_gram1125_run8 := by decide +kernel

private def box17503_7_gram1125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1125_run8.bind (run row17503Orientation.signs 2 0xa29882a7))).map Grid.toRows)
private def box17503_7_gram1125_run16 : Option (Grid 11) := box17503_7_gram1125_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1125_run16_eq : (box17503_7_gram1125_run8.bind (run row17503Orientation.signs 2 0xa29882a7)) = box17503_7_gram1125_run16 := by decide +kernel

private theorem box17503_7_gram1125_run : box17503_7_gram1123_right.bind (run row17503Orientation.signs 18 0xa29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941) = box17503_7_gram1125_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941 box17503_7_gram1125_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa29882a77296927692a1a2517251a941215097a8 box17503_7_gram1125_run8_eq (box17503_7_gram1125_run16_eq))

def box17503_7_gram1125 : Tree 11 := .close 18 0xa29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941
private theorem box17503_7_gram1125_checked : box17503_7_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1123_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1125_run (by decide +kernel)

def box17503_7_gram1123 : Tree 11 := .split 24 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a38193818031 8 10 (-26593235578386) box17503_7_gram1124 box17503_7_gram1125
private theorem box17503_7_gram1123_checked : box17503_7_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1121_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1123_run box17503_7_gram1123_left_eq box17503_7_gram1123_right_eq box17503_7_gram1124_checked box17503_7_gram1125_checked

def box17503_7_gram1121 : Tree 11 := .split 9 0xa941918387a1938187a575a151a8918484a1 1 8 (185376935159826) box17503_7_gram1122 box17503_7_gram1123
private theorem box17503_7_gram1121_checked : box17503_7_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1117_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1121_run box17503_7_gram1121_left_eq box17503_7_gram1121_right_eq box17503_7_gram1122_checked box17503_7_gram1123_checked

def box17503_7_gram1117 : Tree 11 := .split 4 0x91839381a9419031 8 10 (-32928917759124) box17503_7_gram1118 box17503_7_gram1121
private theorem box17503_7_gram1117_checked : box17503_7_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1116_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1117_run box17503_7_gram1117_left_eq box17503_7_gram1117_right_eq box17503_7_gram1118_checked box17503_7_gram1121_checked

private def box17503_7_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1116_right.bind (run row17503Orientation.signs 4 0x938191a451a4a371))).map Grid.toRows)
private def box17503_7_gram1126_run0 : Option (Grid 11) := box17503_7_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1126_run0_eq : (box17503_7_gram1116_right.bind (run row17503Orientation.signs 4 0x938191a451a4a371)) = box17503_7_gram1126_run0 := by decide +kernel

private theorem box17503_7_gram1126_run : box17503_7_gram1116_right.bind (run row17503Orientation.signs 4 0x938191a451a4a371) = box17503_7_gram1126_run0 :=
  box17503_7_gram1126_run0_eq

private def box17503_7_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1126_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1126_left : Option (Grid 11) := box17503_7_gram1126_leftRows.map Grid.ofRows
private theorem box17503_7_gram1126_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1126_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1126_left := by decide +kernel

private def box17503_7_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1126_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1126_right : Option (Grid 11) := box17503_7_gram1126_rightRows.map Grid.ofRows
private theorem box17503_7_gram1126_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1126_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1126_right := by decide +kernel

private def box17503_7_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1126_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183))).map Grid.toRows)
private def box17503_7_gram1127_run0 : Option (Grid 11) := box17503_7_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1127_run0_eq : (box17503_7_gram1126_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183)) = box17503_7_gram1127_run0 := by decide +kernel

private theorem box17503_7_gram1127_run : box17503_7_gram1126_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183) = box17503_7_gram1127_run0 :=
  box17503_7_gram1127_run0_eq

private def box17503_7_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1127_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1127_left : Option (Grid 11) := box17503_7_gram1127_leftRows.map Grid.ofRows
private theorem box17503_7_gram1127_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1127_run0 0 0 1 8 (185376935159826) false = box17503_7_gram1127_left := by decide +kernel

private def box17503_7_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1127_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1127_right : Option (Grid 11) := box17503_7_gram1127_rightRows.map Grid.ofRows
private theorem box17503_7_gram1127_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1127_run0 0 0 1 8 (185376935159826) true = box17503_7_gram1127_right := by decide +kernel

private def box17503_7_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1127_left.bind (run row17503Orientation.signs 8 0x8490905240a1a04140989285905282a0a285928582a095a8a943954354a14381a25193a853a851a850a884a1a381a081a94190318031))).map Grid.toRows)
private def box17503_7_gram1128_run0 : Option (Grid 11) := box17503_7_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1128_run0_eq : (box17503_7_gram1127_left.bind (run row17503Orientation.signs 8 0x8490905240a1a04140989285905282a0a285928582a095a8a943954354a14381a25193a853a851a850a884a1a381a081a94190318031)) = box17503_7_gram1128_run0 := by decide +kernel

private def box17503_7_gram1128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1128_run0.bind (run row17503Orientation.signs 8 0x8490905240a1a04140989285905282a0a285928582a095a8a943954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_7_gram1128_run8 : Option (Grid 11) := box17503_7_gram1128_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1128_run8_eq : (box17503_7_gram1128_run0.bind (run row17503Orientation.signs 8 0x8490905240a1a04140989285905282a0a285928582a095a8a943954354a14381a25193a853a8)) = box17503_7_gram1128_run8 := by decide +kernel

private def box17503_7_gram1128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1128_run8.bind (run row17503Orientation.signs 8 0x8490905240a1a04140989285905282a0a285928582a0))).map Grid.toRows)
private def box17503_7_gram1128_run16 : Option (Grid 11) := box17503_7_gram1128_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1128_run16_eq : (box17503_7_gram1128_run8.bind (run row17503Orientation.signs 8 0x8490905240a1a04140989285905282a0a285928582a0)) = box17503_7_gram1128_run16 := by decide +kernel

private def box17503_7_gram1128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1128_run16.bind (run row17503Orientation.signs 3 0x8490905240a1))).map Grid.toRows)
private def box17503_7_gram1128_run24 : Option (Grid 11) := box17503_7_gram1128_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1128_run24_eq : (box17503_7_gram1128_run16.bind (run row17503Orientation.signs 3 0x8490905240a1)) = box17503_7_gram1128_run24 := by decide +kernel

private theorem box17503_7_gram1128_run : box17503_7_gram1127_left.bind (run row17503Orientation.signs 27 0x8490905240a1a04140989285905282a0a285928582a095a8a943954354a14381a25193a853a851a850a884a1a381a081a94190318031) = box17503_7_gram1128_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8490905240a1a04140989285905282a0a285928582a095a8a943954354a14381a25193a853a851a850a884a1a381a081a94190318031 box17503_7_gram1128_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8490905240a1a04140989285905282a0a285928582a095a8a943954354a14381a25193a853a8 box17503_7_gram1128_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8490905240a1a04140989285905282a0a285928582a0 box17503_7_gram1128_run16_eq (box17503_7_gram1128_run24_eq)))

def box17503_7_gram1128 : Tree 11 := .close 27 0x8490905240a1a04140989285905282a0a285928582a095a8a943954354a14381a25193a853a851a850a884a1a381a081a94190318031
private theorem box17503_7_gram1128_checked : box17503_7_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1127_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1128_run (by decide +kernel)

private def box17503_7_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1127_right.bind (run row17503Orientation.signs 8 0xa28595a893a882959285a94182a095a89183a943a25193a8a943954354a14381215093a853a851a850a884a1a381a0815081a94190318031))).map Grid.toRows)
private def box17503_7_gram1129_run0 : Option (Grid 11) := box17503_7_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1129_run0_eq : (box17503_7_gram1127_right.bind (run row17503Orientation.signs 8 0xa28595a893a882959285a94182a095a89183a943a25193a8a943954354a14381215093a853a851a850a884a1a381a0815081a94190318031)) = box17503_7_gram1129_run0 := by decide +kernel

private def box17503_7_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1129_run0.bind (run row17503Orientation.signs 8 0xa28595a893a882959285a94182a095a89183a943a25193a8a943954354a14381215093a853a851a8))).map Grid.toRows)
private def box17503_7_gram1129_run8 : Option (Grid 11) := box17503_7_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1129_run8_eq : (box17503_7_gram1129_run0.bind (run row17503Orientation.signs 8 0xa28595a893a882959285a94182a095a89183a943a25193a8a943954354a14381215093a853a851a8)) = box17503_7_gram1129_run8 := by decide +kernel

private def box17503_7_gram1129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1129_run8.bind (run row17503Orientation.signs 8 0xa28595a893a882959285a94182a095a89183a943a25193a8))).map Grid.toRows)
private def box17503_7_gram1129_run16 : Option (Grid 11) := box17503_7_gram1129_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1129_run16_eq : (box17503_7_gram1129_run8.bind (run row17503Orientation.signs 8 0xa28595a893a882959285a94182a095a89183a943a25193a8)) = box17503_7_gram1129_run16 := by decide +kernel

private def box17503_7_gram1129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1129_run16.bind (run row17503Orientation.signs 4 0xa28595a893a88295))).map Grid.toRows)
private def box17503_7_gram1129_run24 : Option (Grid 11) := box17503_7_gram1129_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1129_run24_eq : (box17503_7_gram1129_run16.bind (run row17503Orientation.signs 4 0xa28595a893a88295)) = box17503_7_gram1129_run24 := by decide +kernel

private theorem box17503_7_gram1129_run : box17503_7_gram1127_right.bind (run row17503Orientation.signs 28 0xa28595a893a882959285a94182a095a89183a943a25193a8a943954354a14381215093a853a851a850a884a1a381a0815081a94190318031) = box17503_7_gram1129_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28595a893a882959285a94182a095a89183a943a25193a8a943954354a14381215093a853a851a850a884a1a381a0815081a94190318031 box17503_7_gram1129_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28595a893a882959285a94182a095a89183a943a25193a8a943954354a14381215093a853a851a8 box17503_7_gram1129_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28595a893a882959285a94182a095a89183a943a25193a8 box17503_7_gram1129_run16_eq (box17503_7_gram1129_run24_eq)))

private def box17503_7_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1129_run24 0 0 1 10 (140635514831670) false).map Grid.toRows)
private def box17503_7_gram1129_left : Option (Grid 11) := box17503_7_gram1129_leftRows.map Grid.ofRows
private theorem box17503_7_gram1129_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1129_run24 0 0 1 10 (140635514831670) false = box17503_7_gram1129_left := by decide +kernel

private def box17503_7_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1129_run24 0 0 1 10 (140635514831670) true).map Grid.toRows)
private def box17503_7_gram1129_right : Option (Grid 11) := box17503_7_gram1129_rightRows.map Grid.ofRows
private theorem box17503_7_gram1129_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1129_run24 0 0 1 10 (140635514831670) true = box17503_7_gram1129_right := by decide +kernel

private def box17503_7_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1129_left.bind (run row17503Orientation.signs 8 0x80944093905250a140a14381a041849095a893a840989285a9435043905254a14381503182a095a893a853a851a884a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_7_gram1130_run0 : Option (Grid 11) := box17503_7_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1130_run0_eq : (box17503_7_gram1129_left.bind (run row17503Orientation.signs 8 0x80944093905250a140a14381a041849095a893a840989285a9435043905254a14381503182a095a893a853a851a884a140a1a381a081a251a941)) = box17503_7_gram1130_run0 := by decide +kernel

private def box17503_7_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1130_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a14381a041849095a893a840989285a9435043905254a14381503182a095a893a8))).map Grid.toRows)
private def box17503_7_gram1130_run8 : Option (Grid 11) := box17503_7_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1130_run8_eq : (box17503_7_gram1130_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a14381a041849095a893a840989285a9435043905254a14381503182a095a893a8)) = box17503_7_gram1130_run8 := by decide +kernel

private def box17503_7_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1130_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a14381a041849095a893a840989285a943))).map Grid.toRows)
private def box17503_7_gram1130_run16 : Option (Grid 11) := box17503_7_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1130_run16_eq : (box17503_7_gram1130_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a14381a041849095a893a840989285a943)) = box17503_7_gram1130_run16 := by decide +kernel

private def box17503_7_gram1130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1130_run16.bind (run row17503Orientation.signs 5 0x80944093905250a140a1))).map Grid.toRows)
private def box17503_7_gram1130_run24 : Option (Grid 11) := box17503_7_gram1130_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1130_run24_eq : (box17503_7_gram1130_run16.bind (run row17503Orientation.signs 5 0x80944093905250a140a1)) = box17503_7_gram1130_run24 := by decide +kernel

private theorem box17503_7_gram1130_run : box17503_7_gram1129_left.bind (run row17503Orientation.signs 29 0x80944093905250a140a14381a041849095a893a840989285a9435043905254a14381503182a095a893a853a851a884a140a1a381a081a251a941) = box17503_7_gram1130_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x80944093905250a140a14381a041849095a893a840989285a9435043905254a14381503182a095a893a853a851a884a140a1a381a081a251a941 box17503_7_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x80944093905250a140a14381a041849095a893a840989285a9435043905254a14381503182a095a893a8 box17503_7_gram1130_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905250a140a14381a041849095a893a840989285a943 box17503_7_gram1130_run16_eq (box17503_7_gram1130_run24_eq)))

def box17503_7_gram1130 : Tree 11 := .close 29 0x80944093905250a140a14381a041849095a893a840989285a9435043905254a14381503182a095a893a853a851a884a140a1a381a081a251a941
private theorem box17503_7_gram1130_checked : box17503_7_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1129_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1130_run (by decide +kernel)

private def box17503_7_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1129_right.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a0215095a893a853a851a850a88295928591a451a4a94384a154a140a1a381a08182a0))).map Grid.toRows)
private def box17503_7_gram1131_run0 : Option (Grid 11) := box17503_7_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1131_run0_eq : (box17503_7_gram1129_right.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a0215095a893a853a851a850a88295928591a451a4a94384a154a140a1a381a08182a0)) = box17503_7_gram1131_run0 := by decide +kernel

private def box17503_7_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1131_run0.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a0215095a893a853a851a850a88295928591a4))).map Grid.toRows)
private def box17503_7_gram1131_run8 : Option (Grid 11) := box17503_7_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1131_run8_eq : (box17503_7_gram1131_run0.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a0215095a893a853a851a850a88295928591a4)) = box17503_7_gram1131_run8 := by decide +kernel

private def box17503_7_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1131_run8.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a02150))).map Grid.toRows)
private def box17503_7_gram1131_run16 : Option (Grid 11) := box17503_7_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1131_run16_eq : (box17503_7_gram1131_run8.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a02150)) = box17503_7_gram1131_run16 := by decide +kernel

private def box17503_7_gram1131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1131_run16.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a9439043))).map Grid.toRows)
private def box17503_7_gram1131_run24 : Option (Grid 11) := box17503_7_gram1131_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1131_run24_eq : (box17503_7_gram1131_run16.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a9439043)) = box17503_7_gram1131_run24 := by decide +kernel

private def box17503_7_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1131_run24.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180))).map Grid.toRows)
private def box17503_7_gram1131_run32 : Option (Grid 11) := box17503_7_gram1131_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1131_run32_eq : (box17503_7_gram1131_run24.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180)) = box17503_7_gram1131_run32 := by decide +kernel

private def box17503_7_gram1131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1131_run32.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a38491849052))).map Grid.toRows)
private def box17503_7_gram1131_run40 : Option (Grid 11) := box17503_7_gram1131_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1131_run40_eq : (box17503_7_gram1131_run32.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a890a8a29882a58295a38491849052)) = box17503_7_gram1131_run40 := by decide +kernel

private def box17503_7_gram1131_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1131_run40.bind (run row17503Orientation.signs 5 0x9320321032a921a993a8))).map Grid.toRows)
private def box17503_7_gram1131_run48 : Option (Grid 11) := box17503_7_gram1131_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1131_run48_eq : (box17503_7_gram1131_run40.bind (run row17503Orientation.signs 5 0x9320321032a921a993a8)) = box17503_7_gram1131_run48 := by decide +kernel

private theorem box17503_7_gram1131_run : box17503_7_gram1129_right.bind (run row17503Orientation.signs 53 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a0215095a893a853a851a850a88295928591a451a4a94384a154a140a1a381a08182a0) = box17503_7_gram1131_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a0215095a893a853a851a850a88295928591a451a4a94384a154a140a1a381a08182a0 box17503_7_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a0215095a893a853a851a850a88295928591a4 box17503_7_gram1131_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a02150 box17503_7_gram1131_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a9439043 box17503_7_gram1131_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180 box17503_7_gram1131_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x9320321032a921a993a892a890a8a29882a58295a38491849052 box17503_7_gram1131_run40_eq (box17503_7_gram1131_run48_eq))))))

def box17503_7_gram1131 : Tree 11 := .close 53 0x9320321032a921a993a892a890a8a29882a58295a3849184905250a14381a251a941a04121a084909180913095a8a0984098a2859285a94390435043905254a14381a251503182a0215095a893a853a851a850a88295928591a451a4a94384a154a140a1a381a08182a0
private theorem box17503_7_gram1131_checked : box17503_7_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1129_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1131_run (by decide +kernel)

def box17503_7_gram1129 : Tree 11 := .split 28 0xa28595a893a882959285a94182a095a89183a943a25193a8a943954354a14381215093a853a851a850a884a1a381a0815081a94190318031 1 10 (140635514831670) box17503_7_gram1130 box17503_7_gram1131
private theorem box17503_7_gram1129_checked : box17503_7_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1127_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1129_run box17503_7_gram1129_left_eq box17503_7_gram1129_right_eq box17503_7_gram1130_checked box17503_7_gram1131_checked

def box17503_7_gram1127 : Tree 11 := .split 4 0x918393a8a9419183 1 8 (185376935159826) box17503_7_gram1128 box17503_7_gram1129
private theorem box17503_7_gram1127_checked : box17503_7_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1126_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1127_run box17503_7_gram1127_left_eq box17503_7_gram1127_right_eq box17503_7_gram1128_checked box17503_7_gram1129_checked

private def box17503_7_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1126_right.bind (run row17503Orientation.signs 5 0x9183903193a8a381a941))).map Grid.toRows)
private def box17503_7_gram1132_run0 : Option (Grid 11) := box17503_7_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1132_run0_eq : (box17503_7_gram1126_right.bind (run row17503Orientation.signs 5 0x9183903193a8a381a941)) = box17503_7_gram1132_run0 := by decide +kernel

private theorem box17503_7_gram1132_run : box17503_7_gram1126_right.bind (run row17503Orientation.signs 5 0x9183903193a8a381a941) = box17503_7_gram1132_run0 :=
  box17503_7_gram1132_run0_eq

private def box17503_7_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1132_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1132_left : Option (Grid 11) := box17503_7_gram1132_leftRows.map Grid.ofRows
private theorem box17503_7_gram1132_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1132_run0 0 0 1 8 (185376935159826) false = box17503_7_gram1132_left := by decide +kernel

private def box17503_7_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1132_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1132_right : Option (Grid 11) := box17503_7_gram1132_rightRows.map Grid.ofRows
private theorem box17503_7_gram1132_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1132_run0 0 0 1 8 (185376935159826) true = box17503_7_gram1132_right := by decide +kernel

private def box17503_7_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1132_left.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031))).map Grid.toRows)
private def box17503_7_gram1133_run0 : Option (Grid 11) := box17503_7_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1133_run0_eq : (box17503_7_gram1132_left.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031)) = box17503_7_gram1133_run0 := by decide +kernel

private def box17503_7_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1133_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a8))).map Grid.toRows)
private def box17503_7_gram1133_run8 : Option (Grid 11) := box17503_7_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1133_run8_eq : (box17503_7_gram1133_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a8)) = box17503_7_gram1133_run8 := by decide +kernel

private def box17503_7_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1133_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a8))).map Grid.toRows)
private def box17503_7_gram1133_run16 : Option (Grid 11) := box17503_7_gram1133_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1133_run16_eq : (box17503_7_gram1133_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a8)) = box17503_7_gram1133_run16 := by decide +kernel

private def box17503_7_gram1133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1133_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183))).map Grid.toRows)
private def box17503_7_gram1133_run24 : Option (Grid 11) := box17503_7_gram1133_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1133_run24_eq : (box17503_7_gram1133_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183)) = box17503_7_gram1133_run24 := by decide +kernel

private def box17503_7_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1133_run24.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a8))).map Grid.toRows)
private def box17503_7_gram1133_run32 : Option (Grid 11) := box17503_7_gram1133_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1133_run32_eq : (box17503_7_gram1133_run24.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a8)) = box17503_7_gram1133_run32 := by decide +kernel

private def box17503_7_gram1133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1133_run32.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a980))).map Grid.toRows)
private def box17503_7_gram1133_run40 : Option (Grid 11) := box17503_7_gram1133_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1133_run40_eq : (box17503_7_gram1133_run32.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a980)) = box17503_7_gram1133_run40 := by decide +kernel

private def box17503_7_gram1133_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1133_run40.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180))).map Grid.toRows)
private def box17503_7_gram1133_run48 : Option (Grid 11) := box17503_7_gram1133_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1133_run48_eq : (box17503_7_gram1133_run40.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a9809180)) = box17503_7_gram1133_run48 := by decide +kernel

private def box17503_7_gram1133_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1133_run48.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_7_gram1133_run56 : Option (Grid 11) := box17503_7_gram1133_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1133_run56_eq : (box17503_7_gram1133_run48.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_7_gram1133_run56 := by decide +kernel

private theorem box17503_7_gram1133_run : box17503_7_gram1132_left.bind (run row17503Orientation.signs 58 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031) = box17503_7_gram1133_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031 box17503_7_gram1133_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a8 box17503_7_gram1133_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a8 box17503_7_gram1133_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183 box17503_7_gram1133_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a8 box17503_7_gram1133_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a980 box17503_7_gram1133_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a190a150a1a941a04121a0a9809180 box17503_7_gram1133_run48_eq (box17503_7_gram1133_run56_eq)))))))

def box17503_7_gram1133 : Tree 11 := .close 58 0x905295a192a190a150a1a941a04121a0a9809180a0984098a28591a49183905282a0a98093a892a890a8a2859052a94182a092a891a8a285a94182a091a8a28592859183a94182a093a8a2859183a94182a093a89183954354a14381a251a94193a853a851a850a8918484a1a381a081a9418031
private theorem box17503_7_gram1133_checked : box17503_7_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1132_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1133_run (by decide +kernel)

private def box17503_7_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1132_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8918354a1a251a94193a853a851a850a8918384a140a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_7_gram1134_run0 : Option (Grid 11) := box17503_7_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1134_run0_eq : (box17503_7_gram1132_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8918354a1a251a94193a853a851a850a8918384a140a1a381a0815081a9418031)) = box17503_7_gram1134_run0 := by decide +kernel

private def box17503_7_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1134_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8918354a1a251a94193a853a851a850a8))).map Grid.toRows)
private def box17503_7_gram1134_run8 : Option (Grid 11) := box17503_7_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1134_run8_eq : (box17503_7_gram1134_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8918354a1a251a94193a853a851a850a8)) = box17503_7_gram1134_run8 := by decide +kernel

private def box17503_7_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1134_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8))).map Grid.toRows)
private def box17503_7_gram1134_run16 : Option (Grid 11) := box17503_7_gram1134_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1134_run16_eq : (box17503_7_gram1134_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8)) = box17503_7_gram1134_run16 := by decide +kernel

private def box17503_7_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1134_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a941))).map Grid.toRows)
private def box17503_7_gram1134_run24 : Option (Grid 11) := box17503_7_gram1134_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1134_run24_eq : (box17503_7_gram1134_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a941)) = box17503_7_gram1134_run24 := by decide +kernel

private def box17503_7_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1134_run24.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a884939183))).map Grid.toRows)
private def box17503_7_gram1134_run32 : Option (Grid 11) := box17503_7_gram1134_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1134_run32_eq : (box17503_7_gram1134_run24.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a884939183)) = box17503_7_gram1134_run32 := by decide +kernel

private def box17503_7_gram1134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1134_run32.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a89285))).map Grid.toRows)
private def box17503_7_gram1134_run40 : Option (Grid 11) := box17503_7_gram1134_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1134_run40_eq : (box17503_7_gram1134_run32.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a89285)) = box17503_7_gram1134_run40 := by decide +kernel

private def box17503_7_gram1134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1134_run40.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a0984098))).map Grid.toRows)
private def box17503_7_gram1134_run48 : Option (Grid 11) := box17503_7_gram1134_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1134_run48_eq : (box17503_7_gram1134_run40.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490952090a850a8a0984098)) = box17503_7_gram1134_run48 := by decide +kernel

private def box17503_7_gram1134_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1134_run48.bind (run row17503Orientation.signs 3 0x9084905250a1))).map Grid.toRows)
private def box17503_7_gram1134_run56 : Option (Grid 11) := box17503_7_gram1134_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1134_run56_eq : (box17503_7_gram1134_run48.bind (run row17503Orientation.signs 3 0x9084905250a1)) = box17503_7_gram1134_run56 := by decide +kernel

private theorem box17503_7_gram1134_run : box17503_7_gram1132_right.bind (run row17503Orientation.signs 59 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8918354a1a251a94193a853a851a850a8918384a140a1a381a0815081a9418031) = box17503_7_gram1134_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8918354a1a251a94193a853a851a850a8918384a140a1a381a0815081a9418031 box17503_7_gram1134_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8918354a1a251a94193a853a851a850a8 box17503_7_gram1134_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8 box17503_7_gram1134_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a941 box17503_7_gram1134_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a884939183 box17503_7_gram1134_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a89285 box17503_7_gram1134_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x9084905250a140a1a0418490952090a850a8a0984098 box17503_7_gram1134_run48_eq (box17503_7_gram1134_run56_eq)))))))

def box17503_7_gram1134 : Tree 11 := .close 59 0x9084905250a140a1a0418490952090a850a8a09840989285905295a895434381a94191a892858493918395434381a94193a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94182a093a8918354a1a251a94193a853a851a850a8918384a140a1a381a0815081a9418031
private theorem box17503_7_gram1134_checked : box17503_7_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1132_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1134_run (by decide +kernel)

def box17503_7_gram1132 : Tree 11 := .split 5 0x9183903193a8a381a941 1 8 (185376935159826) box17503_7_gram1133 box17503_7_gram1134
private theorem box17503_7_gram1132_checked : box17503_7_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1126_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1132_run box17503_7_gram1132_left_eq box17503_7_gram1132_right_eq box17503_7_gram1133_checked box17503_7_gram1134_checked

def box17503_7_gram1126 : Tree 11 := .split 4 0x938191a451a4a371 8 10 (-32928917759124) box17503_7_gram1127 box17503_7_gram1132
private theorem box17503_7_gram1126_checked : box17503_7_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1116_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1126_run box17503_7_gram1126_left_eq box17503_7_gram1126_right_eq box17503_7_gram1127_checked box17503_7_gram1132_checked

def box17503_7_gram1116 : Tree 11 := .split 4 0x9183938191838431 1 10 (134299832650932) box17503_7_gram1117 box17503_7_gram1126
private theorem box17503_7_gram1116_checked : box17503_7_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1102_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1116_run box17503_7_gram1116_left_eq box17503_7_gram1116_right_eq box17503_7_gram1117_checked box17503_7_gram1126_checked

def box17503_7_gram1102 : Tree 11 := .split 2 0x91a451a4 1 8 (173097215861337) box17503_7_gram1103 box17503_7_gram1116
theorem box17503_7_gram1102_checked : box17503_7_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1084_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1102_run box17503_7_gram1102_left_eq box17503_7_gram1102_right_eq box17503_7_gram1103_checked box17503_7_gram1116_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
