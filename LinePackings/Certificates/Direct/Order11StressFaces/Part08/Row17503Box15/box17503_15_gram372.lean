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
private def box17503_15_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram371_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram372_run0 : Option (Grid 11) := box17503_15_gram372_run0Rows.map Grid.ofRows
private theorem box17503_15_gram372_run0_eq : (box17503_15_gram371_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram372_run0 := by decide +kernel

private theorem box17503_15_gram372_run : box17503_15_gram371_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram372_run0 :=
  box17503_15_gram372_run0_eq

private def box17503_15_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram372_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram372_left : Option (Grid 11) := box17503_15_gram372_leftRows.map Grid.ofRows
private theorem box17503_15_gram372_left_eq : splitChild? row17503Orientation.signs box17503_15_gram372_run0 0 0 1 8 (177226635255925) false = box17503_15_gram372_left := by decide +kernel

private def box17503_15_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram372_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram372_right : Option (Grid 11) := box17503_15_gram372_rightRows.map Grid.ofRows
private theorem box17503_15_gram372_right_eq : splitChild? row17503Orientation.signs box17503_15_gram372_run0 0 0 1 8 (177226635255925) true = box17503_15_gram372_right := by decide +kernel

private def box17503_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram372_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_15_gram373_run0 : Option (Grid 11) := box17503_15_gram373_run0Rows.map Grid.ofRows
private theorem box17503_15_gram373_run0_eq : (box17503_15_gram372_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_15_gram373_run0 := by decide +kernel

private theorem box17503_15_gram373_run : box17503_15_gram372_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_15_gram373_run0 :=
  box17503_15_gram373_run0_eq

private def box17503_15_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram373_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram373_left : Option (Grid 11) := box17503_15_gram373_leftRows.map Grid.ofRows
private theorem box17503_15_gram373_left_eq : splitChild? row17503Orientation.signs box17503_15_gram373_run0 0 0 1 10 (66030530111298) false = box17503_15_gram373_left := by decide +kernel

private def box17503_15_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram373_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram373_right : Option (Grid 11) := box17503_15_gram373_rightRows.map Grid.ofRows
private theorem box17503_15_gram373_right_eq : splitChild? row17503Orientation.signs box17503_15_gram373_run0 0 0 1 10 (66030530111298) true = box17503_15_gram373_right := by decide +kernel

private def box17503_15_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram373_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram374_run0 : Option (Grid 11) := box17503_15_gram374_run0Rows.map Grid.ofRows
private theorem box17503_15_gram374_run0_eq : (box17503_15_gram373_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram374_run0 := by decide +kernel

private theorem box17503_15_gram374_run : box17503_15_gram373_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram374_run0 :=
  box17503_15_gram374_run0_eq

private def box17503_15_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram374_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram374_left : Option (Grid 11) := box17503_15_gram374_leftRows.map Grid.ofRows
private theorem box17503_15_gram374_left_eq : splitChild? row17503Orientation.signs box17503_15_gram374_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram374_left := by decide +kernel

private def box17503_15_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram374_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram374_right : Option (Grid 11) := box17503_15_gram374_rightRows.map Grid.ofRows
private theorem box17503_15_gram374_right_eq : splitChild? row17503Orientation.signs box17503_15_gram374_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram374_right := by decide +kernel

private def box17503_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram374_left.bind (run row17503Orientation.signs 8 0x908375a19381512075a851a850a8a285918484a1a081))).map Grid.toRows)
private def box17503_15_gram375_run0 : Option (Grid 11) := box17503_15_gram375_run0Rows.map Grid.ofRows
private theorem box17503_15_gram375_run0_eq : (box17503_15_gram374_left.bind (run row17503Orientation.signs 8 0x908375a19381512075a851a850a8a285918484a1a081)) = box17503_15_gram375_run0 := by decide +kernel

private def box17503_15_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram375_run0.bind (run row17503Orientation.signs 3 0x908375a19381))).map Grid.toRows)
private def box17503_15_gram375_run8 : Option (Grid 11) := box17503_15_gram375_run8Rows.map Grid.ofRows
private theorem box17503_15_gram375_run8_eq : (box17503_15_gram375_run0.bind (run row17503Orientation.signs 3 0x908375a19381)) = box17503_15_gram375_run8 := by decide +kernel

private theorem box17503_15_gram375_run : box17503_15_gram374_left.bind (run row17503Orientation.signs 11 0x908375a19381512075a851a850a8a285918484a1a081) = box17503_15_gram375_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x908375a19381512075a851a850a8a285918484a1a081 box17503_15_gram375_run0_eq (box17503_15_gram375_run8_eq)

private def box17503_15_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram375_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram375_left : Option (Grid 11) := box17503_15_gram375_leftRows.map Grid.ofRows
private theorem box17503_15_gram375_left_eq : splitChild? row17503Orientation.signs box17503_15_gram375_run8 0 0 1 8 (165292165390749) false = box17503_15_gram375_left := by decide +kernel

private def box17503_15_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram375_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram375_right : Option (Grid 11) := box17503_15_gram375_rightRows.map Grid.ofRows
private theorem box17503_15_gram375_right_eq : splitChild? row17503Orientation.signs box17503_15_gram375_run8 0 0 1 8 (165292165390749) true = box17503_15_gram375_right := by decide +kernel

private def box17503_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram375_left.bind (run row17503Orientation.signs 8 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a193814381a25121a0a98053a851a850a85187918487a384a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram376_run0 : Option (Grid 11) := box17503_15_gram376_run0Rows.map Grid.ofRows
private theorem box17503_15_gram376_run0_eq : (box17503_15_gram375_left.bind (run row17503Orientation.signs 8 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a193814381a25121a0a98053a851a850a85187918487a384a190a1a981a381a0818031)) = box17503_15_gram376_run0 := by decide +kernel

private def box17503_15_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram376_run0.bind (run row17503Orientation.signs 8 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a193814381a25121a0a98053a851a850a85187))).map Grid.toRows)
private def box17503_15_gram376_run8 : Option (Grid 11) := box17503_15_gram376_run8Rows.map Grid.ofRows
private theorem box17503_15_gram376_run8_eq : (box17503_15_gram376_run0.bind (run row17503Orientation.signs 8 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a193814381a25121a0a98053a851a850a85187)) = box17503_15_gram376_run8 := by decide +kernel

private def box17503_15_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram376_run8.bind (run row17503Orientation.signs 8 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a19381))).map Grid.toRows)
private def box17503_15_gram376_run16 : Option (Grid 11) := box17503_15_gram376_run16Rows.map Grid.ofRows
private theorem box17503_15_gram376_run16_eq : (box17503_15_gram376_run8.bind (run row17503Orientation.signs 8 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a19381)) = box17503_15_gram376_run16 := by decide +kernel

private def box17503_15_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram376_run16.bind (run row17503Orientation.signs 8 0x5092958292a190a1a2518231502121a0a980321021a9))).map Grid.toRows)
private def box17503_15_gram376_run24 : Option (Grid 11) := box17503_15_gram376_run24Rows.map Grid.ofRows
private theorem box17503_15_gram376_run24_eq : (box17503_15_gram376_run16.bind (run row17503Orientation.signs 8 0x5092958292a190a1a2518231502121a0a980321021a9)) = box17503_15_gram376_run24 := by decide +kernel

private def box17503_15_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram376_run24.bind (run row17503Orientation.signs 3 0x5092958292a1))).map Grid.toRows)
private def box17503_15_gram376_run32 : Option (Grid 11) := box17503_15_gram376_run32Rows.map Grid.ofRows
private theorem box17503_15_gram376_run32_eq : (box17503_15_gram376_run24.bind (run row17503Orientation.signs 3 0x5092958292a1)) = box17503_15_gram376_run32 := by decide +kernel

private theorem box17503_15_gram376_run : box17503_15_gram375_left.bind (run row17503Orientation.signs 35 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a193814381a25121a0a98053a851a850a85187918487a384a190a1a981a381a0818031) = box17503_15_gram376_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a193814381a25121a0a98053a851a850a85187918487a384a190a1a981a381a0818031 box17503_15_gram376_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a193814381a25121a0a98053a851a850a85187 box17503_15_gram376_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a19381 box17503_15_gram376_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x5092958292a190a1a2518231502121a0a980321021a9 box17503_15_gram376_run24_eq (box17503_15_gram376_run32_eq))))

def box17503_15_gram376 : Tree 11 := .close 35 0x5092958292a190a1a2518231502121a0a980321021a9927682a5954397a154a172a190a193814381a25121a0a98053a851a850a85187918487a384a190a1a981a381a0818031
private theorem box17503_15_gram376_checked : box17503_15_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram375_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram376_run (by decide +kernel)

private def box17503_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram375_right.bind (run row17503Orientation.signs 8 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251a98051a84381908121a0512053a850a8918484a190a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram377_run0 : Option (Grid 11) := box17503_15_gram377_run0Rows.map Grid.ofRows
private theorem box17503_15_gram377_run0_eq : (box17503_15_gram375_right.bind (run row17503Orientation.signs 8 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251a98051a84381908121a0512053a850a8918484a190a1a981a3819381a0818031)) = box17503_15_gram377_run0 := by decide +kernel

private def box17503_15_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram377_run0.bind (run row17503Orientation.signs 8 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251a98051a84381908121a0512053a850a8))).map Grid.toRows)
private def box17503_15_gram377_run8 : Option (Grid 11) := box17503_15_gram377_run8Rows.map Grid.ofRows
private theorem box17503_15_gram377_run8_eq : (box17503_15_gram377_run0.bind (run row17503Orientation.signs 8 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251a98051a84381908121a0512053a850a8)) = box17503_15_gram377_run8 := by decide +kernel

private def box17503_15_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram377_run8.bind (run row17503Orientation.signs 8 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251))).map Grid.toRows)
private def box17503_15_gram377_run16 : Option (Grid 11) := box17503_15_gram377_run16Rows.map Grid.ofRows
private theorem box17503_15_gram377_run16_eq : (box17503_15_gram377_run8.bind (run row17503Orientation.signs 8 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251)) = box17503_15_gram377_run16 := by decide +kernel

private def box17503_15_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram377_run16.bind (run row17503Orientation.signs 8 0x5092958292a1a2518231502121a051203210))).map Grid.toRows)
private def box17503_15_gram377_run24 : Option (Grid 11) := box17503_15_gram377_run24Rows.map Grid.ofRows
private theorem box17503_15_gram377_run24_eq : (box17503_15_gram377_run16.bind (run row17503Orientation.signs 8 0x5092958292a1a2518231502121a051203210)) = box17503_15_gram377_run24 := by decide +kernel

private def box17503_15_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram377_run24.bind (run row17503Orientation.signs 1 0x5092))).map Grid.toRows)
private def box17503_15_gram377_run32 : Option (Grid 11) := box17503_15_gram377_run32Rows.map Grid.ofRows
private theorem box17503_15_gram377_run32_eq : (box17503_15_gram377_run24.bind (run row17503Orientation.signs 1 0x5092)) = box17503_15_gram377_run32 := by decide +kernel

private theorem box17503_15_gram377_run : box17503_15_gram375_right.bind (run row17503Orientation.signs 33 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251a98051a84381908121a0512053a850a8918484a190a1a981a3819381a0818031) = box17503_15_gram377_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251a98051a84381908121a0512053a850a8918484a190a1a981a3819381a0818031 box17503_15_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251a98051a84381908121a0512053a850a8 box17503_15_gram377_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251 box17503_15_gram377_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x5092958292a1a2518231502121a051203210 box17503_15_gram377_run24_eq (box17503_15_gram377_run32_eq))))

def box17503_15_gram377 : Tree 11 := .close 33 0x5092958292a1a2518231502121a05120321021a9927682a5954397a154a172a1a251a98051a84381908121a0512053a850a8918484a190a1a981a3819381a0818031
private theorem box17503_15_gram377_checked : box17503_15_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram375_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram377_run (by decide +kernel)

def box17503_15_gram375 : Tree 11 := .split 11 0x908375a19381512075a851a850a8a285918484a1a081 1 8 (165292165390749) box17503_15_gram376 box17503_15_gram377
private theorem box17503_15_gram375_checked : box17503_15_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram374_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram375_run box17503_15_gram375_left_eq box17503_15_gram375_right_eq box17503_15_gram376_checked box17503_15_gram377_checked

private def box17503_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram374_right.bind (run row17503Orientation.signs 7 0x75a1a25151a8518353a89184a381))).map Grid.toRows)
private def box17503_15_gram378_run0 : Option (Grid 11) := box17503_15_gram378_run0Rows.map Grid.ofRows
private theorem box17503_15_gram378_run0_eq : (box17503_15_gram374_right.bind (run row17503Orientation.signs 7 0x75a1a25151a8518353a89184a381)) = box17503_15_gram378_run0 := by decide +kernel

private theorem box17503_15_gram378_run : box17503_15_gram374_right.bind (run row17503Orientation.signs 7 0x75a1a25151a8518353a89184a381) = box17503_15_gram378_run0 :=
  box17503_15_gram378_run0_eq

private def box17503_15_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram378_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram378_left : Option (Grid 11) := box17503_15_gram378_leftRows.map Grid.ofRows
private theorem box17503_15_gram378_left_eq : splitChild? row17503Orientation.signs box17503_15_gram378_run0 0 0 1 8 (165292165390749) false = box17503_15_gram378_left := by decide +kernel

private def box17503_15_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram378_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram378_right : Option (Grid 11) := box17503_15_gram378_rightRows.map Grid.ofRows
private theorem box17503_15_gram378_right_eq : splitChild? row17503Orientation.signs box17503_15_gram378_run0 0 0 1 8 (165292165390749) true = box17503_15_gram378_right := by decide +kernel

private def box17503_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram378_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a98051a89184908384a19381a0818031))).map Grid.toRows)
private def box17503_15_gram379_run0 : Option (Grid 11) := box17503_15_gram379_run0Rows.map Grid.ofRows
private theorem box17503_15_gram379_run0_eq : (box17503_15_gram378_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a98051a89184908384a19381a0818031)) = box17503_15_gram379_run0 := by decide +kernel

private def box17503_15_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram379_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0))).map Grid.toRows)
private def box17503_15_gram379_run8 : Option (Grid 11) := box17503_15_gram379_run8Rows.map Grid.ofRows
private theorem box17503_15_gram379_run8_eq : (box17503_15_gram379_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0)) = box17503_15_gram379_run8 := by decide +kernel

private def box17503_15_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram379_run8.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_15_gram379_run16 : Option (Grid 11) := box17503_15_gram379_run16Rows.map Grid.ofRows
private theorem box17503_15_gram379_run16_eq : (box17503_15_gram379_run8.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_15_gram379_run16 := by decide +kernel

private theorem box17503_15_gram379_run : box17503_15_gram378_left.bind (run row17503Orientation.signs 19 0x21a921a772969276a28597a192a1a251725182a021a0a98051a89184908384a19381a0818031) = box17503_15_gram379_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a921a772969276a28597a192a1a251725182a021a0a98051a89184908384a19381a0818031 box17503_15_gram379_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a772969276a28597a192a1a251725182a021a0 box17503_15_gram379_run8_eq (box17503_15_gram379_run16_eq))

def box17503_15_gram379 : Tree 11 := .close 19 0x21a921a772969276a28597a192a1a251725182a021a0a98051a89184908384a19381a0818031
private theorem box17503_15_gram379_checked : box17503_15_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram378_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram379_run (by decide +kernel)

private def box17503_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram378_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0a980512021a99276a285908497a190a17251a941904182a021a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram380_run0 : Option (Grid 11) := box17503_15_gram380_run0Rows.map Grid.ofRows
private theorem box17503_15_gram380_run0_eq : (box17503_15_gram378_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0a980512021a99276a285908497a190a17251a941904182a021a051a850a8918484a1a0818031)) = box17503_15_gram380_run0 := by decide +kernel

private def box17503_15_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram380_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0a980512021a99276a285908497a190a17251a9419041))).map Grid.toRows)
private def box17503_15_gram380_run8 : Option (Grid 11) := box17503_15_gram380_run8Rows.map Grid.ofRows
private theorem box17503_15_gram380_run8_eq : (box17503_15_gram380_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0a980512021a99276a285908497a190a17251a9419041)) = box17503_15_gram380_run8 := by decide +kernel

private def box17503_15_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram380_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0a980512021a9))).map Grid.toRows)
private def box17503_15_gram380_run16 : Option (Grid 11) := box17503_15_gram380_run16Rows.map Grid.ofRows
private theorem box17503_15_gram380_run16_eq : (box17503_15_gram380_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0a980512021a9)) = box17503_15_gram380_run16 := by decide +kernel

private theorem box17503_15_gram380_run : box17503_15_gram378_right.bind (run row17503Orientation.signs 24 0x92a1a291a251a92121a0a980512021a99276a285908497a190a17251a941904182a021a051a850a8918484a1a0818031) = box17503_15_gram380_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x92a1a291a251a92121a0a980512021a99276a285908497a190a17251a941904182a021a051a850a8918484a1a0818031 box17503_15_gram380_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x92a1a291a251a92121a0a980512021a99276a285908497a190a17251a9419041 box17503_15_gram380_run8_eq (box17503_15_gram380_run16_eq))

def box17503_15_gram380 : Tree 11 := .close 24 0x92a1a291a251a92121a0a980512021a99276a285908497a190a17251a941904182a021a051a850a8918484a1a0818031
private theorem box17503_15_gram380_checked : box17503_15_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram378_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram380_run (by decide +kernel)

def box17503_15_gram378 : Tree 11 := .split 7 0x75a1a25151a8518353a89184a381 1 8 (165292165390749) box17503_15_gram379 box17503_15_gram380
private theorem box17503_15_gram378_checked : box17503_15_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram374_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram378_run box17503_15_gram378_left_eq box17503_15_gram378_right_eq box17503_15_gram379_checked box17503_15_gram380_checked

def box17503_15_gram374 : Tree 11 := .split 1 0xa041 8 10 (-139702372770378) box17503_15_gram375 box17503_15_gram378
private theorem box17503_15_gram374_checked : box17503_15_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram373_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram374_run box17503_15_gram374_left_eq box17503_15_gram374_right_eq box17503_15_gram375_checked box17503_15_gram378_checked

private theorem box17503_15_gram381_run : box17503_15_gram373_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram373_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram373_right

private def box17503_15_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram373_right 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram381_left : Option (Grid 11) := box17503_15_gram381_leftRows.map Grid.ofRows
private theorem box17503_15_gram381_left_eq : splitChild? row17503Orientation.signs box17503_15_gram373_right 0 0 8 10 (-139702372770378) false = box17503_15_gram381_left := by decide +kernel

private def box17503_15_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram373_right 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram381_right : Option (Grid 11) := box17503_15_gram381_rightRows.map Grid.ofRows
private theorem box17503_15_gram381_right_eq : splitChild? row17503Orientation.signs box17503_15_gram373_right 0 0 8 10 (-139702372770378) true = box17503_15_gram381_right := by decide +kernel

private def box17503_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram381_left.bind (run row17503Orientation.signs 5 0xa041904191a882a5a285))).map Grid.toRows)
private def box17503_15_gram382_run0 : Option (Grid 11) := box17503_15_gram382_run0Rows.map Grid.ofRows
private theorem box17503_15_gram382_run0_eq : (box17503_15_gram381_left.bind (run row17503Orientation.signs 5 0xa041904191a882a5a285)) = box17503_15_gram382_run0 := by decide +kernel

private theorem box17503_15_gram382_run : box17503_15_gram381_left.bind (run row17503Orientation.signs 5 0xa041904191a882a5a285) = box17503_15_gram382_run0 :=
  box17503_15_gram382_run0_eq

private def box17503_15_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram382_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram382_left : Option (Grid 11) := box17503_15_gram382_leftRows.map Grid.ofRows
private theorem box17503_15_gram382_left_eq : splitChild? row17503Orientation.signs box17503_15_gram382_run0 0 0 1 8 (165292165390749) false = box17503_15_gram382_left := by decide +kernel

private def box17503_15_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram382_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram382_right : Option (Grid 11) := box17503_15_gram382_rightRows.map Grid.ofRows
private theorem box17503_15_gram382_right_eq : splitChild? row17503Orientation.signs box17503_15_gram382_run0 0 0 1 8 (165292165390749) true = box17503_15_gram382_right := by decide +kernel

private def box17503_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram382_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a25182a021a0a98051a8a28587a1908182a0512050a887a390a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram383_run0 : Option (Grid 11) := box17503_15_gram383_run0Rows.map Grid.ofRows
private theorem box17503_15_gram383_run0_eq : (box17503_15_gram382_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a25182a021a0a98051a8a28587a1908182a0512050a887a390a1a981a381a0818031)) = box17503_15_gram383_run0 := by decide +kernel

private def box17503_15_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram383_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a25182a021a0a98051a8a28587a1908182a0))).map Grid.toRows)
private def box17503_15_gram383_run8 : Option (Grid 11) := box17503_15_gram383_run8Rows.map Grid.ofRows
private theorem box17503_15_gram383_run8_eq : (box17503_15_gram383_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a25182a021a0a98051a8a28587a1908182a0)) = box17503_15_gram383_run8 := by decide +kernel

private def box17503_15_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram383_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a251))).map Grid.toRows)
private def box17503_15_gram383_run16 : Option (Grid 11) := box17503_15_gram383_run16Rows.map Grid.ofRows
private theorem box17503_15_gram383_run16_eq : (box17503_15_gram383_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a251)) = box17503_15_gram383_run16 := by decide +kernel

private def box17503_15_gram383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram383_run16.bind (run row17503Orientation.signs 2 0x219882a7))).map Grid.toRows)
private def box17503_15_gram383_run24 : Option (Grid 11) := box17503_15_gram383_run24Rows.map Grid.ofRows
private theorem box17503_15_gram383_run24_eq : (box17503_15_gram383_run16.bind (run row17503Orientation.signs 2 0x219882a7)) = box17503_15_gram383_run24 := by decide +kernel

private theorem box17503_15_gram383_run : box17503_15_gram382_left.bind (run row17503Orientation.signs 26 0x219882a721a772969276a28597a192a172a1a25182a021a0a98051a8a28587a1908182a0512050a887a390a1a981a381a0818031) = box17503_15_gram383_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x219882a721a772969276a28597a192a172a1a25182a021a0a98051a8a28587a1908182a0512050a887a390a1a981a381a0818031 box17503_15_gram383_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x219882a721a772969276a28597a192a172a1a25182a021a0a98051a8a28587a1908182a0 box17503_15_gram383_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x219882a721a772969276a28597a192a172a1a251 box17503_15_gram383_run16_eq (box17503_15_gram383_run24_eq)))

def box17503_15_gram383 : Tree 11 := .close 26 0x219882a721a772969276a28597a192a172a1a25182a021a0a98051a8a28587a1908182a0512050a887a390a1a981a381a0818031
private theorem box17503_15_gram383_checked : box17503_15_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram382_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram383_run (by decide +kernel)

private def box17503_15_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram382_right.bind (run row17503Orientation.signs 8 0xa0414031512050a8438184a1a08184318031))).map Grid.toRows)
private def box17503_15_gram384_run0 : Option (Grid 11) := box17503_15_gram384_run0Rows.map Grid.ofRows
private theorem box17503_15_gram384_run0_eq : (box17503_15_gram382_right.bind (run row17503Orientation.signs 8 0xa0414031512050a8438184a1a08184318031)) = box17503_15_gram384_run0 := by decide +kernel

private def box17503_15_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram384_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram384_run8 : Option (Grid 11) := box17503_15_gram384_run8Rows.map Grid.ofRows
private theorem box17503_15_gram384_run8_eq : (box17503_15_gram384_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram384_run8 := by decide +kernel

private theorem box17503_15_gram384_run : box17503_15_gram382_right.bind (run row17503Orientation.signs 9 0xa0414031512050a8438184a1a08184318031) = box17503_15_gram384_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031512050a8438184a1a08184318031 box17503_15_gram384_run0_eq (box17503_15_gram384_run8_eq)

private def box17503_15_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram384_run8 0 0 1 10 (72169850332888) false).map Grid.toRows)
private def box17503_15_gram384_left : Option (Grid 11) := box17503_15_gram384_leftRows.map Grid.ofRows
private theorem box17503_15_gram384_left_eq : splitChild? row17503Orientation.signs box17503_15_gram384_run8 0 0 1 10 (72169850332888) false = box17503_15_gram384_left := by decide +kernel

private def box17503_15_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram384_run8 0 0 1 10 (72169850332888) true).map Grid.toRows)
private def box17503_15_gram384_right : Option (Grid 11) := box17503_15_gram384_rightRows.map Grid.ofRows
private theorem box17503_15_gram384_right_eq : splitChild? row17503Orientation.signs box17503_15_gram384_run8 0 0 1 10 (72169850332888) true = box17503_15_gram384_right := by decide +kernel

private def box17503_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram384_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a251a94121a051a89184a081))).map Grid.toRows)
private def box17503_15_gram385_run0 : Option (Grid 11) := box17503_15_gram385_run0Rows.map Grid.ofRows
private theorem box17503_15_gram385_run0_eq : (box17503_15_gram384_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a172a1a251a94121a051a89184a081)) = box17503_15_gram385_run0 := by decide +kernel

private def box17503_15_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram385_run0.bind (run row17503Orientation.signs 6 0xa52121a05120a21021a99276))).map Grid.toRows)
private def box17503_15_gram385_run8 : Option (Grid 11) := box17503_15_gram385_run8Rows.map Grid.ofRows
private theorem box17503_15_gram385_run8_eq : (box17503_15_gram385_run0.bind (run row17503Orientation.signs 6 0xa52121a05120a21021a99276)) = box17503_15_gram385_run8 := by decide +kernel

private theorem box17503_15_gram385_run : box17503_15_gram384_left.bind (run row17503Orientation.signs 14 0xa52121a05120a21021a9927697a172a1a251a94121a051a89184a081) = box17503_15_gram385_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa52121a05120a21021a9927697a172a1a251a94121a051a89184a081 box17503_15_gram385_run0_eq (box17503_15_gram385_run8_eq)

def box17503_15_gram385 : Tree 11 := .close 14 0xa52121a05120a21021a9927697a172a1a251a94121a051a89184a081
private theorem box17503_15_gram385_checked : box17503_15_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram384_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram385_run (by decide +kernel)

private def box17503_15_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram384_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a285824372a142a1a25142a021a0321051a897a1a251a94121a0512091a851a850a8a081))).map Grid.toRows)
private def box17503_15_gram386_run0 : Option (Grid 11) := box17503_15_gram386_run0Rows.map Grid.ofRows
private theorem box17503_15_gram386_run0_eq : (box17503_15_gram384_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a285824372a142a1a25142a021a0321051a897a1a251a94121a0512091a851a850a8a081)) = box17503_15_gram386_run0 := by decide +kernel

private def box17503_15_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram386_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a285824372a142a1a25142a021a0321051a897a1))).map Grid.toRows)
private def box17503_15_gram386_run8 : Option (Grid 11) := box17503_15_gram386_run8Rows.map Grid.ofRows
private theorem box17503_15_gram386_run8_eq : (box17503_15_gram386_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a285824372a142a1a25142a021a0321051a897a1)) = box17503_15_gram386_run8 := by decide +kernel

private def box17503_15_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram386_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a2858243))).map Grid.toRows)
private def box17503_15_gram386_run16 : Option (Grid 11) := box17503_15_gram386_run16Rows.map Grid.ofRows
private theorem box17503_15_gram386_run16_eq : (box17503_15_gram386_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a2858243)) = box17503_15_gram386_run16 := by decide +kernel

private theorem box17503_15_gram386_run : box17503_15_gram384_right.bind (run row17503Orientation.signs 24 0xa25121a05120a21021a99276a285824372a142a1a25142a021a0321051a897a1a251a94121a0512091a851a850a8a081) = box17503_15_gram386_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa25121a05120a21021a99276a285824372a142a1a25142a021a0321051a897a1a251a94121a0512091a851a850a8a081 box17503_15_gram386_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a05120a21021a99276a285824372a142a1a25142a021a0321051a897a1 box17503_15_gram386_run8_eq (box17503_15_gram386_run16_eq))

def box17503_15_gram386 : Tree 11 := .close 24 0xa25121a05120a21021a99276a285824372a142a1a25142a021a0321051a897a1a251a94121a0512091a851a850a8a081
private theorem box17503_15_gram386_checked : box17503_15_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram384_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram386_run (by decide +kernel)

def box17503_15_gram384 : Tree 11 := .split 9 0xa0414031512050a8438184a1a08184318031 1 10 (72169850332888) box17503_15_gram385 box17503_15_gram386
private theorem box17503_15_gram384_checked : box17503_15_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram382_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram384_run box17503_15_gram384_left_eq box17503_15_gram384_right_eq box17503_15_gram385_checked box17503_15_gram386_checked

def box17503_15_gram382 : Tree 11 := .split 5 0xa041904191a882a5a285 1 8 (165292165390749) box17503_15_gram383 box17503_15_gram384
private theorem box17503_15_gram382_checked : box17503_15_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram381_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram382_run box17503_15_gram382_left_eq box17503_15_gram382_right_eq box17503_15_gram383_checked box17503_15_gram384_checked

private def box17503_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram381_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram387_run0 : Option (Grid 11) := box17503_15_gram387_run0Rows.map Grid.ofRows
private theorem box17503_15_gram387_run0_eq : (box17503_15_gram381_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram387_run0 := by decide +kernel

private theorem box17503_15_gram387_run : box17503_15_gram381_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram387_run0 :=
  box17503_15_gram387_run0_eq

private def box17503_15_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram387_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram387_left : Option (Grid 11) := box17503_15_gram387_leftRows.map Grid.ofRows
private theorem box17503_15_gram387_left_eq : splitChild? row17503Orientation.signs box17503_15_gram387_run0 0 0 1 8 (165292165390749) false = box17503_15_gram387_left := by decide +kernel

private def box17503_15_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram387_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram387_right : Option (Grid 11) := box17503_15_gram387_rightRows.map Grid.ofRows
private theorem box17503_15_gram387_right_eq : splitChild? row17503Orientation.signs box17503_15_gram387_run0 0 0 1 8 (165292165390749) true = box17503_15_gram387_right := by decide +kernel

private def box17503_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram387_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a980215051a89084518387a190a14081904153a850a8918487a384a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram388_run0 : Option (Grid 11) := box17503_15_gram388_run0Rows.map Grid.ofRows
private theorem box17503_15_gram388_run0_eq : (box17503_15_gram387_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a980215051a89084518387a190a14081904153a850a8918487a384a1a981a381a0818031)) = box17503_15_gram388_run0 := by decide +kernel

private def box17503_15_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram388_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a980215051a89084518387a190a14081904153a8))).map Grid.toRows)
private def box17503_15_gram388_run8 : Option (Grid 11) := box17503_15_gram388_run8Rows.map Grid.ofRows
private theorem box17503_15_gram388_run8_eq : (box17503_15_gram388_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a980215051a89084518387a190a14081904153a8)) = box17503_15_gram388_run8 := by decide +kernel

private def box17503_15_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram388_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a9802150))).map Grid.toRows)
private def box17503_15_gram388_run16 : Option (Grid 11) := box17503_15_gram388_run16Rows.map Grid.ofRows
private theorem box17503_15_gram388_run16_eq : (box17503_15_gram388_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a9802150)) = box17503_15_gram388_run16 := by decide +kernel

private def box17503_15_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram388_run16.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28592a1a2517251))).map Grid.toRows)
private def box17503_15_gram388_run24 : Option (Grid 11) := box17503_15_gram388_run24Rows.map Grid.ofRows
private theorem box17503_15_gram388_run24_eq : (box17503_15_gram388_run16.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28592a1a2517251)) = box17503_15_gram388_run24 := by decide +kernel

private def box17503_15_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram388_run24.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_15_gram388_run32 : Option (Grid 11) := box17503_15_gram388_run32Rows.map Grid.ofRows
private theorem box17503_15_gram388_run32_eq : (box17503_15_gram388_run24.bind (run row17503Orientation.signs 1 0x2198)) = box17503_15_gram388_run32 := by decide +kernel

private theorem box17503_15_gram388_run : box17503_15_gram387_left.bind (run row17503Orientation.signs 33 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a980215051a89084518387a190a14081904153a850a8918487a384a1a981a381a0818031) = box17503_15_gram388_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a980215051a89084518387a190a14081904153a850a8918487a384a1a981a381a0818031 box17503_15_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a980215051a89084518387a190a14081904153a8 box17503_15_gram388_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a9802150 box17503_15_gram388_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x219882a721a772969276a28592a1a2517251 box17503_15_gram388_run24_eq (box17503_15_gram388_run32_eq))))

def box17503_15_gram388 : Tree 11 := .close 33 0x219882a721a772969276a28592a1a251725182a021a082a597a175a1a251a980215051a89084518387a190a14081904153a850a8918487a384a1a981a381a0818031
private theorem box17503_15_gram388_checked : box17503_15_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram387_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram388_run (by decide +kernel)

private def box17503_15_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram387_right.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081a25151a8908490a193814381a941904121a0512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram389_run0 : Option (Grid 11) := box17503_15_gram389_run0Rows.map Grid.ofRows
private theorem box17503_15_gram389_run0_eq : (box17503_15_gram387_right.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081a25151a8908490a193814381a941904121a0512050a8918484a140a1a0818031)) = box17503_15_gram389_run0 := by decide +kernel

private def box17503_15_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram389_run0.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081a25151a8908490a193814381a9419041))).map Grid.toRows)
private def box17503_15_gram389_run8 : Option (Grid 11) := box17503_15_gram389_run8Rows.map Grid.ofRows
private theorem box17503_15_gram389_run8_eq : (box17503_15_gram389_run0.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081a25151a8908490a193814381a9419041)) = box17503_15_gram389_run8 := by decide +kernel

private def box17503_15_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram389_run8.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081))).map Grid.toRows)
private def box17503_15_gram389_run16 : Option (Grid 11) := box17503_15_gram389_run16Rows.map Grid.ofRows
private theorem box17503_15_gram389_run16_eq : (box17503_15_gram389_run8.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081)) = box17503_15_gram389_run16 := by decide +kernel

private def box17503_15_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram389_run16.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251))).map Grid.toRows)
private def box17503_15_gram389_run24 : Option (Grid 11) := box17503_15_gram389_run24Rows.map Grid.ofRows
private theorem box17503_15_gram389_run24_eq : (box17503_15_gram389_run16.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251)) = box17503_15_gram389_run24 := by decide +kernel

private def box17503_15_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram389_run24.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0))).map Grid.toRows)
private def box17503_15_gram389_run32 : Option (Grid 11) := box17503_15_gram389_run32Rows.map Grid.ofRows
private theorem box17503_15_gram389_run32_eq : (box17503_15_gram389_run24.bind (run row17503Orientation.signs 8 0x32949384849342934392934292a142a1a25121a0)) = box17503_15_gram389_run32 := by decide +kernel

private def box17503_15_gram389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram389_run32.bind (run row17503Orientation.signs 2 0x32949384))).map Grid.toRows)
private def box17503_15_gram389_run40 : Option (Grid 11) := box17503_15_gram389_run40Rows.map Grid.ofRows
private theorem box17503_15_gram389_run40_eq : (box17503_15_gram389_run32.bind (run row17503Orientation.signs 2 0x32949384)) = box17503_15_gram389_run40 := by decide +kernel

private theorem box17503_15_gram389_run : box17503_15_gram387_right.bind (run row17503Orientation.signs 42 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081a25151a8908490a193814381a941904121a0512050a8918484a140a1a0818031) = box17503_15_gram389_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081a25151a8908490a193814381a941904121a0512050a8918484a140a1a0818031 box17503_15_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081a25151a8908490a193814381a9419041 box17503_15_gram389_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081 box17503_15_gram389_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251 box17503_15_gram389_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x32949384849342934392934292a142a1a25121a0 box17503_15_gram389_run32_eq (box17503_15_gram389_run40_eq)))))

def box17503_15_gram389 : Tree 11 := .close 42 0x32949384849342934392934292a142a1a25121a0321021a942989276a28597a192a1a251725182a042a021a0a98082a575a19081a25151a8908490a193814381a941904121a0512050a8918484a140a1a0818031
private theorem box17503_15_gram389_checked : box17503_15_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram387_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram389_run (by decide +kernel)

def box17503_15_gram387 : Tree 11 := .split 1 0xa041 1 8 (165292165390749) box17503_15_gram388 box17503_15_gram389
private theorem box17503_15_gram387_checked : box17503_15_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram381_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram387_run box17503_15_gram387_left_eq box17503_15_gram387_right_eq box17503_15_gram388_checked box17503_15_gram389_checked

def box17503_15_gram381 : Tree 11 := .split 0 0x0 8 10 (-139702372770378) box17503_15_gram382 box17503_15_gram387
private theorem box17503_15_gram381_checked : box17503_15_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram373_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram381_run box17503_15_gram381_left_eq box17503_15_gram381_right_eq box17503_15_gram382_checked box17503_15_gram387_checked

def box17503_15_gram373 : Tree 11 := .split 4 0x4031438184a18031 1 10 (66030530111298) box17503_15_gram374 box17503_15_gram381
private theorem box17503_15_gram373_checked : box17503_15_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram372_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram373_run box17503_15_gram373_left_eq box17503_15_gram373_right_eq box17503_15_gram374_checked box17503_15_gram381_checked

private def box17503_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram372_right.bind (run row17503Orientation.signs 4 0x9041403143818431))).map Grid.toRows)
private def box17503_15_gram390_run0 : Option (Grid 11) := box17503_15_gram390_run0Rows.map Grid.ofRows
private theorem box17503_15_gram390_run0_eq : (box17503_15_gram372_right.bind (run row17503Orientation.signs 4 0x9041403143818431)) = box17503_15_gram390_run0 := by decide +kernel

private theorem box17503_15_gram390_run : box17503_15_gram372_right.bind (run row17503Orientation.signs 4 0x9041403143818431) = box17503_15_gram390_run0 :=
  box17503_15_gram390_run0_eq

private def box17503_15_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram390_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram390_left : Option (Grid 11) := box17503_15_gram390_leftRows.map Grid.ofRows
private theorem box17503_15_gram390_left_eq : splitChild? row17503Orientation.signs box17503_15_gram390_run0 0 0 1 10 (66030530111298) false = box17503_15_gram390_left := by decide +kernel

private def box17503_15_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram390_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram390_right : Option (Grid 11) := box17503_15_gram390_rightRows.map Grid.ofRows
private theorem box17503_15_gram390_right_eq : splitChild? row17503Orientation.signs box17503_15_gram390_run0 0 0 1 10 (66030530111298) true = box17503_15_gram390_right := by decide +kernel

private def box17503_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram390_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_15_gram391_run0 : Option (Grid 11) := box17503_15_gram391_run0Rows.map Grid.ofRows
private theorem box17503_15_gram391_run0_eq : (box17503_15_gram390_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_15_gram391_run0 := by decide +kernel

private theorem box17503_15_gram391_run : box17503_15_gram390_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_15_gram391_run0 :=
  box17503_15_gram391_run0_eq

private def box17503_15_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram391_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram391_left : Option (Grid 11) := box17503_15_gram391_leftRows.map Grid.ofRows
private theorem box17503_15_gram391_left_eq : splitChild? row17503Orientation.signs box17503_15_gram391_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram391_left := by decide +kernel

private def box17503_15_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram391_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram391_right : Option (Grid 11) := box17503_15_gram391_rightRows.map Grid.ofRows
private theorem box17503_15_gram391_right_eq : splitChild? row17503Orientation.signs box17503_15_gram391_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram391_right := by decide +kernel

private def box17503_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram391_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1))).map Grid.toRows)
private def box17503_15_gram392_run0 : Option (Grid 11) := box17503_15_gram392_run0Rows.map Grid.ofRows
private theorem box17503_15_gram392_run0_eq : (box17503_15_gram391_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1)) = box17503_15_gram392_run0 := by decide +kernel

private theorem box17503_15_gram392_run : box17503_15_gram391_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1) = box17503_15_gram392_run0 :=
  box17503_15_gram392_run0_eq

private def box17503_15_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram392_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram392_left : Option (Grid 11) := box17503_15_gram392_leftRows.map Grid.ofRows
private theorem box17503_15_gram392_left_eq : splitChild? row17503Orientation.signs box17503_15_gram392_run0 0 0 1 8 (189161105121101) false = box17503_15_gram392_left := by decide +kernel

private def box17503_15_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram392_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram392_right : Option (Grid 11) := box17503_15_gram392_rightRows.map Grid.ofRows
private theorem box17503_15_gram392_right_eq : splitChild? row17503Orientation.signs box17503_15_gram392_run0 0 0 1 8 (189161105121101) true = box17503_15_gram392_right := by decide +kernel

private def box17503_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram392_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120321050a8908490a14381a041403121a0a98051a8918484a140a14381a0818031))).map Grid.toRows)
private def box17503_15_gram393_run0 : Option (Grid 11) := box17503_15_gram393_run0Rows.map Grid.ofRows
private theorem box17503_15_gram393_run0_eq : (box17503_15_gram392_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120321050a8908490a14381a041403121a0a98051a8918484a140a14381a0818031)) = box17503_15_gram393_run0 := by decide +kernel

private def box17503_15_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram393_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120321050a8908490a14381a041403121a0))).map Grid.toRows)
private def box17503_15_gram393_run8 : Option (Grid 11) := box17503_15_gram393_run8Rows.map Grid.ofRows
private theorem box17503_15_gram393_run8_eq : (box17503_15_gram393_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120321050a8908490a14381a041403121a0)) = box17503_15_gram393_run8 := by decide +kernel

private def box17503_15_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram393_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120))).map Grid.toRows)
private def box17503_15_gram393_run16 : Option (Grid 11) := box17503_15_gram393_run16Rows.map Grid.ofRows
private theorem box17503_15_gram393_run16_eq : (box17503_15_gram393_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120)) = box17503_15_gram393_run16 := by decide +kernel

private def box17503_15_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram393_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296))).map Grid.toRows)
private def box17503_15_gram393_run24 : Option (Grid 11) := box17503_15_gram393_run24Rows.map Grid.ofRows
private theorem box17503_15_gram393_run24_eq : (box17503_15_gram393_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296)) = box17503_15_gram393_run24 := by decide +kernel

private def box17503_15_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram393_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1))).map Grid.toRows)
private def box17503_15_gram393_run32 : Option (Grid 11) := box17503_15_gram393_run32Rows.map Grid.ofRows
private theorem box17503_15_gram393_run32_eq : (box17503_15_gram393_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a1)) = box17503_15_gram393_run32 := by decide +kernel

private def box17503_15_gram393_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram393_run32.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_15_gram393_run40 : Option (Grid 11) := box17503_15_gram393_run40Rows.map Grid.ofRows
private theorem box17503_15_gram393_run40_eq : (box17503_15_gram393_run32.bind (run row17503Orientation.signs 1 0x2198)) = box17503_15_gram393_run40 := by decide +kernel

private theorem box17503_15_gram393_run : box17503_15_gram392_left.bind (run row17503Orientation.signs 41 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120321050a8908490a14381a041403121a0a98051a8918484a140a14381a0818031) = box17503_15_gram393_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120321050a8908490a14381a041403121a0a98051a8918484a140a14381a0818031 box17503_15_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120321050a8908490a14381a041403121a0 box17503_15_gram393_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120 box17503_15_gram393_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296 box17503_15_gram393_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a77296927682a5a285824392a172a1 box17503_15_gram393_run32_eq (box17503_15_gram393_run40_eq)))))

def box17503_15_gram393 : Tree 11 := .close 41 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a87296a28597a192a1a251823121a0a9805120321050a8908490a14381a041403121a0a98051a8918484a140a14381a0818031
private theorem box17503_15_gram393_checked : box17503_15_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram392_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram393_run (by decide +kernel)

private def box17503_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram392_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a9849184a084a08184318031))).map Grid.toRows)
private def box17503_15_gram394_run0 : Option (Grid 11) := box17503_15_gram394_run0Rows.map Grid.ofRows
private theorem box17503_15_gram394_run0_eq : (box17503_15_gram392_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a9849184a084a08184318031)) = box17503_15_gram394_run0 := by decide +kernel

private def box17503_15_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram394_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_15_gram394_run8 : Option (Grid 11) := box17503_15_gram394_run8Rows.map Grid.ofRows
private theorem box17503_15_gram394_run8_eq : (box17503_15_gram394_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_15_gram394_run8 := by decide +kernel

private theorem box17503_15_gram394_run : box17503_15_gram392_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a9849184a084a08184318031) = box17503_15_gram394_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a9849184a084a08184318031 box17503_15_gram394_run0_eq (box17503_15_gram394_run8_eq)

def box17503_15_gram394 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a9849184a084a08184318031
private theorem box17503_15_gram394_checked : box17503_15_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram392_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram394_run (by decide +kernel)

def box17503_15_gram392 : Tree 11 := .split 5 0xa04140314381a28584a1 1 8 (189161105121101) box17503_15_gram393 box17503_15_gram394
private theorem box17503_15_gram392_checked : box17503_15_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram391_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram392_run box17503_15_gram392_left_eq box17503_15_gram392_right_eq box17503_15_gram393_checked box17503_15_gram394_checked

private def box17503_15_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram391_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_15_gram395_run0 : Option (Grid 11) := box17503_15_gram395_run0Rows.map Grid.ofRows
private theorem box17503_15_gram395_run0_eq : (box17503_15_gram391_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_15_gram395_run0 := by decide +kernel

private theorem box17503_15_gram395_run : box17503_15_gram391_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_15_gram395_run0 :=
  box17503_15_gram395_run0_eq

private def box17503_15_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram395_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram395_left : Option (Grid 11) := box17503_15_gram395_leftRows.map Grid.ofRows
private theorem box17503_15_gram395_left_eq : splitChild? row17503Orientation.signs box17503_15_gram395_run0 0 0 1 8 (189161105121101) false = box17503_15_gram395_left := by decide +kernel

private def box17503_15_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram395_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram395_right : Option (Grid 11) := box17503_15_gram395_rightRows.map Grid.ofRows
private theorem box17503_15_gram395_right_eq : splitChild? row17503Orientation.signs box17503_15_gram395_run0 0 0 1 8 (189161105121101) true = box17503_15_gram395_right := by decide +kernel

private def box17503_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram395_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980908475a190a1a251a041403151a8438121a0512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram396_run0 : Option (Grid 11) := box17503_15_gram396_run0Rows.map Grid.ofRows
private theorem box17503_15_gram396_run0_eq : (box17503_15_gram395_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980908475a190a1a251a041403151a8438121a0512050a8918484a140a1a0818031)) = box17503_15_gram396_run0 := by decide +kernel

private def box17503_15_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram396_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980908475a190a1a251a041403151a84381))).map Grid.toRows)
private def box17503_15_gram396_run8 : Option (Grid 11) := box17503_15_gram396_run8Rows.map Grid.ofRows
private theorem box17503_15_gram396_run8_eq : (box17503_15_gram396_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980908475a190a1a251a041403151a84381)) = box17503_15_gram396_run8 := by decide +kernel

private def box17503_15_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram396_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980))).map Grid.toRows)
private def box17503_15_gram396_run16 : Option (Grid 11) := box17503_15_gram396_run16Rows.map Grid.ofRows
private theorem box17503_15_gram396_run16_eq : (box17503_15_gram396_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a251725121a0a980)) = box17503_15_gram396_run16 := by decide +kernel

private def box17503_15_gram396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram396_run16.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_15_gram396_run24 : Option (Grid 11) := box17503_15_gram396_run24Rows.map Grid.ofRows
private theorem box17503_15_gram396_run24_eq : (box17503_15_gram396_run16.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_15_gram396_run24 := by decide +kernel

private theorem box17503_15_gram396_run : box17503_15_gram395_left.bind (run row17503Orientation.signs 27 0xa52121a05120a21021a9927697a1a251725121a0a980908475a190a1a251a041403151a8438121a0512050a8918484a140a1a0818031) = box17503_15_gram396_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa52121a05120a21021a9927697a1a251725121a0a980908475a190a1a251a041403151a8438121a0512050a8918484a140a1a0818031 box17503_15_gram396_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a9927697a1a251725121a0a980908475a190a1a251a041403151a84381 box17503_15_gram396_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a9927697a1a251725121a0a980 box17503_15_gram396_run16_eq (box17503_15_gram396_run24_eq)))

def box17503_15_gram396 : Tree 11 := .close 27 0xa52121a05120a21021a9927697a1a251725121a0a980908475a190a1a251a041403151a8438121a0512050a8918484a140a1a0818031
private theorem box17503_15_gram396_checked : box17503_15_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram395_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram396_run (by decide +kernel)

private def box17503_15_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram395_right.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0a980512053a851a850a893849184908484a190a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_15_gram397_run0 : Option (Grid 11) := box17503_15_gram397_run0Rows.map Grid.ofRows
private theorem box17503_15_gram397_run0_eq : (box17503_15_gram395_right.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0a980512053a851a850a893849184908484a190a140a1a3814381a08184318031)) = box17503_15_gram397_run0 := by decide +kernel

private def box17503_15_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram397_run0.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0a980512053a851a850a8938491849084))).map Grid.toRows)
private def box17503_15_gram397_run8 : Option (Grid 11) := box17503_15_gram397_run8Rows.map Grid.ofRows
private theorem box17503_15_gram397_run8_eq : (box17503_15_gram397_run0.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0a980512053a851a850a8938491849084)) = box17503_15_gram397_run8 := by decide +kernel

private def box17503_15_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram397_run8.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0))).map Grid.toRows)
private def box17503_15_gram397_run16 : Option (Grid 11) := box17503_15_gram397_run16Rows.map Grid.ofRows
private theorem box17503_15_gram397_run16_eq : (box17503_15_gram397_run8.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0)) = box17503_15_gram397_run16 := by decide +kernel

private def box17503_15_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram397_run16.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084))).map Grid.toRows)
private def box17503_15_gram397_run24 : Option (Grid 11) := box17503_15_gram397_run24Rows.map Grid.ofRows
private theorem box17503_15_gram397_run24_eq : (box17503_15_gram397_run16.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084)) = box17503_15_gram397_run24 := by decide +kernel

private def box17503_15_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram397_run24.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1))).map Grid.toRows)
private def box17503_15_gram397_run32 : Option (Grid 11) := box17503_15_gram397_run32Rows.map Grid.ofRows
private theorem box17503_15_gram397_run32_eq : (box17503_15_gram397_run24.bind (run row17503Orientation.signs 8 0xa092a052905292a1a271a251502121a050a87296927692a172a1)) = box17503_15_gram397_run32 := by decide +kernel

private def box17503_15_gram397_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram397_run32.bind (run row17503Orientation.signs 5 0xa092a052905292a1a271))).map Grid.toRows)
private def box17503_15_gram397_run40 : Option (Grid 11) := box17503_15_gram397_run40Rows.map Grid.ofRows
private theorem box17503_15_gram397_run40_eq : (box17503_15_gram397_run32.bind (run row17503Orientation.signs 5 0xa092a052905292a1a271)) = box17503_15_gram397_run40 := by decide +kernel

private theorem box17503_15_gram397_run : box17503_15_gram395_right.bind (run row17503Orientation.signs 45 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0a980512053a851a850a893849184908484a190a140a1a3814381a08184318031) = box17503_15_gram397_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0a980512053a851a850a893849184908484a190a140a1a3814381a08184318031 box17503_15_gram397_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0a980512053a851a850a8938491849084 box17503_15_gram397_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0 box17503_15_gram397_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084 box17503_15_gram397_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa092a052905292a1a271a251502121a050a87296927692a172a1 box17503_15_gram397_run32_eq (box17503_15_gram397_run40_eq)))))

def box17503_15_gram397 : Tree 11 := .close 45 0xa092a052905292a1a271a251502121a050a87296927692a172a1a251a041403121a0a98051a851989084954397a154a14381a251a041403121a0a980512053a851a850a893849184908484a190a140a1a3814381a08184318031
private theorem box17503_15_gram397_checked : box17503_15_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram395_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram397_run (by decide +kernel)

def box17503_15_gram395 : Tree 11 := .split 2 0xa94191a8 1 8 (189161105121101) box17503_15_gram396 box17503_15_gram397
private theorem box17503_15_gram395_checked : box17503_15_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram391_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram395_run box17503_15_gram395_left_eq box17503_15_gram395_right_eq box17503_15_gram396_checked box17503_15_gram397_checked

def box17503_15_gram391 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-139702372770378) box17503_15_gram392 box17503_15_gram395
private theorem box17503_15_gram391_checked : box17503_15_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram390_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram391_run box17503_15_gram391_left_eq box17503_15_gram391_right_eq box17503_15_gram392_checked box17503_15_gram395_checked

private def box17503_15_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram390_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_15_gram398_run0 : Option (Grid 11) := box17503_15_gram398_run0Rows.map Grid.ofRows
private theorem box17503_15_gram398_run0_eq : (box17503_15_gram390_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_15_gram398_run0 := by decide +kernel

private theorem box17503_15_gram398_run : box17503_15_gram390_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_15_gram398_run0 :=
  box17503_15_gram398_run0_eq

private def box17503_15_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram398_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram398_left : Option (Grid 11) := box17503_15_gram398_leftRows.map Grid.ofRows
private theorem box17503_15_gram398_left_eq : splitChild? row17503Orientation.signs box17503_15_gram398_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram398_left := by decide +kernel

private def box17503_15_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram398_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram398_right : Option (Grid 11) := box17503_15_gram398_rightRows.map Grid.ofRows
private theorem box17503_15_gram398_right_eq : splitChild? row17503Orientation.signs box17503_15_gram398_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram398_right := by decide +kernel

private def box17503_15_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram398_left.bind (run row17503Orientation.signs 8 0xa0414031321097a14381a94121a091a8a28584a1a081))).map Grid.toRows)
private def box17503_15_gram399_run0 : Option (Grid 11) := box17503_15_gram399_run0Rows.map Grid.ofRows
private theorem box17503_15_gram399_run0_eq : (box17503_15_gram398_left.bind (run row17503Orientation.signs 8 0xa0414031321097a14381a94121a091a8a28584a1a081)) = box17503_15_gram399_run0 := by decide +kernel

private def box17503_15_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram399_run0.bind (run row17503Orientation.signs 3 0xa04140313210))).map Grid.toRows)
private def box17503_15_gram399_run8 : Option (Grid 11) := box17503_15_gram399_run8Rows.map Grid.ofRows
private theorem box17503_15_gram399_run8_eq : (box17503_15_gram399_run0.bind (run row17503Orientation.signs 3 0xa04140313210)) = box17503_15_gram399_run8 := by decide +kernel

private theorem box17503_15_gram399_run : box17503_15_gram398_left.bind (run row17503Orientation.signs 11 0xa0414031321097a14381a94121a091a8a28584a1a081) = box17503_15_gram399_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0414031321097a14381a94121a091a8a28584a1a081 box17503_15_gram399_run0_eq (box17503_15_gram399_run8_eq)

private def box17503_15_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram399_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram399_left : Option (Grid 11) := box17503_15_gram399_leftRows.map Grid.ofRows
private theorem box17503_15_gram399_left_eq : splitChild? row17503Orientation.signs box17503_15_gram399_run8 0 0 1 8 (189161105121101) false = box17503_15_gram399_left := by decide +kernel

private def box17503_15_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram399_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram399_right : Option (Grid 11) := box17503_15_gram399_rightRows.map Grid.ofRows
private theorem box17503_15_gram399_right_eq : splitChild? row17503Orientation.signs box17503_15_gram399_run8 0 0 1 8 (189161105121101) true = box17503_15_gram399_right := by decide +kernel

private def box17503_15_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram399_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1823121a03210a285a0418231403121a04381a0818031))).map Grid.toRows)
private def box17503_15_gram400_run0 : Option (Grid 11) := box17503_15_gram400_run0Rows.map Grid.ofRows
private theorem box17503_15_gram400_run0_eq : (box17503_15_gram399_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1823121a03210a285a0418231403121a04381a0818031)) = box17503_15_gram400_run0 := by decide +kernel

private def box17503_15_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram400_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1823121a03210))).map Grid.toRows)
private def box17503_15_gram400_run8 : Option (Grid 11) := box17503_15_gram400_run8Rows.map Grid.ofRows
private theorem box17503_15_gram400_run8_eq : (box17503_15_gram400_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1823121a03210)) = box17503_15_gram400_run8 := by decide +kernel

private def box17503_15_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram400_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_15_gram400_run16 : Option (Grid 11) := box17503_15_gram400_run16Rows.map Grid.ofRows
private theorem box17503_15_gram400_run16_eq : (box17503_15_gram400_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_15_gram400_run16 := by decide +kernel

private theorem box17503_15_gram400_run : box17503_15_gram399_left.bind (run row17503Orientation.signs 17 0x21a772969276a28592a172a1823121a03210a285a0418231403121a04381a0818031) = box17503_15_gram400_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28592a172a1823121a03210a285a0418231403121a04381a0818031 box17503_15_gram400_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28592a172a1823121a03210 box17503_15_gram400_run8_eq (box17503_15_gram400_run16_eq))

def box17503_15_gram400 : Tree 11 := .close 17 0x21a772969276a28592a172a1823121a03210a285a0418231403121a04381a0818031
private theorem box17503_15_gram400_checked : box17503_15_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram399_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram400_run (by decide +kernel)

private def box17503_15_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram399_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_15_gram401_run0 : Option (Grid 11) := box17503_15_gram401_run0Rows.map Grid.ofRows
private theorem box17503_15_gram401_run0_eq : (box17503_15_gram399_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_15_gram401_run0 := by decide +kernel

private theorem box17503_15_gram401_run : box17503_15_gram399_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_15_gram401_run0 :=
  box17503_15_gram401_run0_eq

def box17503_15_gram401 : Tree 11 := .close 2 0x41a88431
private theorem box17503_15_gram401_checked : box17503_15_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram399_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram401_run (by decide +kernel)

def box17503_15_gram399 : Tree 11 := .split 11 0xa0414031321097a14381a94121a091a8a28584a1a081 1 8 (189161105121101) box17503_15_gram400 box17503_15_gram401
private theorem box17503_15_gram399_checked : box17503_15_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram398_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram399_run box17503_15_gram399_left_eq box17503_15_gram399_right_eq box17503_15_gram400_checked box17503_15_gram401_checked

private def box17503_15_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram398_right.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_15_gram402_run0 : Option (Grid 11) := box17503_15_gram402_run0Rows.map Grid.ofRows
private theorem box17503_15_gram402_run0_eq : (box17503_15_gram398_right.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_15_gram402_run0 := by decide +kernel

private theorem box17503_15_gram402_run : box17503_15_gram398_right.bind (run row17503Orientation.signs 1 0x95a8) = box17503_15_gram402_run0 :=
  box17503_15_gram402_run0_eq

private def box17503_15_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram402_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram402_left : Option (Grid 11) := box17503_15_gram402_leftRows.map Grid.ofRows
private theorem box17503_15_gram402_left_eq : splitChild? row17503Orientation.signs box17503_15_gram402_run0 0 0 1 8 (189161105121101) false = box17503_15_gram402_left := by decide +kernel

private def box17503_15_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram402_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram402_right : Option (Grid 11) := box17503_15_gram402_rightRows.map Grid.ofRows
private theorem box17503_15_gram402_right_eq : splitChild? row17503Orientation.signs box17503_15_gram402_run0 0 0 1 8 (189161105121101) true = box17503_15_gram402_right := by decide +kernel

private def box17503_15_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram402_left.bind (run row17503Orientation.signs 8 0x512050a8a0414031438184a1a0818031))).map Grid.toRows)
private def box17503_15_gram403_run0 : Option (Grid 11) := box17503_15_gram403_run0Rows.map Grid.ofRows
private theorem box17503_15_gram403_run0_eq : (box17503_15_gram402_left.bind (run row17503Orientation.signs 8 0x512050a8a0414031438184a1a0818031)) = box17503_15_gram403_run0 := by decide +kernel

private theorem box17503_15_gram403_run : box17503_15_gram402_left.bind (run row17503Orientation.signs 8 0x512050a8a0414031438184a1a0818031) = box17503_15_gram403_run0 :=
  box17503_15_gram403_run0_eq

private def box17503_15_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram403_run0 0 0 1 10 (72169850332888) false).map Grid.toRows)
private def box17503_15_gram403_left : Option (Grid 11) := box17503_15_gram403_leftRows.map Grid.ofRows
private theorem box17503_15_gram403_left_eq : splitChild? row17503Orientation.signs box17503_15_gram403_run0 0 0 1 10 (72169850332888) false = box17503_15_gram403_left := by decide +kernel

private def box17503_15_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram403_run0 0 0 1 10 (72169850332888) true).map Grid.toRows)
private def box17503_15_gram403_right : Option (Grid 11) := box17503_15_gram403_rightRows.map Grid.ofRows
private theorem box17503_15_gram403_right_eq : splitChild? row17503Orientation.signs box17503_15_gram403_run0 0 0 1 10 (72169850332888) true = box17503_15_gram403_right := by decide +kernel

private def box17503_15_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram403_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1a041))).map Grid.toRows)
private def box17503_15_gram404_run0 : Option (Grid 11) := box17503_15_gram404_run0Rows.map Grid.ofRows
private theorem box17503_15_gram404_run0_eq : (box17503_15_gram403_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1a041)) = box17503_15_gram404_run0 := by decide +kernel

private def box17503_15_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram404_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a1))).map Grid.toRows)
private def box17503_15_gram404_run8 : Option (Grid 11) := box17503_15_gram404_run8Rows.map Grid.ofRows
private theorem box17503_15_gram404_run8_eq : (box17503_15_gram404_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a1)) = box17503_15_gram404_run8 := by decide +kernel

private theorem box17503_15_gram404_run : box17503_15_gram403_left.bind (run row17503Orientation.signs 16 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1a041) = box17503_15_gram404_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1a041 box17503_15_gram404_run0_eq (box17503_15_gram404_run8_eq)

def box17503_15_gram404 : Tree 11 := .close 16 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1a041
private theorem box17503_15_gram404_checked : box17503_15_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram403_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram404_run (by decide +kernel)

private def box17503_15_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram403_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8a081))).map Grid.toRows)
private def box17503_15_gram405_run0 : Option (Grid 11) := box17503_15_gram405_run0Rows.map Grid.ofRows
private theorem box17503_15_gram405_run0_eq : (box17503_15_gram403_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8a081)) = box17503_15_gram405_run0 := by decide +kernel

private def box17503_15_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram405_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a251))).map Grid.toRows)
private def box17503_15_gram405_run8 : Option (Grid 11) := box17503_15_gram405_run8Rows.map Grid.ofRows
private theorem box17503_15_gram405_run8_eq : (box17503_15_gram405_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a075a1a251)) = box17503_15_gram405_run8 := by decide +kernel

private theorem box17503_15_gram405_run : box17503_15_gram403_right.bind (run row17503Orientation.signs 16 0xa21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8a081) = box17503_15_gram405_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8a081 box17503_15_gram405_run0_eq (box17503_15_gram405_run8_eq)

def box17503_15_gram405 : Tree 11 := .close 16 0xa21021a99276a251725121a075a1a25151a897a1a94121a0512091a850a8a081
private theorem box17503_15_gram405_checked : box17503_15_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram403_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram405_run (by decide +kernel)

def box17503_15_gram403 : Tree 11 := .split 8 0x512050a8a0414031438184a1a0818031 1 10 (72169850332888) box17503_15_gram404 box17503_15_gram405
private theorem box17503_15_gram403_checked : box17503_15_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram402_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram403_run box17503_15_gram403_left_eq box17503_15_gram403_right_eq box17503_15_gram404_checked box17503_15_gram405_checked

private def box17503_15_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram402_right.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_15_gram406_run0 : Option (Grid 11) := box17503_15_gram406_run0Rows.map Grid.ofRows
private theorem box17503_15_gram406_run0_eq : (box17503_15_gram402_right.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a140a1a3814381a08184318031)) = box17503_15_gram406_run0 := by decide +kernel

private def box17503_15_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram406_run0.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384))).map Grid.toRows)
private def box17503_15_gram406_run8 : Option (Grid 11) := box17503_15_gram406_run8Rows.map Grid.ofRows
private theorem box17503_15_gram406_run8_eq : (box17503_15_gram406_run0.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384)) = box17503_15_gram406_run8 := by decide +kernel

private def box17503_15_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram406_run8.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a0414031))).map Grid.toRows)
private def box17503_15_gram406_run16 : Option (Grid 11) := box17503_15_gram406_run16Rows.map Grid.ofRows
private theorem box17503_15_gram406_run16_eq : (box17503_15_gram406_run8.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a0414031)) = box17503_15_gram406_run16 := by decide +kernel

private def box17503_15_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram406_run16.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a03210519872969543))).map Grid.toRows)
private def box17503_15_gram406_run24 : Option (Grid 11) := box17503_15_gram406_run24Rows.map Grid.ofRows
private theorem box17503_15_gram406_run24_eq : (box17503_15_gram406_run16.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a03210519872969543)) = box17503_15_gram406_run24 := by decide +kernel

private def box17503_15_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram406_run24.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251))).map Grid.toRows)
private def box17503_15_gram406_run32 : Option (Grid 11) := box17503_15_gram406_run32Rows.map Grid.ofRows
private theorem box17503_15_gram406_run32_eq : (box17503_15_gram406_run24.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251)) = box17503_15_gram406_run32 := by decide +kernel

private def box17503_15_gram406_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram406_run32.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5))).map Grid.toRows)
private def box17503_15_gram406_run40 : Option (Grid 11) := box17503_15_gram406_run40Rows.map Grid.ofRows
private theorem box17503_15_gram406_run40_eq : (box17503_15_gram406_run32.bind (run row17503Orientation.signs 8 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5)) = box17503_15_gram406_run40 := by decide +kernel

private def box17503_15_gram406_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram406_run40.bind (run row17503Orientation.signs 7 0xa09290729762703292a172a1a271))).map Grid.toRows)
private def box17503_15_gram406_run48 : Option (Grid 11) := box17503_15_gram406_run48Rows.map Grid.ofRows
private theorem box17503_15_gram406_run48_eq : (box17503_15_gram406_run40.bind (run row17503Orientation.signs 7 0xa09290729762703292a172a1a271)) = box17503_15_gram406_run48 := by decide +kernel

private theorem box17503_15_gram406_run : box17503_15_gram402_right.bind (run row17503Orientation.signs 55 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a140a1a3814381a08184318031) = box17503_15_gram406_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a140a1a3814381a08184318031 box17503_15_gram406_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384 box17503_15_gram406_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a0414031 box17503_15_gram406_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a03210519872969543 box17503_15_gram406_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251 box17503_15_gram406_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5 box17503_15_gram406_run40_eq (box17503_15_gram406_run48_eq))))))

def box17503_15_gram406 : Tree 11 := .close 55 0xa09290729762703292a172a1a2712130a920321032a821a77296927682a5a285908492a172a190a170a1a271a251a0418231403121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a140a1a3814381a08184318031
private theorem box17503_15_gram406_checked : box17503_15_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram402_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram406_run (by decide +kernel)

def box17503_15_gram402 : Tree 11 := .split 1 0x95a8 1 8 (189161105121101) box17503_15_gram403 box17503_15_gram406
private theorem box17503_15_gram402_checked : box17503_15_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram398_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram402_run box17503_15_gram402_left_eq box17503_15_gram402_right_eq box17503_15_gram403_checked box17503_15_gram406_checked

def box17503_15_gram398 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-139702372770378) box17503_15_gram399 box17503_15_gram402
private theorem box17503_15_gram398_checked : box17503_15_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram390_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram398_run box17503_15_gram398_left_eq box17503_15_gram398_right_eq box17503_15_gram399_checked box17503_15_gram402_checked

def box17503_15_gram390 : Tree 11 := .split 4 0x9041403143818431 1 10 (66030530111298) box17503_15_gram391 box17503_15_gram398
private theorem box17503_15_gram390_checked : box17503_15_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram372_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram390_run box17503_15_gram390_left_eq box17503_15_gram390_right_eq box17503_15_gram391_checked box17503_15_gram398_checked

def box17503_15_gram372 : Tree 11 := .split 1 0xa285 1 8 (177226635255925) box17503_15_gram373 box17503_15_gram390
theorem box17503_15_gram372_checked : box17503_15_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram371_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram372_run box17503_15_gram372_left_eq box17503_15_gram372_right_eq box17503_15_gram373_checked box17503_15_gram390_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
