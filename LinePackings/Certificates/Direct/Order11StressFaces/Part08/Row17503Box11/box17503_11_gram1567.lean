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
private def box17503_11_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1566_left.bind (run row17503Orientation.signs 3 0x938191839381))).map Grid.toRows)
private def box17503_11_gram1567_run0 : Option (Grid 11) := box17503_11_gram1567_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1567_run0_eq : (box17503_11_gram1566_left.bind (run row17503Orientation.signs 3 0x938191839381)) = box17503_11_gram1567_run0 := by decide +kernel

private theorem box17503_11_gram1567_run : box17503_11_gram1566_left.bind (run row17503Orientation.signs 3 0x938191839381) = box17503_11_gram1567_run0 :=
  box17503_11_gram1567_run0_eq

private def box17503_11_gram1567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1567_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1567_left : Option (Grid 11) := box17503_11_gram1567_leftRows.map Grid.ofRows
private theorem box17503_11_gram1567_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1567_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1567_left := by decide +kernel

private def box17503_11_gram1567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1567_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1567_right : Option (Grid 11) := box17503_11_gram1567_rightRows.map Grid.ofRows
private theorem box17503_11_gram1567_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1567_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1567_right := by decide +kernel

private def box17503_11_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1567_left.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_11_gram1568_run0 : Option (Grid 11) := box17503_11_gram1568_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1568_run0_eq : (box17503_11_gram1567_left.bind (run row17503Orientation.signs 1 0x9031)) = box17503_11_gram1568_run0 := by decide +kernel

private theorem box17503_11_gram1568_run : box17503_11_gram1567_left.bind (run row17503Orientation.signs 1 0x9031) = box17503_11_gram1568_run0 :=
  box17503_11_gram1568_run0_eq

private def box17503_11_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1568_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1568_left : Option (Grid 11) := box17503_11_gram1568_leftRows.map Grid.ofRows
private theorem box17503_11_gram1568_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1568_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1568_left := by decide +kernel

private def box17503_11_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1568_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1568_right : Option (Grid 11) := box17503_11_gram1568_rightRows.map Grid.ofRows
private theorem box17503_11_gram1568_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1568_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1568_right := by decide +kernel

private def box17503_11_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1568_left.bind (run row17503Orientation.signs 3 0x54a1a25151a8))).map Grid.toRows)
private def box17503_11_gram1569_run0 : Option (Grid 11) := box17503_11_gram1569_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1569_run0_eq : (box17503_11_gram1568_left.bind (run row17503Orientation.signs 3 0x54a1a25151a8)) = box17503_11_gram1569_run0 := by decide +kernel

private theorem box17503_11_gram1569_run : box17503_11_gram1568_left.bind (run row17503Orientation.signs 3 0x54a1a25151a8) = box17503_11_gram1569_run0 :=
  box17503_11_gram1569_run0_eq

private def box17503_11_gram1569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1569_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1569_left : Option (Grid 11) := box17503_11_gram1569_leftRows.map Grid.ofRows
private theorem box17503_11_gram1569_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1569_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1569_left := by decide +kernel

private def box17503_11_gram1569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1569_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1569_right : Option (Grid 11) := box17503_11_gram1569_rightRows.map Grid.ofRows
private theorem box17503_11_gram1569_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1569_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1569_right := by decide +kernel

private def box17503_11_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1569_left.bind (run row17503Orientation.signs 8 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a193814081745184a082a075a853a851a850a8918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1570_run0 : Option (Grid 11) := box17503_11_gram1570_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1570_run0_eq : (box17503_11_gram1569_left.bind (run row17503Orientation.signs 8 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a193814081745184a082a075a853a851a850a8918487a384a140a1a381a0818031)) = box17503_11_gram1570_run0 := by decide +kernel

private def box17503_11_gram1570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1570_run0.bind (run row17503Orientation.signs 8 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a193814081745184a082a075a853a851a8))).map Grid.toRows)
private def box17503_11_gram1570_run8 : Option (Grid 11) := box17503_11_gram1570_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1570_run8_eq : (box17503_11_gram1570_run0.bind (run row17503Orientation.signs 8 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a193814081745184a082a075a853a851a8)) = box17503_11_gram1570_run8 := by decide +kernel

private def box17503_11_gram1570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1570_run8.bind (run row17503Orientation.signs 8 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a1))).map Grid.toRows)
private def box17503_11_gram1570_run16 : Option (Grid 11) := box17503_11_gram1570_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1570_run16_eq : (box17503_11_gram1570_run8.bind (run row17503Orientation.signs 8 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a1)) = box17503_11_gram1570_run16 := by decide +kernel

private def box17503_11_gram1570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1570_run16.bind (run row17503Orientation.signs 8 0x9276928597a482a0a980a2859052725182a021a0a2859285954393814381))).map Grid.toRows)
private def box17503_11_gram1570_run24 : Option (Grid 11) := box17503_11_gram1570_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1570_run24_eq : (box17503_11_gram1570_run16.bind (run row17503Orientation.signs 8 0x9276928597a482a0a980a2859052725182a021a0a2859285954393814381)) = box17503_11_gram1570_run24 := by decide +kernel

private def box17503_11_gram1570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1570_run24.bind (run row17503Orientation.signs 7 0x9276928597a482a0a980a2859052))).map Grid.toRows)
private def box17503_11_gram1570_run32 : Option (Grid 11) := box17503_11_gram1570_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1570_run32_eq : (box17503_11_gram1570_run24.bind (run row17503Orientation.signs 7 0x9276928597a482a0a980a2859052)) = box17503_11_gram1570_run32 := by decide +kernel

private theorem box17503_11_gram1570_run : box17503_11_gram1569_left.bind (run row17503Orientation.signs 39 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a193814081745184a082a075a853a851a850a8918487a384a140a1a381a0818031) = box17503_11_gram1570_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a193814081745184a082a075a853a851a850a8918487a384a140a1a381a0818031 box17503_11_gram1570_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a193814081745184a082a075a853a851a8 box17503_11_gram1570_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a1 box17503_11_gram1570_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9276928597a482a0a980a2859052725182a021a0a2859285954393814381 box17503_11_gram1570_run24_eq (box17503_11_gram1570_run32_eq))))

def box17503_11_gram1570 : Tree 11 := .close 39 0x9276928597a482a0a980a2859052725182a021a0a285928595439381438184a082a0a2859184918375a174a154a193814081745184a082a075a853a851a850a8918487a384a140a1a381a0818031
private theorem box17503_11_gram1570_checked : box17503_11_gram1570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1569_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1570_run (by decide +kernel)

private def box17503_11_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1569_right.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1571_run0 : Option (Grid 11) := box17503_11_gram1571_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1571_run0_eq : (box17503_11_gram1569_right.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031)) = box17503_11_gram1571_run0 := by decide +kernel

private def box17503_11_gram1571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1571_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a1938143814081745182a075a853a851a850a8))).map Grid.toRows)
private def box17503_11_gram1571_run8 : Option (Grid 11) := box17503_11_gram1571_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1571_run8_eq : (box17503_11_gram1571_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a1938143814081745182a075a853a851a850a8)) = box17503_11_gram1571_run8 := by decide +kernel

private def box17503_11_gram1571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1571_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a19381))).map Grid.toRows)
private def box17503_11_gram1571_run16 : Option (Grid 11) := box17503_11_gram1571_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1571_run16_eq : (box17503_11_gram1571_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a19381)) = box17503_11_gram1571_run16 := by decide +kernel

private def box17503_11_gram1571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1571_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285))).map Grid.toRows)
private def box17503_11_gram1571_run24 : Option (Grid 11) := box17503_11_gram1571_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1571_run24_eq : (box17503_11_gram1571_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285)) = box17503_11_gram1571_run24 := by decide +kernel

private def box17503_11_gram1571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1571_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0))).map Grid.toRows)
private def box17503_11_gram1571_run32 : Option (Grid 11) := box17503_11_gram1571_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1571_run32_eq : (box17503_11_gram1571_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0)) = box17503_11_gram1571_run32 := by decide +kernel

private def box17503_11_gram1571_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1571_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0))).map Grid.toRows)
private def box17503_11_gram1571_run40 : Option (Grid 11) := box17503_11_gram1571_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1571_run40_eq : (box17503_11_gram1571_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0)) = box17503_11_gram1571_run40 := by decide +kernel

private def box17503_11_gram1571_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1571_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285))).map Grid.toRows)
private def box17503_11_gram1571_run48 : Option (Grid 11) := box17503_11_gram1571_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1571_run48_eq : (box17503_11_gram1571_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285)) = box17503_11_gram1571_run48 := by decide +kernel

private def box17503_11_gram1571_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1571_run48.bind (run row17503Orientation.signs 7 0x943292a142a1a291a9219321a940))).map Grid.toRows)
private def box17503_11_gram1571_run56 : Option (Grid 11) := box17503_11_gram1571_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1571_run56_eq : (box17503_11_gram1571_run48.bind (run row17503Orientation.signs 7 0x943292a142a1a291a9219321a940)) = box17503_11_gram1571_run56 := by decide +kernel

private theorem box17503_11_gram1571_run : box17503_11_gram1569_right.bind (run row17503Orientation.signs 63 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031) = box17503_11_gram1571_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031 box17503_11_gram1571_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a1938143814081745182a075a853a851a850a8 box17503_11_gram1571_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a19381 box17503_11_gram1571_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285 box17503_11_gram1571_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0 box17503_11_gram1571_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0 box17503_11_gram1571_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285 box17503_11_gram1571_run48_eq (box17503_11_gram1571_run56_eq)))))))

def box17503_11_gram1571 : Tree 11 := .close 63 0x943292a142a1a291a9219321a9404210321021a9409821a772969276a285928597a491a497629052725182a021a0a980a9407296a28592859052a94182a0a28592859183954382a093a890a8a285a94182a0a285918375a174a154a1938143814081745182a075a853a851a850a8918487a3918384a1a3819381a0818031
private theorem box17503_11_gram1571_checked : box17503_11_gram1571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1569_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1571_run (by decide +kernel)

def box17503_11_gram1569 : Tree 11 := .split 3 0x54a1a25151a8 1 8 (163049309957412) box17503_11_gram1570 box17503_11_gram1571
private theorem box17503_11_gram1569_checked : box17503_11_gram1569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1568_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1569_run box17503_11_gram1569_left_eq box17503_11_gram1569_right_eq box17503_11_gram1570_checked box17503_11_gram1571_checked

private def box17503_11_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1568_right.bind (run row17503Orientation.signs 4 0x54a1a25151a884a1))).map Grid.toRows)
private def box17503_11_gram1572_run0 : Option (Grid 11) := box17503_11_gram1572_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1572_run0_eq : (box17503_11_gram1568_right.bind (run row17503Orientation.signs 4 0x54a1a25151a884a1)) = box17503_11_gram1572_run0 := by decide +kernel

private theorem box17503_11_gram1572_run : box17503_11_gram1568_right.bind (run row17503Orientation.signs 4 0x54a1a25151a884a1) = box17503_11_gram1572_run0 :=
  box17503_11_gram1572_run0_eq

private def box17503_11_gram1572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1572_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1572_left : Option (Grid 11) := box17503_11_gram1572_leftRows.map Grid.ofRows
private theorem box17503_11_gram1572_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1572_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1572_left := by decide +kernel

private def box17503_11_gram1572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1572_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1572_right : Option (Grid 11) := box17503_11_gram1572_rightRows.map Grid.ofRows
private theorem box17503_11_gram1572_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1572_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1572_right := by decide +kernel

private def box17503_11_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1572_left.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a154a193814081a25184a075a853a851a8918487a3918384a1a381a08140818031))).map Grid.toRows)
private def box17503_11_gram1573_run0 : Option (Grid 11) := box17503_11_gram1573_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1573_run0_eq : (box17503_11_gram1572_left.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a154a193814081a25184a075a853a851a8918487a3918384a1a381a08140818031)) = box17503_11_gram1573_run0 := by decide +kernel

private def box17503_11_gram1573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1573_run0.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a154a193814081a25184a075a853a851a8))).map Grid.toRows)
private def box17503_11_gram1573_run8 : Option (Grid 11) := box17503_11_gram1573_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1573_run8_eq : (box17503_11_gram1573_run0.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a154a193814081a25184a075a853a851a8)) = box17503_11_gram1573_run8 := by decide +kernel

private def box17503_11_gram1573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1573_run8.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a1))).map Grid.toRows)
private def box17503_11_gram1573_run16 : Option (Grid 11) := box17503_11_gram1573_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1573_run16_eq : (box17503_11_gram1573_run8.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a1)) = box17503_11_gram1573_run16 := by decide +kernel

private def box17503_11_gram1573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1573_run16.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a0))).map Grid.toRows)
private def box17503_11_gram1573_run24 : Option (Grid 11) := box17503_11_gram1573_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1573_run24_eq : (box17503_11_gram1573_run16.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a0)) = box17503_11_gram1573_run24 := by decide +kernel

private def box17503_11_gram1573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1573_run24.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285))).map Grid.toRows)
private def box17503_11_gram1573_run32 : Option (Grid 11) := box17503_11_gram1573_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1573_run32_eq : (box17503_11_gram1573_run24.bind (run row17503Orientation.signs 8 0x8094906240819276928572856072978182a07296a285)) = box17503_11_gram1573_run32 := by decide +kernel

private def box17503_11_gram1573_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1573_run32.bind (run row17503Orientation.signs 3 0x809490624081))).map Grid.toRows)
private def box17503_11_gram1573_run40 : Option (Grid 11) := box17503_11_gram1573_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1573_run40_eq : (box17503_11_gram1573_run32.bind (run row17503Orientation.signs 3 0x809490624081)) = box17503_11_gram1573_run40 := by decide +kernel

private theorem box17503_11_gram1573_run : box17503_11_gram1572_left.bind (run row17503Orientation.signs 43 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a154a193814081a25184a075a853a851a8918487a3918384a1a381a08140818031) = box17503_11_gram1573_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a154a193814081a25184a075a853a851a8918487a3918384a1a381a08140818031 box17503_11_gram1573_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a154a193814081a25184a075a853a851a8 box17503_11_gram1573_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a1 box17503_11_gram1573_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a0 box17503_11_gram1573_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x8094906240819276928572856072978182a07296a285 box17503_11_gram1573_run32_eq (box17503_11_gram1573_run40_eq)))))

def box17503_11_gram1573 : Tree 11 := .close 43 0x8094906240819276928572856072978182a07296a285928572859184954397819381438184a082a075a870a8a0879184918387a175a154a193814081a25184a075a853a851a8918487a3918384a1a381a08140818031
private theorem box17503_11_gram1573_checked : box17503_11_gram1573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1572_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1573_run (by decide +kernel)

private def box17503_11_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1572_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a154a193814381745182a075a853a851a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1574_run0 : Option (Grid 11) := box17503_11_gram1574_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run0_eq : (box17503_11_gram1572_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a154a193814381745182a075a853a851a8918487a3918384a1a3819381a0818031)) = box17503_11_gram1574_run0 := by decide +kernel

private def box17503_11_gram1574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a154a193814381745182a075a853a851a8))).map Grid.toRows)
private def box17503_11_gram1574_run8 : Option (Grid 11) := box17503_11_gram1574_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run8_eq : (box17503_11_gram1574_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a154a193814381745182a075a853a851a8)) = box17503_11_gram1574_run8 := by decide +kernel

private def box17503_11_gram1574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a1))).map Grid.toRows)
private def box17503_11_gram1574_run16 : Option (Grid 11) := box17503_11_gram1574_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run16_eq : (box17503_11_gram1574_run8.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a1)) = box17503_11_gram1574_run16 := by decide +kernel

private def box17503_11_gram1574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run16.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285))).map Grid.toRows)
private def box17503_11_gram1574_run24 : Option (Grid 11) := box17503_11_gram1574_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run24_eq : (box17503_11_gram1574_run16.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285)) = box17503_11_gram1574_run24 := by decide +kernel

private def box17503_11_gram1574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run24.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285))).map Grid.toRows)
private def box17503_11_gram1574_run32 : Option (Grid 11) := box17503_11_gram1574_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run32_eq : (box17503_11_gram1574_run24.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285)) = box17503_11_gram1574_run32 := by decide +kernel

private def box17503_11_gram1574_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run32.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a0))).map Grid.toRows)
private def box17503_11_gram1574_run40 : Option (Grid 11) := box17503_11_gram1574_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run40_eq : (box17503_11_gram1574_run32.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a0)) = box17503_11_gram1574_run40 := by decide +kernel

private def box17503_11_gram1574_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run40.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a285))).map Grid.toRows)
private def box17503_11_gram1574_run48 : Option (Grid 11) := box17503_11_gram1574_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run48_eq : (box17503_11_gram1574_run40.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a285)) = box17503_11_gram1574_run48 := by decide +kernel

private def box17503_11_gram1574_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run48.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a8))).map Grid.toRows)
private def box17503_11_gram1574_run56 : Option (Grid 11) := box17503_11_gram1574_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run56_eq : (box17503_11_gram1574_run48.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a8)) = box17503_11_gram1574_run56 := by decide +kernel

private def box17503_11_gram1574_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run56.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296))).map Grid.toRows)
private def box17503_11_gram1574_run64 : Option (Grid 11) := box17503_11_gram1574_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run64_eq : (box17503_11_gram1574_run56.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296)) = box17503_11_gram1574_run64 := by decide +kernel

private def box17503_11_gram1574_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1574_run64.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a28597a4))).map Grid.toRows)
private def box17503_11_gram1574_run72 : Option (Grid 11) := box17503_11_gram1574_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1574_run72_eq : (box17503_11_gram1574_run64.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a28597a4)) = box17503_11_gram1574_run72 := by decide +kernel

private theorem box17503_11_gram1574_run : box17503_11_gram1572_right.bind (run row17503Orientation.signs 79 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a154a193814381745182a075a853a851a8918487a3918384a1a3819381a0818031) = box17503_11_gram1574_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a154a193814381745182a075a853a851a8918487a3918384a1a3819381a0818031 box17503_11_gram1574_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a154a193814381745182a075a853a851a8 box17503_11_gram1574_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a1 box17503_11_gram1574_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285 box17503_11_gram1574_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285 box17503_11_gram1574_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a0 box17503_11_gram1574_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a285 box17503_11_gram1574_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a8 box17503_11_gram1574_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296 box17503_11_gram1574_run64_eq (box17503_11_gram1574_run72_eq)))))))))

def box17503_11_gram1574 : Tree 11 := .close 79 0x21a72197a28772969276a28597a491a49762725182a021a0a98092a87296a285976290629781725182a021a092a87296a2859183607282a092a87296a28582a093a892a8a28597817251a94182a02130a28592853285918382a093a8a285a94182a0a2859183954382a093a8a285a94182a070a8a285918387a175a174a154a193814381745182a075a853a851a8918487a3918384a1a3819381a0818031
private theorem box17503_11_gram1574_checked : box17503_11_gram1574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1572_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1574_run (by decide +kernel)

def box17503_11_gram1572 : Tree 11 := .split 4 0x54a1a25151a884a1 1 8 (163049309957412) box17503_11_gram1573 box17503_11_gram1574
private theorem box17503_11_gram1572_checked : box17503_11_gram1572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1568_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1572_run box17503_11_gram1572_left_eq box17503_11_gram1572_right_eq box17503_11_gram1573_checked box17503_11_gram1574_checked

def box17503_11_gram1568 : Tree 11 := .split 1 0x9031 8 10 (-37184014893588) box17503_11_gram1569 box17503_11_gram1572
private theorem box17503_11_gram1568_checked : box17503_11_gram1568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1567_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1568_run box17503_11_gram1568_left_eq box17503_11_gram1568_right_eq box17503_11_gram1569_checked box17503_11_gram1572_checked

private def box17503_11_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1567_right.bind (run row17503Orientation.signs 3 0x903191a4a041))).map Grid.toRows)
private def box17503_11_gram1575_run0 : Option (Grid 11) := box17503_11_gram1575_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1575_run0_eq : (box17503_11_gram1567_right.bind (run row17503Orientation.signs 3 0x903191a4a041)) = box17503_11_gram1575_run0 := by decide +kernel

private theorem box17503_11_gram1575_run : box17503_11_gram1567_right.bind (run row17503Orientation.signs 3 0x903191a4a041) = box17503_11_gram1575_run0 :=
  box17503_11_gram1575_run0_eq

private def box17503_11_gram1575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1575_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1575_left : Option (Grid 11) := box17503_11_gram1575_leftRows.map Grid.ofRows
private theorem box17503_11_gram1575_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1575_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1575_left := by decide +kernel

private def box17503_11_gram1575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1575_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1575_right : Option (Grid 11) := box17503_11_gram1575_rightRows.map Grid.ofRows
private theorem box17503_11_gram1575_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1575_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1575_right := by decide +kernel

private def box17503_11_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1575_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_11_gram1576_run0 : Option (Grid 11) := box17503_11_gram1576_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1576_run0_eq : (box17503_11_gram1575_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_11_gram1576_run0 := by decide +kernel

private theorem box17503_11_gram1576_run : box17503_11_gram1575_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_11_gram1576_run0 :=
  box17503_11_gram1576_run0_eq

private def box17503_11_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1576_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1576_left : Option (Grid 11) := box17503_11_gram1576_leftRows.map Grid.ofRows
private theorem box17503_11_gram1576_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1576_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1576_left := by decide +kernel

private def box17503_11_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1576_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1576_right : Option (Grid 11) := box17503_11_gram1576_rightRows.map Grid.ofRows
private theorem box17503_11_gram1576_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1576_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1576_right := by decide +kernel

private def box17503_11_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1576_left.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a2859183938182a054a143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1577_run0 : Option (Grid 11) := box17503_11_gram1577_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1577_run0_eq : (box17503_11_gram1576_left.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a2859183938182a054a143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_11_gram1577_run0 := by decide +kernel

private def box17503_11_gram1577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1577_run0.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a2859183938182a054a143814081a2512150))).map Grid.toRows)
private def box17503_11_gram1577_run8 : Option (Grid 11) := box17503_11_gram1577_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1577_run8_eq : (box17503_11_gram1577_run0.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a2859183938182a054a143814081a2512150)) = box17503_11_gram1577_run8 := by decide +kernel

private def box17503_11_gram1577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1577_run8.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285))).map Grid.toRows)
private def box17503_11_gram1577_run16 : Option (Grid 11) := box17503_11_gram1577_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1577_run16_eq : (box17503_11_gram1577_run8.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285)) = box17503_11_gram1577_run16 := by decide +kernel

private theorem box17503_11_gram1577_run : box17503_11_gram1576_left.bind (run row17503Orientation.signs 24 0x84104098905292859543938182a0a2859183938182a054a143814081a251215053a851a850a8918484a1a381a0818031) = box17503_11_gram1577_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x84104098905292859543938182a0a2859183938182a054a143814081a251215053a851a850a8918484a1a381a0818031 box17503_11_gram1577_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098905292859543938182a0a2859183938182a054a143814081a2512150 box17503_11_gram1577_run8_eq (box17503_11_gram1577_run16_eq))

def box17503_11_gram1577 : Tree 11 := .close 24 0x84104098905292859543938182a0a2859183938182a054a143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_11_gram1577_checked : box17503_11_gram1577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1576_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1577_run (by decide +kernel)

private def box17503_11_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1576_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285918354a193814381a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1578_run0 : Option (Grid 11) := box17503_11_gram1578_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1578_run0_eq : (box17503_11_gram1576_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285918354a193814381a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_11_gram1578_run0 := by decide +kernel

private def box17503_11_gram1578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1578_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285918354a193814381a94182a053a851a8))).map Grid.toRows)
private def box17503_11_gram1578_run8 : Option (Grid 11) := box17503_11_gram1578_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1578_run8_eq : (box17503_11_gram1578_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285918354a193814381a94182a053a851a8)) = box17503_11_gram1578_run8 := by decide +kernel

private def box17503_11_gram1578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1578_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285))).map Grid.toRows)
private def box17503_11_gram1578_run16 : Option (Grid 11) := box17503_11_gram1578_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1578_run16_eq : (box17503_11_gram1578_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285)) = box17503_11_gram1578_run16 := by decide +kernel

private def box17503_11_gram1578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1578_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a28592859543))).map Grid.toRows)
private def box17503_11_gram1578_run24 : Option (Grid 11) := box17503_11_gram1578_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1578_run24_eq : (box17503_11_gram1578_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a28592859543)) = box17503_11_gram1578_run24 := by decide +kernel

private def box17503_11_gram1578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1578_run24.bind (run row17503Orientation.signs 4 0x8094905250a140a1))).map Grid.toRows)
private def box17503_11_gram1578_run32 : Option (Grid 11) := box17503_11_gram1578_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1578_run32_eq : (box17503_11_gram1578_run24.bind (run row17503Orientation.signs 4 0x8094905250a140a1)) = box17503_11_gram1578_run32 := by decide +kernel

private theorem box17503_11_gram1578_run : box17503_11_gram1576_right.bind (run row17503Orientation.signs 36 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285918354a193814381a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_11_gram1578_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285918354a193814381a94182a053a851a850a89184918384a1a3819381a0818031 box17503_11_gram1578_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285918354a193814381a94182a053a851a8 box17503_11_gram1578_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285 box17503_11_gram1578_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905250a140a1a04140989285905282a0a28592859543 box17503_11_gram1578_run24_eq (box17503_11_gram1578_run32_eq))))

def box17503_11_gram1578 : Tree 11 := .close 36 0x8094905250a140a1a04140989285905282a0a2859285954382a093a8a285a943a94182a093a8a285918354a193814381a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_11_gram1578_checked : box17503_11_gram1578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1576_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1578_run (by decide +kernel)

def box17503_11_gram1576 : Tree 11 := .split 2 0xa25151a8 1 8 (163049309957412) box17503_11_gram1577 box17503_11_gram1578
private theorem box17503_11_gram1576_checked : box17503_11_gram1576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1575_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1576_run box17503_11_gram1576_left_eq box17503_11_gram1576_right_eq box17503_11_gram1577_checked box17503_11_gram1578_checked

private theorem box17503_11_gram1579_run : box17503_11_gram1575_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1575_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1575_right

private def box17503_11_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1575_right 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1579_left : Option (Grid 11) := box17503_11_gram1579_leftRows.map Grid.ofRows
private theorem box17503_11_gram1579_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1575_right 0 0 1 8 (163049309957412) false = box17503_11_gram1579_left := by decide +kernel

private def box17503_11_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1575_right 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1579_right : Option (Grid 11) := box17503_11_gram1579_rightRows.map Grid.ofRows
private theorem box17503_11_gram1579_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1575_right 0 0 1 8 (163049309957412) true = box17503_11_gram1579_right := by decide +kernel

private def box17503_11_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1579_left.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a28582a054a1a9814081a251215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1580_run0 : Option (Grid 11) := box17503_11_gram1580_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1580_run0_eq : (box17503_11_gram1579_left.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a28582a054a1a9814081a251215053a851a850a89184918384a1a3819381a0818031)) = box17503_11_gram1580_run0 := by decide +kernel

private def box17503_11_gram1580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1580_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a28582a054a1a9814081a251215053a851a8))).map Grid.toRows)
private def box17503_11_gram1580_run8 : Option (Grid 11) := box17503_11_gram1580_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1580_run8_eq : (box17503_11_gram1580_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a28582a054a1a9814081a251215053a851a8)) = box17503_11_gram1580_run8 := by decide +kernel

private def box17503_11_gram1580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1580_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a285))).map Grid.toRows)
private def box17503_11_gram1580_run16 : Option (Grid 11) := box17503_11_gram1580_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1580_run16_eq : (box17503_11_gram1580_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a285)) = box17503_11_gram1580_run16 := by decide +kernel

private def box17503_11_gram1580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1580_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183))).map Grid.toRows)
private def box17503_11_gram1580_run24 : Option (Grid 11) := box17503_11_gram1580_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1580_run24_eq : (box17503_11_gram1580_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183)) = box17503_11_gram1580_run24 := by decide +kernel

private def box17503_11_gram1580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1580_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582))).map Grid.toRows)
private def box17503_11_gram1580_run32 : Option (Grid 11) := box17503_11_gram1580_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1580_run32_eq : (box17503_11_gram1580_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582)) = box17503_11_gram1580_run32 := by decide +kernel

private def box17503_11_gram1580_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1580_run32.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a2859285954395829052))).map Grid.toRows)
private def box17503_11_gram1580_run40 : Option (Grid 11) := box17503_11_gram1580_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1580_run40_eq : (box17503_11_gram1580_run32.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a2859285954395829052)) = box17503_11_gram1580_run40 := by decide +kernel

private def box17503_11_gram1580_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1580_run40.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a49052))).map Grid.toRows)
private def box17503_11_gram1580_run48 : Option (Grid 11) := box17503_11_gram1580_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1580_run48_eq : (box17503_11_gram1580_run40.bind (run row17503Orientation.signs 8 0x809490a2905292a140a19581a041a980a94095a84098a28591a49052)) = box17503_11_gram1580_run48 := by decide +kernel

private def box17503_11_gram1580_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1580_run48.bind (run row17503Orientation.signs 6 0x809490a2905292a140a19581))).map Grid.toRows)
private def box17503_11_gram1580_run56 : Option (Grid 11) := box17503_11_gram1580_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1580_run56_eq : (box17503_11_gram1580_run48.bind (run row17503Orientation.signs 6 0x809490a2905292a140a19581)) = box17503_11_gram1580_run56 := by decide +kernel

private theorem box17503_11_gram1580_run : box17503_11_gram1579_left.bind (run row17503Orientation.signs 62 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a28582a054a1a9814081a251215053a851a850a89184918384a1a3819381a0818031) = box17503_11_gram1580_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a28582a054a1a9814081a251215053a851a850a89184918384a1a3819381a0818031 box17503_11_gram1580_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a28582a054a1a9814081a251215053a851a8 box17503_11_gram1580_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a285 box17503_11_gram1580_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183 box17503_11_gram1580_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582 box17503_11_gram1580_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a2859285954395829052 box17503_11_gram1580_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a140a19581a041a980a94095a84098a28591a49052 box17503_11_gram1580_run48_eq (box17503_11_gram1580_run56_eq)))))))

def box17503_11_gram1580 : Tree 11 := .close 62 0x809490a2905292a140a19581a041a980a94095a84098a28591a4905282a021a0a980a28592859543958290529381a94182a0a2859285918395439582938182a0a285928582a0a28591849183954393814381408184a082a090a8a28582a054a1a9814081a251215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_11_gram1580_checked : box17503_11_gram1580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1579_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1580_run (by decide +kernel)

private def box17503_11_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1579_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a8a285a94182a0a28582a04381a25153a851a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1581_run0 : Option (Grid 11) := box17503_11_gram1581_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1581_run0_eq : (box17503_11_gram1579_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a8a285a94182a0a28582a04381a25153a851a89184918384a1a381a0818031)) = box17503_11_gram1581_run0 := by decide +kernel

private def box17503_11_gram1581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1581_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a8a285a94182a0a28582a04381a251))).map Grid.toRows)
private def box17503_11_gram1581_run8 : Option (Grid 11) := box17503_11_gram1581_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1581_run8_eq : (box17503_11_gram1581_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a8a285a94182a0a28582a04381a251)) = box17503_11_gram1581_run8 := by decide +kernel

private def box17503_11_gram1581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1581_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1581_run16 : Option (Grid 11) := box17503_11_gram1581_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1581_run16_eq : (box17503_11_gram1581_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a0)) = box17503_11_gram1581_run16 := by decide +kernel

private def box17503_11_gram1581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1581_run16.bind (run row17503Orientation.signs 5 0x93a8a285a94182a0a285))).map Grid.toRows)
private def box17503_11_gram1581_run24 : Option (Grid 11) := box17503_11_gram1581_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1581_run24_eq : (box17503_11_gram1581_run16.bind (run row17503Orientation.signs 5 0x93a8a285a94182a0a285)) = box17503_11_gram1581_run24 := by decide +kernel

private theorem box17503_11_gram1581_run : box17503_11_gram1579_right.bind (run row17503Orientation.signs 29 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a8a285a94182a0a28582a04381a25153a851a89184918384a1a381a0818031) = box17503_11_gram1581_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a8a285a94182a0a28582a04381a25153a851a89184918384a1a381a0818031 box17503_11_gram1581_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a8a285a94182a0a28582a04381a251 box17503_11_gram1581_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a0 box17503_11_gram1581_run16_eq (box17503_11_gram1581_run24_eq)))

private def box17503_11_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1581_run24 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1581_left : Option (Grid 11) := box17503_11_gram1581_leftRows.map Grid.ofRows
private theorem box17503_11_gram1581_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1581_run24 0 0 1 10 (143232695550819) false = box17503_11_gram1581_left := by decide +kernel

private def box17503_11_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1581_run24 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1581_right : Option (Grid 11) := box17503_11_gram1581_rightRows.map Grid.ofRows
private theorem box17503_11_gram1581_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1581_run24 0 0 1 10 (143232695550819) true = box17503_11_gram1581_right := by decide +kernel

private def box17503_11_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1581_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a093a832a84298a2859285954354a14381a94182a051a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1582_run0 : Option (Grid 11) := box17503_11_gram1582_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1582_run0_eq : (box17503_11_gram1581_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a093a832a84298a2859285954354a14381a94182a051a850a89184918384a140a1a381a081)) = box17503_11_gram1582_run0 := by decide +kernel

private def box17503_11_gram1582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1582_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a093a832a84298a2859285954354a14381a94182a0))).map Grid.toRows)
private def box17503_11_gram1582_run8 : Option (Grid 11) := box17503_11_gram1582_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1582_run8_eq : (box17503_11_gram1582_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a093a832a84298a2859285954354a14381a94182a0)) = box17503_11_gram1582_run8 := by decide +kernel

private def box17503_11_gram1582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1582_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a093a832a8))).map Grid.toRows)
private def box17503_11_gram1582_run16 : Option (Grid 11) := box17503_11_gram1582_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1582_run16_eq : (box17503_11_gram1582_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a093a832a8)) = box17503_11_gram1582_run16 := by decide +kernel

private theorem box17503_11_gram1582_run : box17503_11_gram1581_left.bind (run row17503Orientation.signs 24 0x4210409821a44293905242a093a832a84298a2859285954354a14381a94182a051a850a89184918384a140a1a381a081) = box17503_11_gram1582_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4210409821a44293905242a093a832a84298a2859285954354a14381a94182a051a850a89184918384a140a1a381a081 box17503_11_gram1582_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409821a44293905242a093a832a84298a2859285954354a14381a94182a0 box17503_11_gram1582_run8_eq (box17503_11_gram1582_run16_eq))

def box17503_11_gram1582 : Tree 11 := .close 24 0x4210409821a44293905242a093a832a84298a2859285954354a14381a94182a051a850a89184918384a140a1a381a081
private theorem box17503_11_gram1582_checked : box17503_11_gram1582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1581_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1582_run (by decide +kernel)

private def box17503_11_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1581_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a1438182a053a892a851a850a8a28592859184a943954384a154a140a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1583_run0 : Option (Grid 11) := box17503_11_gram1583_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1583_run0_eq : (box17503_11_gram1581_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a1438182a053a892a851a850a8a28592859184a943954384a154a140a1a381a08182a0)) = box17503_11_gram1583_run0 := by decide +kernel

private def box17503_11_gram1583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1583_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a1438182a053a892a851a850a8a28592859184))).map Grid.toRows)
private def box17503_11_gram1583_run8 : Option (Grid 11) := box17503_11_gram1583_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1583_run8_eq : (box17503_11_gram1583_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a1438182a053a892a851a850a8a28592859184)) = box17503_11_gram1583_run8 := by decide +kernel

private def box17503_11_gram1583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1583_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a14381))).map Grid.toRows)
private def box17503_11_gram1583_run16 : Option (Grid 11) := box17503_11_gram1583_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1583_run16_eq : (box17503_11_gram1583_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a14381)) = box17503_11_gram1583_run16 := by decide +kernel

private def box17503_11_gram1583_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1583_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913093a8))).map Grid.toRows)
private def box17503_11_gram1583_run24 : Option (Grid 11) := box17503_11_gram1583_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1583_run24_eq : (box17503_11_gram1583_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913093a8)) = box17503_11_gram1583_run24 := by decide +kernel

private theorem box17503_11_gram1583_run : box17503_11_gram1581_right.bind (run row17503Orientation.signs 32 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a1438182a053a892a851a850a8a28592859184a943954384a154a140a1a381a08182a0) = box17503_11_gram1583_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a1438182a053a892a851a850a8a28592859184a943954384a154a140a1a381a08182a0 box17503_11_gram1583_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a1438182a053a892a851a850a8a28592859184 box17503_11_gram1583_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a14381 box17503_11_gram1583_run16_eq (box17503_11_gram1583_run24_eq)))

def box17503_11_gram1583 : Tree 11 := .close 32 0x905290a150a1a041a980a940913093a890a840989285a9439543905254a1438182a053a892a851a850a8a28592859184a943954384a154a140a1a381a08182a0
private theorem box17503_11_gram1583_checked : box17503_11_gram1583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1581_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1583_run (by decide +kernel)

def box17503_11_gram1581 : Tree 11 := .split 29 0x93a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a8a285a94182a0a28582a04381a25153a851a89184918384a1a381a0818031 1 10 (143232695550819) box17503_11_gram1582 box17503_11_gram1583
private theorem box17503_11_gram1581_checked : box17503_11_gram1581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1579_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1581_run box17503_11_gram1581_left_eq box17503_11_gram1581_right_eq box17503_11_gram1582_checked box17503_11_gram1583_checked

def box17503_11_gram1579 : Tree 11 := .split 0 0x0 1 8 (163049309957412) box17503_11_gram1580 box17503_11_gram1581
private theorem box17503_11_gram1579_checked : box17503_11_gram1579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1575_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1579_run box17503_11_gram1579_left_eq box17503_11_gram1579_right_eq box17503_11_gram1580_checked box17503_11_gram1581_checked

def box17503_11_gram1575 : Tree 11 := .split 3 0x903191a4a041 8 10 (-37184014893588) box17503_11_gram1576 box17503_11_gram1579
private theorem box17503_11_gram1575_checked : box17503_11_gram1575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1567_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1575_run box17503_11_gram1575_left_eq box17503_11_gram1575_right_eq box17503_11_gram1576_checked box17503_11_gram1579_checked

def box17503_11_gram1567 : Tree 11 := .split 3 0x938191839381 1 10 (136994537865100) box17503_11_gram1568 box17503_11_gram1575
theorem box17503_11_gram1567_checked : box17503_11_gram1567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1566_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1567_run box17503_11_gram1567_left_eq box17503_11_gram1567_right_eq box17503_11_gram1568_checked box17503_11_gram1575_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
