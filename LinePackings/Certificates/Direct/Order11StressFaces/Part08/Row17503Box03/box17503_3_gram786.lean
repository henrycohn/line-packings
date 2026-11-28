module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram786_run : box17503_3_gram760_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram760_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram760_right

private def box17503_3_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram760_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram786_left : Option (Grid 11) := box17503_3_gram786_leftRows.map Grid.ofRows
private theorem box17503_3_gram786_left_eq : splitChild? row17503Orientation.signs box17503_3_gram760_right 0 0 1 8 (171043600849265) false = box17503_3_gram786_left := by decide +kernel

private def box17503_3_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram760_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram786_right : Option (Grid 11) := box17503_3_gram786_rightRows.map Grid.ofRows
private theorem box17503_3_gram786_right_eq : splitChild? row17503Orientation.signs box17503_3_gram760_right 0 0 1 8 (171043600849265) true = box17503_3_gram786_right := by decide +kernel

private def box17503_3_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram786_left.bind (run row17503Orientation.signs 2 0x91838031))).map Grid.toRows)
private def box17503_3_gram787_run0 : Option (Grid 11) := box17503_3_gram787_run0Rows.map Grid.ofRows
private theorem box17503_3_gram787_run0_eq : (box17503_3_gram786_left.bind (run row17503Orientation.signs 2 0x91838031)) = box17503_3_gram787_run0 := by decide +kernel

private theorem box17503_3_gram787_run : box17503_3_gram786_left.bind (run row17503Orientation.signs 2 0x91838031) = box17503_3_gram787_run0 :=
  box17503_3_gram787_run0_eq

private def box17503_3_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram787_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram787_left : Option (Grid 11) := box17503_3_gram787_leftRows.map Grid.ofRows
private theorem box17503_3_gram787_left_eq : splitChild? row17503Orientation.signs box17503_3_gram787_run0 0 0 1 10 (131618257127873) false = box17503_3_gram787_left := by decide +kernel

private def box17503_3_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram787_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram787_right : Option (Grid 11) := box17503_3_gram787_rightRows.map Grid.ofRows
private theorem box17503_3_gram787_right_eq : splitChild? row17503Orientation.signs box17503_3_gram787_run0 0 0 1 10 (131618257127873) true = box17503_3_gram787_right := by decide +kernel

private def box17503_3_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram787_left.bind (run row17503Orientation.signs 8 0x82a054a14381a081a25151a8a08384a1a381a371))).map Grid.toRows)
private def box17503_3_gram788_run0 : Option (Grid 11) := box17503_3_gram788_run0Rows.map Grid.ofRows
private theorem box17503_3_gram788_run0_eq : (box17503_3_gram787_left.bind (run row17503Orientation.signs 8 0x82a054a14381a081a25151a8a08384a1a381a371)) = box17503_3_gram788_run0 := by decide +kernel

private def box17503_3_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram788_run0.bind (run row17503Orientation.signs 2 0x82a054a1))).map Grid.toRows)
private def box17503_3_gram788_run8 : Option (Grid 11) := box17503_3_gram788_run8Rows.map Grid.ofRows
private theorem box17503_3_gram788_run8_eq : (box17503_3_gram788_run0.bind (run row17503Orientation.signs 2 0x82a054a1)) = box17503_3_gram788_run8 := by decide +kernel

private theorem box17503_3_gram788_run : box17503_3_gram787_left.bind (run row17503Orientation.signs 10 0x82a054a14381a081a25151a8a08384a1a381a371) = box17503_3_gram788_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a054a14381a081a25151a8a08384a1a381a371 box17503_3_gram788_run0_eq (box17503_3_gram788_run8_eq)

private def box17503_3_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram788_run8 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram788_left : Option (Grid 11) := box17503_3_gram788_leftRows.map Grid.ofRows
private theorem box17503_3_gram788_left_eq : splitChild? row17503Orientation.signs box17503_3_gram788_run8 0 0 8 10 (-54435532648124) false = box17503_3_gram788_left := by decide +kernel

private def box17503_3_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram788_run8 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram788_right : Option (Grid 11) := box17503_3_gram788_rightRows.map Grid.ofRows
private theorem box17503_3_gram788_right_eq : splitChild? row17503Orientation.signs box17503_3_gram788_run8 0 0 8 10 (-54435532648124) true = box17503_3_gram788_right := by decide +kernel

private def box17503_3_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram788_left.bind (run row17503Orientation.signs 8 0x9031a285725182a053a8a28582a075a8a28571a4918387a174a154a193817451425182a075a851a8a28587a384a1a381))).map Grid.toRows)
private def box17503_3_gram789_run0 : Option (Grid 11) := box17503_3_gram789_run0Rows.map Grid.ofRows
private theorem box17503_3_gram789_run0_eq : (box17503_3_gram788_left.bind (run row17503Orientation.signs 8 0x9031a285725182a053a8a28582a075a8a28571a4918387a174a154a193817451425182a075a851a8a28587a384a1a381)) = box17503_3_gram789_run0 := by decide +kernel

private def box17503_3_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram789_run0.bind (run row17503Orientation.signs 8 0x9031a285725182a053a8a28582a075a8a28571a4918387a174a154a193817451))).map Grid.toRows)
private def box17503_3_gram789_run8 : Option (Grid 11) := box17503_3_gram789_run8Rows.map Grid.ofRows
private theorem box17503_3_gram789_run8_eq : (box17503_3_gram789_run0.bind (run row17503Orientation.signs 8 0x9031a285725182a053a8a28582a075a8a28571a4918387a174a154a193817451)) = box17503_3_gram789_run8 := by decide +kernel

private def box17503_3_gram789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram789_run8.bind (run row17503Orientation.signs 8 0x9031a285725182a053a8a28582a075a8))).map Grid.toRows)
private def box17503_3_gram789_run16 : Option (Grid 11) := box17503_3_gram789_run16Rows.map Grid.ofRows
private theorem box17503_3_gram789_run16_eq : (box17503_3_gram789_run8.bind (run row17503Orientation.signs 8 0x9031a285725182a053a8a28582a075a8)) = box17503_3_gram789_run16 := by decide +kernel

private theorem box17503_3_gram789_run : box17503_3_gram788_left.bind (run row17503Orientation.signs 24 0x9031a285725182a053a8a28582a075a8a28571a4918387a174a154a193817451425182a075a851a8a28587a384a1a381) = box17503_3_gram789_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9031a285725182a053a8a28582a075a8a28571a4918387a174a154a193817451425182a075a851a8a28587a384a1a381 box17503_3_gram789_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9031a285725182a053a8a28582a075a8a28571a4918387a174a154a193817451 box17503_3_gram789_run8_eq (box17503_3_gram789_run16_eq))

private def box17503_3_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram789_run16 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram789_left : Option (Grid 11) := box17503_3_gram789_leftRows.map Grid.ofRows
private theorem box17503_3_gram789_left_eq : splitChild? row17503Orientation.signs box17503_3_gram789_run16 0 0 1 8 (158596804176731) false = box17503_3_gram789_left := by decide +kernel

private def box17503_3_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram789_run16 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram789_right : Option (Grid 11) := box17503_3_gram789_rightRows.map Grid.ofRows
private theorem box17503_3_gram789_right_eq : splitChild? row17503Orientation.signs box17503_3_gram789_run16 0 0 1 8 (158596804176731) true = box17503_3_gram789_right := by decide +kernel

private def box17503_3_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram789_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692769285954387a184a1978193814381))).map Grid.toRows)
private def box17503_3_gram790_run0 : Option (Grid 11) := box17503_3_gram790_run0Rows.map Grid.ofRows
private theorem box17503_3_gram790_run0_eq : (box17503_3_gram789_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692769285954387a184a1978193814381)) = box17503_3_gram790_run0 := by decide +kernel

private def box17503_3_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram790_run0.bind (run row17503Orientation.signs 4 0x429882a742a77296))).map Grid.toRows)
private def box17503_3_gram790_run8 : Option (Grid 11) := box17503_3_gram790_run8Rows.map Grid.ofRows
private theorem box17503_3_gram790_run8_eq : (box17503_3_gram790_run0.bind (run row17503Orientation.signs 4 0x429882a742a77296)) = box17503_3_gram790_run8 := by decide +kernel

private theorem box17503_3_gram790_run : box17503_3_gram789_left.bind (run row17503Orientation.signs 12 0x429882a742a7729692769285954387a184a1978193814381) = box17503_3_gram790_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x429882a742a7729692769285954387a184a1978193814381 box17503_3_gram790_run0_eq (box17503_3_gram790_run8_eq)

def box17503_3_gram790 : Tree 11 := .close 12 0x429882a742a7729692769285954387a184a1978193814381
private theorem box17503_3_gram790_checked : box17503_3_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram789_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram790_run (by decide +kernel)

private def box17503_3_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram789_right.bind (run row17503Orientation.signs 8 0x8094905292a14081a94121a050a891849183954384a19381a0818031))).map Grid.toRows)
private def box17503_3_gram791_run0 : Option (Grid 11) := box17503_3_gram791_run0Rows.map Grid.ofRows
private theorem box17503_3_gram791_run0_eq : (box17503_3_gram789_right.bind (run row17503Orientation.signs 8 0x8094905292a14081a94121a050a891849183954384a19381a0818031)) = box17503_3_gram791_run0 := by decide +kernel

private def box17503_3_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram791_run0.bind (run row17503Orientation.signs 6 0x8094905292a14081a94121a0))).map Grid.toRows)
private def box17503_3_gram791_run8 : Option (Grid 11) := box17503_3_gram791_run8Rows.map Grid.ofRows
private theorem box17503_3_gram791_run8_eq : (box17503_3_gram791_run0.bind (run row17503Orientation.signs 6 0x8094905292a14081a94121a0)) = box17503_3_gram791_run8 := by decide +kernel

private theorem box17503_3_gram791_run : box17503_3_gram789_right.bind (run row17503Orientation.signs 14 0x8094905292a14081a94121a050a891849183954384a19381a0818031) = box17503_3_gram791_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a14081a94121a050a891849183954384a19381a0818031 box17503_3_gram791_run0_eq (box17503_3_gram791_run8_eq)

def box17503_3_gram791 : Tree 11 := .close 14 0x8094905292a14081a94121a050a891849183954384a19381a0818031
private theorem box17503_3_gram791_checked : box17503_3_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram789_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram791_run (by decide +kernel)

def box17503_3_gram789 : Tree 11 := .split 24 0x9031a285725182a053a8a28582a075a8a28571a4918387a174a154a193817451425182a075a851a8a28587a384a1a381 1 8 (158596804176731) box17503_3_gram790 box17503_3_gram791
private theorem box17503_3_gram789_checked : box17503_3_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram788_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram789_run box17503_3_gram789_left_eq box17503_3_gram789_right_eq box17503_3_gram790_checked box17503_3_gram791_checked

private def box17503_3_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram788_right.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a174a154a19381745182a075a853a851a8a285918487a384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_3_gram792_run0 : Option (Grid 11) := box17503_3_gram792_run0Rows.map Grid.ofRows
private theorem box17503_3_gram792_run0_eq : (box17503_3_gram788_right.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a174a154a19381745182a075a853a851a8a285918487a384a140a1a381a08182a0)) = box17503_3_gram792_run0 := by decide +kernel

private def box17503_3_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram792_run0.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a174a154a19381745182a075a853a851a8))).map Grid.toRows)
private def box17503_3_gram792_run8 : Option (Grid 11) := box17503_3_gram792_run8Rows.map Grid.ofRows
private theorem box17503_3_gram792_run8_eq : (box17503_3_gram792_run0.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a174a154a19381745182a075a853a851a8)) = box17503_3_gram792_run8 := by decide +kernel

private def box17503_3_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram792_run8.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a1))).map Grid.toRows)
private def box17503_3_gram792_run16 : Option (Grid 11) := box17503_3_gram792_run16Rows.map Grid.ofRows
private theorem box17503_3_gram792_run16_eq : (box17503_3_gram792_run8.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a1)) = box17503_3_gram792_run16 := by decide +kernel

private def box17503_3_gram792_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram792_run16.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a0))).map Grid.toRows)
private def box17503_3_gram792_run24 : Option (Grid 11) := box17503_3_gram792_run24Rows.map Grid.ofRows
private theorem box17503_3_gram792_run24_eq : (box17503_3_gram792_run16.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a0)) = box17503_3_gram792_run24 := by decide +kernel

private def box17503_3_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram792_run24.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285))).map Grid.toRows)
private def box17503_3_gram792_run32 : Option (Grid 11) := box17503_3_gram792_run32Rows.map Grid.ofRows
private theorem box17503_3_gram792_run32_eq : (box17503_3_gram792_run24.bind (run row17503Orientation.signs 8 0x934292a142a19381a241a9212130321021a942989276a28592857285)) = box17503_3_gram792_run32 := by decide +kernel

private def box17503_3_gram792_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram792_run32.bind (run row17503Orientation.signs 6 0x934292a142a19381a241a921))).map Grid.toRows)
private def box17503_3_gram792_run40 : Option (Grid 11) := box17503_3_gram792_run40Rows.map Grid.ofRows
private theorem box17503_3_gram792_run40_eq : (box17503_3_gram792_run32.bind (run row17503Orientation.signs 6 0x934292a142a19381a241a921)) = box17503_3_gram792_run40 := by decide +kernel

private theorem box17503_3_gram792_run : box17503_3_gram788_right.bind (run row17503Orientation.signs 46 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a174a154a19381745182a075a853a851a8a285918487a384a140a1a381a08182a0) = box17503_3_gram792_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a174a154a19381745182a075a853a851a8a285918487a384a140a1a381a08182a0 box17503_3_gram792_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a174a154a19381745182a075a853a851a8 box17503_3_gram792_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a1 box17503_3_gram792_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a0 box17503_3_gram792_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x934292a142a19381a241a9212130321021a942989276a28592857285 box17503_3_gram792_run32_eq (box17503_3_gram792_run40_eq)))))

def box17503_3_gram792 : Tree 11 := .close 46 0x934292a142a19381a241a9212130321021a942989276a28592857285a9749183954375a174a19781938182a042a021a075a8a087a28571a4918387a174a154a19381745182a075a853a851a8a285918487a384a140a1a381a08182a0
private theorem box17503_3_gram792_checked : box17503_3_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram788_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram792_run (by decide +kernel)

def box17503_3_gram788 : Tree 11 := .split 10 0x82a054a14381a081a25151a8a08384a1a381a371 8 10 (-54435532648124) box17503_3_gram789 box17503_3_gram792
private theorem box17503_3_gram788_checked : box17503_3_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram787_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram788_run box17503_3_gram788_left_eq box17503_3_gram788_right_eq box17503_3_gram789_checked box17503_3_gram792_checked

private def box17503_3_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram787_right.bind (run row17503Orientation.signs 8 0x9031918393819183938191a4a083a381a371a041))).map Grid.toRows)
private def box17503_3_gram793_run0 : Option (Grid 11) := box17503_3_gram793_run0Rows.map Grid.ofRows
private theorem box17503_3_gram793_run0_eq : (box17503_3_gram787_right.bind (run row17503Orientation.signs 8 0x9031918393819183938191a4a083a381a371a041)) = box17503_3_gram793_run0 := by decide +kernel

private def box17503_3_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram793_run0.bind (run row17503Orientation.signs 2 0x90319183))).map Grid.toRows)
private def box17503_3_gram793_run8 : Option (Grid 11) := box17503_3_gram793_run8Rows.map Grid.ofRows
private theorem box17503_3_gram793_run8_eq : (box17503_3_gram793_run0.bind (run row17503Orientation.signs 2 0x90319183)) = box17503_3_gram793_run8 := by decide +kernel

private theorem box17503_3_gram793_run : box17503_3_gram787_right.bind (run row17503Orientation.signs 10 0x9031918393819183938191a4a083a381a371a041) = box17503_3_gram793_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9031918393819183938191a4a083a381a371a041 box17503_3_gram793_run0_eq (box17503_3_gram793_run8_eq)

private def box17503_3_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram793_run8 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram793_left : Option (Grid 11) := box17503_3_gram793_leftRows.map Grid.ofRows
private theorem box17503_3_gram793_left_eq : splitChild? row17503Orientation.signs box17503_3_gram793_run8 0 0 8 10 (-54435532648124) false = box17503_3_gram793_left := by decide +kernel

private def box17503_3_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram793_run8 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram793_right : Option (Grid 11) := box17503_3_gram793_rightRows.map Grid.ofRows
private theorem box17503_3_gram793_right_eq : splitChild? row17503Orientation.signs box17503_3_gram793_run8 0 0 8 10 (-54435532648124) true = box17503_3_gram793_right := by decide +kernel

private def box17503_3_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram793_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_3_gram794_run0 : Option (Grid 11) := box17503_3_gram794_run0Rows.map Grid.ofRows
private theorem box17503_3_gram794_run0_eq : (box17503_3_gram793_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081)) = box17503_3_gram794_run0 := by decide +kernel

private def box17503_3_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram794_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_3_gram794_run8 : Option (Grid 11) := box17503_3_gram794_run8Rows.map Grid.ofRows
private theorem box17503_3_gram794_run8_eq : (box17503_3_gram794_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_3_gram794_run8 := by decide +kernel

private theorem box17503_3_gram794_run : box17503_3_gram793_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081) = box17503_3_gram794_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081 box17503_3_gram794_run0_eq (box17503_3_gram794_run8_eq)

private def box17503_3_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram794_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram794_left : Option (Grid 11) := box17503_3_gram794_leftRows.map Grid.ofRows
private theorem box17503_3_gram794_left_eq : splitChild? row17503Orientation.signs box17503_3_gram794_run8 0 0 1 8 (158596804176731) false = box17503_3_gram794_left := by decide +kernel

private def box17503_3_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram794_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram794_right : Option (Grid 11) := box17503_3_gram794_rightRows.map Grid.ofRows
private theorem box17503_3_gram794_right_eq : splitChild? row17503Orientation.signs box17503_3_gram794_run8 0 0 1 8 (158596804176731) true = box17503_3_gram794_right := by decide +kernel

private def box17503_3_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram794_left.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a2859285a9439543a9819381438182a021a053a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram795_run0 : Option (Grid 11) := box17503_3_gram795_run0Rows.map Grid.ofRows
private theorem box17503_3_gram795_run0_eq : (box17503_3_gram794_left.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a2859285a9439543a9819381438182a021a053a89184918384a1a3819381a0818031)) = box17503_3_gram795_run0 := by decide +kernel

private def box17503_3_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram795_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a2859285a9439543a9819381438182a021a0))).map Grid.toRows)
private def box17503_3_gram795_run8 : Option (Grid 11) := box17503_3_gram795_run8Rows.map Grid.ofRows
private theorem box17503_3_gram795_run8_eq : (box17503_3_gram795_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a2859285a9439543a9819381438182a021a0)) = box17503_3_gram795_run8 := by decide +kernel

private def box17503_3_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram795_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a285))).map Grid.toRows)
private def box17503_3_gram795_run16 : Option (Grid 11) := box17503_3_gram795_run16Rows.map Grid.ofRows
private theorem box17503_3_gram795_run16_eq : (box17503_3_gram795_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a285)) = box17503_3_gram795_run16 := by decide +kernel

private def box17503_3_gram795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram795_run16.bind (run row17503Orientation.signs 2 0xa4212130))).map Grid.toRows)
private def box17503_3_gram795_run24 : Option (Grid 11) := box17503_3_gram795_run24Rows.map Grid.ofRows
private theorem box17503_3_gram795_run24_eq : (box17503_3_gram795_run16.bind (run row17503Orientation.signs 2 0xa4212130)) = box17503_3_gram795_run24 := by decide +kernel

private theorem box17503_3_gram795_run : box17503_3_gram794_left.bind (run row17503Orientation.signs 26 0xa4212130321032a921a993a8a2984298a985a2859285a9439543a9819381438182a021a053a89184918384a1a3819381a0818031) = box17503_3_gram795_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa4212130321032a921a993a8a2984298a985a2859285a9439543a9819381438182a021a053a89184918384a1a3819381a0818031 box17503_3_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa4212130321032a921a993a8a2984298a985a2859285a9439543a9819381438182a021a0 box17503_3_gram795_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa4212130321032a921a993a8a2984298a985a285 box17503_3_gram795_run16_eq (box17503_3_gram795_run24_eq)))

def box17503_3_gram795 : Tree 11 := .close 26 0xa4212130321032a921a993a8a2984298a985a2859285a9439543a9819381438182a021a053a89184918384a1a3819381a0818031
private theorem box17503_3_gram795_checked : box17503_3_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram794_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram795_run (by decide +kernel)

private def box17503_3_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram794_right.bind (run row17503Orientation.signs 8 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a943954393814381a94182a021a053a8a98591849183954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram796_run0 : Option (Grid 11) := box17503_3_gram796_run0Rows.map Grid.ofRows
private theorem box17503_3_gram796_run0_eq : (box17503_3_gram794_right.bind (run row17503Orientation.signs 8 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a943954393814381a94182a021a053a8a98591849183954384a1a38193814381a0818031)) = box17503_3_gram796_run0 := by decide +kernel

private def box17503_3_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram796_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a943954393814381a94182a021a053a8a9859184))).map Grid.toRows)
private def box17503_3_gram796_run8 : Option (Grid 11) := box17503_3_gram796_run8Rows.map Grid.ofRows
private theorem box17503_3_gram796_run8_eq : (box17503_3_gram796_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a943954393814381a94182a021a053a8a9859184)) = box17503_3_gram796_run8 := by decide +kernel

private def box17503_3_gram796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram796_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a9439543))).map Grid.toRows)
private def box17503_3_gram796_run16 : Option (Grid 11) := box17503_3_gram796_run16Rows.map Grid.ofRows
private theorem box17503_3_gram796_run16_eq : (box17503_3_gram796_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a9439543)) = box17503_3_gram796_run16 := by decide +kernel

private def box17503_3_gram796_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram796_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a142512130321032a921a9))).map Grid.toRows)
private def box17503_3_gram796_run24 : Option (Grid 11) := box17503_3_gram796_run24Rows.map Grid.ofRows
private theorem box17503_3_gram796_run24_eq : (box17503_3_gram796_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a142512130321032a921a9)) = box17503_3_gram796_run24 := by decide +kernel

private def box17503_3_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram796_run24.bind (run row17503Orientation.signs 1 0x4392))).map Grid.toRows)
private def box17503_3_gram796_run32 : Option (Grid 11) := box17503_3_gram796_run32Rows.map Grid.ofRows
private theorem box17503_3_gram796_run32_eq : (box17503_3_gram796_run24.bind (run row17503Orientation.signs 1 0x4392)) = box17503_3_gram796_run32 := by decide +kernel

private theorem box17503_3_gram796_run : box17503_3_gram794_right.bind (run row17503Orientation.signs 33 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a943954393814381a94182a021a053a8a98591849183954384a1a38193814381a0818031) = box17503_3_gram796_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a943954393814381a94182a021a053a8a98591849183954384a1a38193814381a0818031 box17503_3_gram796_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a943954393814381a94182a021a053a8a9859184 box17503_3_gram796_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a9439543 box17503_3_gram796_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4392934292a142a142512130321032a921a9 box17503_3_gram796_run24_eq (box17503_3_gram796_run32_eq))))

def box17503_3_gram796 : Tree 11 := .close 33 0x4392934292a142a142512130321032a921a993a84298a985a285928591a4a943954393814381a94182a021a053a8a98591849183954384a1a38193814381a0818031
private theorem box17503_3_gram796_checked : box17503_3_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram794_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram796_run (by decide +kernel)

def box17503_3_gram794 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081 1 8 (158596804176731) box17503_3_gram795 box17503_3_gram796
private theorem box17503_3_gram794_checked : box17503_3_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram793_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram794_run box17503_3_gram794_left_eq box17503_3_gram794_right_eq box17503_3_gram795_checked box17503_3_gram796_checked

private def box17503_3_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram793_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28574a1745182a075a154a1a25175a853a851a887a3a381a081))).map Grid.toRows)
private def box17503_3_gram797_run0 : Option (Grid 11) := box17503_3_gram797_run0Rows.map Grid.ofRows
private theorem box17503_3_gram797_run0_eq : (box17503_3_gram793_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28574a1745182a075a154a1a25175a853a851a887a3a381a081)) = box17503_3_gram797_run0 := by decide +kernel

private def box17503_3_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram797_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28574a1745182a075a1))).map Grid.toRows)
private def box17503_3_gram797_run8 : Option (Grid 11) := box17503_3_gram797_run8Rows.map Grid.ofRows
private theorem box17503_3_gram797_run8_eq : (box17503_3_gram797_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28574a1745182a075a1)) = box17503_3_gram797_run8 := by decide +kernel

private def box17503_3_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram797_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_3_gram797_run16 : Option (Grid 11) := box17503_3_gram797_run16Rows.map Grid.ofRows
private theorem box17503_3_gram797_run16_eq : (box17503_3_gram797_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_3_gram797_run16 := by decide +kernel

private theorem box17503_3_gram797_run : box17503_3_gram793_right.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28574a1745182a075a154a1a25175a853a851a887a3a381a081) = box17503_3_gram797_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28574a1745182a075a154a1a25175a853a851a887a3a381a081 box17503_3_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28574a1745182a075a1 box17503_3_gram797_run8_eq (box17503_3_gram797_run16_eq))

private def box17503_3_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram797_run16 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram797_left : Option (Grid 11) := box17503_3_gram797_leftRows.map Grid.ofRows
private theorem box17503_3_gram797_left_eq : splitChild? row17503Orientation.signs box17503_3_gram797_run16 0 0 1 8 (158596804176731) false = box17503_3_gram797_left := by decide +kernel

private def box17503_3_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram797_run16 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram797_right : Option (Grid 11) := box17503_3_gram797_rightRows.map Grid.ofRows
private theorem box17503_3_gram797_right_eq : splitChild? row17503Orientation.signs box17503_3_gram797_run16 0 0 1 8 (158596804176731) true = box17503_3_gram797_right := by decide +kernel

private def box17503_3_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram797_left.bind (run row17503Orientation.signs 8 0x9276928597a49543a98293814381725184a082a021a0928595434381a08140818031))).map Grid.toRows)
private def box17503_3_gram798_run0 : Option (Grid 11) := box17503_3_gram798_run0Rows.map Grid.ofRows
private theorem box17503_3_gram798_run0_eq : (box17503_3_gram797_left.bind (run row17503Orientation.signs 8 0x9276928597a49543a98293814381725184a082a021a0928595434381a08140818031)) = box17503_3_gram798_run0 := by decide +kernel

private def box17503_3_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram798_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543a98293814381725184a0))).map Grid.toRows)
private def box17503_3_gram798_run8 : Option (Grid 11) := box17503_3_gram798_run8Rows.map Grid.ofRows
private theorem box17503_3_gram798_run8_eq : (box17503_3_gram798_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543a98293814381725184a0)) = box17503_3_gram798_run8 := by decide +kernel

private def box17503_3_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram798_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_3_gram798_run16 : Option (Grid 11) := box17503_3_gram798_run16Rows.map Grid.ofRows
private theorem box17503_3_gram798_run16_eq : (box17503_3_gram798_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_3_gram798_run16 := by decide +kernel

private theorem box17503_3_gram798_run : box17503_3_gram797_left.bind (run row17503Orientation.signs 17 0x9276928597a49543a98293814381725184a082a021a0928595434381a08140818031) = box17503_3_gram798_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9276928597a49543a98293814381725184a082a021a0928595434381a08140818031 box17503_3_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9276928597a49543a98293814381725184a0 box17503_3_gram798_run8_eq (box17503_3_gram798_run16_eq))

def box17503_3_gram798 : Tree 11 := .close 17 0x9276928597a49543a98293814381725184a082a021a0928595434381a08140818031
private theorem box17503_3_gram798_checked : box17503_3_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram797_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram798_run (by decide +kernel)

private def box17503_3_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram797_right.bind (run row17503Orientation.signs 8 0x84104098905292a1a94121a050a891849183954384a140a14381a0818031))).map Grid.toRows)
private def box17503_3_gram799_run0 : Option (Grid 11) := box17503_3_gram799_run0Rows.map Grid.ofRows
private theorem box17503_3_gram799_run0_eq : (box17503_3_gram797_right.bind (run row17503Orientation.signs 8 0x84104098905292a1a94121a050a891849183954384a140a14381a0818031)) = box17503_3_gram799_run0 := by decide +kernel

private def box17503_3_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram799_run0.bind (run row17503Orientation.signs 7 0x84104098905292a1a94121a050a8))).map Grid.toRows)
private def box17503_3_gram799_run8 : Option (Grid 11) := box17503_3_gram799_run8Rows.map Grid.ofRows
private theorem box17503_3_gram799_run8_eq : (box17503_3_gram799_run0.bind (run row17503Orientation.signs 7 0x84104098905292a1a94121a050a8)) = box17503_3_gram799_run8 := by decide +kernel

private theorem box17503_3_gram799_run : box17503_3_gram797_right.bind (run row17503Orientation.signs 15 0x84104098905292a1a94121a050a891849183954384a140a14381a0818031) = box17503_3_gram799_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84104098905292a1a94121a050a891849183954384a140a14381a0818031 box17503_3_gram799_run0_eq (box17503_3_gram799_run8_eq)

def box17503_3_gram799 : Tree 11 := .close 15 0x84104098905292a1a94121a050a891849183954384a140a14381a0818031
private theorem box17503_3_gram799_checked : box17503_3_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram797_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram799_run (by decide +kernel)

def box17503_3_gram797 : Tree 11 := .split 17 0xa28582a0a28582a0a28574a1745182a075a154a1a25175a853a851a887a3a381a081 1 8 (158596804176731) box17503_3_gram798 box17503_3_gram799
private theorem box17503_3_gram797_checked : box17503_3_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram793_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram797_run box17503_3_gram797_left_eq box17503_3_gram797_right_eq box17503_3_gram798_checked box17503_3_gram799_checked

def box17503_3_gram793 : Tree 11 := .split 10 0x9031918393819183938191a4a083a381a371a041 8 10 (-54435532648124) box17503_3_gram794 box17503_3_gram797
private theorem box17503_3_gram793_checked : box17503_3_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram787_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram793_run box17503_3_gram793_left_eq box17503_3_gram793_right_eq box17503_3_gram794_checked box17503_3_gram797_checked

def box17503_3_gram787 : Tree 11 := .split 2 0x91838031 1 10 (131618257127873) box17503_3_gram788 box17503_3_gram793
private theorem box17503_3_gram787_checked : box17503_3_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram786_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram787_run box17503_3_gram787_left_eq box17503_3_gram787_right_eq box17503_3_gram788_checked box17503_3_gram793_checked

private def box17503_3_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram786_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431))).map Grid.toRows)
private def box17503_3_gram800_run0 : Option (Grid 11) := box17503_3_gram800_run0Rows.map Grid.ofRows
private theorem box17503_3_gram800_run0_eq : (box17503_3_gram786_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431)) = box17503_3_gram800_run0 := by decide +kernel

private theorem box17503_3_gram800_run : box17503_3_gram786_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431) = box17503_3_gram800_run0 :=
  box17503_3_gram800_run0_eq

private def box17503_3_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram800_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram800_left : Option (Grid 11) := box17503_3_gram800_leftRows.map Grid.ofRows
private theorem box17503_3_gram800_left_eq : splitChild? row17503Orientation.signs box17503_3_gram800_run0 0 0 1 10 (131618257127873) false = box17503_3_gram800_left := by decide +kernel

private def box17503_3_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram800_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram800_right : Option (Grid 11) := box17503_3_gram800_rightRows.map Grid.ofRows
private theorem box17503_3_gram800_right_eq : splitChild? row17503Orientation.signs box17503_3_gram800_run0 0 0 1 10 (131618257127873) true = box17503_3_gram800_right := by decide +kernel

private def box17503_3_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram800_left.bind (run row17503Orientation.signs 3 0x54a151a8a941))).map Grid.toRows)
private def box17503_3_gram801_run0 : Option (Grid 11) := box17503_3_gram801_run0Rows.map Grid.ofRows
private theorem box17503_3_gram801_run0_eq : (box17503_3_gram800_left.bind (run row17503Orientation.signs 3 0x54a151a8a941)) = box17503_3_gram801_run0 := by decide +kernel

private theorem box17503_3_gram801_run : box17503_3_gram800_left.bind (run row17503Orientation.signs 3 0x54a151a8a941) = box17503_3_gram801_run0 :=
  box17503_3_gram801_run0_eq

private def box17503_3_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram801_run0 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram801_left : Option (Grid 11) := box17503_3_gram801_leftRows.map Grid.ofRows
private theorem box17503_3_gram801_left_eq : splitChild? row17503Orientation.signs box17503_3_gram801_run0 0 0 8 10 (-54435532648124) false = box17503_3_gram801_left := by decide +kernel

private def box17503_3_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram801_run0 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram801_right : Option (Grid 11) := box17503_3_gram801_rightRows.map Grid.ofRows
private theorem box17503_3_gram801_right_eq : splitChild? row17503Orientation.signs box17503_3_gram801_run0 0 0 8 10 (-54435532648124) true = box17503_3_gram801_right := by decide +kernel

private def box17503_3_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram801_left.bind (run row17503Orientation.signs 4 0x74a1745175a151a8))).map Grid.toRows)
private def box17503_3_gram802_run0 : Option (Grid 11) := box17503_3_gram802_run0Rows.map Grid.ofRows
private theorem box17503_3_gram802_run0_eq : (box17503_3_gram801_left.bind (run row17503Orientation.signs 4 0x74a1745175a151a8)) = box17503_3_gram802_run0 := by decide +kernel

private theorem box17503_3_gram802_run : box17503_3_gram801_left.bind (run row17503Orientation.signs 4 0x74a1745175a151a8) = box17503_3_gram802_run0 :=
  box17503_3_gram802_run0_eq

private def box17503_3_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram802_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram802_left : Option (Grid 11) := box17503_3_gram802_leftRows.map Grid.ofRows
private theorem box17503_3_gram802_left_eq : splitChild? row17503Orientation.signs box17503_3_gram802_run0 0 0 1 8 (183490397521799) false = box17503_3_gram802_left := by decide +kernel

private def box17503_3_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram802_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram802_right : Option (Grid 11) := box17503_3_gram802_rightRows.map Grid.ofRows
private theorem box17503_3_gram802_right_eq : splitChild? row17503Orientation.signs box17503_3_gram802_run0 0 0 1 8 (183490397521799) true = box17503_3_gram802_right := by decide +kernel

private def box17503_3_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram802_left.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a14381a251215093a853a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram803_run0 : Option (Grid 11) := box17503_3_gram803_run0Rows.map Grid.ofRows
private theorem box17503_3_gram803_run0_eq : (box17503_3_gram802_left.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a14381a251215093a853a851a850a884a1a3819381a0818031)) = box17503_3_gram803_run0 := by decide +kernel

private def box17503_3_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram803_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a14381a251215093a8))).map Grid.toRows)
private def box17503_3_gram803_run8 : Option (Grid 11) := box17503_3_gram803_run8Rows.map Grid.ofRows
private theorem box17503_3_gram803_run8_eq : (box17503_3_gram803_run0.bind (run row17503Orientation.signs 8 0x9276928597a4725182a021a0a985954375a154a14381a251215093a8)) = box17503_3_gram803_run8 := by decide +kernel

private def box17503_3_gram803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram803_run8.bind (run row17503Orientation.signs 6 0x9276928597a4725182a021a0))).map Grid.toRows)
private def box17503_3_gram803_run16 : Option (Grid 11) := box17503_3_gram803_run16Rows.map Grid.ofRows
private theorem box17503_3_gram803_run16_eq : (box17503_3_gram803_run8.bind (run row17503Orientation.signs 6 0x9276928597a4725182a021a0)) = box17503_3_gram803_run16 := by decide +kernel

private theorem box17503_3_gram803_run : box17503_3_gram802_left.bind (run row17503Orientation.signs 22 0x9276928597a4725182a021a0a985954375a154a14381a251215093a853a851a850a884a1a3819381a0818031) = box17503_3_gram803_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9276928597a4725182a021a0a985954375a154a14381a251215093a853a851a850a884a1a3819381a0818031 box17503_3_gram803_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9276928597a4725182a021a0a985954375a154a14381a251215093a8 box17503_3_gram803_run8_eq (box17503_3_gram803_run16_eq))

def box17503_3_gram803 : Tree 11 := .close 22 0x9276928597a4725182a021a0a985954375a154a14381a251215093a853a851a850a884a1a3819381a0818031
private theorem box17503_3_gram803_checked : box17503_3_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram802_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram803_run (by decide +kernel)

private def box17503_3_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram802_right.bind (run row17503Orientation.signs 8 0x512021a99276a285928597a491a4a943725182a021a093a8a985a943954354a193814381a25153a891a851a850a884a150a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram804_run0 : Option (Grid 11) := box17503_3_gram804_run0Rows.map Grid.ofRows
private theorem box17503_3_gram804_run0_eq : (box17503_3_gram802_right.bind (run row17503Orientation.signs 8 0x512021a99276a285928597a491a4a943725182a021a093a8a985a943954354a193814381a25153a891a851a850a884a150a1a381a0818031)) = box17503_3_gram804_run0 := by decide +kernel

private def box17503_3_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram804_run0.bind (run row17503Orientation.signs 8 0x512021a99276a285928597a491a4a943725182a021a093a8a985a943954354a193814381a25153a8))).map Grid.toRows)
private def box17503_3_gram804_run8 : Option (Grid 11) := box17503_3_gram804_run8Rows.map Grid.ofRows
private theorem box17503_3_gram804_run8_eq : (box17503_3_gram804_run0.bind (run row17503Orientation.signs 8 0x512021a99276a285928597a491a4a943725182a021a093a8a985a943954354a193814381a25153a8)) = box17503_3_gram804_run8 := by decide +kernel

private def box17503_3_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram804_run8.bind (run row17503Orientation.signs 8 0x512021a99276a285928597a491a4a943725182a021a093a8))).map Grid.toRows)
private def box17503_3_gram804_run16 : Option (Grid 11) := box17503_3_gram804_run16Rows.map Grid.ofRows
private theorem box17503_3_gram804_run16_eq : (box17503_3_gram804_run8.bind (run row17503Orientation.signs 8 0x512021a99276a285928597a491a4a943725182a021a093a8)) = box17503_3_gram804_run16 := by decide +kernel

private def box17503_3_gram804_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram804_run16.bind (run row17503Orientation.signs 4 0x512021a99276a285))).map Grid.toRows)
private def box17503_3_gram804_run24 : Option (Grid 11) := box17503_3_gram804_run24Rows.map Grid.ofRows
private theorem box17503_3_gram804_run24_eq : (box17503_3_gram804_run16.bind (run row17503Orientation.signs 4 0x512021a99276a285)) = box17503_3_gram804_run24 := by decide +kernel

private theorem box17503_3_gram804_run : box17503_3_gram802_right.bind (run row17503Orientation.signs 28 0x512021a99276a285928597a491a4a943725182a021a093a8a985a943954354a193814381a25153a891a851a850a884a150a1a381a0818031) = box17503_3_gram804_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x512021a99276a285928597a491a4a943725182a021a093a8a985a943954354a193814381a25153a891a851a850a884a150a1a381a0818031 box17503_3_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x512021a99276a285928597a491a4a943725182a021a093a8a985a943954354a193814381a25153a8 box17503_3_gram804_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x512021a99276a285928597a491a4a943725182a021a093a8 box17503_3_gram804_run16_eq (box17503_3_gram804_run24_eq)))

def box17503_3_gram804 : Tree 11 := .close 28 0x512021a99276a285928597a491a4a943725182a021a093a8a985a943954354a193814381a25153a891a851a850a884a150a1a381a0818031
private theorem box17503_3_gram804_checked : box17503_3_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram802_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram804_run (by decide +kernel)

def box17503_3_gram802 : Tree 11 := .split 4 0x74a1745175a151a8 1 8 (183490397521799) box17503_3_gram803 box17503_3_gram804
private theorem box17503_3_gram802_checked : box17503_3_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram801_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram802_run box17503_3_gram802_left_eq box17503_3_gram802_right_eq box17503_3_gram803_checked box17503_3_gram804_checked

private def box17503_3_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram801_right.bind (run row17503Orientation.signs 7 0x87a571a475a174a17451a25151a8))).map Grid.toRows)
private def box17503_3_gram805_run0 : Option (Grid 11) := box17503_3_gram805_run0Rows.map Grid.ofRows
private theorem box17503_3_gram805_run0_eq : (box17503_3_gram801_right.bind (run row17503Orientation.signs 7 0x87a571a475a174a17451a25151a8)) = box17503_3_gram805_run0 := by decide +kernel

private theorem box17503_3_gram805_run : box17503_3_gram801_right.bind (run row17503Orientation.signs 7 0x87a571a475a174a17451a25151a8) = box17503_3_gram805_run0 :=
  box17503_3_gram805_run0_eq

private def box17503_3_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram805_run0 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram805_left : Option (Grid 11) := box17503_3_gram805_leftRows.map Grid.ofRows
private theorem box17503_3_gram805_left_eq : splitChild? row17503Orientation.signs box17503_3_gram805_run0 0 0 1 8 (183490397521799) false = box17503_3_gram805_left := by decide +kernel

private def box17503_3_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram805_run0 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram805_right : Option (Grid 11) := box17503_3_gram805_rightRows.map Grid.ofRows
private theorem box17503_3_gram805_right_eq : splitChild? row17503Orientation.signs box17503_3_gram805_run0 0 0 1 8 (183490397521799) true = box17503_3_gram805_right := by decide +kernel

private def box17503_3_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram805_left.bind (run row17503Orientation.signs 8 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram806_run0 : Option (Grid 11) := box17503_3_gram806_run0Rows.map Grid.ofRows
private theorem box17503_3_gram806_run0_eq : (box17503_3_gram805_left.bind (run row17503Orientation.signs 8 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_3_gram806_run0 := by decide +kernel

private def box17503_3_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram806_run0.bind (run row17503Orientation.signs 8 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a8))).map Grid.toRows)
private def box17503_3_gram806_run8 : Option (Grid 11) := box17503_3_gram806_run8Rows.map Grid.ofRows
private theorem box17503_3_gram806_run8_eq : (box17503_3_gram806_run0.bind (run row17503Orientation.signs 8 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a8)) = box17503_3_gram806_run8 := by decide +kernel

private def box17503_3_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram806_run8.bind (run row17503Orientation.signs 8 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251))).map Grid.toRows)
private def box17503_3_gram806_run16 : Option (Grid 11) := box17503_3_gram806_run16Rows.map Grid.ofRows
private theorem box17503_3_gram806_run16_eq : (box17503_3_gram806_run8.bind (run row17503Orientation.signs 8 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251)) = box17503_3_gram806_run16 := by decide +kernel

private def box17503_3_gram806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram806_run16.bind (run row17503Orientation.signs 8 0x934242a1a2712130321021a993a8429872969276a985a285))).map Grid.toRows)
private def box17503_3_gram806_run24 : Option (Grid 11) := box17503_3_gram806_run24Rows.map Grid.ofRows
private theorem box17503_3_gram806_run24_eq : (box17503_3_gram806_run16.bind (run row17503Orientation.signs 8 0x934242a1a2712130321021a993a8429872969276a985a285)) = box17503_3_gram806_run24 := by decide +kernel

private def box17503_3_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram806_run24.bind (run row17503Orientation.signs 4 0x934242a1a2712130))).map Grid.toRows)
private def box17503_3_gram806_run32 : Option (Grid 11) := box17503_3_gram806_run32Rows.map Grid.ofRows
private theorem box17503_3_gram806_run32_eq : (box17503_3_gram806_run24.bind (run row17503Orientation.signs 4 0x934242a1a2712130)) = box17503_3_gram806_run32 := by decide +kernel

private theorem box17503_3_gram806_run : box17503_3_gram805_left.bind (run row17503Orientation.signs 36 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031) = box17503_3_gram806_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031 box17503_3_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a8 box17503_3_gram806_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251 box17503_3_gram806_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x934242a1a2712130321021a993a8429872969276a985a285 box17503_3_gram806_run24_eq (box17503_3_gram806_run32_eq))))

def box17503_3_gram806 : Tree 11 := .close 36 0x934242a1a2712130321021a993a8429872969276a985a2859285954397a154a19781438172514251a94182a0215075a893a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_3_gram806_checked : box17503_3_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram805_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram806_run (by decide +kernel)

private def box17503_3_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram805_right.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a285928597a491a4725182a021a095a8a985a285a943954354a1438182a093a853a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_3_gram807_run0 : Option (Grid 11) := box17503_3_gram807_run0Rows.map Grid.ofRows
private theorem box17503_3_gram807_run0_eq : (box17503_3_gram805_right.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a285928597a491a4725182a021a095a8a985a285a943954354a1438182a093a853a884a1a3819381a0818031)) = box17503_3_gram807_run0 := by decide +kernel

private def box17503_3_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram807_run0.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a285928597a491a4725182a021a095a8a985a285a943954354a14381))).map Grid.toRows)
private def box17503_3_gram807_run8 : Option (Grid 11) := box17503_3_gram807_run8Rows.map Grid.ofRows
private theorem box17503_3_gram807_run8_eq : (box17503_3_gram807_run0.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a285928597a491a4725182a021a095a8a985a285a943954354a14381)) = box17503_3_gram807_run8 := by decide +kernel

private def box17503_3_gram807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram807_run8.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a285928597a491a4725182a0))).map Grid.toRows)
private def box17503_3_gram807_run16 : Option (Grid 11) := box17503_3_gram807_run16Rows.map Grid.ofRows
private theorem box17503_3_gram807_run16_eq : (box17503_3_gram807_run8.bind (run row17503Orientation.signs 8 0x21a9a29821a772969276a285928597a491a4725182a0)) = box17503_3_gram807_run16 := by decide +kernel

private def box17503_3_gram807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram807_run16.bind (run row17503Orientation.signs 3 0x21a9a29821a7))).map Grid.toRows)
private def box17503_3_gram807_run24 : Option (Grid 11) := box17503_3_gram807_run24Rows.map Grid.ofRows
private theorem box17503_3_gram807_run24_eq : (box17503_3_gram807_run16.bind (run row17503Orientation.signs 3 0x21a9a29821a7)) = box17503_3_gram807_run24 := by decide +kernel

private theorem box17503_3_gram807_run : box17503_3_gram805_right.bind (run row17503Orientation.signs 27 0x21a9a29821a772969276a285928597a491a4725182a021a095a8a985a285a943954354a1438182a093a853a884a1a3819381a0818031) = box17503_3_gram807_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a9a29821a772969276a285928597a491a4725182a021a095a8a985a285a943954354a1438182a093a853a884a1a3819381a0818031 box17503_3_gram807_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a9a29821a772969276a285928597a491a4725182a021a095a8a985a285a943954354a14381 box17503_3_gram807_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a9a29821a772969276a285928597a491a4725182a0 box17503_3_gram807_run16_eq (box17503_3_gram807_run24_eq)))

def box17503_3_gram807 : Tree 11 := .close 27 0x21a9a29821a772969276a285928597a491a4725182a021a095a8a985a285a943954354a1438182a093a853a884a1a3819381a0818031
private theorem box17503_3_gram807_checked : box17503_3_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram805_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram807_run (by decide +kernel)

def box17503_3_gram805 : Tree 11 := .split 7 0x87a571a475a174a17451a25151a8 1 8 (183490397521799) box17503_3_gram806 box17503_3_gram807
private theorem box17503_3_gram805_checked : box17503_3_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram801_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram805_run box17503_3_gram805_left_eq box17503_3_gram805_right_eq box17503_3_gram806_checked box17503_3_gram807_checked

def box17503_3_gram801 : Tree 11 := .split 3 0x54a151a8a941 8 10 (-54435532648124) box17503_3_gram802 box17503_3_gram805
private theorem box17503_3_gram801_checked : box17503_3_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram800_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram801_run box17503_3_gram801_left_eq box17503_3_gram801_right_eq box17503_3_gram802_checked box17503_3_gram805_checked

private def box17503_3_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram800_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_3_gram808_run0 : Option (Grid 11) := box17503_3_gram808_run0Rows.map Grid.ofRows
private theorem box17503_3_gram808_run0_eq : (box17503_3_gram800_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_3_gram808_run0 := by decide +kernel

private theorem box17503_3_gram808_run : box17503_3_gram800_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_3_gram808_run0 :=
  box17503_3_gram808_run0_eq

private def box17503_3_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram808_run0 0 0 8 10 (-54435532648124) false).map Grid.toRows)
private def box17503_3_gram808_left : Option (Grid 11) := box17503_3_gram808_leftRows.map Grid.ofRows
private theorem box17503_3_gram808_left_eq : splitChild? row17503Orientation.signs box17503_3_gram808_run0 0 0 8 10 (-54435532648124) false = box17503_3_gram808_left := by decide +kernel

private def box17503_3_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram808_run0 0 0 8 10 (-54435532648124) true).map Grid.toRows)
private def box17503_3_gram808_right : Option (Grid 11) := box17503_3_gram808_rightRows.map Grid.ofRows
private theorem box17503_3_gram808_right_eq : splitChild? row17503Orientation.signs box17503_3_gram808_run0 0 0 8 10 (-54435532648124) true = box17503_3_gram808_right := by decide +kernel

private def box17503_3_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram808_left.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a891a8a94191a4a985954393a854a14381a251a941503153a891a851a884a1a081))).map Grid.toRows)
private def box17503_3_gram809_run0 : Option (Grid 11) := box17503_3_gram809_run0Rows.map Grid.ofRows
private theorem box17503_3_gram809_run0_eq : (box17503_3_gram808_left.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a891a8a94191a4a985954393a854a14381a251a941503153a891a851a884a1a081)) = box17503_3_gram809_run0 := by decide +kernel

private def box17503_3_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram809_run0.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a891a8a94191a4a985954393a854a14381))).map Grid.toRows)
private def box17503_3_gram809_run8 : Option (Grid 11) := box17503_3_gram809_run8Rows.map Grid.ofRows
private theorem box17503_3_gram809_run8_eq : (box17503_3_gram809_run0.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a891a8a94191a4a985954393a854a14381)) = box17503_3_gram809_run8 := by decide +kernel

private def box17503_3_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram809_run8.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a8))).map Grid.toRows)
private def box17503_3_gram809_run16 : Option (Grid 11) := box17503_3_gram809_run16Rows.map Grid.ofRows
private theorem box17503_3_gram809_run16_eq : (box17503_3_gram809_run8.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a8)) = box17503_3_gram809_run16 := by decide +kernel

private def box17503_3_gram809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram809_run16.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941))).map Grid.toRows)
private def box17503_3_gram809_run24 : Option (Grid 11) := box17503_3_gram809_run24Rows.map Grid.ofRows
private theorem box17503_3_gram809_run24_eq : (box17503_3_gram809_run16.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941)) = box17503_3_gram809_run24 := by decide +kernel

private def box17503_3_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram809_run24.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941))).map Grid.toRows)
private def box17503_3_gram809_run32 : Option (Grid 11) := box17503_3_gram809_run32Rows.map Grid.ofRows
private theorem box17503_3_gram809_run32_eq : (box17503_3_gram809_run24.bind (run row17503Orientation.signs 8 0x90529271903195a893a850a850987296a083905297a192a1a391a941)) = box17503_3_gram809_run32 := by decide +kernel

private def box17503_3_gram809_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram809_run32.bind (run row17503Orientation.signs 6 0x90529271903195a893a850a8))).map Grid.toRows)
private def box17503_3_gram809_run40 : Option (Grid 11) := box17503_3_gram809_run40Rows.map Grid.ofRows
private theorem box17503_3_gram809_run40_eq : (box17503_3_gram809_run32.bind (run row17503Orientation.signs 6 0x90529271903195a893a850a8)) = box17503_3_gram809_run40 := by decide +kernel

private theorem box17503_3_gram809_run : box17503_3_gram808_left.bind (run row17503Orientation.signs 46 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a891a8a94191a4a985954393a854a14381a251a941503153a891a851a884a1a081) = box17503_3_gram809_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a891a8a94191a4a985954393a854a14381a251a941503153a891a851a884a1a081 box17503_3_gram809_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a891a8a94191a4a985954393a854a14381 box17503_3_gram809_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a8 box17503_3_gram809_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941 box17503_3_gram809_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x90529271903195a893a850a850987296a083905297a192a1a391a941 box17503_3_gram809_run32_eq (box17503_3_gram809_run40_eq)))))

private def box17503_3_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram809_run40 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram809_left : Option (Grid 11) := box17503_3_gram809_leftRows.map Grid.ofRows
private theorem box17503_3_gram809_left_eq : splitChild? row17503Orientation.signs box17503_3_gram809_run40 0 0 1 8 (183490397521799) false = box17503_3_gram809_left := by decide +kernel

private def box17503_3_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram809_run40 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram809_right : Option (Grid 11) := box17503_3_gram809_rightRows.map Grid.ofRows
private theorem box17503_3_gram809_right_eq : splitChild? row17503Orientation.signs box17503_3_gram809_run40 0 0 1 8 (183490397521799) true = box17503_3_gram809_right := by decide +kernel

private def box17503_3_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram809_left.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_3_gram810_run0 : Option (Grid 11) := box17503_3_gram810_run0Rows.map Grid.ofRows
private theorem box17503_3_gram810_run0_eq : (box17503_3_gram809_left.bind (run row17503Orientation.signs 1 0x9310)) = box17503_3_gram810_run0 := by decide +kernel

private theorem box17503_3_gram810_run : box17503_3_gram809_left.bind (run row17503Orientation.signs 1 0x9310) = box17503_3_gram810_run0 :=
  box17503_3_gram810_run0_eq

def box17503_3_gram810 : Tree 11 := .close 1 0x9310
private theorem box17503_3_gram810_checked : box17503_3_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram809_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram810_run (by decide +kernel)

private def box17503_3_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram809_right.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_3_gram811_run0 : Option (Grid 11) := box17503_3_gram811_run0Rows.map Grid.ofRows
private theorem box17503_3_gram811_run0_eq : (box17503_3_gram809_right.bind (run row17503Orientation.signs 1 0x9310)) = box17503_3_gram811_run0 := by decide +kernel

private theorem box17503_3_gram811_run : box17503_3_gram809_right.bind (run row17503Orientation.signs 1 0x9310) = box17503_3_gram811_run0 :=
  box17503_3_gram811_run0_eq

def box17503_3_gram811 : Tree 11 := .close 1 0x9310
private theorem box17503_3_gram811_checked : box17503_3_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram809_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram811_run (by decide +kernel)

def box17503_3_gram809 : Tree 11 := .split 46 0x90529271903195a893a850a850987296a083905297a192a1a391a941903195a891a4a94191a8a98595a8a941a98591a4954393a8a9859543a94193a891a8a94191a4a985954393a854a14381a251a941503153a891a851a884a1a081 1 8 (183490397521799) box17503_3_gram810 box17503_3_gram811
private theorem box17503_3_gram809_checked : box17503_3_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram808_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram809_run box17503_3_gram809_left_eq box17503_3_gram809_right_eq box17503_3_gram810_checked box17503_3_gram811_checked

private def box17503_3_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram808_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a8a941918393a8a941918354a1a25193a853a851a884a1a381a941))).map Grid.toRows)
private def box17503_3_gram812_run0 : Option (Grid 11) := box17503_3_gram812_run0Rows.map Grid.ofRows
private theorem box17503_3_gram812_run0_eq : (box17503_3_gram808_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a8a941918393a8a941918354a1a25193a853a851a884a1a381a941)) = box17503_3_gram812_run0 := by decide +kernel

private def box17503_3_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram812_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_3_gram812_run8 : Option (Grid 11) := box17503_3_gram812_run8Rows.map Grid.ofRows
private theorem box17503_3_gram812_run8_eq : (box17503_3_gram812_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a8a941918393a8a9419183)) = box17503_3_gram812_run8 := by decide +kernel

private def box17503_3_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram812_run8.bind (run row17503Orientation.signs 7 0x93a8a941918393a8a941918393a8))).map Grid.toRows)
private def box17503_3_gram812_run16 : Option (Grid 11) := box17503_3_gram812_run16Rows.map Grid.ofRows
private theorem box17503_3_gram812_run16_eq : (box17503_3_gram812_run8.bind (run row17503Orientation.signs 7 0x93a8a941918393a8a941918393a8)) = box17503_3_gram812_run16 := by decide +kernel

private theorem box17503_3_gram812_run : box17503_3_gram808_right.bind (run row17503Orientation.signs 23 0x93a8a941918393a8a941918393a8a941918393a8a941918393a8a941918354a1a25193a853a851a884a1a381a941) = box17503_3_gram812_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a8a941918393a8a941918393a8a941918393a8a941918393a8a941918354a1a25193a853a851a884a1a381a941 box17503_3_gram812_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a8a941918393a8a941918393a8a941918393a8a941918393a8a9419183 box17503_3_gram812_run8_eq (box17503_3_gram812_run16_eq))

private def box17503_3_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram812_run16 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram812_left : Option (Grid 11) := box17503_3_gram812_leftRows.map Grid.ofRows
private theorem box17503_3_gram812_left_eq : splitChild? row17503Orientation.signs box17503_3_gram812_run16 0 0 1 8 (183490397521799) false = box17503_3_gram812_left := by decide +kernel

private def box17503_3_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram812_run16 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram812_right : Option (Grid 11) := box17503_3_gram812_rightRows.map Grid.ofRows
private theorem box17503_3_gram812_right_eq : splitChild? row17503Orientation.signs box17503_3_gram812_run16 0 0 1 8 (183490397521799) true = box17503_3_gram812_right := by decide +kernel

private def box17503_3_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram812_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a28591a49183a943954375a1438182a093a851a8a985954384a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram813_run0 : Option (Grid 11) := box17503_3_gram813_run0Rows.map Grid.ofRows
private theorem box17503_3_gram813_run0_eq : (box17503_3_gram812_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a28591a49183a943954375a1438182a093a851a8a985954384a1a3814381a0818031)) = box17503_3_gram813_run0 := by decide +kernel

private def box17503_3_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram813_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a28591a49183a943954375a1438182a093a8))).map Grid.toRows)
private def box17503_3_gram813_run8 : Option (Grid 11) := box17503_3_gram813_run8Rows.map Grid.ofRows
private theorem box17503_3_gram813_run8_eq : (box17503_3_gram813_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a28591a49183a943954375a1438182a093a8)) = box17503_3_gram813_run8 := by decide +kernel

private def box17503_3_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram813_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a285))).map Grid.toRows)
private def box17503_3_gram813_run16 : Option (Grid 11) := box17503_3_gram813_run16Rows.map Grid.ofRows
private theorem box17503_3_gram813_run16_eq : (box17503_3_gram813_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a285)) = box17503_3_gram813_run16 := by decide +kernel

private def box17503_3_gram813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram813_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a285928591a4))).map Grid.toRows)
private def box17503_3_gram813_run24 : Option (Grid 11) := box17503_3_gram813_run24Rows.map Grid.ofRows
private theorem box17503_3_gram813_run24_eq : (box17503_3_gram813_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a285928591a4)) = box17503_3_gram813_run24 := by decide +kernel

private def box17503_3_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram813_run24.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_3_gram813_run32 : Option (Grid 11) := box17503_3_gram813_run32Rows.map Grid.ofRows
private theorem box17503_3_gram813_run32_eq : (box17503_3_gram813_run24.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_3_gram813_run32 := by decide +kernel

private theorem box17503_3_gram813_run : box17503_3_gram812_left.bind (run row17503Orientation.signs 34 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a28591a49183a943954375a1438182a093a851a8a985954384a1a3814381a0818031) = box17503_3_gram813_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a28591a49183a943954375a1438182a093a851a8a985954384a1a3814381a0818031 box17503_3_gram813_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a28591a49183a943954375a1438182a093a8 box17503_3_gram813_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a285 box17503_3_gram813_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a8a29892768295a285928591a4 box17503_3_gram813_run24_eq (box17503_3_gram813_run32_eq))))

def box17503_3_gram813 : Tree 11 := .close 34 0x312032a921a993a8a29892768295a285928591a497a17251a94182a021a095a8a985a28591a49183a943954375a1438182a093a851a8a985954384a1a3814381a0818031
private theorem box17503_3_gram813_checked : box17503_3_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram812_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram813_run (by decide +kernel)

private def box17503_3_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram812_right.bind (run row17503Orientation.signs 8 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram814_run0 : Option (Grid 11) := box17503_3_gram814_run0Rows.map Grid.ofRows
private theorem box17503_3_gram814_run0_eq : (box17503_3_gram812_right.bind (run row17503Orientation.signs 8 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031)) = box17503_3_gram814_run0 := by decide +kernel

private def box17503_3_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram814_run0.bind (run row17503Orientation.signs 8 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985))).map Grid.toRows)
private def box17503_3_gram814_run8 : Option (Grid 11) := box17503_3_gram814_run8Rows.map Grid.ofRows
private theorem box17503_3_gram814_run8_eq : (box17503_3_gram814_run0.bind (run row17503Orientation.signs 8 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985)) = box17503_3_gram814_run8 := by decide +kernel

private def box17503_3_gram814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram814_run8.bind (run row17503Orientation.signs 8 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a943))).map Grid.toRows)
private def box17503_3_gram814_run16 : Option (Grid 11) := box17503_3_gram814_run16Rows.map Grid.ofRows
private theorem box17503_3_gram814_run16_eq : (box17503_3_gram814_run8.bind (run row17503Orientation.signs 8 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a943)) = box17503_3_gram814_run16 := by decide +kernel

private def box17503_3_gram814_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram814_run16.bind (run row17503Orientation.signs 8 0x918393819180931091a49183905292a1))).map Grid.toRows)
private def box17503_3_gram814_run24 : Option (Grid 11) := box17503_3_gram814_run24Rows.map Grid.ofRows
private theorem box17503_3_gram814_run24_eq : (box17503_3_gram814_run16.bind (run row17503Orientation.signs 8 0x918393819180931091a49183905292a1)) = box17503_3_gram814_run24 := by decide +kernel

private theorem box17503_3_gram814_run : box17503_3_gram812_right.bind (run row17503Orientation.signs 32 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031) = box17503_3_gram814_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031 box17503_3_gram814_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985 box17503_3_gram814_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a943 box17503_3_gram814_run16_eq (box17503_3_gram814_run24_eq)))

def box17503_3_gram814 : Tree 11 := .close 32 0x918393819180931091a49183905292a1a941903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031
private theorem box17503_3_gram814_checked : box17503_3_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram812_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram814_run (by decide +kernel)

def box17503_3_gram812 : Tree 11 := .split 23 0x93a8a941918393a8a941918393a8a941918393a8a941918393a8a941918354a1a25193a853a851a884a1a381a941 1 8 (183490397521799) box17503_3_gram813 box17503_3_gram814
private theorem box17503_3_gram812_checked : box17503_3_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram808_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram812_run box17503_3_gram812_left_eq box17503_3_gram812_right_eq box17503_3_gram813_checked box17503_3_gram814_checked

def box17503_3_gram808 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-54435532648124) box17503_3_gram809 box17503_3_gram812
private theorem box17503_3_gram808_checked : box17503_3_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram800_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram808_run box17503_3_gram808_left_eq box17503_3_gram808_right_eq box17503_3_gram809_checked box17503_3_gram812_checked

def box17503_3_gram800 : Tree 11 := .split 6 0x918393819183938191838431 1 10 (131618257127873) box17503_3_gram801 box17503_3_gram808
private theorem box17503_3_gram800_checked : box17503_3_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram786_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram800_run box17503_3_gram800_left_eq box17503_3_gram800_right_eq box17503_3_gram801_checked box17503_3_gram808_checked

def box17503_3_gram786 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram787 box17503_3_gram800
theorem box17503_3_gram786_checked : box17503_3_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram760_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram786_run box17503_3_gram786_left_eq box17503_3_gram786_right_eq box17503_3_gram787_checked box17503_3_gram800_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
