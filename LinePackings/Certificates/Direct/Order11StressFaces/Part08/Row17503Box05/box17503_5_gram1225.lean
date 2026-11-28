module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1193_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083))).map Grid.toRows)
private def box17503_5_gram1225_run0 : Option (Grid 11) := box17503_5_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1225_run0_eq : (box17503_5_gram1193_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083)) = box17503_5_gram1225_run0 := by decide +kernel

private theorem box17503_5_gram1225_run : box17503_5_gram1193_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083) = box17503_5_gram1225_run0 :=
  box17503_5_gram1225_run0_eq

private def box17503_5_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1225_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram1225_left : Option (Grid 11) := box17503_5_gram1225_leftRows.map Grid.ofRows
private theorem box17503_5_gram1225_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1225_run0 0 0 1 8 (172069478299726) false = box17503_5_gram1225_left := by decide +kernel

private def box17503_5_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1225_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram1225_right : Option (Grid 11) := box17503_5_gram1225_rightRows.map Grid.ofRows
private theorem box17503_5_gram1225_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1225_run0 0 0 1 8 (172069478299726) true = box17503_5_gram1225_right := by decide +kernel

private def box17503_5_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1225_left.bind (run row17503Orientation.signs 5 0x9381918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram1226_run0 : Option (Grid 11) := box17503_5_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1226_run0_eq : (box17503_5_gram1225_left.bind (run row17503Orientation.signs 5 0x9381918484a1a0818031)) = box17503_5_gram1226_run0 := by decide +kernel

private theorem box17503_5_gram1226_run : box17503_5_gram1225_left.bind (run row17503Orientation.signs 5 0x9381918484a1a0818031) = box17503_5_gram1226_run0 :=
  box17503_5_gram1226_run0_eq

private def box17503_5_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1226_run0 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram1226_left : Option (Grid 11) := box17503_5_gram1226_leftRows.map Grid.ofRows
private theorem box17503_5_gram1226_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1226_run0 0 0 8 10 (-5278362381398) false = box17503_5_gram1226_left := by decide +kernel

private def box17503_5_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1226_run0 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram1226_right : Option (Grid 11) := box17503_5_gram1226_rightRows.map Grid.ofRows
private theorem box17503_5_gram1226_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1226_run0 0 0 8 10 (-5278362381398) true = box17503_5_gram1226_right := by decide +kernel

private def box17503_5_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1226_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_5_gram1227_run0 : Option (Grid 11) := box17503_5_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1227_run0_eq : (box17503_5_gram1226_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_5_gram1227_run0 := by decide +kernel

private theorem box17503_5_gram1227_run : box17503_5_gram1226_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_5_gram1227_run0 :=
  box17503_5_gram1227_run0_eq

private def box17503_5_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1227_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1227_left : Option (Grid 11) := box17503_5_gram1227_leftRows.map Grid.ofRows
private theorem box17503_5_gram1227_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1227_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1227_left := by decide +kernel

private def box17503_5_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1227_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1227_right : Option (Grid 11) := box17503_5_gram1227_rightRows.map Grid.ofRows
private theorem box17503_5_gram1227_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1227_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1227_right := by decide +kernel

private def box17503_5_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1227_left.bind (run row17503Orientation.signs 8 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a25151a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram1228_run0 : Option (Grid 11) := box17503_5_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1228_run0_eq : (box17503_5_gram1227_left.bind (run row17503Orientation.signs 8 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a25151a8918484a140a1a381a081)) = box17503_5_gram1228_run0 := by decide +kernel

private def box17503_5_gram1228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1228_run0.bind (run row17503Orientation.signs 8 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0a285918382a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_5_gram1228_run8 : Option (Grid 11) := box17503_5_gram1228_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1228_run8_eq : (box17503_5_gram1228_run0.bind (run row17503Orientation.signs 8 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0a285918382a0a28582a0a28582a0a285)) = box17503_5_gram1228_run8 := by decide +kernel

private def box17503_5_gram1228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1228_run8.bind (run row17503Orientation.signs 8 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0))).map Grid.toRows)
private def box17503_5_gram1228_run16 : Option (Grid 11) := box17503_5_gram1228_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1228_run16_eq : (box17503_5_gram1228_run8.bind (run row17503Orientation.signs 8 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0)) = box17503_5_gram1228_run16 := by decide +kernel

private def box17503_5_gram1228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1228_run16.bind (run row17503Orientation.signs 7 0x32a84298923182a0a28582a0a285))).map Grid.toRows)
private def box17503_5_gram1228_run24 : Option (Grid 11) := box17503_5_gram1228_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1228_run24_eq : (box17503_5_gram1228_run16.bind (run row17503Orientation.signs 7 0x32a84298923182a0a28582a0a285)) = box17503_5_gram1228_run24 := by decide +kernel

private theorem box17503_5_gram1228_run : box17503_5_gram1227_left.bind (run row17503Orientation.signs 31 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a25151a8918484a140a1a381a081) = box17503_5_gram1228_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a25151a8918484a140a1a381a081 box17503_5_gram1228_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0a285918382a0a28582a0a28582a0a285 box17503_5_gram1228_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0 box17503_5_gram1228_run16_eq (box17503_5_gram1228_run24_eq)))

private def box17503_5_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1228_run24 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1228_left : Option (Grid 11) := box17503_5_gram1228_leftRows.map Grid.ofRows
private theorem box17503_5_gram1228_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1228_run24 0 0 1 8 (159705755286427) false = box17503_5_gram1228_left := by decide +kernel

private def box17503_5_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1228_run24 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1228_right : Option (Grid 11) := box17503_5_gram1228_rightRows.map Grid.ofRows
private theorem box17503_5_gram1228_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1228_run24 0 0 1 8 (159705755286427) true = box17503_5_gram1228_right := by decide +kernel

private def box17503_5_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1228_left.bind (run row17503Orientation.signs 8 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a890a870a850a8a28587a3a9439243a981a3814381a08190819231803142a02130))).map Grid.toRows)
private def box17503_5_gram1229_run0 : Option (Grid 11) := box17503_5_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1229_run0_eq : (box17503_5_gram1228_left.bind (run row17503Orientation.signs 8 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a890a870a850a8a28587a3a9439243a981a3814381a08190819231803142a02130)) = box17503_5_gram1229_run0 := by decide +kernel

private def box17503_5_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1229_run0.bind (run row17503Orientation.signs 8 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a890a870a850a8a28587a3a9439243a981))).map Grid.toRows)
private def box17503_5_gram1229_run8 : Option (Grid 11) := box17503_5_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1229_run8_eq : (box17503_5_gram1229_run0.bind (run row17503Orientation.signs 8 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a890a870a850a8a28587a3a9439243a981)) = box17503_5_gram1229_run8 := by decide +kernel

private def box17503_5_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1229_run8.bind (run row17503Orientation.signs 8 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a8))).map Grid.toRows)
private def box17503_5_gram1229_run16 : Option (Grid 11) := box17503_5_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1229_run16_eq : (box17503_5_gram1229_run8.bind (run row17503Orientation.signs 8 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a8)) = box17503_5_gram1229_run16 := by decide +kernel

private def box17503_5_gram1229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1229_run16.bind (run row17503Orientation.signs 8 0x40989076809460546592509295829052))).map Grid.toRows)
private def box17503_5_gram1229_run24 : Option (Grid 11) := box17503_5_gram1229_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1229_run24_eq : (box17503_5_gram1229_run16.bind (run row17503Orientation.signs 8 0x40989076809460546592509295829052)) = box17503_5_gram1229_run24 := by decide +kernel

private theorem box17503_5_gram1229_run : box17503_5_gram1228_left.bind (run row17503Orientation.signs 32 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a890a870a850a8a28587a3a9439243a981a3814381a08190819231803142a02130) = box17503_5_gram1229_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a890a870a850a8a28587a3a9439243a981a3814381a08190819231803142a02130 box17503_5_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a890a870a850a8a28587a3a9439243a981 box17503_5_gram1229_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a8 box17503_5_gram1229_run16_eq (box17503_5_gram1229_run24_eq)))

def box17503_5_gram1229 : Tree 11 := .close 32 0x4098907680946054659250929582905254a1408184a082a0958097a892a851a890a870a850a8a28587a3a9439243a981a3814381a08190819231803142a02130
private theorem box17503_5_gram1229_checked : box17503_5_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1228_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1229_run (by decide +kernel)

private def box17503_5_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1228_right.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a8a943a381438140819231803142a02130))).map Grid.toRows)
private def box17503_5_gram1230_run0 : Option (Grid 11) := box17503_5_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1230_run0_eq : (box17503_5_gram1228_right.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a8a943a381438140819231803142a02130)) = box17503_5_gram1230_run0 := by decide +kernel

private def box17503_5_gram1230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1230_run0.bind (run row17503Orientation.signs 6 0x312021a44293324093a892a8))).map Grid.toRows)
private def box17503_5_gram1230_run8 : Option (Grid 11) := box17503_5_gram1230_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1230_run8_eq : (box17503_5_gram1230_run0.bind (run row17503Orientation.signs 6 0x312021a44293324093a892a8)) = box17503_5_gram1230_run8 := by decide +kernel

private theorem box17503_5_gram1230_run : box17503_5_gram1228_right.bind (run row17503Orientation.signs 14 0x312021a44293324093a892a8a943a381438140819231803142a02130) = box17503_5_gram1230_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312021a44293324093a892a8a943a381438140819231803142a02130 box17503_5_gram1230_run0_eq (box17503_5_gram1230_run8_eq)

def box17503_5_gram1230 : Tree 11 := .close 14 0x312021a44293324093a892a8a943a381438140819231803142a02130
private theorem box17503_5_gram1230_checked : box17503_5_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1228_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1230_run (by decide +kernel)

def box17503_5_gram1228 : Tree 11 := .split 31 0x32a84298923182a0a28582a0a28582a093a832a8a28582a0a285a94182a0a285918382a0a28582a0a28582a0a28582a0a25151a8918484a140a1a381a081 1 8 (159705755286427) box17503_5_gram1229 box17503_5_gram1230
private theorem box17503_5_gram1228_checked : box17503_5_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1227_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1228_run box17503_5_gram1228_left_eq box17503_5_gram1228_right_eq box17503_5_gram1229_checked box17503_5_gram1230_checked

private def box17503_5_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1227_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4918354a182a0a28582a0a25151a454a153a851a851a4918484a154a1a371a041))).map Grid.toRows)
private def box17503_5_gram1231_run0 : Option (Grid 11) := box17503_5_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1231_run0_eq : (box17503_5_gram1227_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4918354a182a0a28582a0a25151a454a153a851a851a4918484a154a1a371a041)) = box17503_5_gram1231_run0 := by decide +kernel

private def box17503_5_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1231_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4918354a182a0a28582a0a25151a454a1))).map Grid.toRows)
private def box17503_5_gram1231_run8 : Option (Grid 11) := box17503_5_gram1231_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1231_run8_eq : (box17503_5_gram1231_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4918354a182a0a28582a0a25151a454a1)) = box17503_5_gram1231_run8 := by decide +kernel

private def box17503_5_gram1231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1231_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4))).map Grid.toRows)
private def box17503_5_gram1231_run16 : Option (Grid 11) := box17503_5_gram1231_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1231_run16_eq : (box17503_5_gram1231_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4)) = box17503_5_gram1231_run16 := by decide +kernel

private def box17503_5_gram1231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1231_run16.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0))).map Grid.toRows)
private def box17503_5_gram1231_run24 : Option (Grid 11) := box17503_5_gram1231_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1231_run24_eq : (box17503_5_gram1231_run16.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0)) = box17503_5_gram1231_run24 := by decide +kernel

private def box17503_5_gram1231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1231_run24.bind (run row17503Orientation.signs 6 0x93a8a285a94182a0a28582a0))).map Grid.toRows)
private def box17503_5_gram1231_run32 : Option (Grid 11) := box17503_5_gram1231_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1231_run32_eq : (box17503_5_gram1231_run24.bind (run row17503Orientation.signs 6 0x93a8a285a94182a0a28582a0)) = box17503_5_gram1231_run32 := by decide +kernel

private theorem box17503_5_gram1231_run : box17503_5_gram1227_right.bind (run row17503Orientation.signs 38 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4918354a182a0a28582a0a25151a454a153a851a851a4918484a154a1a371a041) = box17503_5_gram1231_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4918354a182a0a28582a0a25151a454a153a851a851a4918484a154a1a371a041 box17503_5_gram1231_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4918354a182a0a28582a0a25151a454a1 box17503_5_gram1231_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4 box17503_5_gram1231_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0 box17503_5_gram1231_run24_eq (box17503_5_gram1231_run32_eq))))

private def box17503_5_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1231_run32 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1231_left : Option (Grid 11) := box17503_5_gram1231_leftRows.map Grid.ofRows
private theorem box17503_5_gram1231_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1231_run32 0 0 1 8 (159705755286427) false = box17503_5_gram1231_left := by decide +kernel

private def box17503_5_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1231_run32 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1231_right : Option (Grid 11) := box17503_5_gram1231_rightRows.map Grid.ofRows
private theorem box17503_5_gram1231_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1231_run32 0 0 1 8 (159705755286427) true = box17503_5_gram1231_right := by decide +kernel

private def box17503_5_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1231_left.bind (run row17503Orientation.signs 8 0x93212130321032a9a285219382a032a093a8a2859184a94384a1a3814381a081803182a0))).map Grid.toRows)
private def box17503_5_gram1232_run0 : Option (Grid 11) := box17503_5_gram1232_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1232_run0_eq : (box17503_5_gram1231_left.bind (run row17503Orientation.signs 8 0x93212130321032a9a285219382a032a093a8a2859184a94384a1a3814381a081803182a0)) = box17503_5_gram1232_run0 := by decide +kernel

private def box17503_5_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1232_run0.bind (run row17503Orientation.signs 8 0x93212130321032a9a285219382a032a093a8a285))).map Grid.toRows)
private def box17503_5_gram1232_run8 : Option (Grid 11) := box17503_5_gram1232_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1232_run8_eq : (box17503_5_gram1232_run0.bind (run row17503Orientation.signs 8 0x93212130321032a9a285219382a032a093a8a285)) = box17503_5_gram1232_run8 := by decide +kernel

private def box17503_5_gram1232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1232_run8.bind (run row17503Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box17503_5_gram1232_run16 : Option (Grid 11) := box17503_5_gram1232_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1232_run16_eq : (box17503_5_gram1232_run8.bind (run row17503Orientation.signs 2 0x93212130)) = box17503_5_gram1232_run16 := by decide +kernel

private theorem box17503_5_gram1232_run : box17503_5_gram1231_left.bind (run row17503Orientation.signs 18 0x93212130321032a9a285219382a032a093a8a2859184a94384a1a3814381a081803182a0) = box17503_5_gram1232_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93212130321032a9a285219382a032a093a8a2859184a94384a1a3814381a081803182a0 box17503_5_gram1232_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93212130321032a9a285219382a032a093a8a285 box17503_5_gram1232_run8_eq (box17503_5_gram1232_run16_eq))

def box17503_5_gram1232 : Tree 11 := .close 18 0x93212130321032a9a285219382a032a093a8a2859184a94384a1a3814381a081803182a0
private theorem box17503_5_gram1232_checked : box17503_5_gram1232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1231_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1232_run (by decide +kernel)

private def box17503_5_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1231_right.bind (run row17503Orientation.signs 8 0xa8408410a09840989052408192a850a8a2859285a943954384a1a3814381a08150819031803182a0))).map Grid.toRows)
private def box17503_5_gram1233_run0 : Option (Grid 11) := box17503_5_gram1233_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1233_run0_eq : (box17503_5_gram1231_right.bind (run row17503Orientation.signs 8 0xa8408410a09840989052408192a850a8a2859285a943954384a1a3814381a08150819031803182a0)) = box17503_5_gram1233_run0 := by decide +kernel

private def box17503_5_gram1233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1233_run0.bind (run row17503Orientation.signs 8 0xa8408410a09840989052408192a850a8a2859285a9439543))).map Grid.toRows)
private def box17503_5_gram1233_run8 : Option (Grid 11) := box17503_5_gram1233_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1233_run8_eq : (box17503_5_gram1233_run0.bind (run row17503Orientation.signs 8 0xa8408410a09840989052408192a850a8a2859285a9439543)) = box17503_5_gram1233_run8 := by decide +kernel

private def box17503_5_gram1233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1233_run8.bind (run row17503Orientation.signs 4 0xa8408410a0984098))).map Grid.toRows)
private def box17503_5_gram1233_run16 : Option (Grid 11) := box17503_5_gram1233_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1233_run16_eq : (box17503_5_gram1233_run8.bind (run row17503Orientation.signs 4 0xa8408410a0984098)) = box17503_5_gram1233_run16 := by decide +kernel

private theorem box17503_5_gram1233_run : box17503_5_gram1231_right.bind (run row17503Orientation.signs 20 0xa8408410a09840989052408192a850a8a2859285a943954384a1a3814381a08150819031803182a0) = box17503_5_gram1233_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa8408410a09840989052408192a850a8a2859285a943954384a1a3814381a08150819031803182a0 box17503_5_gram1233_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa8408410a09840989052408192a850a8a2859285a9439543 box17503_5_gram1233_run8_eq (box17503_5_gram1233_run16_eq))

def box17503_5_gram1233 : Tree 11 := .close 20 0xa8408410a09840989052408192a850a8a2859285a943954384a1a3814381a08150819031803182a0
private theorem box17503_5_gram1233_checked : box17503_5_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1231_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1233_run (by decide +kernel)

def box17503_5_gram1231 : Tree 11 := .split 38 0x93a8a285a94182a0a28582a0a28582a0a285918382a093a8a28582a0a28554a1a94182a0a28582a0a28551a4918354a182a0a28582a0a25151a454a153a851a851a4918484a154a1a371a041 1 8 (159705755286427) box17503_5_gram1232 box17503_5_gram1233
private theorem box17503_5_gram1231_checked : box17503_5_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1227_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1231_run box17503_5_gram1231_left_eq box17503_5_gram1231_right_eq box17503_5_gram1232_checked box17503_5_gram1233_checked

def box17503_5_gram1227 : Tree 11 := .split 1 0xa285 1 10 (158493211937338) box17503_5_gram1228 box17503_5_gram1231
private theorem box17503_5_gram1227_checked : box17503_5_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1226_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1227_run box17503_5_gram1227_left_eq box17503_5_gram1227_right_eq box17503_5_gram1228_checked box17503_5_gram1231_checked

private def box17503_5_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1226_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_5_gram1234_run0 : Option (Grid 11) := box17503_5_gram1234_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1234_run0_eq : (box17503_5_gram1226_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_5_gram1234_run0 := by decide +kernel

private theorem box17503_5_gram1234_run : box17503_5_gram1226_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_5_gram1234_run0 :=
  box17503_5_gram1234_run0_eq

private def box17503_5_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1234_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1234_left : Option (Grid 11) := box17503_5_gram1234_leftRows.map Grid.ofRows
private theorem box17503_5_gram1234_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1234_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1234_left := by decide +kernel

private def box17503_5_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1234_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1234_right : Option (Grid 11) := box17503_5_gram1234_rightRows.map Grid.ofRows
private theorem box17503_5_gram1234_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1234_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1234_right := by decide +kernel

private def box17503_5_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1234_left.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a94182a051a4918354a1a2519031a38075a853a851a851a4918484a154a1a381a081))).map Grid.toRows)
private def box17503_5_gram1235_run0 : Option (Grid 11) := box17503_5_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1235_run0_eq : (box17503_5_gram1234_left.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a94182a051a4918354a1a2519031a38075a853a851a851a4918484a154a1a381a081)) = box17503_5_gram1235_run0 := by decide +kernel

private def box17503_5_gram1235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1235_run0.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a94182a051a4918354a1a2519031a38075a8))).map Grid.toRows)
private def box17503_5_gram1235_run8 : Option (Grid 11) := box17503_5_gram1235_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1235_run8_eq : (box17503_5_gram1235_run0.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a94182a051a4918354a1a2519031a38075a8)) = box17503_5_gram1235_run8 := by decide +kernel

private def box17503_5_gram1235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1235_run8.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a941))).map Grid.toRows)
private def box17503_5_gram1235_run16 : Option (Grid 11) := box17503_5_gram1235_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1235_run16_eq : (box17503_5_gram1235_run8.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a941)) = box17503_5_gram1235_run16 := by decide +kernel

private def box17503_5_gram1235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1235_run16.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a021303285))).map Grid.toRows)
private def box17503_5_gram1235_run24 : Option (Grid 11) := box17503_5_gram1235_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1235_run24_eq : (box17503_5_gram1235_run16.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a021303285)) = box17503_5_gram1235_run24 := by decide +kernel

private def box17503_5_gram1235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1235_run24.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0))).map Grid.toRows)
private def box17503_5_gram1235_run32 : Option (Grid 11) := box17503_5_gram1235_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1235_run32_eq : (box17503_5_gram1235_run24.bind (run row17503Orientation.signs 8 0x3285a25182a0213032859183a25182a0)) = box17503_5_gram1235_run32 := by decide +kernel

private theorem box17503_5_gram1235_run : box17503_5_gram1234_left.bind (run row17503Orientation.signs 40 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a94182a051a4918354a1a2519031a38075a853a851a851a4918484a154a1a381a081) = box17503_5_gram1235_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a94182a051a4918354a1a2519031a38075a853a851a851a4918484a154a1a381a081 box17503_5_gram1235_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a94182a051a4918354a1a2519031a38075a8 box17503_5_gram1235_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a941 box17503_5_gram1235_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a021303285 box17503_5_gram1235_run24_eq (box17503_5_gram1235_run32_eq))))

private def box17503_5_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1235_run32 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1235_left : Option (Grid 11) := box17503_5_gram1235_leftRows.map Grid.ofRows
private theorem box17503_5_gram1235_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1235_run32 0 0 1 8 (159705755286427) false = box17503_5_gram1235_left := by decide +kernel

private def box17503_5_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1235_run32 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1235_right : Option (Grid 11) := box17503_5_gram1235_rightRows.map Grid.ofRows
private theorem box17503_5_gram1235_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1235_run32 0 0 1 8 (159705755286427) true = box17503_5_gram1235_right := by decide +kernel

private def box17503_5_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1235_left.bind (run row17503Orientation.signs 8 0x907660736392923132a0a380213097a893a890a870a8328591a487a3a943a981a3814381a081a251803182a02130))).map Grid.toRows)
private def box17503_5_gram1236_run0 : Option (Grid 11) := box17503_5_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1236_run0_eq : (box17503_5_gram1235_left.bind (run row17503Orientation.signs 8 0x907660736392923132a0a380213097a893a890a870a8328591a487a3a943a981a3814381a081a251803182a02130)) = box17503_5_gram1236_run0 := by decide +kernel

private def box17503_5_gram1236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1236_run0.bind (run row17503Orientation.signs 8 0x907660736392923132a0a380213097a893a890a870a8328591a487a3a943))).map Grid.toRows)
private def box17503_5_gram1236_run8 : Option (Grid 11) := box17503_5_gram1236_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1236_run8_eq : (box17503_5_gram1236_run0.bind (run row17503Orientation.signs 8 0x907660736392923132a0a380213097a893a890a870a8328591a487a3a943)) = box17503_5_gram1236_run8 := by decide +kernel

private def box17503_5_gram1236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1236_run8.bind (run row17503Orientation.signs 7 0x907660736392923132a0a3802130))).map Grid.toRows)
private def box17503_5_gram1236_run16 : Option (Grid 11) := box17503_5_gram1236_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1236_run16_eq : (box17503_5_gram1236_run8.bind (run row17503Orientation.signs 7 0x907660736392923132a0a3802130)) = box17503_5_gram1236_run16 := by decide +kernel

private theorem box17503_5_gram1236_run : box17503_5_gram1235_left.bind (run row17503Orientation.signs 23 0x907660736392923132a0a380213097a893a890a870a8328591a487a3a943a981a3814381a081a251803182a02130) = box17503_5_gram1236_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x907660736392923132a0a380213097a893a890a870a8328591a487a3a943a981a3814381a081a251803182a02130 box17503_5_gram1236_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x907660736392923132a0a380213097a893a890a870a8328591a487a3a943 box17503_5_gram1236_run8_eq (box17503_5_gram1236_run16_eq))

def box17503_5_gram1236 : Tree 11 := .close 23 0x907660736392923132a0a380213097a893a890a870a8328591a487a3a943a981a3814381a081a251803182a02130
private theorem box17503_5_gram1236_checked : box17503_5_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1235_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1236_run (by decide +kernel)

private def box17503_5_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1235_right.bind (run row17503Orientation.signs 8 0x906292313240213090a860a84296328591a48694a981645053a850a89183a94384a1a3814381a0815081408165714251923180316120))).map Grid.toRows)
private def box17503_5_gram1237_run0 : Option (Grid 11) := box17503_5_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1237_run0_eq : (box17503_5_gram1235_right.bind (run row17503Orientation.signs 8 0x906292313240213090a860a84296328591a48694a981645053a850a89183a94384a1a3814381a0815081408165714251923180316120)) = box17503_5_gram1237_run0 := by decide +kernel

private def box17503_5_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1237_run0.bind (run row17503Orientation.signs 8 0x906292313240213090a860a84296328591a48694a981645053a850a89183a94384a1a3814381))).map Grid.toRows)
private def box17503_5_gram1237_run8 : Option (Grid 11) := box17503_5_gram1237_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1237_run8_eq : (box17503_5_gram1237_run0.bind (run row17503Orientation.signs 8 0x906292313240213090a860a84296328591a48694a981645053a850a89183a94384a1a3814381)) = box17503_5_gram1237_run8 := by decide +kernel

private def box17503_5_gram1237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1237_run8.bind (run row17503Orientation.signs 8 0x906292313240213090a860a84296328591a48694a981))).map Grid.toRows)
private def box17503_5_gram1237_run16 : Option (Grid 11) := box17503_5_gram1237_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1237_run16_eq : (box17503_5_gram1237_run8.bind (run row17503Orientation.signs 8 0x906292313240213090a860a84296328591a48694a981)) = box17503_5_gram1237_run16 := by decide +kernel

private def box17503_5_gram1237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1237_run16.bind (run row17503Orientation.signs 3 0x906292313240))).map Grid.toRows)
private def box17503_5_gram1237_run24 : Option (Grid 11) := box17503_5_gram1237_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1237_run24_eq : (box17503_5_gram1237_run16.bind (run row17503Orientation.signs 3 0x906292313240)) = box17503_5_gram1237_run24 := by decide +kernel

private theorem box17503_5_gram1237_run : box17503_5_gram1235_right.bind (run row17503Orientation.signs 27 0x906292313240213090a860a84296328591a48694a981645053a850a89183a94384a1a3814381a0815081408165714251923180316120) = box17503_5_gram1237_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x906292313240213090a860a84296328591a48694a981645053a850a89183a94384a1a3814381a0815081408165714251923180316120 box17503_5_gram1237_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x906292313240213090a860a84296328591a48694a981645053a850a89183a94384a1a3814381 box17503_5_gram1237_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x906292313240213090a860a84296328591a48694a981 box17503_5_gram1237_run16_eq (box17503_5_gram1237_run24_eq)))

def box17503_5_gram1237 : Tree 11 := .close 27 0x906292313240213090a860a84296328591a48694a981645053a850a89183a94384a1a3814381a0815081408165714251923180316120
private theorem box17503_5_gram1237_checked : box17503_5_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1235_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1237_run (by decide +kernel)

def box17503_5_gram1235 : Tree 11 := .split 40 0x3285a25182a0213032859183a25182a0213093a83285a251a94182a0213032859183a25182a0213093a83285a251a94182a051a4918354a1a2519031a38075a853a851a851a4918484a154a1a381a081 1 8 (159705755286427) box17503_5_gram1236 box17503_5_gram1237
private theorem box17503_5_gram1235_checked : box17503_5_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1234_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1235_run box17503_5_gram1235_left_eq box17503_5_gram1235_right_eq box17503_5_gram1236_checked box17503_5_gram1237_checked

private def box17503_5_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1234_right.bind (run row17503Orientation.signs 8 0x93a8328551a454a1a94182a0a25151a4918354a19031a31095a853a851a851a4918484a1a381a041))).map Grid.toRows)
private def box17503_5_gram1238_run0 : Option (Grid 11) := box17503_5_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1238_run0_eq : (box17503_5_gram1234_right.bind (run row17503Orientation.signs 8 0x93a8328551a454a1a94182a0a25151a4918354a19031a31095a853a851a851a4918484a1a381a041)) = box17503_5_gram1238_run0 := by decide +kernel

private def box17503_5_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1238_run0.bind (run row17503Orientation.signs 8 0x93a8328551a454a1a94182a0a25151a4918354a19031a310))).map Grid.toRows)
private def box17503_5_gram1238_run8 : Option (Grid 11) := box17503_5_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1238_run8_eq : (box17503_5_gram1238_run0.bind (run row17503Orientation.signs 8 0x93a8328551a454a1a94182a0a25151a4918354a19031a310)) = box17503_5_gram1238_run8 := by decide +kernel

private def box17503_5_gram1238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1238_run8.bind (run row17503Orientation.signs 4 0x93a8328551a454a1))).map Grid.toRows)
private def box17503_5_gram1238_run16 : Option (Grid 11) := box17503_5_gram1238_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1238_run16_eq : (box17503_5_gram1238_run8.bind (run row17503Orientation.signs 4 0x93a8328551a454a1)) = box17503_5_gram1238_run16 := by decide +kernel

private theorem box17503_5_gram1238_run : box17503_5_gram1234_right.bind (run row17503Orientation.signs 20 0x93a8328551a454a1a94182a0a25151a4918354a19031a31095a853a851a851a4918484a1a381a041) = box17503_5_gram1238_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8328551a454a1a94182a0a25151a4918354a19031a31095a853a851a851a4918484a1a381a041 box17503_5_gram1238_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8328551a454a1a94182a0a25151a4918354a19031a310 box17503_5_gram1238_run8_eq (box17503_5_gram1238_run16_eq))

private def box17503_5_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1238_run16 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1238_left : Option (Grid 11) := box17503_5_gram1238_leftRows.map Grid.ofRows
private theorem box17503_5_gram1238_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1238_run16 0 0 1 8 (159705755286427) false = box17503_5_gram1238_left := by decide +kernel

private def box17503_5_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1238_run16 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1238_right : Option (Grid 11) := box17503_5_gram1238_rightRows.map Grid.ofRows
private theorem box17503_5_gram1238_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1238_run16 0 0 1 8 (159705755286427) true = box17503_5_gram1238_right := by decide +kernel

private def box17503_5_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1238_left.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a0a38093a890a89184a943a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1239_run0 : Option (Grid 11) := box17503_5_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1239_run0_eq : (box17503_5_gram1238_left.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a0a38093a890a89184a943a3814381a0818031)) = box17503_5_gram1239_run0 := by decide +kernel

private def box17503_5_gram1239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1239_run0.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a0a380))).map Grid.toRows)
private def box17503_5_gram1239_run8 : Option (Grid 11) := box17503_5_gram1239_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1239_run8_eq : (box17503_5_gram1239_run0.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a0a380)) = box17503_5_gram1239_run8 := by decide +kernel

private theorem box17503_5_gram1239_run : box17503_5_gram1238_left.bind (run row17503Orientation.signs 16 0x90626032923121303210219332a0a38093a890a89184a943a3814381a0818031) = box17503_5_gram1239_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90626032923121303210219332a0a38093a890a89184a943a3814381a0818031 box17503_5_gram1239_run0_eq (box17503_5_gram1239_run8_eq)

def box17503_5_gram1239 : Tree 11 := .close 16 0x90626032923121303210219332a0a38093a890a89184a943a3814381a0818031
private theorem box17503_5_gram1239_checked : box17503_5_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1238_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1239_run (by decide +kernel)

private def box17503_5_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1238_right.bind (run row17503Orientation.signs 8 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a053a892a891a851a892859183a9439543a38153814381a0815081a25180312130))).map Grid.toRows)
private def box17503_5_gram1240_run0 : Option (Grid 11) := box17503_5_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1240_run0_eq : (box17503_5_gram1238_right.bind (run row17503Orientation.signs 8 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a053a892a891a851a892859183a9439543a38153814381a0815081a25180312130)) = box17503_5_gram1240_run0 := by decide +kernel

private def box17503_5_gram1240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1240_run0.bind (run row17503Orientation.signs 8 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a053a892a891a851a892859183a9439543))).map Grid.toRows)
private def box17503_5_gram1240_run8 : Option (Grid 11) := box17503_5_gram1240_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1240_run8_eq : (box17503_5_gram1240_run0.bind (run row17503Orientation.signs 8 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a053a892a891a851a892859183a9439543)) = box17503_5_gram1240_run8 := by decide +kernel

private def box17503_5_gram1240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1240_run8.bind (run row17503Orientation.signs 8 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a0))).map Grid.toRows)
private def box17503_5_gram1240_run16 : Option (Grid 11) := box17503_5_gram1240_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1240_run16_eq : (box17503_5_gram1240_run8.bind (run row17503Orientation.signs 8 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a0)) = box17503_5_gram1240_run16 := by decide +kernel

private def box17503_5_gram1240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1240_run16.bind (run row17503Orientation.signs 8 0x90529251954195809180213091a890a8))).map Grid.toRows)
private def box17503_5_gram1240_run24 : Option (Grid 11) := box17503_5_gram1240_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1240_run24_eq : (box17503_5_gram1240_run16.bind (run row17503Orientation.signs 8 0x90529251954195809180213091a890a8)) = box17503_5_gram1240_run24 := by decide +kernel

private theorem box17503_5_gram1240_run : box17503_5_gram1238_right.bind (run row17503Orientation.signs 32 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a053a892a891a851a892859183a9439543a38153814381a0815081a25180312130) = box17503_5_gram1240_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a053a892a891a851a892859183a9439543a38153814381a0815081a25180312130 box17503_5_gram1240_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a053a892a891a851a892859183a9439543 box17503_5_gram1240_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a0 box17503_5_gram1240_run16_eq (box17503_5_gram1240_run24_eq)))

def box17503_5_gram1240 : Tree 11 := .close 32 0x90529251954195809180213091a890a850a8328551a4905254a1a941954182a053a892a891a851a892859183a9439543a38153814381a0815081a25180312130
private theorem box17503_5_gram1240_checked : box17503_5_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1238_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1240_run (by decide +kernel)

def box17503_5_gram1238 : Tree 11 := .split 20 0x93a8328551a454a1a94182a0a25151a4918354a19031a31095a853a851a851a4918484a1a381a041 1 8 (159705755286427) box17503_5_gram1239 box17503_5_gram1240
private theorem box17503_5_gram1238_checked : box17503_5_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1234_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1238_run box17503_5_gram1238_left_eq box17503_5_gram1238_right_eq box17503_5_gram1239_checked box17503_5_gram1240_checked

def box17503_5_gram1234 : Tree 11 := .split 1 0xa081 1 10 (158493211937338) box17503_5_gram1235 box17503_5_gram1238
private theorem box17503_5_gram1234_checked : box17503_5_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1226_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1234_run box17503_5_gram1234_left_eq box17503_5_gram1234_right_eq box17503_5_gram1235_checked box17503_5_gram1238_checked

def box17503_5_gram1226 : Tree 11 := .split 5 0x9381918484a1a0818031 8 10 (-5278362381398) box17503_5_gram1227 box17503_5_gram1234
private theorem box17503_5_gram1226_checked : box17503_5_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1225_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1226_run box17503_5_gram1226_left_eq box17503_5_gram1226_right_eq box17503_5_gram1227_checked box17503_5_gram1234_checked

private def box17503_5_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1225_right.bind (run row17503Orientation.signs 4 0x938191a491838031))).map Grid.toRows)
private def box17503_5_gram1241_run0 : Option (Grid 11) := box17503_5_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1241_run0_eq : (box17503_5_gram1225_right.bind (run row17503Orientation.signs 4 0x938191a491838031)) = box17503_5_gram1241_run0 := by decide +kernel

private theorem box17503_5_gram1241_run : box17503_5_gram1225_right.bind (run row17503Orientation.signs 4 0x938191a491838031) = box17503_5_gram1241_run0 :=
  box17503_5_gram1241_run0_eq

private def box17503_5_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1241_run0 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram1241_left : Option (Grid 11) := box17503_5_gram1241_leftRows.map Grid.ofRows
private theorem box17503_5_gram1241_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1241_run0 0 0 8 10 (-5278362381398) false = box17503_5_gram1241_left := by decide +kernel

private def box17503_5_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1241_run0 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram1241_right : Option (Grid 11) := box17503_5_gram1241_rightRows.map Grid.ofRows
private theorem box17503_5_gram1241_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1241_run0 0 0 8 10 (-5278362381398) true = box17503_5_gram1241_right := by decide +kernel

private def box17503_5_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1241_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_5_gram1242_run0 : Option (Grid 11) := box17503_5_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1242_run0_eq : (box17503_5_gram1241_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_5_gram1242_run0 := by decide +kernel

private theorem box17503_5_gram1242_run : box17503_5_gram1241_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_5_gram1242_run0 :=
  box17503_5_gram1242_run0_eq

private def box17503_5_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1242_run0 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1242_left : Option (Grid 11) := box17503_5_gram1242_leftRows.map Grid.ofRows
private theorem box17503_5_gram1242_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1242_run0 0 0 1 10 (158493211937338) false = box17503_5_gram1242_left := by decide +kernel

private def box17503_5_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1242_run0 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1242_right : Option (Grid 11) := box17503_5_gram1242_rightRows.map Grid.ofRows
private theorem box17503_5_gram1242_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1242_run0 0 0 1 10 (158493211937338) true = box17503_5_gram1242_right := by decide +kernel

private def box17503_5_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1242_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4918354a151a454a193a851a454a1a94151a891a451a4918384a1a381a3719031))).map Grid.toRows)
private def box17503_5_gram1243_run0 : Option (Grid 11) := box17503_5_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1243_run0_eq : (box17503_5_gram1242_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4918354a151a454a193a851a454a1a94151a891a451a4918384a1a381a3719031)) = box17503_5_gram1243_run0 := by decide +kernel

private def box17503_5_gram1243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1243_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4918354a151a454a193a851a454a1a941))).map Grid.toRows)
private def box17503_5_gram1243_run8 : Option (Grid 11) := box17503_5_gram1243_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1243_run8_eq : (box17503_5_gram1243_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4918354a151a454a193a851a454a1a941)) = box17503_5_gram1243_run8 := by decide +kernel

private def box17503_5_gram1243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1243_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4))).map Grid.toRows)
private def box17503_5_gram1243_run16 : Option (Grid 11) := box17503_5_gram1243_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1243_run16_eq : (box17503_5_gram1243_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4)) = box17503_5_gram1243_run16 := by decide +kernel

private def box17503_5_gram1243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1243_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a941))).map Grid.toRows)
private def box17503_5_gram1243_run24 : Option (Grid 11) := box17503_5_gram1243_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1243_run24_eq : (box17503_5_gram1243_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a941)) = box17503_5_gram1243_run24 := by decide +kernel

private def box17503_5_gram1243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1243_run24.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_5_gram1243_run32 : Option (Grid 11) := box17503_5_gram1243_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1243_run32_eq : (box17503_5_gram1243_run24.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_5_gram1243_run32 := by decide +kernel

private theorem box17503_5_gram1243_run : box17503_5_gram1242_left.bind (run row17503Orientation.signs 34 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4918354a151a454a193a851a454a1a94151a891a451a4918384a1a381a3719031) = box17503_5_gram1243_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4918354a151a454a193a851a454a1a94151a891a451a4918384a1a381a3719031 box17503_5_gram1243_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4918354a151a454a193a851a454a1a941 box17503_5_gram1243_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4 box17503_5_gram1243_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a94191a4918393a8a94191a4918393a8a941 box17503_5_gram1243_run24_eq (box17503_5_gram1243_run32_eq))))

private def box17503_5_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1243_run32 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram1243_left : Option (Grid 11) := box17503_5_gram1243_leftRows.map Grid.ofRows
private theorem box17503_5_gram1243_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1243_run32 0 0 1 8 (184433201313025) false = box17503_5_gram1243_left := by decide +kernel

private def box17503_5_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1243_run32 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram1243_right : Option (Grid 11) := box17503_5_gram1243_rightRows.map Grid.ofRows
private theorem box17503_5_gram1243_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1243_run32 0 0 1 8 (184433201313025) true = box17503_5_gram1243_right := by decide +kernel

private def box17503_5_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1243_left.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a8928551a4918354a1a251a941954182a093a851a850a8918484a1a381a08150818031))).map Grid.toRows)
private def box17503_5_gram1244_run0 : Option (Grid 11) := box17503_5_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1244_run0_eq : (box17503_5_gram1243_left.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a8928551a4918354a1a251a941954182a093a851a850a8918484a1a381a08150818031)) = box17503_5_gram1244_run0 := by decide +kernel

private def box17503_5_gram1244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1244_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a8928551a4918354a1a251a941954182a093a8))).map Grid.toRows)
private def box17503_5_gram1244_run8 : Option (Grid 11) := box17503_5_gram1244_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1244_run8_eq : (box17503_5_gram1244_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a8928551a4918354a1a251a941954182a093a8)) = box17503_5_gram1244_run8 := by decide +kernel

private def box17503_5_gram1244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1244_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a89285))).map Grid.toRows)
private def box17503_5_gram1244_run16 : Option (Grid 11) := box17503_5_gram1244_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1244_run16_eq : (box17503_5_gram1244_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a89285)) = box17503_5_gram1244_run16 := by decide +kernel

private def box17503_5_gram1244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1244_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a391a9419541a980918091a890a850a8))).map Grid.toRows)
private def box17503_5_gram1244_run24 : Option (Grid 11) := box17503_5_gram1244_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1244_run24_eq : (box17503_5_gram1244_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a391a9419541a980918091a890a850a8)) = box17503_5_gram1244_run24 := by decide +kernel

private def box17503_5_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1244_run24.bind (run row17503Orientation.signs 5 0x931093a890a891a49052))).map Grid.toRows)
private def box17503_5_gram1244_run32 : Option (Grid 11) := box17503_5_gram1244_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1244_run32_eq : (box17503_5_gram1244_run24.bind (run row17503Orientation.signs 5 0x931093a890a891a49052)) = box17503_5_gram1244_run32 := by decide +kernel

private theorem box17503_5_gram1244_run : box17503_5_gram1243_left.bind (run row17503Orientation.signs 37 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a8928551a4918354a1a251a941954182a093a851a850a8918484a1a381a08150818031) = box17503_5_gram1244_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a8928551a4918354a1a251a941954182a093a851a850a8918484a1a381a08150818031 box17503_5_gram1244_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a8928551a4918354a1a251a941954182a093a8 box17503_5_gram1244_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a89285 box17503_5_gram1244_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x931093a890a891a49052a391a9419541a980918091a890a850a8 box17503_5_gram1244_run24_eq (box17503_5_gram1244_run32_eq))))

def box17503_5_gram1244 : Tree 11 := .close 37 0x931093a890a891a49052a391a9419541a980918091a890a850a8a09892859052a941954182a091a8928551a4918354a1a251a941954182a093a851a850a8918484a1a381a08150818031
private theorem box17503_5_gram1244_checked : box17503_5_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1243_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1244_run (by decide +kernel)

private def box17503_5_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1243_right.bind (run row17503Orientation.signs 8 0x8430431040988493905292a14381a251a94195415031215093a853a891a851a850a884939183a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_5_gram1245_run0 : Option (Grid 11) := box17503_5_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1245_run0_eq : (box17503_5_gram1243_right.bind (run row17503Orientation.signs 8 0x8430431040988493905292a14381a251a94195415031215093a853a891a851a850a884939183a94384a140a1a3814381a08150818031)) = box17503_5_gram1245_run0 := by decide +kernel

private def box17503_5_gram1245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1245_run0.bind (run row17503Orientation.signs 8 0x8430431040988493905292a14381a251a94195415031215093a853a891a851a850a884939183))).map Grid.toRows)
private def box17503_5_gram1245_run8 : Option (Grid 11) := box17503_5_gram1245_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1245_run8_eq : (box17503_5_gram1245_run0.bind (run row17503Orientation.signs 8 0x8430431040988493905292a14381a251a94195415031215093a853a891a851a850a884939183)) = box17503_5_gram1245_run8 := by decide +kernel

private def box17503_5_gram1245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1245_run8.bind (run row17503Orientation.signs 8 0x8430431040988493905292a14381a251a94195415031))).map Grid.toRows)
private def box17503_5_gram1245_run16 : Option (Grid 11) := box17503_5_gram1245_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1245_run16_eq : (box17503_5_gram1245_run8.bind (run row17503Orientation.signs 8 0x8430431040988493905292a14381a251a94195415031)) = box17503_5_gram1245_run16 := by decide +kernel

private def box17503_5_gram1245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1245_run16.bind (run row17503Orientation.signs 3 0x843043104098))).map Grid.toRows)
private def box17503_5_gram1245_run24 : Option (Grid 11) := box17503_5_gram1245_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1245_run24_eq : (box17503_5_gram1245_run16.bind (run row17503Orientation.signs 3 0x843043104098)) = box17503_5_gram1245_run24 := by decide +kernel

private theorem box17503_5_gram1245_run : box17503_5_gram1243_right.bind (run row17503Orientation.signs 27 0x8430431040988493905292a14381a251a94195415031215093a853a891a851a850a884939183a94384a140a1a3814381a08150818031) = box17503_5_gram1245_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8430431040988493905292a14381a251a94195415031215093a853a891a851a850a884939183a94384a140a1a3814381a08150818031 box17503_5_gram1245_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8430431040988493905292a14381a251a94195415031215093a853a891a851a850a884939183 box17503_5_gram1245_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8430431040988493905292a14381a251a94195415031 box17503_5_gram1245_run16_eq (box17503_5_gram1245_run24_eq)))

def box17503_5_gram1245 : Tree 11 := .close 27 0x8430431040988493905292a14381a251a94195415031215093a853a891a851a850a884939183a94384a140a1a3814381a08150818031
private theorem box17503_5_gram1245_checked : box17503_5_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1243_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1245_run (by decide +kernel)

def box17503_5_gram1243 : Tree 11 := .split 34 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a854a1a251a94191a451a4918354a151a454a193a851a454a1a94151a891a451a4918384a1a381a3719031 1 8 (184433201313025) box17503_5_gram1244 box17503_5_gram1245
private theorem box17503_5_gram1243_checked : box17503_5_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1242_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1243_run box17503_5_gram1243_left_eq box17503_5_gram1243_right_eq box17503_5_gram1244_checked box17503_5_gram1245_checked

private def box17503_5_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1242_right.bind (run row17503Orientation.signs 8 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a94193a891a451a454a1a941903191a451a4918354a193a853a851a851a4a371a941))).map Grid.toRows)
private def box17503_5_gram1246_run0 : Option (Grid 11) := box17503_5_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1246_run0_eq : (box17503_5_gram1242_right.bind (run row17503Orientation.signs 8 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a94193a891a451a454a1a941903191a451a4918354a193a853a851a851a4a371a941)) = box17503_5_gram1246_run0 := by decide +kernel

private def box17503_5_gram1246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1246_run0.bind (run row17503Orientation.signs 8 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a94193a891a451a454a1a941903191a451a4))).map Grid.toRows)
private def box17503_5_gram1246_run8 : Option (Grid 11) := box17503_5_gram1246_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1246_run8_eq : (box17503_5_gram1246_run0.bind (run row17503Orientation.signs 8 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a94193a891a451a454a1a941903191a451a4)) = box17503_5_gram1246_run8 := by decide +kernel

private def box17503_5_gram1246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1246_run8.bind (run row17503Orientation.signs 8 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a941))).map Grid.toRows)
private def box17503_5_gram1246_run16 : Option (Grid 11) := box17503_5_gram1246_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1246_run16_eq : (box17503_5_gram1246_run8.bind (run row17503Orientation.signs 8 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a941)) = box17503_5_gram1246_run16 := by decide +kernel

private def box17503_5_gram1246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1246_run16.bind (run row17503Orientation.signs 7 0x928591a4918354a1a94195415031))).map Grid.toRows)
private def box17503_5_gram1246_run24 : Option (Grid 11) := box17503_5_gram1246_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1246_run24_eq : (box17503_5_gram1246_run16.bind (run row17503Orientation.signs 7 0x928591a4918354a1a94195415031)) = box17503_5_gram1246_run24 := by decide +kernel

private theorem box17503_5_gram1246_run : box17503_5_gram1242_right.bind (run row17503Orientation.signs 31 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a94193a891a451a454a1a941903191a451a4918354a193a853a851a851a4a371a941) = box17503_5_gram1246_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a94193a891a451a454a1a941903191a451a4918354a193a853a851a851a4a371a941 box17503_5_gram1246_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a94193a891a451a454a1a941903191a451a4 box17503_5_gram1246_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a941 box17503_5_gram1246_run16_eq (box17503_5_gram1246_run24_eq)))

private def box17503_5_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1246_run24 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram1246_left : Option (Grid 11) := box17503_5_gram1246_leftRows.map Grid.ofRows
private theorem box17503_5_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1246_run24 0 0 1 8 (184433201313025) false = box17503_5_gram1246_left := by decide +kernel

private def box17503_5_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1246_run24 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram1246_right : Option (Grid 11) := box17503_5_gram1246_rightRows.map Grid.ofRows
private theorem box17503_5_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1246_run24 0 0 1 8 (184433201313025) true = box17503_5_gram1246_right := by decide +kernel

private def box17503_5_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1246_left.bind (run row17503Orientation.signs 8 0x809484934093905240a143819541a041918093a891a851a890a850a8a0984098a943905284a1a3814381a081508195418031))).map Grid.toRows)
private def box17503_5_gram1247_run0 : Option (Grid 11) := box17503_5_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1247_run0_eq : (box17503_5_gram1246_left.bind (run row17503Orientation.signs 8 0x809484934093905240a143819541a041918093a891a851a890a850a8a0984098a943905284a1a3814381a081508195418031)) = box17503_5_gram1247_run0 := by decide +kernel

private def box17503_5_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1247_run0.bind (run row17503Orientation.signs 8 0x809484934093905240a143819541a041918093a891a851a890a850a8a0984098a943))).map Grid.toRows)
private def box17503_5_gram1247_run8 : Option (Grid 11) := box17503_5_gram1247_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1247_run8_eq : (box17503_5_gram1247_run0.bind (run row17503Orientation.signs 8 0x809484934093905240a143819541a041918093a891a851a890a850a8a0984098a943)) = box17503_5_gram1247_run8 := by decide +kernel

private def box17503_5_gram1247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1247_run8.bind (run row17503Orientation.signs 8 0x809484934093905240a143819541a0419180))).map Grid.toRows)
private def box17503_5_gram1247_run16 : Option (Grid 11) := box17503_5_gram1247_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1247_run16_eq : (box17503_5_gram1247_run8.bind (run row17503Orientation.signs 8 0x809484934093905240a143819541a0419180)) = box17503_5_gram1247_run16 := by decide +kernel

private def box17503_5_gram1247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1247_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_5_gram1247_run24 : Option (Grid 11) := box17503_5_gram1247_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1247_run24_eq : (box17503_5_gram1247_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_5_gram1247_run24 := by decide +kernel

private theorem box17503_5_gram1247_run : box17503_5_gram1246_left.bind (run row17503Orientation.signs 25 0x809484934093905240a143819541a041918093a891a851a890a850a8a0984098a943905284a1a3814381a081508195418031) = box17503_5_gram1247_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809484934093905240a143819541a041918093a891a851a890a850a8a0984098a943905284a1a3814381a081508195418031 box17503_5_gram1247_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809484934093905240a143819541a041918093a891a851a890a850a8a0984098a943 box17503_5_gram1247_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809484934093905240a143819541a0419180 box17503_5_gram1247_run16_eq (box17503_5_gram1247_run24_eq)))

def box17503_5_gram1247 : Tree 11 := .close 25 0x809484934093905240a143819541a041918093a891a851a890a850a8a0984098a943905284a1a3814381a081508195418031
private theorem box17503_5_gram1247_checked : box17503_5_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1246_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1247_run (by decide +kernel)

private def box17503_5_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1246_right.bind (run row17503Orientation.signs 8 0x9052925150312150952051a890a89285a94395439052a38153814381a08150818031))).map Grid.toRows)
private def box17503_5_gram1248_run0 : Option (Grid 11) := box17503_5_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1248_run0_eq : (box17503_5_gram1246_right.bind (run row17503Orientation.signs 8 0x9052925150312150952051a890a89285a94395439052a38153814381a08150818031)) = box17503_5_gram1248_run0 := by decide +kernel

private def box17503_5_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1248_run0.bind (run row17503Orientation.signs 8 0x9052925150312150952051a890a89285a943))).map Grid.toRows)
private def box17503_5_gram1248_run8 : Option (Grid 11) := box17503_5_gram1248_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1248_run8_eq : (box17503_5_gram1248_run0.bind (run row17503Orientation.signs 8 0x9052925150312150952051a890a89285a943)) = box17503_5_gram1248_run8 := by decide +kernel

private def box17503_5_gram1248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1248_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_5_gram1248_run16 : Option (Grid 11) := box17503_5_gram1248_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1248_run16_eq : (box17503_5_gram1248_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_5_gram1248_run16 := by decide +kernel

private theorem box17503_5_gram1248_run : box17503_5_gram1246_right.bind (run row17503Orientation.signs 17 0x9052925150312150952051a890a89285a94395439052a38153814381a08150818031) = box17503_5_gram1248_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9052925150312150952051a890a89285a94395439052a38153814381a08150818031 box17503_5_gram1248_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9052925150312150952051a890a89285a943 box17503_5_gram1248_run8_eq (box17503_5_gram1248_run16_eq))

def box17503_5_gram1248 : Tree 11 := .close 17 0x9052925150312150952051a890a89285a94395439052a38153814381a08150818031
private theorem box17503_5_gram1248_checked : box17503_5_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1246_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1248_run (by decide +kernel)

def box17503_5_gram1246 : Tree 11 := .split 31 0x928591a4918354a1a9419541503193a884a582a551a4918354a1a251a94193a891a451a454a1a941903191a451a4918354a193a853a851a851a4a371a941 1 8 (184433201313025) box17503_5_gram1247 box17503_5_gram1248
private theorem box17503_5_gram1246_checked : box17503_5_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1242_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1246_run box17503_5_gram1246_left_eq box17503_5_gram1246_right_eq box17503_5_gram1247_checked box17503_5_gram1248_checked

def box17503_5_gram1242 : Tree 11 := .split 1 0xa285 1 10 (158493211937338) box17503_5_gram1243 box17503_5_gram1246
private theorem box17503_5_gram1242_checked : box17503_5_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1241_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1242_run box17503_5_gram1242_left_eq box17503_5_gram1242_right_eq box17503_5_gram1243_checked box17503_5_gram1246_checked

private def box17503_5_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1241_right.bind (run row17503Orientation.signs 8 0x918393a891a4a94191a4918393a8a94191a4918393a8a941918354a193a882a551a454a1a251a94195a853a851a891a49183a9419031))).map Grid.toRows)
private def box17503_5_gram1249_run0 : Option (Grid 11) := box17503_5_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1249_run0_eq : (box17503_5_gram1241_right.bind (run row17503Orientation.signs 8 0x918393a891a4a94191a4918393a8a94191a4918393a8a941918354a193a882a551a454a1a251a94195a853a851a891a49183a9419031)) = box17503_5_gram1249_run0 := by decide +kernel

private def box17503_5_gram1249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1249_run0.bind (run row17503Orientation.signs 8 0x918393a891a4a94191a4918393a8a94191a4918393a8a941918354a193a882a551a454a1a251))).map Grid.toRows)
private def box17503_5_gram1249_run8 : Option (Grid 11) := box17503_5_gram1249_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1249_run8_eq : (box17503_5_gram1249_run0.bind (run row17503Orientation.signs 8 0x918393a891a4a94191a4918393a8a94191a4918393a8a941918354a193a882a551a454a1a251)) = box17503_5_gram1249_run8 := by decide +kernel

private def box17503_5_gram1249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1249_run8.bind (run row17503Orientation.signs 8 0x918393a891a4a94191a4918393a8a94191a4918393a8))).map Grid.toRows)
private def box17503_5_gram1249_run16 : Option (Grid 11) := box17503_5_gram1249_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1249_run16_eq : (box17503_5_gram1249_run8.bind (run row17503Orientation.signs 8 0x918393a891a4a94191a4918393a8a94191a4918393a8)) = box17503_5_gram1249_run16 := by decide +kernel

private def box17503_5_gram1249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1249_run16.bind (run row17503Orientation.signs 3 0x918393a891a4))).map Grid.toRows)
private def box17503_5_gram1249_run24 : Option (Grid 11) := box17503_5_gram1249_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1249_run24_eq : (box17503_5_gram1249_run16.bind (run row17503Orientation.signs 3 0x918393a891a4)) = box17503_5_gram1249_run24 := by decide +kernel

private theorem box17503_5_gram1249_run : box17503_5_gram1241_right.bind (run row17503Orientation.signs 27 0x918393a891a4a94191a4918393a8a94191a4918393a8a941918354a193a882a551a454a1a251a94195a853a851a891a49183a9419031) = box17503_5_gram1249_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x918393a891a4a94191a4918393a8a94191a4918393a8a941918354a193a882a551a454a1a251a94195a853a851a891a49183a9419031 box17503_5_gram1249_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x918393a891a4a94191a4918393a8a94191a4918393a8a941918354a193a882a551a454a1a251 box17503_5_gram1249_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x918393a891a4a94191a4918393a8a94191a4918393a8 box17503_5_gram1249_run16_eq (box17503_5_gram1249_run24_eq)))

private def box17503_5_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1249_run24 0 0 1 10 (158493211937338) false).map Grid.toRows)
private def box17503_5_gram1249_left : Option (Grid 11) := box17503_5_gram1249_leftRows.map Grid.ofRows
private theorem box17503_5_gram1249_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1249_run24 0 0 1 10 (158493211937338) false = box17503_5_gram1249_left := by decide +kernel

private def box17503_5_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1249_run24 0 0 1 10 (158493211937338) true).map Grid.toRows)
private def box17503_5_gram1249_right : Option (Grid 11) := box17503_5_gram1249_rightRows.map Grid.ofRows
private theorem box17503_5_gram1249_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1249_run24 0 0 1 10 (158493211937338) true = box17503_5_gram1249_right := by decide +kernel

private def box17503_5_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1249_left.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251a941954193a853a891a851a8439882a551a484a154a1a381a081a371a251a941))).map Grid.toRows)
private def box17503_5_gram1250_run0 : Option (Grid 11) := box17503_5_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1250_run0_eq : (box17503_5_gram1249_left.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251a941954193a853a891a851a8439882a551a484a154a1a381a081a371a251a941)) = box17503_5_gram1250_run0 := by decide +kernel

private def box17503_5_gram1250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1250_run0.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251a941954193a853a891a851a8439882a5))).map Grid.toRows)
private def box17503_5_gram1250_run8 : Option (Grid 11) := box17503_5_gram1250_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1250_run8_eq : (box17503_5_gram1250_run0.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251a941954193a853a891a851a8439882a5)) = box17503_5_gram1250_run8 := by decide +kernel

private def box17503_5_gram1250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1250_run8.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251))).map Grid.toRows)
private def box17503_5_gram1250_run16 : Option (Grid 11) := box17503_5_gram1250_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1250_run16_eq : (box17503_5_gram1250_run8.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251)) = box17503_5_gram1250_run16 := by decide +kernel

private def box17503_5_gram1250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1250_run16.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a098928551a49183905254a15081a94195415031))).map Grid.toRows)
private def box17503_5_gram1250_run24 : Option (Grid 11) := box17503_5_gram1250_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1250_run24_eq : (box17503_5_gram1250_run16.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a098928551a49183905254a15081a94195415031)) = box17503_5_gram1250_run24 := by decide +kernel

private def box17503_5_gram1250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1250_run24.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a0989285))).map Grid.toRows)
private def box17503_5_gram1250_run32 : Option (Grid 11) := box17503_5_gram1250_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1250_run32_eq : (box17503_5_gram1250_run24.bind (run row17503Orientation.signs 8 0x431040988094905250a14051954191a8a0989285)) = box17503_5_gram1250_run32 := by decide +kernel

private def box17503_5_gram1250_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1250_run32.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_5_gram1250_run40 : Option (Grid 11) := box17503_5_gram1250_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1250_run40_eq : (box17503_5_gram1250_run32.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_5_gram1250_run40 := by decide +kernel

private theorem box17503_5_gram1250_run : box17503_5_gram1249_left.bind (run row17503Orientation.signs 42 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251a941954193a853a891a851a8439882a551a484a154a1a381a081a371a251a941) = box17503_5_gram1250_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251a941954193a853a891a851a8439882a551a484a154a1a381a081a371a251a941 box17503_5_gram1250_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251a941954193a853a891a851a8439882a5 box17503_5_gram1250_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251 box17503_5_gram1250_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x431040988094905250a14051954191a8a098928551a49183905254a15081a94195415031 box17503_5_gram1250_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x431040988094905250a14051954191a8a0989285 box17503_5_gram1250_run32_eq (box17503_5_gram1250_run40_eq)))))

def box17503_5_gram1250 : Tree 11 := .close 42 0x431040988094905250a14051954191a8a098928551a49183905254a15081a9419541503193a891a882a5928551a4918354a1a251a941954193a853a891a851a8439882a551a484a154a1a381a081a371a251a941
private theorem box17503_5_gram1250_checked : box17503_5_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1249_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1250_run (by decide +kernel)

private def box17503_5_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1249_right.bind (run row17503Orientation.signs 8 0x905250a19541a04191a851a890a8409884a5928551a4a154905254a15081a051a9419541503151a8928591a451a454a1a9419541))).map Grid.toRows)
private def box17503_5_gram1251_run0 : Option (Grid 11) := box17503_5_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1251_run0_eq : (box17503_5_gram1249_right.bind (run row17503Orientation.signs 8 0x905250a19541a04191a851a890a8409884a5928551a4a154905254a15081a051a9419541503151a8928591a451a454a1a9419541)) = box17503_5_gram1251_run0 := by decide +kernel

private def box17503_5_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1251_run0.bind (run row17503Orientation.signs 8 0x905250a19541a04191a851a890a8409884a5928551a4a154905254a15081a051a9419541))).map Grid.toRows)
private def box17503_5_gram1251_run8 : Option (Grid 11) := box17503_5_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1251_run8_eq : (box17503_5_gram1251_run0.bind (run row17503Orientation.signs 8 0x905250a19541a04191a851a890a8409884a5928551a4a154905254a15081a051a9419541)) = box17503_5_gram1251_run8 := by decide +kernel

private def box17503_5_gram1251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1251_run8.bind (run row17503Orientation.signs 8 0x905250a19541a04191a851a890a8409884a59285))).map Grid.toRows)
private def box17503_5_gram1251_run16 : Option (Grid 11) := box17503_5_gram1251_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1251_run16_eq : (box17503_5_gram1251_run8.bind (run row17503Orientation.signs 8 0x905250a19541a04191a851a890a8409884a59285)) = box17503_5_gram1251_run16 := by decide +kernel

private def box17503_5_gram1251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1251_run16.bind (run row17503Orientation.signs 2 0x905250a1))).map Grid.toRows)
private def box17503_5_gram1251_run24 : Option (Grid 11) := box17503_5_gram1251_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1251_run24_eq : (box17503_5_gram1251_run16.bind (run row17503Orientation.signs 2 0x905250a1)) = box17503_5_gram1251_run24 := by decide +kernel

private theorem box17503_5_gram1251_run : box17503_5_gram1249_right.bind (run row17503Orientation.signs 26 0x905250a19541a04191a851a890a8409884a5928551a4a154905254a15081a051a9419541503151a8928591a451a454a1a9419541) = box17503_5_gram1251_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905250a19541a04191a851a890a8409884a5928551a4a154905254a15081a051a9419541503151a8928591a451a454a1a9419541 box17503_5_gram1251_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905250a19541a04191a851a890a8409884a5928551a4a154905254a15081a051a9419541 box17503_5_gram1251_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905250a19541a04191a851a890a8409884a59285 box17503_5_gram1251_run16_eq (box17503_5_gram1251_run24_eq)))

def box17503_5_gram1251 : Tree 11 := .close 26 0x905250a19541a04191a851a890a8409884a5928551a4a154905254a15081a051a9419541503151a8928591a451a454a1a9419541
private theorem box17503_5_gram1251_checked : box17503_5_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1249_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1251_run (by decide +kernel)

def box17503_5_gram1249 : Tree 11 := .split 27 0x918393a891a4a94191a4918393a8a94191a4918393a8a941918354a193a882a551a454a1a251a94195a853a851a891a49183a9419031 1 10 (158493211937338) box17503_5_gram1250 box17503_5_gram1251
private theorem box17503_5_gram1249_checked : box17503_5_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1241_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1249_run box17503_5_gram1249_left_eq box17503_5_gram1249_right_eq box17503_5_gram1250_checked box17503_5_gram1251_checked

def box17503_5_gram1241 : Tree 11 := .split 4 0x938191a491838031 8 10 (-5278362381398) box17503_5_gram1242 box17503_5_gram1249
private theorem box17503_5_gram1241_checked : box17503_5_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1225_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1241_run box17503_5_gram1241_left_eq box17503_5_gram1241_right_eq box17503_5_gram1242_checked box17503_5_gram1249_checked

def box17503_5_gram1225 : Tree 11 := .split 5 0x84a554a151a451a8a083 1 8 (172069478299726) box17503_5_gram1226 box17503_5_gram1241
theorem box17503_5_gram1225_checked : box17503_5_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1193_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1225_run box17503_5_gram1225_left_eq box17503_5_gram1225_right_eq box17503_5_gram1226_checked box17503_5_gram1241_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
