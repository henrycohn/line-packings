module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram502_right.bind (run row17503Orientation.signs 4 0x91a451a4a341a041))).map Grid.toRows)
private def box17503_0_gram532_run0 : Option (Grid 11) := box17503_0_gram532_run0Rows.map Grid.ofRows
private theorem box17503_0_gram532_run0_eq : (box17503_0_gram502_right.bind (run row17503Orientation.signs 4 0x91a451a4a341a041)) = box17503_0_gram532_run0 := by decide +kernel

private theorem box17503_0_gram532_run : box17503_0_gram502_right.bind (run row17503Orientation.signs 4 0x91a451a4a341a041) = box17503_0_gram532_run0 :=
  box17503_0_gram532_run0_eq

private def box17503_0_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram532_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram532_left : Option (Grid 11) := box17503_0_gram532_leftRows.map Grid.ofRows
private theorem box17503_0_gram532_left_eq : splitChild? row17503Orientation.signs box17503_0_gram532_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram532_left := by decide +kernel

private def box17503_0_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram532_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram532_right : Option (Grid 11) := box17503_0_gram532_rightRows.map Grid.ofRows
private theorem box17503_0_gram532_right_eq : splitChild? row17503Orientation.signs box17503_0_gram532_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram532_right := by decide +kernel

private def box17503_0_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram532_left.bind (run row17503Orientation.signs 8 0x91a4a94191a454a354a1a941903153a8519891a451a495a354a193814381a371a94153a891a851a8a28591a451a4718387a184a154a1a981))).map Grid.toRows)
private def box17503_0_gram533_run0 : Option (Grid 11) := box17503_0_gram533_run0Rows.map Grid.ofRows
private theorem box17503_0_gram533_run0_eq : (box17503_0_gram532_left.bind (run row17503Orientation.signs 8 0x91a4a94191a454a354a1a941903153a8519891a451a495a354a193814381a371a94153a891a851a8a28591a451a4718387a184a154a1a981)) = box17503_0_gram533_run0 := by decide +kernel

private def box17503_0_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram533_run0.bind (run row17503Orientation.signs 8 0x91a4a94191a454a354a1a941903153a8519891a451a495a354a193814381a371a94153a891a851a8))).map Grid.toRows)
private def box17503_0_gram533_run8 : Option (Grid 11) := box17503_0_gram533_run8Rows.map Grid.ofRows
private theorem box17503_0_gram533_run8_eq : (box17503_0_gram533_run0.bind (run row17503Orientation.signs 8 0x91a4a94191a454a354a1a941903153a8519891a451a495a354a193814381a371a94153a891a851a8)) = box17503_0_gram533_run8 := by decide +kernel

private def box17503_0_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram533_run8.bind (run row17503Orientation.signs 8 0x91a4a94191a454a354a1a941903153a8519891a451a495a3))).map Grid.toRows)
private def box17503_0_gram533_run16 : Option (Grid 11) := box17503_0_gram533_run16Rows.map Grid.ofRows
private theorem box17503_0_gram533_run16_eq : (box17503_0_gram533_run8.bind (run row17503Orientation.signs 8 0x91a4a94191a454a354a1a941903153a8519891a451a495a3)) = box17503_0_gram533_run16 := by decide +kernel

private def box17503_0_gram533_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram533_run16.bind (run row17503Orientation.signs 4 0x91a4a94191a454a3))).map Grid.toRows)
private def box17503_0_gram533_run24 : Option (Grid 11) := box17503_0_gram533_run24Rows.map Grid.ofRows
private theorem box17503_0_gram533_run24_eq : (box17503_0_gram533_run16.bind (run row17503Orientation.signs 4 0x91a4a94191a454a3)) = box17503_0_gram533_run24 := by decide +kernel

private theorem box17503_0_gram533_run : box17503_0_gram532_left.bind (run row17503Orientation.signs 28 0x91a4a94191a454a354a1a941903153a8519891a451a495a354a193814381a371a94153a891a851a8a28591a451a4718387a184a154a1a981) = box17503_0_gram533_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x91a4a94191a454a354a1a941903153a8519891a451a495a354a193814381a371a94153a891a851a8a28591a451a4718387a184a154a1a981 box17503_0_gram533_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x91a4a94191a454a354a1a941903153a8519891a451a495a354a193814381a371a94153a891a851a8 box17503_0_gram533_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4a94191a454a354a1a941903153a8519891a451a495a3 box17503_0_gram533_run16_eq (box17503_0_gram533_run24_eq)))

private def box17503_0_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram533_run24 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram533_left : Option (Grid 11) := box17503_0_gram533_leftRows.map Grid.ofRows
private theorem box17503_0_gram533_left_eq : splitChild? row17503Orientation.signs box17503_0_gram533_run24 0 0 1 8 (119229662738392) false = box17503_0_gram533_left := by decide +kernel

private def box17503_0_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram533_run24 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram533_right : Option (Grid 11) := box17503_0_gram533_rightRows.map Grid.ofRows
private theorem box17503_0_gram533_right_eq : splitChild? row17503Orientation.signs box17503_0_gram533_run24 0 0 1 8 (119229662738392) true = box17503_0_gram533_right := by decide +kernel

private def box17503_0_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram533_left.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a9819381a37191a850a8a98591a495a37183504387a1a98193814381a08140818031))).map Grid.toRows)
private def box17503_0_gram534_run0 : Option (Grid 11) := box17503_0_gram534_run0Rows.map Grid.ofRows
private theorem box17503_0_gram534_run0_eq : (box17503_0_gram533_left.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a9819381a37191a850a8a98591a495a37183504387a1a98193814381a08140818031)) = box17503_0_gram534_run0 := by decide +kernel

private def box17503_0_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram534_run0.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a9819381a37191a850a8a98591a495a37183))).map Grid.toRows)
private def box17503_0_gram534_run8 : Option (Grid 11) := box17503_0_gram534_run8Rows.map Grid.ofRows
private theorem box17503_0_gram534_run8_eq : (box17503_0_gram534_run0.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a9819381a37191a850a8a98591a495a37183)) = box17503_0_gram534_run8 := by decide +kernel

private def box17503_0_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram534_run8.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a981))).map Grid.toRows)
private def box17503_0_gram534_run16 : Option (Grid 11) := box17503_0_gram534_run16Rows.map Grid.ofRows
private theorem box17503_0_gram534_run16_eq : (box17503_0_gram534_run8.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a981)) = box17503_0_gram534_run16 := by decide +kernel

private def box17503_0_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram534_run16.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a985))).map Grid.toRows)
private def box17503_0_gram534_run24 : Option (Grid 11) := box17503_0_gram534_run24Rows.map Grid.ofRows
private theorem box17503_0_gram534_run24_eq : (box17503_0_gram534_run16.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a985)) = box17503_0_gram534_run24 := by decide +kernel

private def box17503_0_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram534_run24.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a985))).map Grid.toRows)
private def box17503_0_gram534_run32 : Option (Grid 11) := box17503_0_gram534_run32Rows.map Grid.ofRows
private theorem box17503_0_gram534_run32_eq : (box17503_0_gram534_run24.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a985)) = box17503_0_gram534_run32 := by decide +kernel

private def box17503_0_gram534_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram534_run32.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a9419180))).map Grid.toRows)
private def box17503_0_gram534_run40 : Option (Grid 11) := box17503_0_gram534_run40Rows.map Grid.ofRows
private theorem box17503_0_gram534_run40_eq : (box17503_0_gram534_run32.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a9419180)) = box17503_0_gram534_run40 := by decide +kernel

private def box17503_0_gram534_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram534_run40.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a293))).map Grid.toRows)
private def box17503_0_gram534_run48 : Option (Grid 11) := box17503_0_gram534_run48Rows.map Grid.ofRows
private theorem box17503_0_gram534_run48_eq : (box17503_0_gram534_run40.bind (run row17503Orientation.signs 8 0x82717261829092802180612082a5619492a3a293)) = box17503_0_gram534_run48 := by decide +kernel

private def box17503_0_gram534_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram534_run48.bind (run row17503Orientation.signs 2 0x82717261))).map Grid.toRows)
private def box17503_0_gram534_run56 : Option (Grid 11) := box17503_0_gram534_run56Rows.map Grid.ofRows
private theorem box17503_0_gram534_run56_eq : (box17503_0_gram534_run48.bind (run row17503Orientation.signs 2 0x82717261)) = box17503_0_gram534_run56 := by decide +kernel

private theorem box17503_0_gram534_run : box17503_0_gram533_left.bind (run row17503Orientation.signs 58 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a9819381a37191a850a8a98591a495a37183504387a1a98193814381a08140818031) = box17503_0_gram534_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a9819381a37191a850a8a98591a495a37183504387a1a98193814381a08140818031 box17503_0_gram534_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a9819381a37191a850a8a98591a495a37183 box17503_0_gram534_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a981 box17503_0_gram534_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a985 box17503_0_gram534_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a985 box17503_0_gram534_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a9419180 box17503_0_gram534_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x82717261829092802180612082a5619492a3a293 box17503_0_gram534_run48_eq (box17503_0_gram534_run56_eq)))))))

def box17503_0_gram534 : Tree 11 := .close 58 0x82717261829092802180612082a5619492a3a29390526052a391938190819271a941918064a991a495a39052a98193819271a98591a495a392a3a9819781938191a8a98591a495a3a9819381a98591a495a3a9819381a37191a850a8a98591a495a37183504387a1a98193814381a08140818031
private theorem box17503_0_gram534_checked : box17503_0_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram533_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram534_run (by decide +kernel)

private def box17503_0_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram533_right.bind (run row17503Orientation.signs 5 0xa19491a8a98595a3a981))).map Grid.toRows)
private def box17503_0_gram535_run0 : Option (Grid 11) := box17503_0_gram535_run0Rows.map Grid.ofRows
private theorem box17503_0_gram535_run0_eq : (box17503_0_gram533_right.bind (run row17503Orientation.signs 5 0xa19491a8a98595a3a981)) = box17503_0_gram535_run0 := by decide +kernel

private theorem box17503_0_gram535_run : box17503_0_gram533_right.bind (run row17503Orientation.signs 5 0xa19491a8a98595a3a981) = box17503_0_gram535_run0 :=
  box17503_0_gram535_run0_eq

def box17503_0_gram535 : Tree 11 := .close 5 0xa19491a8a98595a3a981
private theorem box17503_0_gram535_checked : box17503_0_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram533_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram535_run (by decide +kernel)

def box17503_0_gram533 : Tree 11 := .split 28 0x91a4a94191a454a354a1a941903153a8519891a451a495a354a193814381a371a94153a891a851a8a28591a451a4718387a184a154a1a981 1 8 (119229662738392) box17503_0_gram534 box17503_0_gram535
private theorem box17503_0_gram533_checked : box17503_0_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram532_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram533_run box17503_0_gram533_left_eq box17503_0_gram533_right_eq box17503_0_gram534_checked box17503_0_gram535_checked

private theorem box17503_0_gram536_run : box17503_0_gram532_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram532_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram532_right

private def box17503_0_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram532_right 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram536_left : Option (Grid 11) := box17503_0_gram536_leftRows.map Grid.ofRows
private theorem box17503_0_gram536_left_eq : splitChild? row17503Orientation.signs box17503_0_gram532_right 0 0 1 8 (119229662738392) false = box17503_0_gram536_left := by decide +kernel

private def box17503_0_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram532_right 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram536_right : Option (Grid 11) := box17503_0_gram536_rightRows.map Grid.ofRows
private theorem box17503_0_gram536_right_eq : splitChild? row17503Orientation.signs box17503_0_gram532_right 0 0 1 8 (119229662738392) true = box17503_0_gram536_right := by decide +kernel

private def box17503_0_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram536_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a98191a4a9818031))).map Grid.toRows)
private def box17503_0_gram537_run0 : Option (Grid 11) := box17503_0_gram537_run0Rows.map Grid.ofRows
private theorem box17503_0_gram537_run0_eq : (box17503_0_gram536_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a98191a4a9818031)) = box17503_0_gram537_run0 := by decide +kernel

private theorem box17503_0_gram537_run : box17503_0_gram536_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a98191a4a9818031) = box17503_0_gram537_run0 :=
  box17503_0_gram537_run0_eq

private def box17503_0_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram537_run0 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram537_left : Option (Grid 11) := box17503_0_gram537_leftRows.map Grid.ofRows
private theorem box17503_0_gram537_left_eq : splitChild? row17503Orientation.signs box17503_0_gram537_run0 0 0 1 10 (181641217566152) false = box17503_0_gram537_left := by decide +kernel

private def box17503_0_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram537_run0 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram537_right : Option (Grid 11) := box17503_0_gram537_rightRows.map Grid.ofRows
private theorem box17503_0_gram537_right_eq : splitChild? row17503Orientation.signs box17503_0_gram537_run0 0 0 1 10 (181641217566152) true = box17503_0_gram537_right := by decide +kernel

private def box17503_0_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram537_left.bind (run row17503Orientation.signs 8 0x504354a14381408153a851a891a484a1a981))).map Grid.toRows)
private def box17503_0_gram538_run0 : Option (Grid 11) := box17503_0_gram538_run0Rows.map Grid.ofRows
private theorem box17503_0_gram538_run0_eq : (box17503_0_gram537_left.bind (run row17503Orientation.signs 8 0x504354a14381408153a851a891a484a1a981)) = box17503_0_gram538_run0 := by decide +kernel

private def box17503_0_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram538_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_0_gram538_run8 : Option (Grid 11) := box17503_0_gram538_run8Rows.map Grid.ofRows
private theorem box17503_0_gram538_run8_eq : (box17503_0_gram538_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_0_gram538_run8 := by decide +kernel

private theorem box17503_0_gram538_run : box17503_0_gram537_left.bind (run row17503Orientation.signs 9 0x504354a14381408153a851a891a484a1a981) = box17503_0_gram538_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a14381408153a851a891a484a1a981 box17503_0_gram538_run0_eq (box17503_0_gram538_run8_eq)

private def box17503_0_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram538_run8 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram538_left : Option (Grid 11) := box17503_0_gram538_leftRows.map Grid.ofRows
private theorem box17503_0_gram538_left_eq : splitChild? row17503Orientation.signs box17503_0_gram538_run8 0 0 8 10 (-103602928984983) false = box17503_0_gram538_left := by decide +kernel

private def box17503_0_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram538_run8 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram538_right : Option (Grid 11) := box17503_0_gram538_rightRows.map Grid.ofRows
private theorem box17503_0_gram538_right_eq : splitChild? row17503Orientation.signs box17503_0_gram538_run8 0 0 8 10 (-103602928984983) true = box17503_0_gram538_right := by decide +kernel

private def box17503_0_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram538_left.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081))).map Grid.toRows)
private def box17503_0_gram539_run0 : Option (Grid 11) := box17503_0_gram539_run0Rows.map Grid.ofRows
private theorem box17503_0_gram539_run0_eq : (box17503_0_gram538_left.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081)) = box17503_0_gram539_run0 := by decide +kernel

private def box17503_0_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram539_run0.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543a981938191a454a3a981438153a891a8))).map Grid.toRows)
private def box17503_0_gram539_run8 : Option (Grid 11) := box17503_0_gram539_run8Rows.map Grid.ofRows
private theorem box17503_0_gram539_run8_eq : (box17503_0_gram539_run0.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543a981938191a454a3a981438153a891a8)) = box17503_0_gram539_run8 := by decide +kernel

private def box17503_0_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram539_run8.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543))).map Grid.toRows)
private def box17503_0_gram539_run16 : Option (Grid 11) := box17503_0_gram539_run16Rows.map Grid.ofRows
private theorem box17503_0_gram539_run16_eq : (box17503_0_gram539_run8.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543)) = box17503_0_gram539_run16 := by decide +kernel

private def box17503_0_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram539_run16.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381))).map Grid.toRows)
private def box17503_0_gram539_run24 : Option (Grid 11) := box17503_0_gram539_run24Rows.map Grid.ofRows
private theorem box17503_0_gram539_run24_eq : (box17503_0_gram539_run16.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381)) = box17503_0_gram539_run24 := by decide +kernel

private def box17503_0_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram539_run24.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a985))).map Grid.toRows)
private def box17503_0_gram539_run32 : Option (Grid 11) := box17503_0_gram539_run32Rows.map Grid.ofRows
private theorem box17503_0_gram539_run32_eq : (box17503_0_gram539_run24.bind (run row17503Orientation.signs 8 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a985)) = box17503_0_gram539_run32 := by decide +kernel

private def box17503_0_gram539_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram539_run32.bind (run row17503Orientation.signs 7 0x109891a4905292a1a94190312150))).map Grid.toRows)
private def box17503_0_gram539_run40 : Option (Grid 11) := box17503_0_gram539_run40Rows.map Grid.ofRows
private theorem box17503_0_gram539_run40_eq : (box17503_0_gram539_run32.bind (run row17503Orientation.signs 7 0x109891a4905292a1a94190312150)) = box17503_0_gram539_run40 := by decide +kernel

private theorem box17503_0_gram539_run : box17503_0_gram538_left.bind (run row17503Orientation.signs 47 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081) = box17503_0_gram539_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081 box17503_0_gram539_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543a981938191a454a3a981438153a891a8 box17503_0_gram539_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543 box17503_0_gram539_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381 box17503_0_gram539_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a985 box17503_0_gram539_run32_eq (box17503_0_gram539_run40_eq)))))

def box17503_0_gram539 : Tree 11 := .close 47 0x109891a4905292a1a9419031215095a891a85198a98591a4a98195a8a98591a495a3a981a98591a49543a9819381a98591a49543938191a8a98591a49543a981938191a454a3a981438153a891a851a850a8a28591a484a1a981a381a081
private theorem box17503_0_gram539_checked : box17503_0_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram538_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram539_run (by decide +kernel)

private def box17503_0_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram538_right.bind (run row17503Orientation.signs 8 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985a285954354a19381438182a0a25053a891a851a850a851a454a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram540_run0 : Option (Grid 11) := box17503_0_gram540_run0Rows.map Grid.ofRows
private theorem box17503_0_gram540_run0_eq : (box17503_0_gram538_right.bind (run row17503Orientation.signs 8 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985a285954354a19381438182a0a25053a891a851a850a851a454a384a1a381a081)) = box17503_0_gram540_run0 := by decide +kernel

private def box17503_0_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram540_run0.bind (run row17503Orientation.signs 8 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985a285954354a19381438182a0a25053a8))).map Grid.toRows)
private def box17503_0_gram540_run8 : Option (Grid 11) := box17503_0_gram540_run8Rows.map Grid.ofRows
private theorem box17503_0_gram540_run8_eq : (box17503_0_gram540_run0.bind (run row17503Orientation.signs 8 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985a285954354a19381438182a0a25053a8)) = box17503_0_gram540_run8 := by decide +kernel

private def box17503_0_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram540_run8.bind (run row17503Orientation.signs 8 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985))).map Grid.toRows)
private def box17503_0_gram540_run16 : Option (Grid 11) := box17503_0_gram540_run16Rows.map Grid.ofRows
private theorem box17503_0_gram540_run16_eq : (box17503_0_gram540_run8.bind (run row17503Orientation.signs 8 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985)) = box17503_0_gram540_run16 := by decide +kernel

private def box17503_0_gram540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram540_run16.bind (run row17503Orientation.signs 7 0x312032a921a991a8a98591a49543))).map Grid.toRows)
private def box17503_0_gram540_run24 : Option (Grid 11) := box17503_0_gram540_run24Rows.map Grid.ofRows
private theorem box17503_0_gram540_run24_eq : (box17503_0_gram540_run16.bind (run row17503Orientation.signs 7 0x312032a921a991a8a98591a49543)) = box17503_0_gram540_run24 := by decide +kernel

private theorem box17503_0_gram540_run : box17503_0_gram538_right.bind (run row17503Orientation.signs 31 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985a285954354a19381438182a0a25053a891a851a850a851a454a384a1a381a081) = box17503_0_gram540_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985a285954354a19381438182a0a25053a891a851a850a851a454a384a1a381a081 box17503_0_gram540_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985a285954354a19381438182a0a25053a8 box17503_0_gram540_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985 box17503_0_gram540_run16_eq (box17503_0_gram540_run24_eq)))

def box17503_0_gram540 : Tree 11 := .close 31 0x312032a921a991a8a98591a4954392a1a981938191a8a28591a482a0a985a285954354a19381438182a0a25053a891a851a850a851a454a384a1a381a081
private theorem box17503_0_gram540_checked : box17503_0_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram538_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram540_run (by decide +kernel)

def box17503_0_gram538 : Tree 11 := .split 9 0x504354a14381408153a851a891a484a1a981 8 10 (-103602928984983) box17503_0_gram539 box17503_0_gram540
private theorem box17503_0_gram538_checked : box17503_0_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram537_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram538_run box17503_0_gram538_left_eq box17503_0_gram538_right_eq box17503_0_gram539_checked box17503_0_gram540_checked

private def box17503_0_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram537_right.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381))).map Grid.toRows)
private def box17503_0_gram541_run0 : Option (Grid 11) := box17503_0_gram541_run0Rows.map Grid.ofRows
private theorem box17503_0_gram541_run0_eq : (box17503_0_gram537_right.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381)) = box17503_0_gram541_run0 := by decide +kernel

private def box17503_0_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram541_run0.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943504354a193814381a37153a891a851a8))).map Grid.toRows)
private def box17503_0_gram541_run8 : Option (Grid 11) := box17503_0_gram541_run8Rows.map Grid.ofRows
private theorem box17503_0_gram541_run8_eq : (box17503_0_gram541_run0.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943504354a193814381a37153a891a851a8)) = box17503_0_gram541_run8 := by decide +kernel

private def box17503_0_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram541_run8.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943))).map Grid.toRows)
private def box17503_0_gram541_run16 : Option (Grid 11) := box17503_0_gram541_run16Rows.map Grid.ofRows
private theorem box17503_0_gram541_run16_eq : (box17503_0_gram541_run8.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943)) = box17503_0_gram541_run16 := by decide +kernel

private def box17503_0_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram541_run16.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a94395439381))).map Grid.toRows)
private def box17503_0_gram541_run24 : Option (Grid 11) := box17503_0_gram541_run24Rows.map Grid.ofRows
private theorem box17503_0_gram541_run24_eq : (box17503_0_gram541_run16.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a94395439381)) = box17503_0_gram541_run24 := by decide +kernel

private def box17503_0_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram541_run24.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a981))).map Grid.toRows)
private def box17503_0_gram541_run32 : Option (Grid 11) := box17503_0_gram541_run32Rows.map Grid.ofRows
private theorem box17503_0_gram541_run32_eq : (box17503_0_gram541_run24.bind (run row17503Orientation.signs 8 0x8190918091a490529271a9419231903195a891a8a98591a495a3a981)) = box17503_0_gram541_run32 := by decide +kernel

private def box17503_0_gram541_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram541_run32.bind (run row17503Orientation.signs 6 0x8190918091a490529271a941))).map Grid.toRows)
private def box17503_0_gram541_run40 : Option (Grid 11) := box17503_0_gram541_run40Rows.map Grid.ofRows
private theorem box17503_0_gram541_run40_eq : (box17503_0_gram541_run32.bind (run row17503Orientation.signs 6 0x8190918091a490529271a941)) = box17503_0_gram541_run40 := by decide +kernel

private theorem box17503_0_gram541_run : box17503_0_gram537_right.bind (run row17503Orientation.signs 46 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381) = box17503_0_gram541_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381 box17503_0_gram541_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943504354a193814381a37153a891a851a8 box17503_0_gram541_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943 box17503_0_gram541_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a94395439381 box17503_0_gram541_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x8190918091a490529271a9419231903195a891a8a98591a495a3a981 box17503_0_gram541_run32_eq (box17503_0_gram541_run40_eq)))))

def box17503_0_gram541 : Tree 11 := .close 46 0x8190918091a490529271a9419231903195a891a8a98591a495a3a9819781938191a8a98591a4a9439543938153a891a850a8a98591a495a354a3a943504354a193814381a37153a891a851a891a451a4718387a184a140a1a981a381
private theorem box17503_0_gram541_checked : box17503_0_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram537_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram541_run (by decide +kernel)

def box17503_0_gram537 : Tree 11 := .split 7 0x91a4a98191a4a98191a4a9818031 1 10 (181641217566152) box17503_0_gram538 box17503_0_gram541
private theorem box17503_0_gram537_checked : box17503_0_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram536_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram537_run box17503_0_gram537_left_eq box17503_0_gram537_right_eq box17503_0_gram538_checked box17503_0_gram541_checked

private def box17503_0_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram536_right.bind (run row17503Orientation.signs 8 0x321032a521a5a194a2935193a3919381a94191a4a94153a891a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381))).map Grid.toRows)
private def box17503_0_gram542_run0 : Option (Grid 11) := box17503_0_gram542_run0Rows.map Grid.ofRows
private theorem box17503_0_gram542_run0_eq : (box17503_0_gram536_right.bind (run row17503Orientation.signs 8 0x321032a521a5a194a2935193a3919381a94191a4a94153a891a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381)) = box17503_0_gram542_run0 := by decide +kernel

private def box17503_0_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram542_run0.bind (run row17503Orientation.signs 8 0x321032a521a5a194a2935193a3919381a94191a4a94153a891a8a98591a495a3a94393814381a371))).map Grid.toRows)
private def box17503_0_gram542_run8 : Option (Grid 11) := box17503_0_gram542_run8Rows.map Grid.ofRows
private theorem box17503_0_gram542_run8_eq : (box17503_0_gram542_run0.bind (run row17503Orientation.signs 8 0x321032a521a5a194a2935193a3919381a94191a4a94153a891a8a98591a495a3a94393814381a371)) = box17503_0_gram542_run8 := by decide +kernel

private def box17503_0_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram542_run8.bind (run row17503Orientation.signs 8 0x321032a521a5a194a2935193a3919381a94191a4a94153a8))).map Grid.toRows)
private def box17503_0_gram542_run16 : Option (Grid 11) := box17503_0_gram542_run16Rows.map Grid.ofRows
private theorem box17503_0_gram542_run16_eq : (box17503_0_gram542_run8.bind (run row17503Orientation.signs 8 0x321032a521a5a194a2935193a3919381a94191a4a94153a8)) = box17503_0_gram542_run16 := by decide +kernel

private def box17503_0_gram542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram542_run16.bind (run row17503Orientation.signs 4 0x321032a521a5a194))).map Grid.toRows)
private def box17503_0_gram542_run24 : Option (Grid 11) := box17503_0_gram542_run24Rows.map Grid.ofRows
private theorem box17503_0_gram542_run24_eq : (box17503_0_gram542_run16.bind (run row17503Orientation.signs 4 0x321032a521a5a194)) = box17503_0_gram542_run24 := by decide +kernel

private theorem box17503_0_gram542_run : box17503_0_gram536_right.bind (run row17503Orientation.signs 28 0x321032a521a5a194a2935193a3919381a94191a4a94153a891a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381) = box17503_0_gram542_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a521a5a194a2935193a3919381a94191a4a94153a891a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381 box17503_0_gram542_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a521a5a194a2935193a3919381a94191a4a94153a891a8a98591a495a3a94393814381a371 box17503_0_gram542_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a521a5a194a2935193a3919381a94191a4a94153a8 box17503_0_gram542_run16_eq (box17503_0_gram542_run24_eq)))

def box17503_0_gram542 : Tree 11 := .close 28 0x321032a521a5a194a2935193a3919381a94191a4a94153a891a8a98591a495a3a94393814381a37153a891a891a4718387a184a1a981a381
private theorem box17503_0_gram542_checked : box17503_0_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram536_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram542_run (by decide +kernel)

def box17503_0_gram536 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram537 box17503_0_gram542
private theorem box17503_0_gram536_checked : box17503_0_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram532_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram536_run box17503_0_gram536_left_eq box17503_0_gram536_right_eq box17503_0_gram537_checked box17503_0_gram542_checked

def box17503_0_gram532 : Tree 11 := .split 4 0x91a451a4a341a041 8 10 (-116609310415178) box17503_0_gram533 box17503_0_gram536
theorem box17503_0_gram532_checked : box17503_0_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram502_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram532_run box17503_0_gram532_left_eq box17503_0_gram532_right_eq box17503_0_gram533_checked box17503_0_gram536_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
