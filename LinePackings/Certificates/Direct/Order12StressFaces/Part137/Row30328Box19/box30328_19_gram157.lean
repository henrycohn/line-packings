module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram143_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_19_gram157_run0 : Option (Grid 12) := box30328_19_gram157_run0Rows.map Grid.ofRows
private theorem box30328_19_gram157_run0_eq : (box30328_19_gram143_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_19_gram157_run0 := by decide +kernel

private theorem box30328_19_gram157_run : box30328_19_gram143_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_19_gram157_run0 :=
  box30328_19_gram157_run0_eq

private def box30328_19_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram157_run0 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram157_left : Option (Grid 12) := box30328_19_gram157_leftRows.map Grid.ofRows
private theorem box30328_19_gram157_left_eq : splitChild? row30328Orientation.signs box30328_19_gram157_run0 0 0 5 7 (-186226320703543) false = box30328_19_gram157_left := by decide +kernel

private def box30328_19_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram157_run0 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram157_right : Option (Grid 12) := box30328_19_gram157_rightRows.map Grid.ofRows
private theorem box30328_19_gram157_right_eq : splitChild? row30328Orientation.signs box30328_19_gram157_run0 0 0 5 7 (-186226320703543) true = box30328_19_gram157_right := by decide +kernel

private def box30328_19_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram157_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram158_run0 : Option (Grid 12) := box30328_19_gram158_run0Rows.map Grid.ofRows
private theorem box30328_19_gram158_run0_eq : (box30328_19_gram157_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75)) = box30328_19_gram158_run0 := by decide +kernel

private theorem box30328_19_gram158_run : box30328_19_gram157_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75) = box30328_19_gram158_run0 :=
  box30328_19_gram158_run0_eq

private def box30328_19_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram158_run0 0 0 0 5 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram158_left : Option (Grid 12) := box30328_19_gram158_leftRows.map Grid.ofRows
private theorem box30328_19_gram158_left_eq : splitChild? row30328Orientation.signs box30328_19_gram158_run0 0 0 0 5 (127148088925996) false = box30328_19_gram158_left := by decide +kernel

private def box30328_19_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram158_run0 0 0 0 5 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram158_right : Option (Grid 12) := box30328_19_gram158_rightRows.map Grid.ofRows
private theorem box30328_19_gram158_right_eq : splitChild? row30328Orientation.signs box30328_19_gram158_run0 0 0 0 5 (127148088925996) true = box30328_19_gram158_right := by decide +kernel

private def box30328_19_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram158_left.bind (run row30328Orientation.signs 6 0xa0b571a5b0a5b052a0512150))).map Grid.toRows)
private def box30328_19_gram159_run0 : Option (Grid 12) := box30328_19_gram159_run0Rows.map Grid.ofRows
private theorem box30328_19_gram159_run0_eq : (box30328_19_gram158_left.bind (run row30328Orientation.signs 6 0xa0b571a5b0a5b052a0512150)) = box30328_19_gram159_run0 := by decide +kernel

private theorem box30328_19_gram159_run : box30328_19_gram158_left.bind (run row30328Orientation.signs 6 0xa0b571a5b0a5b052a0512150) = box30328_19_gram159_run0 :=
  box30328_19_gram159_run0_eq

private def box30328_19_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram159_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram159_left : Option (Grid 12) := box30328_19_gram159_leftRows.map Grid.ofRows
private theorem box30328_19_gram159_left_eq : splitChild? row30328Orientation.signs box30328_19_gram159_run0 0 0 0 7 (104195473702612) false = box30328_19_gram159_left := by decide +kernel

private def box30328_19_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram159_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram159_right : Option (Grid 12) := box30328_19_gram159_rightRows.map Grid.ofRows
private theorem box30328_19_gram159_right_eq : splitChild? row30328Orientation.signs box30328_19_gram159_run0 0 0 0 7 (104195473702612) true = box30328_19_gram159_right := by decide +kernel

private def box30328_19_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram159_left.bind (run row30328Orientation.signs 21 0xb25043b8b073b370b073b052a051b3a0a370b210b073a172a0726072b052b271b3a072a0a37071203120))).map Grid.toRows)
private def box30328_19_gram160_run0 : Option (Grid 12) := box30328_19_gram160_run0Rows.map Grid.ofRows
private theorem box30328_19_gram160_run0_eq : (box30328_19_gram159_left.bind (run row30328Orientation.signs 21 0xb25043b8b073b370b073b052a051b3a0a370b210b073a172a0726072b052b271b3a072a0a37071203120)) = box30328_19_gram160_run0 := by decide +kernel

private theorem box30328_19_gram160_run : box30328_19_gram159_left.bind (run row30328Orientation.signs 21 0xb25043b8b073b370b073b052a051b3a0a370b210b073a172a0726072b052b271b3a072a0a37071203120) = box30328_19_gram160_run0 :=
  box30328_19_gram160_run0_eq

private def box30328_19_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram160_run0 0 0 5 7 (-196854281455692) false).map Grid.toRows)
private def box30328_19_gram160_left : Option (Grid 12) := box30328_19_gram160_leftRows.map Grid.ofRows
private theorem box30328_19_gram160_left_eq : splitChild? row30328Orientation.signs box30328_19_gram160_run0 0 0 5 7 (-196854281455692) false = box30328_19_gram160_left := by decide +kernel

private def box30328_19_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram160_run0 0 0 5 7 (-196854281455692) true).map Grid.toRows)
private def box30328_19_gram160_right : Option (Grid 12) := box30328_19_gram160_rightRows.map Grid.ofRows
private theorem box30328_19_gram160_right_eq : splitChild? row30328Orientation.signs box30328_19_gram160_run0 0 0 5 7 (-196854281455692) true = box30328_19_gram160_right := by decide +kernel

private def box30328_19_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram160_left.bind (run row30328Orientation.signs 32 0x63413150612064a9638560738653a482538243826052a832a63285326532a4324271643163b8658782767483a2538672a372873282b68653a2538253a372637242314210321086ba63b8a853a37261724031a6b065b032a03170823086ba31b771a58073a853875365a26572a3726072a6b0a1b0321053b731b772b5a0b571a5ba7560727250))).map Grid.toRows)
private def box30328_19_gram161_run0 : Option (Grid 12) := box30328_19_gram161_run0Rows.map Grid.ofRows
private theorem box30328_19_gram161_run0_eq : (box30328_19_gram160_left.bind (run row30328Orientation.signs 32 0x63413150612064a9638560738653a482538243826052a832a63285326532a4324271643163b8658782767483a2538672a372873282b68653a2538253a372637242314210321086ba63b8a853a37261724031a6b065b032a03170823086ba31b771a58073a853875365a26572a3726072a6b0a1b0321053b731b772b5a0b571a5ba7560727250)) = box30328_19_gram161_run0 := by decide +kernel

private def box30328_19_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram161_run0.bind (run row30328Orientation.signs 32 0x63413150612064a9638560738653a482538243826052a832a63285326532a4324271643163b8658782767483a2538672a372873282b68653a2538253a3726372423142103210))).map Grid.toRows)
private def box30328_19_gram161_run32 : Option (Grid 12) := box30328_19_gram161_run32Rows.map Grid.ofRows
private theorem box30328_19_gram161_run32_eq : (box30328_19_gram161_run0.bind (run row30328Orientation.signs 32 0x63413150612064a9638560738653a482538243826052a832a63285326532a4324271643163b8658782767483a2538672a372873282b68653a2538253a3726372423142103210)) = box30328_19_gram161_run32 := by decide +kernel

private def box30328_19_gram161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram161_run32.bind (run row30328Orientation.signs 3 0x634131506120))).map Grid.toRows)
private def box30328_19_gram161_run64 : Option (Grid 12) := box30328_19_gram161_run64Rows.map Grid.ofRows
private theorem box30328_19_gram161_run64_eq : (box30328_19_gram161_run32.bind (run row30328Orientation.signs 3 0x634131506120)) = box30328_19_gram161_run64 := by decide +kernel

private theorem box30328_19_gram161_run : box30328_19_gram160_left.bind (run row30328Orientation.signs 67 0x63413150612064a9638560738653a482538243826052a832a63285326532a4324271643163b8658782767483a2538672a372873282b68653a2538253a372637242314210321086ba63b8a853a37261724031a6b065b032a03170823086ba31b771a58073a853875365a26572a3726072a6b0a1b0321053b731b772b5a0b571a5ba7560727250) = box30328_19_gram161_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x63413150612064a9638560738653a482538243826052a832a63285326532a4324271643163b8658782767483a2538672a372873282b68653a2538253a372637242314210321086ba63b8a853a37261724031a6b065b032a03170823086ba31b771a58073a853875365a26572a3726072a6b0a1b0321053b731b772b5a0b571a5ba7560727250 box30328_19_gram161_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x63413150612064a9638560738653a482538243826052a832a63285326532a4324271643163b8658782767483a2538672a372873282b68653a2538253a3726372423142103210 box30328_19_gram161_run32_eq (box30328_19_gram161_run64_eq))

def box30328_19_gram161 : Tree 12 := .close 67 0x63413150612064a9638560738653a482538243826052a832a63285326532a4324271643163b8658782767483a2538672a372873282b68653a2538253a372637242314210321086ba63b8a853a37261724031a6b065b032a03170823086ba31b771a58073a853875365a26572a3726072a6b0a1b0321053b731b772b5a0b571a5ba7560727250
private theorem box30328_19_gram161_checked : box30328_19_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram161_run (by decide +kernel)

private def box30328_19_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram160_right.bind (run row30328Orientation.signs 32 0x8065658380738762536260528532653263b882b665838653825363a26372a6b065b086a072a08230532032108073a853875365a2a672a372a0726072a6b03170321053b731b772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_19_gram162_run0 : Option (Grid 12) := box30328_19_gram162_run0Rows.map Grid.ofRows
private theorem box30328_19_gram162_run0_eq : (box30328_19_gram160_right.bind (run row30328Orientation.signs 32 0x8065658380738762536260528532653263b882b665838653825363a26372a6b065b086a072a08230532032108073a853875365a2a672a372a0726072a6b03170321053b731b772b5a0b571a5ba75)) = box30328_19_gram162_run0 := by decide +kernel

private def box30328_19_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram162_run0.bind (run row30328Orientation.signs 7 0x8065658380738762536260528532))).map Grid.toRows)
private def box30328_19_gram162_run32 : Option (Grid 12) := box30328_19_gram162_run32Rows.map Grid.ofRows
private theorem box30328_19_gram162_run32_eq : (box30328_19_gram162_run0.bind (run row30328Orientation.signs 7 0x8065658380738762536260528532)) = box30328_19_gram162_run32 := by decide +kernel

private theorem box30328_19_gram162_run : box30328_19_gram160_right.bind (run row30328Orientation.signs 39 0x8065658380738762536260528532653263b882b665838653825363a26372a6b065b086a072a08230532032108073a853875365a2a672a372a0726072a6b03170321053b731b772b5a0b571a5ba75) = box30328_19_gram162_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x8065658380738762536260528532653263b882b665838653825363a26372a6b065b086a072a08230532032108073a853875365a2a672a372a0726072a6b03170321053b731b772b5a0b571a5ba75 box30328_19_gram162_run0_eq (box30328_19_gram162_run32_eq)

def box30328_19_gram162 : Tree 12 := .close 39 0x8065658380738762536260528532653263b882b665838653825363a26372a6b065b086a072a08230532032108073a853875365a2a672a372a0726072a6b03170321053b731b772b5a0b571a5ba75
private theorem box30328_19_gram162_checked : box30328_19_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram162_run (by decide +kernel)

def box30328_19_gram160 : Tree 12 := .split 21 0xb25043b8b073b370b073b052a051b3a0a370b210b073a172a0726072b052b271b3a072a0a37071203120 5 7 (-196854281455692) box30328_19_gram161 box30328_19_gram162
private theorem box30328_19_gram160_checked : box30328_19_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram160_run box30328_19_gram160_left_eq box30328_19_gram160_right_eq box30328_19_gram161_checked box30328_19_gram162_checked

private def box30328_19_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram159_right.bind (run row30328Orientation.signs 32 0xa85363b8a37232a063708650a150a372a072607265b053b772b565a2a6b032a0b370b250b073b052a051b3a0a120b210b07380736572a3726372a0726072b3a0a370327072507230))).map Grid.toRows)
private def box30328_19_gram163_run0 : Option (Grid 12) := box30328_19_gram163_run0Rows.map Grid.ofRows
private theorem box30328_19_gram163_run0_eq : (box30328_19_gram159_right.bind (run row30328Orientation.signs 32 0xa85363b8a37232a063708650a150a372a072607265b053b772b565a2a6b032a0b370b250b073b052a051b3a0a120b210b07380736572a3726372a0726072b3a0a370327072507230)) = box30328_19_gram163_run0 := by decide +kernel

private def box30328_19_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram163_run0.bind (run row30328Orientation.signs 4 0xa85363b8a37232a0))).map Grid.toRows)
private def box30328_19_gram163_run32 : Option (Grid 12) := box30328_19_gram163_run32Rows.map Grid.ofRows
private theorem box30328_19_gram163_run32_eq : (box30328_19_gram163_run0.bind (run row30328Orientation.signs 4 0xa85363b8a37232a0)) = box30328_19_gram163_run32 := by decide +kernel

private theorem box30328_19_gram163_run : box30328_19_gram159_right.bind (run row30328Orientation.signs 36 0xa85363b8a37232a063708650a150a372a072607265b053b772b565a2a6b032a0b370b250b073b052a051b3a0a120b210b07380736572a3726372a0726072b3a0a370327072507230) = box30328_19_gram163_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xa85363b8a37232a063708650a150a372a072607265b053b772b565a2a6b032a0b370b250b073b052a051b3a0a120b210b07380736572a3726372a0726072b3a0a370327072507230 box30328_19_gram163_run0_eq (box30328_19_gram163_run32_eq)

private def box30328_19_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram163_run32 0 0 5 7 (-196854281455692) false).map Grid.toRows)
private def box30328_19_gram163_left : Option (Grid 12) := box30328_19_gram163_leftRows.map Grid.ofRows
private theorem box30328_19_gram163_left_eq : splitChild? row30328Orientation.signs box30328_19_gram163_run32 0 0 5 7 (-196854281455692) false = box30328_19_gram163_left := by decide +kernel

private def box30328_19_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram163_run32 0 0 5 7 (-196854281455692) true).map Grid.toRows)
private def box30328_19_gram163_right : Option (Grid 12) := box30328_19_gram163_rightRows.map Grid.ofRows
private theorem box30328_19_gram163_right_eq : splitChild? row30328Orientation.signs box30328_19_gram163_run32 0 0 5 7 (-196854281455692) true = box30328_19_gram163_right := by decide +kernel

private def box30328_19_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram163_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram164_run0 : Option (Grid 12) := box30328_19_gram164_run0Rows.map Grid.ofRows
private theorem box30328_19_gram164_run0_eq : (box30328_19_gram163_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram164_run0 := by decide +kernel

private theorem box30328_19_gram164_run : box30328_19_gram163_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram164_run0 :=
  box30328_19_gram164_run0_eq

def box30328_19_gram164 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram164_checked : box30328_19_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram164_run (by decide +kernel)

private def box30328_19_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram163_right.bind (run row30328Orientation.signs 19 0x327676b572b56385b26565838563637276326532321063b88653317086ba53b731b771a5ba75))).map Grid.toRows)
private def box30328_19_gram165_run0 : Option (Grid 12) := box30328_19_gram165_run0Rows.map Grid.ofRows
private theorem box30328_19_gram165_run0_eq : (box30328_19_gram163_right.bind (run row30328Orientation.signs 19 0x327676b572b56385b26565838563637276326532321063b88653317086ba53b731b771a5ba75)) = box30328_19_gram165_run0 := by decide +kernel

private theorem box30328_19_gram165_run : box30328_19_gram163_right.bind (run row30328Orientation.signs 19 0x327676b572b56385b26565838563637276326532321063b88653317086ba53b731b771a5ba75) = box30328_19_gram165_run0 :=
  box30328_19_gram165_run0_eq

def box30328_19_gram165 : Tree 12 := .close 19 0x327676b572b56385b26565838563637276326532321063b88653317086ba53b731b771a5ba75
private theorem box30328_19_gram165_checked : box30328_19_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram165_run (by decide +kernel)

def box30328_19_gram163 : Tree 12 := .split 36 0xa85363b8a37232a063708650a150a372a072607265b053b772b565a2a6b032a0b370b250b073b052a051b3a0a120b210b07380736572a3726372a0726072b3a0a370327072507230 5 7 (-196854281455692) box30328_19_gram164 box30328_19_gram165
private theorem box30328_19_gram163_checked : box30328_19_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram159_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram163_run box30328_19_gram163_left_eq box30328_19_gram163_right_eq box30328_19_gram164_checked box30328_19_gram165_checked

def box30328_19_gram159 : Tree 12 := .split 6 0xa0b571a5b0a5b052a0512150 0 7 (104195473702612) box30328_19_gram160 box30328_19_gram163
private theorem box30328_19_gram159_checked : box30328_19_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram158_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram159_run box30328_19_gram159_left_eq box30328_19_gram159_right_eq box30328_19_gram160_checked box30328_19_gram163_checked

private def box30328_19_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram158_right.bind (run row30328Orientation.signs 16 0xb3a0a372b052a051a1b032a0a3703120b210a0b571a5b0a5b052a05172502150))).map Grid.toRows)
private def box30328_19_gram166_run0 : Option (Grid 12) := box30328_19_gram166_run0Rows.map Grid.ofRows
private theorem box30328_19_gram166_run0_eq : (box30328_19_gram158_right.bind (run row30328Orientation.signs 16 0xb3a0a372b052a051a1b032a0a3703120b210a0b571a5b0a5b052a05172502150)) = box30328_19_gram166_run0 := by decide +kernel

private theorem box30328_19_gram166_run : box30328_19_gram158_right.bind (run row30328Orientation.signs 16 0xb3a0a372b052a051a1b032a0a3703120b210a0b571a5b0a5b052a05172502150) = box30328_19_gram166_run0 :=
  box30328_19_gram166_run0_eq

private def box30328_19_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram166_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram166_left : Option (Grid 12) := box30328_19_gram166_leftRows.map Grid.ofRows
private theorem box30328_19_gram166_left_eq : splitChild? row30328Orientation.signs box30328_19_gram166_run0 0 0 0 7 (104195473702612) false = box30328_19_gram166_left := by decide +kernel

private def box30328_19_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram166_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram166_right : Option (Grid 12) := box30328_19_gram166_rightRows.map Grid.ofRows
private theorem box30328_19_gram166_right_eq : splitChild? row30328Orientation.signs box30328_19_gram166_run0 0 0 0 7 (104195473702612) true = box30328_19_gram166_right := by decide +kernel

private def box30328_19_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram166_left.bind (run row30328Orientation.signs 4 0x71b0b2a0b370b073))).map Grid.toRows)
private def box30328_19_gram167_run0 : Option (Grid 12) := box30328_19_gram167_run0Rows.map Grid.ofRows
private theorem box30328_19_gram167_run0_eq : (box30328_19_gram166_left.bind (run row30328Orientation.signs 4 0x71b0b2a0b370b073)) = box30328_19_gram167_run0 := by decide +kernel

private theorem box30328_19_gram167_run : box30328_19_gram166_left.bind (run row30328Orientation.signs 4 0x71b0b2a0b370b073) = box30328_19_gram167_run0 :=
  box30328_19_gram167_run0_eq

private def box30328_19_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram167_run0 0 0 5 7 (-196854281455692) false).map Grid.toRows)
private def box30328_19_gram167_left : Option (Grid 12) := box30328_19_gram167_leftRows.map Grid.ofRows
private theorem box30328_19_gram167_left_eq : splitChild? row30328Orientation.signs box30328_19_gram167_run0 0 0 5 7 (-196854281455692) false = box30328_19_gram167_left := by decide +kernel

private def box30328_19_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram167_run0 0 0 5 7 (-196854281455692) true).map Grid.toRows)
private def box30328_19_gram167_right : Option (Grid 12) := box30328_19_gram167_rightRows.map Grid.ofRows
private theorem box30328_19_gram167_right_eq : splitChild? row30328Orientation.signs box30328_19_gram167_run0 0 0 5 7 (-196854281455692) true = box30328_19_gram167_right := by decide +kernel

private def box30328_19_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram167_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram168_run0 : Option (Grid 12) := box30328_19_gram168_run0Rows.map Grid.ofRows
private theorem box30328_19_gram168_run0_eq : (box30328_19_gram167_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram168_run0 := by decide +kernel

private theorem box30328_19_gram168_run : box30328_19_gram167_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram168_run0 :=
  box30328_19_gram168_run0_eq

def box30328_19_gram168 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram168_checked : box30328_19_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram167_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram168_run (by decide +kernel)

private def box30328_19_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram167_right.bind (run row30328Orientation.signs 32 0x708680767685876565838073607386535382637287626052873276328532653263b882b6658386726372873272a082b6a2538253a37286a08230321053b78073a8538753a672a372607272a032a0b3703170a3b753b731b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_19_gram169_run0 : Option (Grid 12) := box30328_19_gram169_run0Rows.map Grid.ofRows
private theorem box30328_19_gram169_run0_eq : (box30328_19_gram167_right.bind (run row30328Orientation.signs 32 0x708680767685876565838073607386535382637287626052873276328532653263b882b6658386726372873272a082b6a2538253a37286a08230321053b78073a8538753a672a372607272a032a0b3703170a3b753b731b772b5a0b571a5b0a5ba75)) = box30328_19_gram169_run0 := by decide +kernel

private def box30328_19_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram169_run0.bind (run row30328Orientation.signs 17 0x708680767685876565838073607386535382637287626052873276328532653263b8))).map Grid.toRows)
private def box30328_19_gram169_run32 : Option (Grid 12) := box30328_19_gram169_run32Rows.map Grid.ofRows
private theorem box30328_19_gram169_run32_eq : (box30328_19_gram169_run0.bind (run row30328Orientation.signs 17 0x708680767685876565838073607386535382637287626052873276328532653263b8)) = box30328_19_gram169_run32 := by decide +kernel

private theorem box30328_19_gram169_run : box30328_19_gram167_right.bind (run row30328Orientation.signs 49 0x708680767685876565838073607386535382637287626052873276328532653263b882b6658386726372873272a082b6a2538253a37286a08230321053b78073a8538753a672a372607272a032a0b3703170a3b753b731b772b5a0b571a5b0a5ba75) = box30328_19_gram169_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x708680767685876565838073607386535382637287626052873276328532653263b882b6658386726372873272a082b6a2538253a37286a08230321053b78073a8538753a672a372607272a032a0b3703170a3b753b731b772b5a0b571a5b0a5ba75 box30328_19_gram169_run0_eq (box30328_19_gram169_run32_eq)

def box30328_19_gram169 : Tree 12 := .close 49 0x708680767685876565838073607386535382637287626052873276328532653263b882b6658386726372873272a082b6a2538253a37286a08230321053b78073a8538753a672a372607272a032a0b3703170a3b753b731b772b5a0b571a5b0a5ba75
private theorem box30328_19_gram169_checked : box30328_19_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram167_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram169_run (by decide +kernel)

def box30328_19_gram167 : Tree 12 := .split 4 0x71b0b2a0b370b073 5 7 (-196854281455692) box30328_19_gram168 box30328_19_gram169
private theorem box30328_19_gram167_checked : box30328_19_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram167_run box30328_19_gram167_left_eq box30328_19_gram167_right_eq box30328_19_gram168_checked box30328_19_gram169_checked

private def box30328_19_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram166_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram170_run0 : Option (Grid 12) := box30328_19_gram170_run0Rows.map Grid.ofRows
private theorem box30328_19_gram170_run0_eq : (box30328_19_gram166_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram170_run0 := by decide +kernel

private theorem box30328_19_gram170_run : box30328_19_gram166_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram170_run0 :=
  box30328_19_gram170_run0_eq

def box30328_19_gram170 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram170_checked : box30328_19_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram170_run (by decide +kernel)

def box30328_19_gram166 : Tree 12 := .split 16 0xb3a0a372b052a051a1b032a0a3703120b210a0b571a5b0a5b052a05172502150 0 7 (104195473702612) box30328_19_gram167 box30328_19_gram170
private theorem box30328_19_gram166_checked : box30328_19_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram166_run box30328_19_gram166_left_eq box30328_19_gram166_right_eq box30328_19_gram167_checked box30328_19_gram170_checked

def box30328_19_gram158 : Tree 12 := .split 4 0xa8b5a1b5b2a5ba75 0 5 (127148088925996) box30328_19_gram159 box30328_19_gram166
private theorem box30328_19_gram158_checked : box30328_19_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram157_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram158_run box30328_19_gram158_left_eq box30328_19_gram158_right_eq box30328_19_gram159_checked box30328_19_gram166_checked

private def box30328_19_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram157_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram171_run0 : Option (Grid 12) := box30328_19_gram171_run0Rows.map Grid.ofRows
private theorem box30328_19_gram171_run0_eq : (box30328_19_gram157_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_19_gram171_run0 := by decide +kernel

private theorem box30328_19_gram171_run : box30328_19_gram157_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_19_gram171_run0 :=
  box30328_19_gram171_run0_eq

private def box30328_19_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram171_run0 0 0 0 5 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram171_left : Option (Grid 12) := box30328_19_gram171_leftRows.map Grid.ofRows
private theorem box30328_19_gram171_left_eq : splitChild? row30328Orientation.signs box30328_19_gram171_run0 0 0 0 5 (127148088925996) false = box30328_19_gram171_left := by decide +kernel

private def box30328_19_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram171_run0 0 0 0 5 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram171_right : Option (Grid 12) := box30328_19_gram171_rightRows.map Grid.ofRows
private theorem box30328_19_gram171_right_eq : splitChild? row30328Orientation.signs box30328_19_gram171_run0 0 0 0 5 (127148088925996) true = box30328_19_gram171_right := by decide +kernel

private def box30328_19_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram171_left.bind (run row30328Orientation.signs 7 0x72a071203120a0b5b052a0512150))).map Grid.toRows)
private def box30328_19_gram172_run0 : Option (Grid 12) := box30328_19_gram172_run0Rows.map Grid.ofRows
private theorem box30328_19_gram172_run0_eq : (box30328_19_gram171_left.bind (run row30328Orientation.signs 7 0x72a071203120a0b5b052a0512150)) = box30328_19_gram172_run0 := by decide +kernel

private theorem box30328_19_gram172_run : box30328_19_gram171_left.bind (run row30328Orientation.signs 7 0x72a071203120a0b5b052a0512150) = box30328_19_gram172_run0 :=
  box30328_19_gram172_run0_eq

private def box30328_19_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram172_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram172_left : Option (Grid 12) := box30328_19_gram172_leftRows.map Grid.ofRows
private theorem box30328_19_gram172_left_eq : splitChild? row30328Orientation.signs box30328_19_gram172_run0 0 0 0 7 (104195473702612) false = box30328_19_gram172_left := by decide +kernel

private def box30328_19_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram172_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram172_right : Option (Grid 12) := box30328_19_gram172_rightRows.map Grid.ofRows
private theorem box30328_19_gram172_right_eq : splitChild? row30328Orientation.signs box30328_19_gram172_run0 0 0 0 7 (104195473702612) true = box30328_19_gram172_right := by decide +kernel

private def box30328_19_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram172_left.bind (run row30328Orientation.signs 32 0xb076608576836583867380738762873286a063b882b686738073a8538253a3726372823053203210a8b753b7876587b365b0b3703170b3103172a0726072b052b0717120721072b571a5b073b3a2a672a172b271a370327071207210))).map Grid.toRows)
private def box30328_19_gram173_run0 : Option (Grid 12) := box30328_19_gram173_run0Rows.map Grid.ofRows
private theorem box30328_19_gram173_run0_eq : (box30328_19_gram172_left.bind (run row30328Orientation.signs 32 0xb076608576836583867380738762873286a063b882b686738073a8538253a3726372823053203210a8b753b7876587b365b0b3703170b3103172a0726072b052b0717120721072b571a5b073b3a2a672a172b271a370327071207210)) = box30328_19_gram173_run0 := by decide +kernel

private def box30328_19_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram173_run0.bind (run row30328Orientation.signs 14 0xb076608576836583867380738762873286a063b882b686738073a853))).map Grid.toRows)
private def box30328_19_gram173_run32 : Option (Grid 12) := box30328_19_gram173_run32Rows.map Grid.ofRows
private theorem box30328_19_gram173_run32_eq : (box30328_19_gram173_run0.bind (run row30328Orientation.signs 14 0xb076608576836583867380738762873286a063b882b686738073a853)) = box30328_19_gram173_run32 := by decide +kernel

private theorem box30328_19_gram173_run : box30328_19_gram172_left.bind (run row30328Orientation.signs 46 0xb076608576836583867380738762873286a063b882b686738073a8538253a3726372823053203210a8b753b7876587b365b0b3703170b3103172a0726072b052b0717120721072b571a5b073b3a2a672a172b271a370327071207210) = box30328_19_gram173_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0xb076608576836583867380738762873286a063b882b686738073a8538253a3726372823053203210a8b753b7876587b365b0b3703170b3103172a0726072b052b0717120721072b571a5b073b3a2a672a172b271a370327071207210 box30328_19_gram173_run0_eq (box30328_19_gram173_run32_eq)

def box30328_19_gram173 : Tree 12 := .close 46 0xb076608576836583867380738762873286a063b882b686738073a8538253a3726372823053203210a8b753b7876587b365b0b3703170b3103172a0726072b052b0717120721072b571a5b073b3a2a672a172b271a370327071207210
private theorem box30328_19_gram173_checked : box30328_19_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram173_run (by decide +kernel)

private def box30328_19_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram172_right.bind (run row30328Orientation.signs 32 0x80767683867380736372876260528732653263b882b6658363a286a072a08073a8538753a2538253a6726572a3726372607272a0823053203210a8b753b787b38753a07272a0b3703170531053b731b7b073b052b3a0b21071a5b073a372a072b052b271a051b3a072a032a0a120712071a5b0738073b3a2a372a172a07232707230))).map Grid.toRows)
private def box30328_19_gram174_run0 : Option (Grid 12) := box30328_19_gram174_run0Rows.map Grid.ofRows
private theorem box30328_19_gram174_run0_eq : (box30328_19_gram172_right.bind (run row30328Orientation.signs 32 0x80767683867380736372876260528732653263b882b6658363a286a072a08073a8538753a2538253a6726572a3726372607272a0823053203210a8b753b787b38753a07272a0b3703170531053b731b7b073b052b3a0b21071a5b073a372a072b052b271a051b3a072a032a0a120712071a5b0738073b3a2a372a172a07232707230)) = box30328_19_gram174_run0 := by decide +kernel

private def box30328_19_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram174_run0.bind (run row30328Orientation.signs 32 0x80767683867380736372876260528732653263b882b6658363a286a072a08073a8538753a2538253a6726572a3726372607272a0823053203210a8b753b787b38753))).map Grid.toRows)
private def box30328_19_gram174_run32 : Option (Grid 12) := box30328_19_gram174_run32Rows.map Grid.ofRows
private theorem box30328_19_gram174_run32_eq : (box30328_19_gram174_run0.bind (run row30328Orientation.signs 32 0x80767683867380736372876260528732653263b882b6658363a286a072a08073a8538753a2538253a6726572a3726372607272a0823053203210a8b753b787b38753)) = box30328_19_gram174_run32 := by decide +kernel

private def box30328_19_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram174_run32.bind (run row30328Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30328_19_gram174_run64 : Option (Grid 12) := box30328_19_gram174_run64Rows.map Grid.ofRows
private theorem box30328_19_gram174_run64_eq : (box30328_19_gram174_run32.bind (run row30328Orientation.signs 1 0x8076)) = box30328_19_gram174_run64 := by decide +kernel

private theorem box30328_19_gram174_run : box30328_19_gram172_right.bind (run row30328Orientation.signs 65 0x80767683867380736372876260528732653263b882b6658363a286a072a08073a8538753a2538253a6726572a3726372607272a0823053203210a8b753b787b38753a07272a0b3703170531053b731b7b073b052b3a0b21071a5b073a372a072b052b271a051b3a072a032a0a120712071a5b0738073b3a2a372a172a07232707230) = box30328_19_gram174_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x80767683867380736372876260528732653263b882b6658363a286a072a08073a8538753a2538253a6726572a3726372607272a0823053203210a8b753b787b38753a07272a0b3703170531053b731b7b073b052b3a0b21071a5b073a372a072b052b271a051b3a072a032a0a120712071a5b0738073b3a2a372a172a07232707230 box30328_19_gram174_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x80767683867380736372876260528732653263b882b6658363a286a072a08073a8538753a2538253a6726572a3726372607272a0823053203210a8b753b787b38753 box30328_19_gram174_run32_eq (box30328_19_gram174_run64_eq))

def box30328_19_gram174 : Tree 12 := .close 65 0x80767683867380736372876260528732653263b882b6658363a286a072a08073a8538753a2538253a6726572a3726372607272a0823053203210a8b753b787b38753a07272a0b3703170531053b731b7b073b052b3a0b21071a5b073a372a072b052b271a051b3a072a032a0a120712071a5b0738073b3a2a372a172a07232707230
private theorem box30328_19_gram174_checked : box30328_19_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram172_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram174_run (by decide +kernel)

def box30328_19_gram172 : Tree 12 := .split 7 0x72a071203120a0b5b052a0512150 0 7 (104195473702612) box30328_19_gram173 box30328_19_gram174
private theorem box30328_19_gram172_checked : box30328_19_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram171_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram172_run box30328_19_gram172_left_eq box30328_19_gram172_right_eq box30328_19_gram173_checked box30328_19_gram174_checked

private def box30328_19_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram171_right.bind (run row30328Orientation.signs 32 0x321031b771b0b3a072a0b073a372a051b3a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a072b5a0b571a5b052b271a051a1b071b072a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_19_gram175_run0 : Option (Grid 12) := box30328_19_gram175_run0Rows.map Grid.ofRows
private theorem box30328_19_gram175_run0_eq : (box30328_19_gram171_right.bind (run row30328Orientation.signs 32 0x321031b771b0b3a072a0b073a372a051b3a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a072b5a0b571a5b052b271a051a1b071b072a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_19_gram175_run0 := by decide +kernel

private def box30328_19_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram175_run0.bind (run row30328Orientation.signs 27 0x321031b771b0b3a072a0b073a372a051b3a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a072b5a0b571a5b052b271))).map Grid.toRows)
private def box30328_19_gram175_run32 : Option (Grid 12) := box30328_19_gram175_run32Rows.map Grid.ofRows
private theorem box30328_19_gram175_run32_eq : (box30328_19_gram175_run0.bind (run row30328Orientation.signs 27 0x321031b771b0b3a072a0b073a372a051b3a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a072b5a0b571a5b052b271)) = box30328_19_gram175_run32 := by decide +kernel

private theorem box30328_19_gram175_run : box30328_19_gram171_right.bind (run row30328Orientation.signs 59 0x321031b771b0b3a072a0b073a372a051b3a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a072b5a0b571a5b052b271a051a1b071b072a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_19_gram175_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x321031b771b0b3a072a0b073a372a051b3a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a072b5a0b571a5b052b271a051a1b071b072a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_19_gram175_run0_eq (box30328_19_gram175_run32_eq)

private def box30328_19_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram175_run32 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram175_left : Option (Grid 12) := box30328_19_gram175_leftRows.map Grid.ofRows
private theorem box30328_19_gram175_left_eq : splitChild? row30328Orientation.signs box30328_19_gram175_run32 0 0 0 7 (104195473702612) false = box30328_19_gram175_left := by decide +kernel

private def box30328_19_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram175_run32 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram175_right : Option (Grid 12) := box30328_19_gram175_rightRows.map Grid.ofRows
private theorem box30328_19_gram175_right_eq : splitChild? row30328Orientation.signs box30328_19_gram175_run32 0 0 0 7 (104195473702612) true = box30328_19_gram175_right := by decide +kernel

private def box30328_19_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram175_left.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b6658386738073637260728762873263b882b6825386a072a082a380a3a853a672a372a0726072a8b787b3827380738753a253a37272a0b37053103210b07131707120))).map Grid.toRows)
private def box30328_19_gram176_run0 : Option (Grid 12) := box30328_19_gram176_run0Rows.map Grid.ofRows
private theorem box30328_19_gram176_run0_eq : (box30328_19_gram175_left.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b6658386738073637260728762873263b882b6825386a072a082a380a3a853a672a372a0726072a8b787b3827380738753a253a37272a0b37053103210b07131707120)) = box30328_19_gram176_run0 := by decide +kernel

private def box30328_19_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram176_run0.bind (run row30328Orientation.signs 8 0x856086508520652060b882b680b66583))).map Grid.toRows)
private def box30328_19_gram176_run32 : Option (Grid 12) := box30328_19_gram176_run32Rows.map Grid.ofRows
private theorem box30328_19_gram176_run32_eq : (box30328_19_gram176_run0.bind (run row30328Orientation.signs 8 0x856086508520652060b882b680b66583)) = box30328_19_gram176_run32 := by decide +kernel

private theorem box30328_19_gram176_run : box30328_19_gram175_left.bind (run row30328Orientation.signs 40 0x856086508520652060b882b680b6658386738073637260728762873263b882b6825386a072a082a380a3a853a672a372a0726072a8b787b3827380738753a253a37272a0b37053103210b07131707120) = box30328_19_gram176_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x856086508520652060b882b680b6658386738073637260728762873263b882b6825386a072a082a380a3a853a672a372a0726072a8b787b3827380738753a253a37272a0b37053103210b07131707120 box30328_19_gram176_run0_eq (box30328_19_gram176_run32_eq)

def box30328_19_gram176 : Tree 12 := .close 40 0x856086508520652060b882b680b6658386738073637260728762873263b882b6825386a072a082a380a3a853a672a372a0726072a8b787b3827380738753a253a37272a0b37053103210b07131707120
private theorem box30328_19_gram176_checked : box30328_19_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram175_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram176_run (by decide +kernel)

private def box30328_19_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram175_right.bind (run row30328Orientation.signs 16 0x823053103210807387533170317271b072a032a053b7b073a372a072b3707230))).map Grid.toRows)
private def box30328_19_gram177_run0 : Option (Grid 12) := box30328_19_gram177_run0Rows.map Grid.ofRows
private theorem box30328_19_gram177_run0_eq : (box30328_19_gram175_right.bind (run row30328Orientation.signs 16 0x823053103210807387533170317271b072a032a053b7b073a372a072b3707230)) = box30328_19_gram177_run0 := by decide +kernel

private theorem box30328_19_gram177_run : box30328_19_gram175_right.bind (run row30328Orientation.signs 16 0x823053103210807387533170317271b072a032a053b7b073a372a072b3707230) = box30328_19_gram177_run0 :=
  box30328_19_gram177_run0_eq

private def box30328_19_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram177_run0 0 0 5 7 (-175598359951394) false).map Grid.toRows)
private def box30328_19_gram177_left : Option (Grid 12) := box30328_19_gram177_leftRows.map Grid.ofRows
private theorem box30328_19_gram177_left_eq : splitChild? row30328Orientation.signs box30328_19_gram177_run0 0 0 5 7 (-175598359951394) false = box30328_19_gram177_left := by decide +kernel

private def box30328_19_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram177_run0 0 0 5 7 (-175598359951394) true).map Grid.toRows)
private def box30328_19_gram177_right : Option (Grid 12) := box30328_19_gram177_rightRows.map Grid.ofRows
private theorem box30328_19_gram177_right_eq : splitChild? row30328Orientation.signs box30328_19_gram177_run0 0 0 5 7 (-175598359951394) true = box30328_19_gram177_right := by decide +kernel

private def box30328_19_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram177_left.bind (run row30328Orientation.signs 29 0x652060b880b66583807363726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b5a0b571a5ba75))).map Grid.toRows)
private def box30328_19_gram178_run0 : Option (Grid 12) := box30328_19_gram178_run0Rows.map Grid.ofRows
private theorem box30328_19_gram178_run0_eq : (box30328_19_gram177_left.bind (run row30328Orientation.signs 29 0x652060b880b66583807363726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b5a0b571a5ba75)) = box30328_19_gram178_run0 := by decide +kernel

private theorem box30328_19_gram178_run : box30328_19_gram177_left.bind (run row30328Orientation.signs 29 0x652060b880b66583807363726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b5a0b571a5ba75) = box30328_19_gram178_run0 :=
  box30328_19_gram178_run0_eq

def box30328_19_gram178 : Tree 12 := .close 29 0x652060b880b66583807363726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b5a0b571a5ba75
private theorem box30328_19_gram178_checked : box30328_19_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram178_run (by decide +kernel)

private def box30328_19_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram177_right.bind (run row30328Orientation.signs 32 0x60b880b680738653637260728762657186a072a071305310321063b882b686738073a8538753a2538253a672a37263726172a07260723170a8b753b772b571a5ba75))).map Grid.toRows)
private def box30328_19_gram179_run0 : Option (Grid 12) := box30328_19_gram179_run0Rows.map Grid.ofRows
private theorem box30328_19_gram179_run0_eq : (box30328_19_gram177_right.bind (run row30328Orientation.signs 32 0x60b880b680738653637260728762657186a072a071305310321063b882b686738073a8538753a2538253a672a37263726172a07260723170a8b753b772b571a5ba75)) = box30328_19_gram179_run0 := by decide +kernel

private def box30328_19_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram179_run0.bind (run row30328Orientation.signs 1 0x60b8))).map Grid.toRows)
private def box30328_19_gram179_run32 : Option (Grid 12) := box30328_19_gram179_run32Rows.map Grid.ofRows
private theorem box30328_19_gram179_run32_eq : (box30328_19_gram179_run0.bind (run row30328Orientation.signs 1 0x60b8)) = box30328_19_gram179_run32 := by decide +kernel

private theorem box30328_19_gram179_run : box30328_19_gram177_right.bind (run row30328Orientation.signs 33 0x60b880b680738653637260728762657186a072a071305310321063b882b686738073a8538753a2538253a672a37263726172a07260723170a8b753b772b571a5ba75) = box30328_19_gram179_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x60b880b680738653637260728762657186a072a071305310321063b882b686738073a8538753a2538253a672a37263726172a07260723170a8b753b772b571a5ba75 box30328_19_gram179_run0_eq (box30328_19_gram179_run32_eq)

def box30328_19_gram179 : Tree 12 := .close 33 0x60b880b680738653637260728762657186a072a071305310321063b882b686738073a8538753a2538253a672a37263726172a07260723170a8b753b772b571a5ba75
private theorem box30328_19_gram179_checked : box30328_19_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram177_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram179_run (by decide +kernel)

def box30328_19_gram177 : Tree 12 := .split 16 0x823053103210807387533170317271b072a032a053b7b073a372a072b3707230 5 7 (-175598359951394) box30328_19_gram178 box30328_19_gram179
private theorem box30328_19_gram177_checked : box30328_19_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram175_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram177_run box30328_19_gram177_left_eq box30328_19_gram177_right_eq box30328_19_gram178_checked box30328_19_gram179_checked

def box30328_19_gram175 : Tree 12 := .split 59 0x321031b771b0b3a072a0b073a372a051b3a032a072b5a0b571a5a372a172b052b271a051a1b071b072a032a072b5a0b571a5b052b271a051a1b071b072a0a3707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (104195473702612) box30328_19_gram176 box30328_19_gram177
private theorem box30328_19_gram175_checked : box30328_19_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram171_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram175_run box30328_19_gram175_left_eq box30328_19_gram175_right_eq box30328_19_gram176_checked box30328_19_gram177_checked

def box30328_19_gram171 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (127148088925996) box30328_19_gram172 box30328_19_gram175
private theorem box30328_19_gram171_checked : box30328_19_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram157_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram171_run box30328_19_gram171_left_eq box30328_19_gram171_right_eq box30328_19_gram172_checked box30328_19_gram175_checked

def box30328_19_gram157 : Tree 12 := .split 2 0x80737230 5 7 (-186226320703543) box30328_19_gram158 box30328_19_gram171
theorem box30328_19_gram157_checked : box30328_19_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram157_run box30328_19_gram157_left_eq box30328_19_gram157_right_eq box30328_19_gram158_checked box30328_19_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
