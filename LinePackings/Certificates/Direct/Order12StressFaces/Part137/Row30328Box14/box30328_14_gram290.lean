module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram276_right.bind (run row30328Orientation.signs 4 0xa0b5b0a5a0737230))).map Grid.toRows)
private def box30328_14_gram290_run0 : Option (Grid 12) := box30328_14_gram290_run0Rows.map Grid.ofRows
private theorem box30328_14_gram290_run0_eq : (box30328_14_gram276_right.bind (run row30328Orientation.signs 4 0xa0b5b0a5a0737230)) = box30328_14_gram290_run0 := by decide +kernel

private theorem box30328_14_gram290_run : box30328_14_gram276_right.bind (run row30328Orientation.signs 4 0xa0b5b0a5a0737230) = box30328_14_gram290_run0 :=
  box30328_14_gram290_run0_eq

private def box30328_14_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram290_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram290_left : Option (Grid 12) := box30328_14_gram290_leftRows.map Grid.ofRows
private theorem box30328_14_gram290_left_eq : splitChild? row30328Orientation.signs box30328_14_gram290_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram290_left := by decide +kernel

private def box30328_14_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram290_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram290_right : Option (Grid 12) := box30328_14_gram290_rightRows.map Grid.ofRows
private theorem box30328_14_gram290_right_eq : splitChild? row30328Orientation.signs box30328_14_gram290_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram290_right := by decide +kernel

private def box30328_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram290_left.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b08670873082b68052b2a082a0867082b6a2b5a0b58673807387b08052b2a063b882b6b3a2b0a2867063706520a2b58253a3726072b2a082a03270a8b7a2b572b5a0b58073a853b0a2637287b0b2a03270823072b5a0b5b0a5ba75b0758073b2715370327072507150))).map Grid.toRows)
private def box30328_14_gram291_run0 : Option (Grid 12) := box30328_14_gram291_run0Rows.map Grid.ofRows
private theorem box30328_14_gram291_run0_eq : (box30328_14_gram290_left.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b08670873082b68052b2a082a0867082b6a2b5a0b58673807387b08052b2a063b882b6b3a2b0a2867063706520a2b58253a3726072b2a082a03270a8b7a2b572b5a0b58073a853b0a2637287b0b2a03270823072b5a0b5b0a5ba75b0758073b2715370327072507150)) = box30328_14_gram291_run0 := by decide +kernel

private def box30328_14_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram291_run0.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b08670873082b68052b2a082a0867082b6a2b5a0b58673807387b08052b2a063b882b6b3a2b0a28670))).map Grid.toRows)
private def box30328_14_gram291_run32 : Option (Grid 12) := box30328_14_gram291_run32Rows.map Grid.ofRows
private theorem box30328_14_gram291_run32_eq : (box30328_14_gram291_run0.bind (run row30328Orientation.signs 32 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b08670873082b68052b2a082a0867082b6a2b5a0b58673807387b08052b2a063b882b6b3a2b0a28670)) = box30328_14_gram291_run32 := by decide +kernel

private def box30328_14_gram291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram291_run32.bind (run row30328Orientation.signs 23 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a086708730))).map Grid.toRows)
private def box30328_14_gram291_run64 : Option (Grid 12) := box30328_14_gram291_run64Rows.map Grid.ofRows
private theorem box30328_14_gram291_run64_eq : (box30328_14_gram291_run32.bind (run row30328Orientation.signs 23 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a086708730)) = box30328_14_gram291_run64 := by decide +kernel

private theorem box30328_14_gram291_run : box30328_14_gram290_left.bind (run row30328Orientation.signs 87 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b08670873082b68052b2a082a0867082b6a2b5a0b58673807387b08052b2a063b882b6b3a2b0a2867063706520a2b58253a3726072b2a082a03270a8b7a2b572b5a0b58073a853b0a2637287b0b2a03270823072b5a0b5b0a5ba75b0758073b2715370327072507150) = box30328_14_gram291_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b08670873082b68052b2a082a0867082b6a2b5a0b58673807387b08052b2a063b882b6b3a2b0a2867063706520a2b58253a3726072b2a082a03270a8b7a2b572b5a0b58073a853b0a2637287b0b2a03270823072b5a0b5b0a5ba75b0758073b2715370327072507150 box30328_14_gram291_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b08670873082b68052b2a082a0867082b6a2b5a0b58673807387b08052b2a063b882b6b3a2b0a28670 box30328_14_gram291_run32_eq (box30328_14_gram291_run64_eq))

def box30328_14_gram291 : Tree 12 := .close 87 0x87608730763063b8b387807360738052605287b082a08670873063b86587b38782b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b08670873082b68052b2a082a0867082b6a2b5a0b58673807387b08052b2a063b882b6b3a2b0a2867063706520a2b58253a3726072b2a082a03270a8b7a2b572b5a0b58073a853b0a2637287b0b2a03270823072b5a0b5b0a5ba75b0758073b2715370327072507150
private theorem box30328_14_gram291_checked : box30328_14_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram290_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram291_run (by decide +kernel)

private def box30328_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram290_right.bind (run row30328Orientation.signs 32 0x63b8b3768675607272a0637065203120a2b572b5a0b56072b052b2a072a0a2b572b5a0b571a5b0a5b052a1b0b2a0b3a7a2b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_14_gram292_run0 : Option (Grid 12) := box30328_14_gram292_run0Rows.map Grid.ofRows
private theorem box30328_14_gram292_run0_eq : (box30328_14_gram290_right.bind (run row30328Orientation.signs 32 0x63b8b3768675607272a0637065203120a2b572b5a0b56072b052b2a072a0a2b572b5a0b571a5b0a5b052a1b0b2a0b3a7a2b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b0a7a0b5b0a5ba75b075)) = box30328_14_gram292_run0 := by decide +kernel

private def box30328_14_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram292_run0.bind (run row30328Orientation.signs 12 0x63b8b3768675607272a0637065203120a2b572b5a0b56072))).map Grid.toRows)
private def box30328_14_gram292_run32 : Option (Grid 12) := box30328_14_gram292_run32Rows.map Grid.ofRows
private theorem box30328_14_gram292_run32_eq : (box30328_14_gram292_run0.bind (run row30328Orientation.signs 12 0x63b8b3768675607272a0637065203120a2b572b5a0b56072)) = box30328_14_gram292_run32 := by decide +kernel

private theorem box30328_14_gram292_run : box30328_14_gram290_right.bind (run row30328Orientation.signs 44 0x63b8b3768675607272a0637065203120a2b572b5a0b56072b052b2a072a0a2b572b5a0b571a5b0a5b052a1b0b2a0b3a7a2b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b0a7a0b5b0a5ba75b075) = box30328_14_gram292_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x63b8b3768675607272a0637065203120a2b572b5a0b56072b052b2a072a0a2b572b5a0b571a5b0a5b052a1b0b2a0b3a7a2b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b0a7a0b5b0a5ba75b075 box30328_14_gram292_run0_eq (box30328_14_gram292_run32_eq)

private def box30328_14_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram292_run32 0 0 0 5 (194970399255025) false).map Grid.toRows)
private def box30328_14_gram292_left : Option (Grid 12) := box30328_14_gram292_leftRows.map Grid.ofRows
private theorem box30328_14_gram292_left_eq : splitChild? row30328Orientation.signs box30328_14_gram292_run32 0 0 0 5 (194970399255025) false = box30328_14_gram292_left := by decide +kernel

private def box30328_14_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram292_run32 0 0 0 5 (194970399255025) true).map Grid.toRows)
private def box30328_14_gram292_right : Option (Grid 12) := box30328_14_gram292_rightRows.map Grid.ofRows
private theorem box30328_14_gram292_right_eq : splitChild? row30328Orientation.signs box30328_14_gram292_run32 0 0 0 5 (194970399255025) true = box30328_14_gram292_right := by decide +kernel

private def box30328_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram292_left.bind (run row30328Orientation.signs 32 0x63b8b3105310a2b5b1a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a5b0a531726072b052a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a0b05221507130))).map Grid.toRows)
private def box30328_14_gram293_run0 : Option (Grid 12) := box30328_14_gram293_run0Rows.map Grid.ofRows
private theorem box30328_14_gram293_run0_eq : (box30328_14_gram292_left.bind (run row30328Orientation.signs 32 0x63b8b3105310a2b5b1a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a5b0a531726072b052a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a0b05221507130)) = box30328_14_gram293_run0 := by decide +kernel

private def box30328_14_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram293_run0.bind (run row30328Orientation.signs 16 0x63b8b3105310a2b5b1a58675807331726072b05287b0a1b0b2a072a032707130))).map Grid.toRows)
private def box30328_14_gram293_run32 : Option (Grid 12) := box30328_14_gram293_run32Rows.map Grid.ofRows
private theorem box30328_14_gram293_run32_eq : (box30328_14_gram293_run0.bind (run row30328Orientation.signs 16 0x63b8b3105310a2b5b1a58675807331726072b05287b0a1b0b2a072a032707130)) = box30328_14_gram293_run32 := by decide +kernel

private theorem box30328_14_gram293_run : box30328_14_gram292_left.bind (run row30328Orientation.signs 48 0x63b8b3105310a2b5b1a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a5b0a531726072b052a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a0b05221507130) = box30328_14_gram293_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x63b8b3105310a2b5b1a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a5b0a531726072b052a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a0b05221507130 box30328_14_gram293_run0_eq (box30328_14_gram293_run32_eq)

private def box30328_14_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram293_run32 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram293_left : Option (Grid 12) := box30328_14_gram293_leftRows.map Grid.ofRows
private theorem box30328_14_gram293_left_eq : splitChild? row30328Orientation.signs box30328_14_gram293_run32 0 0 0 7 (102264373771161) false = box30328_14_gram293_left := by decide +kernel

private def box30328_14_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram293_run32 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram293_right : Option (Grid 12) := box30328_14_gram293_rightRows.map Grid.ofRows
private theorem box30328_14_gram293_right_eq : splitChild? row30328Orientation.signs box30328_14_gram293_run32 0 0 0 7 (102264373771161) true = box30328_14_gram293_right := by decide +kernel

private def box30328_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram293_left.bind (run row30328Orientation.signs 32 0x835282b686538253653282a05310321063b8a8b782b6a2b587658673a853637031706520b310531063b8b37686733172a0726072b052b27187b072a06370327071307210))).map Grid.toRows)
private def box30328_14_gram294_run0 : Option (Grid 12) := box30328_14_gram294_run0Rows.map Grid.ofRows
private theorem box30328_14_gram294_run0_eq : (box30328_14_gram293_left.bind (run row30328Orientation.signs 32 0x835282b686538253653282a05310321063b8a8b782b6a2b587658673a853637031706520b310531063b8b37686733172a0726072b052b27187b072a06370327071307210)) = box30328_14_gram294_run0 := by decide +kernel

private def box30328_14_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram294_run0.bind (run row30328Orientation.signs 2 0x835282b6))).map Grid.toRows)
private def box30328_14_gram294_run32 : Option (Grid 12) := box30328_14_gram294_run32Rows.map Grid.ofRows
private theorem box30328_14_gram294_run32_eq : (box30328_14_gram294_run0.bind (run row30328Orientation.signs 2 0x835282b6)) = box30328_14_gram294_run32 := by decide +kernel

private theorem box30328_14_gram294_run : box30328_14_gram293_left.bind (run row30328Orientation.signs 34 0x835282b686538253653282a05310321063b8a8b782b6a2b587658673a853637031706520b310531063b8b37686733172a0726072b052b27187b072a06370327071307210) = box30328_14_gram294_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x835282b686538253653282a05310321063b8a8b782b6a2b587658673a853637031706520b310531063b8b37686733172a0726072b052b27187b072a06370327071307210 box30328_14_gram294_run0_eq (box30328_14_gram294_run32_eq)

def box30328_14_gram294 : Tree 12 := .close 34 0x835282b686538253653282a05310321063b8a8b782b6a2b587658673a853637031706520b310531063b8b37686733172a0726072b052b27187b072a06370327071307210
private theorem box30328_14_gram294_checked : box30328_14_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram293_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram294_run (by decide +kernel)

private def box30328_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram293_right.bind (run row30328Orientation.signs 32 0x7685867587658763653232a063708730531063b8a2b5a0b58673a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130))).map Grid.toRows)
private def box30328_14_gram295_run0 : Option (Grid 12) := box30328_14_gram295_run0Rows.map Grid.ofRows
private theorem box30328_14_gram295_run0_eq : (box30328_14_gram293_right.bind (run row30328Orientation.signs 32 0x7685867587658763653232a063708730531063b8a2b5a0b58673a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130)) = box30328_14_gram295_run0 := by decide +kernel

private def box30328_14_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram295_run0.bind (run row30328Orientation.signs 11 0x7685867587658763653232a063708730531063b8a2b5))).map Grid.toRows)
private def box30328_14_gram295_run32 : Option (Grid 12) := box30328_14_gram295_run32Rows.map Grid.ofRows
private theorem box30328_14_gram295_run32_eq : (box30328_14_gram295_run0.bind (run row30328Orientation.signs 11 0x7685867587658763653232a063708730531063b8a2b5)) = box30328_14_gram295_run32 := by decide +kernel

private theorem box30328_14_gram295_run : box30328_14_gram293_right.bind (run row30328Orientation.signs 43 0x7685867587658763653232a063708730531063b8a2b5a0b58673a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130) = box30328_14_gram295_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x7685867587658763653232a063708730531063b8a2b5a0b58673a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130 box30328_14_gram295_run0_eq (box30328_14_gram295_run32_eq)

def box30328_14_gram295 : Tree 12 := .close 43 0x7685867587658763653232a063708730531063b8a2b5a0b58673a3726072b052805287b0b2a082a072a032a0a3703170b31063b8a8b782b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130
private theorem box30328_14_gram295_checked : box30328_14_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram293_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram295_run (by decide +kernel)

def box30328_14_gram293 : Tree 12 := .split 48 0x63b8b3105310a2b5b1a58675807331726072b05287b0a1b0b2a072a0327071306520a2b5a0b5b1a5b0a531726072b052a1b0b2a072a032707130a2b5a0b5b1a571a53172b052a1b0b2a0a2b5a0b5b1a571a5b0a5b052a1b0b2a0b05221507130 0 7 (102264373771161) box30328_14_gram294 box30328_14_gram295
private theorem box30328_14_gram293_checked : box30328_14_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram292_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram293_run box30328_14_gram293_left_eq box30328_14_gram293_right_eq box30328_14_gram294_checked box30328_14_gram295_checked

private def box30328_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram292_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a0a3706370531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a071303120531063b8b376a2b5a0b571a5b0a586753172a152b052b2a063703270215071306520))).map Grid.toRows)
private def box30328_14_gram296_run0 : Option (Grid 12) := box30328_14_gram296_run0Rows.map Grid.ofRows
private theorem box30328_14_gram296_run0_eq : (box30328_14_gram292_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a0a3706370531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a071303120531063b8b376a2b5a0b571a5b0a586753172a152b052b2a063703270215071306520)) = box30328_14_gram296_run0 := by decide +kernel

private def box30328_14_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram296_run0.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a0a3706370531063b8a8b782b6))).map Grid.toRows)
private def box30328_14_gram296_run32 : Option (Grid 12) := box30328_14_gram296_run32Rows.map Grid.ofRows
private theorem box30328_14_gram296_run32_eq : (box30328_14_gram296_run0.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a0a3706370531063b8a8b782b6)) = box30328_14_gram296_run32 := by decide +kernel

private def box30328_14_gram296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram296_run32.bind (run row30328Orientation.signs 6 0x52808250852082b680738052))).map Grid.toRows)
private def box30328_14_gram296_run64 : Option (Grid 12) := box30328_14_gram296_run64Rows.map Grid.ofRows
private theorem box30328_14_gram296_run64_eq : (box30328_14_gram296_run32.bind (run row30328Orientation.signs 6 0x52808250852082b680738052)) = box30328_14_gram296_run64 := by decide +kernel

private theorem box30328_14_gram296_run : box30328_14_gram292_right.bind (run row30328Orientation.signs 70 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a0a3706370531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a071303120531063b8b376a2b5a0b571a5b0a586753172a152b052b2a063703270215071306520) = box30328_14_gram296_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a0a3706370531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a071303120531063b8b376a2b5a0b571a5b0a586753172a152b052b2a063703270215071306520 box30328_14_gram296_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a0a3706370531063b8a8b782b6 box30328_14_gram296_run32_eq (box30328_14_gram296_run64_eq))

def box30328_14_gram296 : Tree 12 := .close 70 0x52808250852082b68073805287b082a08670873082b6b0a5867380736072805287b082a072a0873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a0a3706370531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a071303120531063b8b376a2b5a0b571a5b0a586753172a152b052b2a063703270215071306520
private theorem box30328_14_gram296_checked : box30328_14_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram292_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram296_run (by decide +kernel)

def box30328_14_gram292 : Tree 12 := .split 44 0x63b8b3768675607272a0637065203120a2b572b5a0b56072b052b2a072a0a2b572b5a0b571a5b0a5b052a1b0b2a0b3a7a2b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b0a7a0b5b0a5ba75b075 0 5 (194970399255025) box30328_14_gram293 box30328_14_gram296
private theorem box30328_14_gram292_checked : box30328_14_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram290_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram292_run box30328_14_gram292_left_eq box30328_14_gram292_right_eq box30328_14_gram293_checked box30328_14_gram296_checked

def box30328_14_gram290 : Tree 12 := .split 4 0xa0b5b0a5a0737230 5 7 (-141073294250229) box30328_14_gram291 box30328_14_gram292
theorem box30328_14_gram290_checked : box30328_14_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram276_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram290_run box30328_14_gram290_left_eq box30328_14_gram290_right_eq box30328_14_gram291_checked box30328_14_gram292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
