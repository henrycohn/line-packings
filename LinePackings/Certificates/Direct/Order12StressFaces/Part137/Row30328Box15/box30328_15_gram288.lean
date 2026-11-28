module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram274_right.bind (run row30328Orientation.signs 3 0xa0b5a0737230))).map Grid.toRows)
private def box30328_15_gram288_run0 : Option (Grid 12) := box30328_15_gram288_run0Rows.map Grid.ofRows
private theorem box30328_15_gram288_run0_eq : (box30328_15_gram274_right.bind (run row30328Orientation.signs 3 0xa0b5a0737230)) = box30328_15_gram288_run0 := by decide +kernel

private theorem box30328_15_gram288_run : box30328_15_gram274_right.bind (run row30328Orientation.signs 3 0xa0b5a0737230) = box30328_15_gram288_run0 :=
  box30328_15_gram288_run0_eq

private def box30328_15_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram288_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram288_left : Option (Grid 12) := box30328_15_gram288_leftRows.map Grid.ofRows
private theorem box30328_15_gram288_left_eq : splitChild? row30328Orientation.signs box30328_15_gram288_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram288_left := by decide +kernel

private def box30328_15_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram288_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram288_right : Option (Grid 12) := box30328_15_gram288_rightRows.map Grid.ofRows
private theorem box30328_15_gram288_right_eq : splitChild? row30328Orientation.signs box30328_15_gram288_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram288_right := by decide +kernel

private def box30328_15_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram288_left.bind (run row30328Orientation.signs 32 0x6520658760736052873063b86587b3878073805287b082a086708750873082b68073805287b082a08670873082b686738073805287b0873063b882b6a2b58673805287b0b2a063b882b6805286706370652082b6a2b5a8538253b3a2a3726072b2a086703270a2b572b580736372607287b0b2a082a08230a8b772b5a0b5b3a5b0a5ba75b0758073a8538753b2715370327072507150))).map Grid.toRows)
private def box30328_15_gram289_run0 : Option (Grid 12) := box30328_15_gram289_run0Rows.map Grid.ofRows
private theorem box30328_15_gram289_run0_eq : (box30328_15_gram288_left.bind (run row30328Orientation.signs 32 0x6520658760736052873063b86587b3878073805287b082a086708750873082b68073805287b082a08670873082b686738073805287b0873063b882b6a2b58673805287b0b2a063b882b6805286706370652082b6a2b5a8538253b3a2a3726072b2a086703270a2b572b580736372607287b0b2a082a08230a8b772b5a0b5b3a5b0a5ba75b0758073a8538753b2715370327072507150)) = box30328_15_gram289_run0 := by decide +kernel

private def box30328_15_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram289_run0.bind (run row30328Orientation.signs 32 0x6520658760736052873063b86587b3878073805287b082a086708750873082b68073805287b082a08670873082b686738073805287b0873063b882b6a2b58673805287b0b2a063b882b6805286706370652082b6a2b5))).map Grid.toRows)
private def box30328_15_gram289_run32 : Option (Grid 12) := box30328_15_gram289_run32Rows.map Grid.ofRows
private theorem box30328_15_gram289_run32_eq : (box30328_15_gram289_run0.bind (run row30328Orientation.signs 32 0x6520658760736052873063b86587b3878073805287b082a086708750873082b68073805287b082a08670873082b686738073805287b0873063b882b6a2b58673805287b0b2a063b882b6805286706370652082b6a2b5)) = box30328_15_gram289_run32 := by decide +kernel

private def box30328_15_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram289_run32.bind (run row30328Orientation.signs 11 0x6520658760736052873063b86587b3878073805287b0))).map Grid.toRows)
private def box30328_15_gram289_run64 : Option (Grid 12) := box30328_15_gram289_run64Rows.map Grid.ofRows
private theorem box30328_15_gram289_run64_eq : (box30328_15_gram289_run32.bind (run row30328Orientation.signs 11 0x6520658760736052873063b86587b3878073805287b0)) = box30328_15_gram289_run64 := by decide +kernel

private theorem box30328_15_gram289_run : box30328_15_gram288_left.bind (run row30328Orientation.signs 75 0x6520658760736052873063b86587b3878073805287b082a086708750873082b68073805287b082a08670873082b686738073805287b0873063b882b6a2b58673805287b0b2a063b882b6805286706370652082b6a2b5a8538253b3a2a3726072b2a086703270a2b572b580736372607287b0b2a082a08230a8b772b5a0b5b3a5b0a5ba75b0758073a8538753b2715370327072507150) = box30328_15_gram289_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x6520658760736052873063b86587b3878073805287b082a086708750873082b68073805287b082a08670873082b686738073805287b0873063b882b6a2b58673805287b0b2a063b882b6805286706370652082b6a2b5a8538253b3a2a3726072b2a086703270a2b572b580736372607287b0b2a082a08230a8b772b5a0b5b3a5b0a5ba75b0758073a8538753b2715370327072507150 box30328_15_gram289_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x6520658760736052873063b86587b3878073805287b082a086708750873082b68073805287b082a08670873082b686738073805287b0873063b882b6a2b58673805287b0b2a063b882b6805286706370652082b6a2b5 box30328_15_gram289_run32_eq (box30328_15_gram289_run64_eq))

def box30328_15_gram289 : Tree 12 := .close 75 0x6520658760736052873063b86587b3878073805287b082a086708750873082b68073805287b082a08670873082b686738073805287b0873063b882b6a2b58673805287b0b2a063b882b6805286706370652082b6a2b5a8538253b3a2a3726072b2a086703270a2b572b580736372607287b0b2a082a08230a8b772b5a0b5b3a5b0a5ba75b0758073a8538753b2715370327072507150
private theorem box30328_15_gram289_checked : box30328_15_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram288_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram289_run (by decide +kernel)

private def box30328_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram288_right.bind (run row30328Orientation.signs 32 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b2a072a063706520a2b572b56072b052b2a0a2b572b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_15_gram290_run0 : Option (Grid 12) := box30328_15_gram290_run0Rows.map Grid.ofRows
private theorem box30328_15_gram290_run0_eq : (box30328_15_gram288_right.bind (run row30328Orientation.signs 32 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b2a072a063706520a2b572b56072b052b2a0a2b572b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075)) = box30328_15_gram290_run0 := by decide +kernel

private def box30328_15_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram290_run0.bind (run row30328Orientation.signs 12 0x63b8b3768675607272a06370652063b8b376a2b5a0b58675))).map Grid.toRows)
private def box30328_15_gram290_run32 : Option (Grid 12) := box30328_15_gram290_run32Rows.map Grid.ofRows
private theorem box30328_15_gram290_run32_eq : (box30328_15_gram290_run0.bind (run row30328Orientation.signs 12 0x63b8b3768675607272a06370652063b8b376a2b5a0b58675)) = box30328_15_gram290_run32 := by decide +kernel

private theorem box30328_15_gram290_run : box30328_15_gram288_right.bind (run row30328Orientation.signs 44 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b2a072a063706520a2b572b56072b052b2a0a2b572b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075) = box30328_15_gram290_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b2a072a063706520a2b572b56072b052b2a0a2b572b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075 box30328_15_gram290_run0_eq (box30328_15_gram290_run32_eq)

private def box30328_15_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram290_run32 0 0 0 5 (195177445712672) false).map Grid.toRows)
private def box30328_15_gram290_left : Option (Grid 12) := box30328_15_gram290_leftRows.map Grid.ofRows
private theorem box30328_15_gram290_left_eq : splitChild? row30328Orientation.signs box30328_15_gram290_run32 0 0 0 5 (195177445712672) false = box30328_15_gram290_left := by decide +kernel

private def box30328_15_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram290_run32 0 0 0 5 (195177445712672) true).map Grid.toRows)
private def box30328_15_gram290_right : Option (Grid 12) := box30328_15_gram290_rightRows.map Grid.ofRows
private theorem box30328_15_gram290_right_eq : splitChild? row30328Orientation.signs box30328_15_gram290_run32 0 0 0 5 (195177445712672) true = box30328_15_gram290_right := by decide +kernel

private def box30328_15_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram290_left.bind (run row30328Orientation.signs 32 0x531063b8b2a0b310a2b531726072b052a1b0b2a072a032707130a8b7a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a0a0b5b1a571a5b0a58675a152b05232702150713065203120))).map Grid.toRows)
private def box30328_15_gram291_run0 : Option (Grid 12) := box30328_15_gram291_run0Rows.map Grid.ofRows
private theorem box30328_15_gram291_run0_eq : (box30328_15_gram290_left.bind (run row30328Orientation.signs 32 0x531063b8b2a0b310a2b531726072b052a1b0b2a072a032707130a8b7a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a0a0b5b1a571a5b0a58675a152b05232702150713065203120)) = box30328_15_gram291_run0 := by decide +kernel

private def box30328_15_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram291_run0.bind (run row30328Orientation.signs 6 0x531063b8b2a0b310a2b53172))).map Grid.toRows)
private def box30328_15_gram291_run32 : Option (Grid 12) := box30328_15_gram291_run32Rows.map Grid.ofRows
private theorem box30328_15_gram291_run32_eq : (box30328_15_gram291_run0.bind (run row30328Orientation.signs 6 0x531063b8b2a0b310a2b53172)) = box30328_15_gram291_run32 := by decide +kernel

private theorem box30328_15_gram291_run : box30328_15_gram290_left.bind (run row30328Orientation.signs 38 0x531063b8b2a0b310a2b531726072b052a1b0b2a072a032707130a8b7a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a0a0b5b1a571a5b0a58675a152b05232702150713065203120) = box30328_15_gram291_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x531063b8b2a0b310a2b531726072b052a1b0b2a072a032707130a8b7a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a0a0b5b1a571a5b0a58675a152b05232702150713065203120 box30328_15_gram291_run0_eq (box30328_15_gram291_run32_eq)

private def box30328_15_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram291_run32 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram291_left : Option (Grid 12) := box30328_15_gram291_leftRows.map Grid.ofRows
private theorem box30328_15_gram291_left_eq : splitChild? row30328Orientation.signs box30328_15_gram291_run32 0 0 0 7 (102650048262244) false = box30328_15_gram291_left := by decide +kernel

private def box30328_15_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram291_run32 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram291_right : Option (Grid 12) := box30328_15_gram291_rightRows.map Grid.ofRows
private theorem box30328_15_gram291_right_eq : splitChild? row30328Orientation.signs box30328_15_gram291_run32 0 0 0 7 (102650048262244) true = box30328_15_gram291_right := by decide +kernel

private def box30328_15_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram291_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b6b3a586538253a372653282a0b3105310321063b8a8b782b6a2b5b1a5a17587658673a853b052b27187b072a06370317071306520b3105310b1a5b0a5a1723172a0726072b052b27172a0327071307210))).map Grid.toRows)
private def box30328_15_gram292_run0 : Option (Grid 12) := box30328_15_gram292_run0Rows.map Grid.ofRows
private theorem box30328_15_gram292_run0_eq : (box30328_15_gram291_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b6b3a586538253a372653282a0b3105310321063b8a8b782b6a2b5b1a5a17587658673a853b052b27187b072a06370317071306520b3105310b1a5b0a5a1723172a0726072b052b27172a0327071307210)) = box30328_15_gram292_run0 := by decide +kernel

private def box30328_15_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram292_run0.bind (run row30328Orientation.signs 13 0x76535382653263b882b6b3a586538253a372653282a0b3105310))).map Grid.toRows)
private def box30328_15_gram292_run32 : Option (Grid 12) := box30328_15_gram292_run32Rows.map Grid.ofRows
private theorem box30328_15_gram292_run32_eq : (box30328_15_gram292_run0.bind (run row30328Orientation.signs 13 0x76535382653263b882b6b3a586538253a372653282a0b3105310)) = box30328_15_gram292_run32 := by decide +kernel

private theorem box30328_15_gram292_run : box30328_15_gram291_left.bind (run row30328Orientation.signs 45 0x76535382653263b882b6b3a586538253a372653282a0b3105310321063b8a8b782b6a2b5b1a5a17587658673a853b052b27187b072a06370317071306520b3105310b1a5b0a5a1723172a0726072b052b27172a0327071307210) = box30328_15_gram292_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x76535382653263b882b6b3a586538253a372653282a0b3105310321063b8a8b782b6a2b5b1a5a17587658673a853b052b27187b072a06370317071306520b3105310b1a5b0a5a1723172a0726072b052b27172a0327071307210 box30328_15_gram292_run0_eq (box30328_15_gram292_run32_eq)

def box30328_15_gram292 : Tree 12 := .close 45 0x76535382653263b882b6b3a586538253a372653282a0b3105310321063b8a8b782b6a2b5b1a5a17587658673a853b052b27187b072a06370317071306520b3105310b1a5b0a5a1723172a0726072b052b27172a0327071307210
private theorem box30328_15_gram292_checked : box30328_15_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram291_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram292_run (by decide +kernel)

private def box30328_15_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram291_right.bind (run row30328Orientation.signs 32 0x80767685867587658073607360728732653287b072a032a08730531063b882b6a2b5a0b58673a372b052805287b0b2a082a072a032a0a3703170b31063b882b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130))).map Grid.toRows)
private def box30328_15_gram293_run0 : Option (Grid 12) := box30328_15_gram293_run0Rows.map Grid.ofRows
private theorem box30328_15_gram293_run0_eq : (box30328_15_gram291_right.bind (run row30328Orientation.signs 32 0x80767685867587658073607360728732653287b072a032a08730531063b882b6a2b5a0b58673a372b052805287b0b2a082a072a032a0a3703170b31063b882b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130)) = box30328_15_gram293_run0 := by decide +kernel

private def box30328_15_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram293_run0.bind (run row30328Orientation.signs 15 0x80767685867587658073607360728732653287b072a032a08730531063b8))).map Grid.toRows)
private def box30328_15_gram293_run32 : Option (Grid 12) := box30328_15_gram293_run32Rows.map Grid.ofRows
private theorem box30328_15_gram293_run32_eq : (box30328_15_gram293_run0.bind (run row30328Orientation.signs 15 0x80767685867587658073607360728732653287b072a032a08730531063b8)) = box30328_15_gram293_run32 := by decide +kernel

private theorem box30328_15_gram293_run : box30328_15_gram291_right.bind (run row30328Orientation.signs 47 0x80767685867587658073607360728732653287b072a032a08730531063b882b6a2b5a0b58673a372b052805287b0b2a082a072a032a0a3703170b31063b882b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130) = box30328_15_gram293_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x80767685867587658073607360728732653287b072a032a08730531063b882b6a2b5a0b58673a372b052805287b0b2a082a072a032a0a3703170b31063b882b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130 box30328_15_gram293_run0_eq (box30328_15_gram293_run32_eq)

def box30328_15_gram293 : Tree 12 := .close 47 0x80767685867587658073607360728732653287b072a032a08730531063b882b6a2b5a0b58673a372b052805287b0b2a082a072a032a0a3703170b31063b882b6b376a0b5b1a5b0a5a1758673a0738073a853317287b06370537032707130
private theorem box30328_15_gram293_checked : box30328_15_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram291_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram293_run (by decide +kernel)

def box30328_15_gram291 : Tree 12 := .split 38 0x531063b8b2a0b310a2b531726072b052a1b0b2a072a032707130a8b7a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a0a0b5b1a571a5b0a58675a152b05232702150713065203120 0 7 (102650048262244) box30328_15_gram292 box30328_15_gram293
private theorem box30328_15_gram291_checked : box30328_15_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram290_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram291_run box30328_15_gram291_left_eq box30328_15_gram291_right_eq box30328_15_gram292_checked box30328_15_gram293_checked

private def box30328_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram290_right.bind (run row30328Orientation.signs 32 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a85331726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a0a3707130312063b8b376a0b571a5b0a58675a152b052b2a063705370327021506520))).map Grid.toRows)
private def box30328_15_gram294_run0 : Option (Grid 12) := box30328_15_gram294_run0Rows.map Grid.ofRows
private theorem box30328_15_gram294_run0_eq : (box30328_15_gram290_right.bind (run row30328Orientation.signs 32 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a85331726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a0a3707130312063b8b376a0b571a5b0a58675a152b052b2a063705370327021506520)) = box30328_15_gram294_run0 := by decide +kernel

private def box30328_15_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram294_run0.bind (run row30328Orientation.signs 32 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a85331726072b052805287b0b2a082a072a0637032707130531063b8))).map Grid.toRows)
private def box30328_15_gram294_run32 : Option (Grid 12) := box30328_15_gram294_run32Rows.map Grid.ofRows
private theorem box30328_15_gram294_run32_eq : (box30328_15_gram294_run0.bind (run row30328Orientation.signs 32 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a85331726072b052805287b0b2a082a072a0637032707130531063b8)) = box30328_15_gram294_run32 := by decide +kernel

private def box30328_15_gram294_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram294_run32.bind (run row30328Orientation.signs 19 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853))).map Grid.toRows)
private def box30328_15_gram294_run64 : Option (Grid 12) := box30328_15_gram294_run64Rows.map Grid.ofRows
private theorem box30328_15_gram294_run64_eq : (box30328_15_gram294_run32.bind (run row30328Orientation.signs 19 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853)) = box30328_15_gram294_run64 := by decide +kernel

private theorem box30328_15_gram294_run : box30328_15_gram290_right.bind (run row30328Orientation.signs 83 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a85331726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a0a3707130312063b8b376a0b571a5b0a58675a152b052b2a063705370327021506520) = box30328_15_gram294_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a85331726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a0a3707130312063b8b376a0b571a5b0a58675a152b052b2a063705370327021506520 box30328_15_gram294_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a85331726072b052805287b0b2a082a072a0637032707130531063b8 box30328_15_gram294_run32_eq (box30328_15_gram294_run64_eq))

def box30328_15_gram294 : Tree 12 := .close 83 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a85331726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b5a0b5b0a586738073a85331726072b05287b0b2a072a0a3707130312063b8b376a0b571a5b0a58675a152b052b2a063705370327021506520
private theorem box30328_15_gram294_checked : box30328_15_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram290_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram294_run (by decide +kernel)

def box30328_15_gram290 : Tree 12 := .split 44 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b2a072a063706520a2b572b56072b052b2a0a2b572b5a0b5b0a56372b052b2a03270a2b572b5a0b5b0a5b052b2a072a065b7b3a7b0a7a0b5b0a5ba75b075 0 5 (195177445712672) box30328_15_gram291 box30328_15_gram294
private theorem box30328_15_gram290_checked : box30328_15_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram288_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram290_run box30328_15_gram290_left_eq box30328_15_gram290_right_eq box30328_15_gram291_checked box30328_15_gram294_checked

def box30328_15_gram288 : Tree 12 := .split 3 0xa0b5a0737230 5 7 (-141590663774112) box30328_15_gram289 box30328_15_gram290
theorem box30328_15_gram288_checked : box30328_15_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram274_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram288_run box30328_15_gram288_left_eq box30328_15_gram288_right_eq box30328_15_gram289_checked box30328_15_gram290_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
