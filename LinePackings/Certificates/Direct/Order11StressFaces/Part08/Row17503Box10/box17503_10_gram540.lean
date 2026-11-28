module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram539_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_10_gram540_run0 : Option (Grid 11) := box17503_10_gram540_run0Rows.map Grid.ofRows
private theorem box17503_10_gram540_run0_eq : (box17503_10_gram539_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5)) = box17503_10_gram540_run0 := by decide +kernel

private theorem box17503_10_gram540_run : box17503_10_gram539_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5) = box17503_10_gram540_run0 :=
  box17503_10_gram540_run0_eq

private def box17503_10_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram540_run0 0 0 1 8 (53122524400617) false).map Grid.toRows)
private def box17503_10_gram540_left : Option (Grid 11) := box17503_10_gram540_leftRows.map Grid.ofRows
private theorem box17503_10_gram540_left_eq : splitChild? row17503Orientation.signs box17503_10_gram540_run0 0 0 1 8 (53122524400617) false = box17503_10_gram540_left := by decide +kernel

private def box17503_10_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram540_run0 0 0 1 8 (53122524400617) true).map Grid.toRows)
private def box17503_10_gram540_right : Option (Grid 11) := box17503_10_gram540_rightRows.map Grid.ofRows
private theorem box17503_10_gram540_right_eq : splitChild? row17503Orientation.signs box17503_10_gram540_run0 0 0 1 8 (53122524400617) true = box17503_10_gram540_right := by decide +kernel

private def box17503_10_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram540_left.bind (run row17503Orientation.signs 3 0x867187312180))).map Grid.toRows)
private def box17503_10_gram541_run0 : Option (Grid 11) := box17503_10_gram541_run0Rows.map Grid.ofRows
private theorem box17503_10_gram541_run0_eq : (box17503_10_gram540_left.bind (run row17503Orientation.signs 3 0x867187312180)) = box17503_10_gram541_run0 := by decide +kernel

private theorem box17503_10_gram541_run : box17503_10_gram540_left.bind (run row17503Orientation.signs 3 0x867187312180) = box17503_10_gram541_run0 :=
  box17503_10_gram541_run0_eq

private def box17503_10_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram541_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram541_left : Option (Grid 11) := box17503_10_gram541_leftRows.map Grid.ofRows
private theorem box17503_10_gram541_left_eq : splitChild? row17503Orientation.signs box17503_10_gram541_run0 0 0 1 10 (123794306852360) false = box17503_10_gram541_left := by decide +kernel

private def box17503_10_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram541_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram541_right : Option (Grid 11) := box17503_10_gram541_rightRows.map Grid.ofRows
private theorem box17503_10_gram541_right_eq : splitChild? row17503Orientation.signs box17503_10_gram541_run0 0 0 1 10 (123794306852360) true = box17503_10_gram541_right := by decide +kernel

private def box17503_10_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram541_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_10_gram542_run0 : Option (Grid 11) := box17503_10_gram542_run0Rows.map Grid.ofRows
private theorem box17503_10_gram542_run0_eq : (box17503_10_gram541_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_10_gram542_run0 := by decide +kernel

private theorem box17503_10_gram542_run : box17503_10_gram541_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_10_gram542_run0 :=
  box17503_10_gram542_run0_eq

private def box17503_10_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram542_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram542_left : Option (Grid 11) := box17503_10_gram542_leftRows.map Grid.ofRows
private theorem box17503_10_gram542_left_eq : splitChild? row17503Orientation.signs box17503_10_gram542_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram542_left := by decide +kernel

private def box17503_10_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram542_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram542_right : Option (Grid 11) := box17503_10_gram542_rightRows.map Grid.ofRows
private theorem box17503_10_gram542_right_eq : splitChild? row17503Orientation.signs box17503_10_gram542_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram542_right := by decide +kernel

private def box17503_10_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram542_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28582a16420a28592a460848254408184a042a0a9804280218082a5a2858254a0814081a04184a042804281408184a04210))).map Grid.toRows)
private def box17503_10_gram543_run0 : Option (Grid 11) := box17503_10_gram543_run0Rows.map Grid.ofRows
private theorem box17503_10_gram543_run0_eq : (box17503_10_gram542_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28582a16420a28592a460848254408184a042a0a9804280218082a5a2858254a0814081a04184a042804281408184a04210)) = box17503_10_gram543_run0 := by decide +kernel

private def box17503_10_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram543_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28582a16420a28592a460848254408184a042a0a9804280218082a5a2858254a081))).map Grid.toRows)
private def box17503_10_gram543_run8 : Option (Grid 11) := box17503_10_gram543_run8Rows.map Grid.ofRows
private theorem box17503_10_gram543_run8_eq : (box17503_10_gram543_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28582a16420a28592a460848254408184a042a0a9804280218082a5a2858254a081)) = box17503_10_gram543_run8 := by decide +kernel

private def box17503_10_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram543_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28582a16420a28592a460848254408184a0))).map Grid.toRows)
private def box17503_10_gram543_run16 : Option (Grid 11) := box17503_10_gram543_run16Rows.map Grid.ofRows
private theorem box17503_10_gram543_run16_eq : (box17503_10_gram543_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28582a16420a28592a460848254408184a0)) = box17503_10_gram543_run16 := by decide +kernel

private def box17503_10_gram543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram543_run16.bind (run row17503Orientation.signs 4 0x8420429682a5a285))).map Grid.toRows)
private def box17503_10_gram543_run24 : Option (Grid 11) := box17503_10_gram543_run24Rows.map Grid.ofRows
private theorem box17503_10_gram543_run24_eq : (box17503_10_gram543_run16.bind (run row17503Orientation.signs 4 0x8420429682a5a285)) = box17503_10_gram543_run24 := by decide +kernel

private theorem box17503_10_gram543_run : box17503_10_gram542_left.bind (run row17503Orientation.signs 28 0x8420429682a5a28582a16420a28592a460848254408184a042a0a9804280218082a5a2858254a0814081a04184a042804281408184a04210) = box17503_10_gram543_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8420429682a5a28582a16420a28592a460848254408184a042a0a9804280218082a5a2858254a0814081a04184a042804281408184a04210 box17503_10_gram543_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8420429682a5a28582a16420a28592a460848254408184a042a0a9804280218082a5a2858254a081 box17503_10_gram543_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8420429682a5a28582a16420a28592a460848254408184a0 box17503_10_gram543_run16_eq (box17503_10_gram543_run24_eq)))

def box17503_10_gram543 : Tree 11 := .close 28 0x8420429682a5a28582a16420a28592a460848254408184a042a0a9804280218082a5a2858254a0814081a04184a042804281408184a04210
private theorem box17503_10_gram543_checked : box17503_10_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram542_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram543_run (by decide +kernel)

private def box17503_10_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram542_right.bind (run row17503Orientation.signs 8 0xa210a28521a3a073a382703272a1a3212180321021a882a5a28582a1))).map Grid.toRows)
private def box17503_10_gram544_run0 : Option (Grid 11) := box17503_10_gram544_run0Rows.map Grid.ofRows
private theorem box17503_10_gram544_run0_eq : (box17503_10_gram542_right.bind (run row17503Orientation.signs 8 0xa210a28521a3a073a382703272a1a3212180321021a882a5a28582a1)) = box17503_10_gram544_run0 := by decide +kernel

private def box17503_10_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram544_run0.bind (run row17503Orientation.signs 6 0xa210a28521a3a073a3827032))).map Grid.toRows)
private def box17503_10_gram544_run8 : Option (Grid 11) := box17503_10_gram544_run8Rows.map Grid.ofRows
private theorem box17503_10_gram544_run8_eq : (box17503_10_gram544_run0.bind (run row17503Orientation.signs 6 0xa210a28521a3a073a3827032)) = box17503_10_gram544_run8 := by decide +kernel

private theorem box17503_10_gram544_run : box17503_10_gram542_right.bind (run row17503Orientation.signs 14 0xa210a28521a3a073a382703272a1a3212180321021a882a5a28582a1) = box17503_10_gram544_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa210a28521a3a073a382703272a1a3212180321021a882a5a28582a1 box17503_10_gram544_run0_eq (box17503_10_gram544_run8_eq)

def box17503_10_gram544 : Tree 11 := .close 14 0xa210a28521a3a073a382703272a1a3212180321021a882a5a28582a1
private theorem box17503_10_gram544_checked : box17503_10_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram542_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram544_run (by decide +kernel)

def box17503_10_gram542 : Tree 11 := .split 3 0xa041408184a1 8 10 (-173895602054987) box17503_10_gram543 box17503_10_gram544
private theorem box17503_10_gram542_checked : box17503_10_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram541_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram542_run box17503_10_gram542_left_eq box17503_10_gram542_right_eq box17503_10_gram543_checked box17503_10_gram544_checked

private def box17503_10_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram541_right.bind (run row17503Orientation.signs 7 0xa04190414310408191a461a484a1))).map Grid.toRows)
private def box17503_10_gram545_run0 : Option (Grid 11) := box17503_10_gram545_run0Rows.map Grid.ofRows
private theorem box17503_10_gram545_run0_eq : (box17503_10_gram541_right.bind (run row17503Orientation.signs 7 0xa04190414310408191a461a484a1)) = box17503_10_gram545_run0 := by decide +kernel

private theorem box17503_10_gram545_run : box17503_10_gram541_right.bind (run row17503Orientation.signs 7 0xa04190414310408191a461a484a1) = box17503_10_gram545_run0 :=
  box17503_10_gram545_run0_eq

private def box17503_10_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram545_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram545_left : Option (Grid 11) := box17503_10_gram545_leftRows.map Grid.ofRows
private theorem box17503_10_gram545_left_eq : splitChild? row17503Orientation.signs box17503_10_gram545_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram545_left := by decide +kernel

private def box17503_10_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram545_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram545_right : Option (Grid 11) := box17503_10_gram545_rightRows.map Grid.ofRows
private theorem box17503_10_gram545_right_eq : splitChild? row17503Orientation.signs box17503_10_gram545_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram545_right := by decide +kernel

private def box17503_10_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram545_left.bind (run row17503Orientation.signs 8 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980a28582544081a041904184a042804281408184a0421091a4a084408184a0a980))).map Grid.toRows)
private def box17503_10_gram546_run0 : Option (Grid 11) := box17503_10_gram546_run0Rows.map Grid.ofRows
private theorem box17503_10_gram546_run0_eq : (box17503_10_gram545_left.bind (run row17503Orientation.signs 8 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980a28582544081a041904184a042804281408184a0421091a4a084408184a0a980)) = box17503_10_gram546_run0 := by decide +kernel

private def box17503_10_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram546_run0.bind (run row17503Orientation.signs 8 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980a28582544081a041904184a042804281))).map Grid.toRows)
private def box17503_10_gram546_run8 : Option (Grid 11) := box17503_10_gram546_run8Rows.map Grid.ofRows
private theorem box17503_10_gram546_run8_eq : (box17503_10_gram546_run0.bind (run row17503Orientation.signs 8 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980a28582544081a041904184a042804281)) = box17503_10_gram546_run8 := by decide +kernel

private def box17503_10_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram546_run8.bind (run row17503Orientation.signs 8 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980))).map Grid.toRows)
private def box17503_10_gram546_run16 : Option (Grid 11) := box17503_10_gram546_run16Rows.map Grid.ofRows
private theorem box17503_10_gram546_run16_eq : (box17503_10_gram546_run8.bind (run row17503Orientation.signs 8 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980)) = box17503_10_gram546_run16 := by decide +kernel

private def box17503_10_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram546_run16.bind (run row17503Orientation.signs 8 0x4296648292a1867142802180824064206120429682a5a28592a461946084))).map Grid.toRows)
private def box17503_10_gram546_run24 : Option (Grid 11) := box17503_10_gram546_run24Rows.map Grid.ofRows
private theorem box17503_10_gram546_run24_eq : (box17503_10_gram546_run16.bind (run row17503Orientation.signs 8 0x4296648292a1867142802180824064206120429682a5a28592a461946084)) = box17503_10_gram546_run24 := by decide +kernel

private def box17503_10_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram546_run24.bind (run row17503Orientation.signs 7 0x4296648292a18671428021808240))).map Grid.toRows)
private def box17503_10_gram546_run32 : Option (Grid 11) := box17503_10_gram546_run32Rows.map Grid.ofRows
private theorem box17503_10_gram546_run32_eq : (box17503_10_gram546_run24.bind (run row17503Orientation.signs 7 0x4296648292a18671428021808240)) = box17503_10_gram546_run32 := by decide +kernel

private theorem box17503_10_gram546_run : box17503_10_gram545_left.bind (run row17503Orientation.signs 39 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980a28582544081a041904184a042804281408184a0421091a4a084408184a0a980) = box17503_10_gram546_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980a28582544081a041904184a042804281408184a0421091a4a084408184a0a980 box17503_10_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980a28582544081a041904184a042804281 box17503_10_gram546_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980 box17503_10_gram546_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x4296648292a1867142802180824064206120429682a5a28592a461946084 box17503_10_gram546_run24_eq (box17503_10_gram546_run32_eq))))

def box17503_10_gram546 : Tree 11 := .close 39 0x4296648292a1867142802180824064206120429682a5a28592a461946084825440818671428064a982a584a0a980a28582544081a041904184a042804281408184a0421091a4a084408184a0a980
private theorem box17503_10_gram546_checked : box17503_10_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram545_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram546_run (by decide +kernel)

private theorem box17503_10_gram547_run : box17503_10_gram545_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram545_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram545_right

private def box17503_10_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram545_right 0 0 1 8 (28818570191337) false).map Grid.toRows)
private def box17503_10_gram547_left : Option (Grid 11) := box17503_10_gram547_leftRows.map Grid.ofRows
private theorem box17503_10_gram547_left_eq : splitChild? row17503Orientation.signs box17503_10_gram545_right 0 0 1 8 (28818570191337) false = box17503_10_gram547_left := by decide +kernel

private def box17503_10_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram545_right 0 0 1 8 (28818570191337) true).map Grid.toRows)
private def box17503_10_gram547_right : Option (Grid 11) := box17503_10_gram547_rightRows.map Grid.ofRows
private theorem box17503_10_gram547_right_eq : splitChild? row17503Orientation.signs box17503_10_gram545_right 0 0 1 8 (28818570191337) true = box17503_10_gram547_right := by decide +kernel

private def box17503_10_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram547_left.bind (run row17503Orientation.signs 8 0x8420429682a542814081927184316480218043104210978140818671804187318431))).map Grid.toRows)
private def box17503_10_gram548_run0 : Option (Grid 11) := box17503_10_gram548_run0Rows.map Grid.ofRows
private theorem box17503_10_gram548_run0_eq : (box17503_10_gram547_left.bind (run row17503Orientation.signs 8 0x8420429682a542814081927184316480218043104210978140818671804187318431)) = box17503_10_gram548_run0 := by decide +kernel

private def box17503_10_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram548_run0.bind (run row17503Orientation.signs 8 0x8420429682a5428140819271843164802180))).map Grid.toRows)
private def box17503_10_gram548_run8 : Option (Grid 11) := box17503_10_gram548_run8Rows.map Grid.ofRows
private theorem box17503_10_gram548_run8_eq : (box17503_10_gram548_run0.bind (run row17503Orientation.signs 8 0x8420429682a5428140819271843164802180)) = box17503_10_gram548_run8 := by decide +kernel

private def box17503_10_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram548_run8.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_10_gram548_run16 : Option (Grid 11) := box17503_10_gram548_run16Rows.map Grid.ofRows
private theorem box17503_10_gram548_run16_eq : (box17503_10_gram548_run8.bind (run row17503Orientation.signs 1 0x8420)) = box17503_10_gram548_run16 := by decide +kernel

private theorem box17503_10_gram548_run : box17503_10_gram547_left.bind (run row17503Orientation.signs 17 0x8420429682a542814081927184316480218043104210978140818671804187318431) = box17503_10_gram548_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8420429682a542814081927184316480218043104210978140818671804187318431 box17503_10_gram548_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8420429682a5428140819271843164802180 box17503_10_gram548_run8_eq (box17503_10_gram548_run16_eq))

def box17503_10_gram548 : Tree 11 := .close 17 0x8420429682a542814081927184316480218043104210978140818671804187318431
private theorem box17503_10_gram548_checked : box17503_10_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram547_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram548_run (by decide +kernel)

private def box17503_10_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram547_right.bind (run row17503Orientation.signs 8 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120a28582544281a08140818671a0418431a9802180612043104210908140818031))).map Grid.toRows)
private def box17503_10_gram549_run0 : Option (Grid 11) := box17503_10_gram549_run0Rows.map Grid.ofRows
private theorem box17503_10_gram549_run0_eq : (box17503_10_gram547_right.bind (run row17503Orientation.signs 8 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120a28582544281a08140818671a0418431a9802180612043104210908140818031)) = box17503_10_gram549_run0 := by decide +kernel

private def box17503_10_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram549_run0.bind (run row17503Orientation.signs 8 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120a28582544281a08140818671a0418431))).map Grid.toRows)
private def box17503_10_gram549_run8 : Option (Grid 11) := box17503_10_gram549_run8Rows.map Grid.ofRows
private theorem box17503_10_gram549_run8_eq : (box17503_10_gram549_run0.bind (run row17503Orientation.signs 8 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120a28582544281a08140818671a0418431)) = box17503_10_gram549_run8 := by decide +kernel

private def box17503_10_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram549_run8.bind (run row17503Orientation.signs 8 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120))).map Grid.toRows)
private def box17503_10_gram549_run16 : Option (Grid 11) := box17503_10_gram549_run16Rows.map Grid.ofRows
private theorem box17503_10_gram549_run16_eq : (box17503_10_gram549_run8.bind (run row17503Orientation.signs 8 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120)) = box17503_10_gram549_run16 := by decide +kernel

private def box17503_10_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram549_run16.bind (run row17503Orientation.signs 7 0x862121808240429682a5a2856194))).map Grid.toRows)
private def box17503_10_gram549_run24 : Option (Grid 11) := box17503_10_gram549_run24Rows.map Grid.ofRows
private theorem box17503_10_gram549_run24_eq : (box17503_10_gram549_run16.bind (run row17503Orientation.signs 7 0x862121808240429682a5a2856194)) = box17503_10_gram549_run24 := by decide +kernel

private theorem box17503_10_gram549_run : box17503_10_gram547_right.bind (run row17503Orientation.signs 31 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120a28582544281a08140818671a0418431a9802180612043104210908140818031) = box17503_10_gram549_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120a28582544281a08140818671a0418431a9802180612043104210908140818031 box17503_10_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120a28582544281a08140818671a0418431 box17503_10_gram549_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120 box17503_10_gram549_run16_eq (box17503_10_gram549_run24_eq)))

def box17503_10_gram549 : Tree 11 := .close 31 0x862121808240429682a5a285619491a292a182a1a28182a0648064206120a28582544281a08140818671a0418431a9802180612043104210908140818031
private theorem box17503_10_gram549_checked : box17503_10_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram547_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram549_run (by decide +kernel)

def box17503_10_gram547 : Tree 11 := .split 0 0x0 1 8 (28818570191337) box17503_10_gram548 box17503_10_gram549
private theorem box17503_10_gram547_checked : box17503_10_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram545_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram547_run box17503_10_gram547_left_eq box17503_10_gram547_right_eq box17503_10_gram548_checked box17503_10_gram549_checked

def box17503_10_gram545 : Tree 11 := .split 7 0xa04190414310408191a461a484a1 8 10 (-173895602054987) box17503_10_gram546 box17503_10_gram547
private theorem box17503_10_gram545_checked : box17503_10_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram541_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram545_run box17503_10_gram545_left_eq box17503_10_gram545_right_eq box17503_10_gram546_checked box17503_10_gram547_checked

def box17503_10_gram541 : Tree 11 := .split 3 0x867187312180 1 10 (123794306852360) box17503_10_gram542 box17503_10_gram545
private theorem box17503_10_gram541_checked : box17503_10_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram540_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram541_run box17503_10_gram541_left_eq box17503_10_gram541_right_eq box17503_10_gram542_checked box17503_10_gram545_checked

private def box17503_10_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram540_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram550_run0 : Option (Grid 11) := box17503_10_gram550_run0Rows.map Grid.ofRows
private theorem box17503_10_gram550_run0_eq : (box17503_10_gram540_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram550_run0 := by decide +kernel

private theorem box17503_10_gram550_run : box17503_10_gram540_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram550_run0 :=
  box17503_10_gram550_run0_eq

private def box17503_10_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram550_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram550_left : Option (Grid 11) := box17503_10_gram550_leftRows.map Grid.ofRows
private theorem box17503_10_gram550_left_eq : splitChild? row17503Orientation.signs box17503_10_gram550_run0 0 0 1 10 (123794306852360) false = box17503_10_gram550_left := by decide +kernel

private def box17503_10_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram550_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram550_right : Option (Grid 11) := box17503_10_gram550_rightRows.map Grid.ofRows
private theorem box17503_10_gram550_right_eq : splitChild? row17503Orientation.signs box17503_10_gram550_run0 0 0 1 10 (123794306852360) true = box17503_10_gram550_right := by decide +kernel

private def box17503_10_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram550_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_10_gram551_run0 : Option (Grid 11) := box17503_10_gram551_run0Rows.map Grid.ofRows
private theorem box17503_10_gram551_run0_eq : (box17503_10_gram550_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_10_gram551_run0 := by decide +kernel

private theorem box17503_10_gram551_run : box17503_10_gram550_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_10_gram551_run0 :=
  box17503_10_gram551_run0_eq

private def box17503_10_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram551_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram551_left : Option (Grid 11) := box17503_10_gram551_leftRows.map Grid.ofRows
private theorem box17503_10_gram551_left_eq : splitChild? row17503Orientation.signs box17503_10_gram551_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram551_left := by decide +kernel

private def box17503_10_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram551_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram551_right : Option (Grid 11) := box17503_10_gram551_rightRows.map Grid.ofRows
private theorem box17503_10_gram551_right_eq : splitChild? row17503Orientation.signs box17503_10_gram551_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram551_right := by decide +kernel

private def box17503_10_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram551_left.bind (run row17503Orientation.signs 8 0x9184a041904184a0a9804081904184a0))).map Grid.toRows)
private def box17503_10_gram552_run0 : Option (Grid 11) := box17503_10_gram552_run0Rows.map Grid.ofRows
private theorem box17503_10_gram552_run0_eq : (box17503_10_gram551_left.bind (run row17503Orientation.signs 8 0x9184a041904184a0a9804081904184a0)) = box17503_10_gram552_run0 := by decide +kernel

private theorem box17503_10_gram552_run : box17503_10_gram551_left.bind (run row17503Orientation.signs 8 0x9184a041904184a0a9804081904184a0) = box17503_10_gram552_run0 :=
  box17503_10_gram552_run0_eq

private def box17503_10_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram552_run0 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram552_left : Option (Grid 11) := box17503_10_gram552_leftRows.map Grid.ofRows
private theorem box17503_10_gram552_left_eq : splitChild? row17503Orientation.signs box17503_10_gram552_run0 0 0 1 8 (77426478609897) false = box17503_10_gram552_left := by decide +kernel

private def box17503_10_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram552_run0 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram552_right : Option (Grid 11) := box17503_10_gram552_rightRows.map Grid.ofRows
private theorem box17503_10_gram552_right_eq : splitChild? row17503Orientation.signs box17503_10_gram552_run0 0 0 1 8 (77426478609897) true = box17503_10_gram552_right := by decide +kernel

private def box17503_10_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram552_left.bind (run row17503Orientation.signs 8 0x427672a142806420729682a5a28592a484a082a0a980428082a5a2859084825474a17481a04184a042804210a081408180312180))).map Grid.toRows)
private def box17503_10_gram553_run0 : Option (Grid 11) := box17503_10_gram553_run0Rows.map Grid.ofRows
private theorem box17503_10_gram553_run0_eq : (box17503_10_gram552_left.bind (run row17503Orientation.signs 8 0x427672a142806420729682a5a28592a484a082a0a980428082a5a2859084825474a17481a04184a042804210a081408180312180)) = box17503_10_gram553_run0 := by decide +kernel

private def box17503_10_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram553_run0.bind (run row17503Orientation.signs 8 0x427672a142806420729682a5a28592a484a082a0a980428082a5a2859084825474a17481))).map Grid.toRows)
private def box17503_10_gram553_run8 : Option (Grid 11) := box17503_10_gram553_run8Rows.map Grid.ofRows
private theorem box17503_10_gram553_run8_eq : (box17503_10_gram553_run0.bind (run row17503Orientation.signs 8 0x427672a142806420729682a5a28592a484a082a0a980428082a5a2859084825474a17481)) = box17503_10_gram553_run8 := by decide +kernel

private def box17503_10_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram553_run8.bind (run row17503Orientation.signs 8 0x427672a142806420729682a5a28592a484a082a0))).map Grid.toRows)
private def box17503_10_gram553_run16 : Option (Grid 11) := box17503_10_gram553_run16Rows.map Grid.ofRows
private theorem box17503_10_gram553_run16_eq : (box17503_10_gram553_run8.bind (run row17503Orientation.signs 8 0x427672a142806420729682a5a28592a484a082a0)) = box17503_10_gram553_run16 := by decide +kernel

private def box17503_10_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram553_run16.bind (run row17503Orientation.signs 2 0x427672a1))).map Grid.toRows)
private def box17503_10_gram553_run24 : Option (Grid 11) := box17503_10_gram553_run24Rows.map Grid.ofRows
private theorem box17503_10_gram553_run24_eq : (box17503_10_gram553_run16.bind (run row17503Orientation.signs 2 0x427672a1)) = box17503_10_gram553_run24 := by decide +kernel

private theorem box17503_10_gram553_run : box17503_10_gram552_left.bind (run row17503Orientation.signs 26 0x427672a142806420729682a5a28592a484a082a0a980428082a5a2859084825474a17481a04184a042804210a081408180312180) = box17503_10_gram553_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x427672a142806420729682a5a28592a484a082a0a980428082a5a2859084825474a17481a04184a042804210a081408180312180 box17503_10_gram553_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x427672a142806420729682a5a28592a484a082a0a980428082a5a2859084825474a17481 box17503_10_gram553_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x427672a142806420729682a5a28592a484a082a0 box17503_10_gram553_run16_eq (box17503_10_gram553_run24_eq)))

def box17503_10_gram553 : Tree 11 := .close 26 0x427672a142806420729682a5a28592a484a082a0a980428082a5a2859084825474a17481a04184a042804210a081408180312180
private theorem box17503_10_gram553_checked : box17503_10_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram552_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram553_run (by decide +kernel)

private def box17503_10_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram552_right.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28592a1823164a9a98032104281908184a042a0218091a890a1a08140818031))).map Grid.toRows)
private def box17503_10_gram554_run0 : Option (Grid 11) := box17503_10_gram554_run0Rows.map Grid.ofRows
private theorem box17503_10_gram554_run0_eq : (box17503_10_gram552_right.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28592a1823164a9a98032104281908184a042a0218091a890a1a08140818031)) = box17503_10_gram554_run0 := by decide +kernel

private def box17503_10_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram554_run0.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28592a1823164a9a980321042819081))).map Grid.toRows)
private def box17503_10_gram554_run8 : Option (Grid 11) := box17503_10_gram554_run8Rows.map Grid.ofRows
private theorem box17503_10_gram554_run8_eq : (box17503_10_gram554_run0.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5a28592a1823164a9a980321042819081)) = box17503_10_gram554_run8 := by decide +kernel

private def box17503_10_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram554_run8.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5))).map Grid.toRows)
private def box17503_10_gram554_run16 : Option (Grid 11) := box17503_10_gram554_run16Rows.map Grid.ofRows
private theorem box17503_10_gram554_run16_eq : (box17503_10_gram554_run8.bind (run row17503Orientation.signs 8 0x629492646492648292a1428021808240429682a5)) = box17503_10_gram554_run16 := by decide +kernel

private def box17503_10_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram554_run16.bind (run row17503Orientation.signs 2 0x62949264))).map Grid.toRows)
private def box17503_10_gram554_run24 : Option (Grid 11) := box17503_10_gram554_run24Rows.map Grid.ofRows
private theorem box17503_10_gram554_run24_eq : (box17503_10_gram554_run16.bind (run row17503Orientation.signs 2 0x62949264)) = box17503_10_gram554_run24 := by decide +kernel

private theorem box17503_10_gram554_run : box17503_10_gram552_right.bind (run row17503Orientation.signs 26 0x629492646492648292a1428021808240429682a5a28592a1823164a9a98032104281908184a042a0218091a890a1a08140818031) = box17503_10_gram554_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x629492646492648292a1428021808240429682a5a28592a1823164a9a98032104281908184a042a0218091a890a1a08140818031 box17503_10_gram554_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x629492646492648292a1428021808240429682a5a28592a1823164a9a980321042819081 box17503_10_gram554_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x629492646492648292a1428021808240429682a5 box17503_10_gram554_run16_eq (box17503_10_gram554_run24_eq)))

def box17503_10_gram554 : Tree 11 := .close 26 0x629492646492648292a1428021808240429682a5a28592a1823164a9a98032104281908184a042a0218091a890a1a08140818031
private theorem box17503_10_gram554_checked : box17503_10_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram552_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram554_run (by decide +kernel)

def box17503_10_gram552 : Tree 11 := .split 8 0x9184a041904184a0a9804081904184a0 1 8 (77426478609897) box17503_10_gram553 box17503_10_gram554
private theorem box17503_10_gram552_checked : box17503_10_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram551_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram552_run box17503_10_gram552_left_eq box17503_10_gram552_right_eq box17503_10_gram553_checked box17503_10_gram554_checked

private theorem box17503_10_gram555_run : box17503_10_gram551_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram551_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram551_right

private def box17503_10_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram551_right 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram555_left : Option (Grid 11) := box17503_10_gram555_leftRows.map Grid.ofRows
private theorem box17503_10_gram555_left_eq : splitChild? row17503Orientation.signs box17503_10_gram551_right 0 0 1 8 (77426478609897) false = box17503_10_gram555_left := by decide +kernel

private def box17503_10_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram551_right 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram555_right : Option (Grid 11) := box17503_10_gram555_rightRows.map Grid.ofRows
private theorem box17503_10_gram555_right_eq : splitChild? row17503Orientation.signs box17503_10_gram551_right 0 0 1 8 (77426478609897) true = box17503_10_gram555_right := by decide +kernel

private def box17503_10_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram555_left.bind (run row17503Orientation.signs 8 0x1083805282a082a5a28550a2508282a1a2812180a28582544280421050a8a081408180312180))).map Grid.toRows)
private def box17503_10_gram556_run0 : Option (Grid 11) := box17503_10_gram556_run0Rows.map Grid.ofRows
private theorem box17503_10_gram556_run0_eq : (box17503_10_gram555_left.bind (run row17503Orientation.signs 8 0x1083805282a082a5a28550a2508282a1a2812180a28582544280421050a8a081408180312180)) = box17503_10_gram556_run0 := by decide +kernel

private def box17503_10_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram556_run0.bind (run row17503Orientation.signs 8 0x1083805282a082a5a28550a2508282a1a2812180a285))).map Grid.toRows)
private def box17503_10_gram556_run8 : Option (Grid 11) := box17503_10_gram556_run8Rows.map Grid.ofRows
private theorem box17503_10_gram556_run8_eq : (box17503_10_gram556_run0.bind (run row17503Orientation.signs 8 0x1083805282a082a5a28550a2508282a1a2812180a285)) = box17503_10_gram556_run8 := by decide +kernel

private def box17503_10_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram556_run8.bind (run row17503Orientation.signs 3 0x1083805282a0))).map Grid.toRows)
private def box17503_10_gram556_run16 : Option (Grid 11) := box17503_10_gram556_run16Rows.map Grid.ofRows
private theorem box17503_10_gram556_run16_eq : (box17503_10_gram556_run8.bind (run row17503Orientation.signs 3 0x1083805282a0)) = box17503_10_gram556_run16 := by decide +kernel

private theorem box17503_10_gram556_run : box17503_10_gram555_left.bind (run row17503Orientation.signs 19 0x1083805282a082a5a28550a2508282a1a2812180a28582544280421050a8a081408180312180) = box17503_10_gram556_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x1083805282a082a5a28550a2508282a1a2812180a28582544280421050a8a081408180312180 box17503_10_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x1083805282a082a5a28550a2508282a1a2812180a285 box17503_10_gram556_run8_eq (box17503_10_gram556_run16_eq))

def box17503_10_gram556 : Tree 11 := .close 19 0x1083805282a082a5a28550a2508282a1a2812180a28582544280421050a8a081408180312180
private theorem box17503_10_gram556_checked : box17503_10_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram555_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram556_run (by decide +kernel)

private def box17503_10_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram555_right.bind (run row17503Orientation.signs 8 0x2176619472a164802180a28591a2869292a182a02180a28582a082a5a2858231a9806120321091849084605284a0218050a8a081408190418031))).map Grid.toRows)
private def box17503_10_gram557_run0 : Option (Grid 11) := box17503_10_gram557_run0Rows.map Grid.ofRows
private theorem box17503_10_gram557_run0_eq : (box17503_10_gram555_right.bind (run row17503Orientation.signs 8 0x2176619472a164802180a28591a2869292a182a02180a28582a082a5a2858231a9806120321091849084605284a0218050a8a081408190418031)) = box17503_10_gram557_run0 := by decide +kernel

private def box17503_10_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram557_run0.bind (run row17503Orientation.signs 8 0x2176619472a164802180a28591a2869292a182a02180a28582a082a5a2858231a9806120321091849084))).map Grid.toRows)
private def box17503_10_gram557_run8 : Option (Grid 11) := box17503_10_gram557_run8Rows.map Grid.ofRows
private theorem box17503_10_gram557_run8_eq : (box17503_10_gram557_run0.bind (run row17503Orientation.signs 8 0x2176619472a164802180a28591a2869292a182a02180a28582a082a5a2858231a9806120321091849084)) = box17503_10_gram557_run8 := by decide +kernel

private def box17503_10_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram557_run8.bind (run row17503Orientation.signs 8 0x2176619472a164802180a28591a2869292a182a02180a28582a0))).map Grid.toRows)
private def box17503_10_gram557_run16 : Option (Grid 11) := box17503_10_gram557_run16Rows.map Grid.ofRows
private theorem box17503_10_gram557_run16_eq : (box17503_10_gram557_run8.bind (run row17503Orientation.signs 8 0x2176619472a164802180a28591a2869292a182a02180a28582a0)) = box17503_10_gram557_run16 := by decide +kernel

private def box17503_10_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram557_run16.bind (run row17503Orientation.signs 5 0x2176619472a164802180))).map Grid.toRows)
private def box17503_10_gram557_run24 : Option (Grid 11) := box17503_10_gram557_run24Rows.map Grid.ofRows
private theorem box17503_10_gram557_run24_eq : (box17503_10_gram557_run16.bind (run row17503Orientation.signs 5 0x2176619472a164802180)) = box17503_10_gram557_run24 := by decide +kernel

private theorem box17503_10_gram557_run : box17503_10_gram555_right.bind (run row17503Orientation.signs 29 0x2176619472a164802180a28591a2869292a182a02180a28582a082a5a2858231a9806120321091849084605284a0218050a8a081408190418031) = box17503_10_gram557_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x2176619472a164802180a28591a2869292a182a02180a28582a082a5a2858231a9806120321091849084605284a0218050a8a081408190418031 box17503_10_gram557_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619472a164802180a28591a2869292a182a02180a28582a082a5a2858231a9806120321091849084 box17503_10_gram557_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619472a164802180a28591a2869292a182a02180a28582a0 box17503_10_gram557_run16_eq (box17503_10_gram557_run24_eq)))

def box17503_10_gram557 : Tree 11 := .close 29 0x2176619472a164802180a28591a2869292a182a02180a28582a082a5a2858231a9806120321091849084605284a0218050a8a081408190418031
private theorem box17503_10_gram557_checked : box17503_10_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram555_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram557_run (by decide +kernel)

def box17503_10_gram555 : Tree 11 := .split 0 0x0 1 8 (77426478609897) box17503_10_gram556 box17503_10_gram557
private theorem box17503_10_gram555_checked : box17503_10_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram551_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram555_run box17503_10_gram555_left_eq box17503_10_gram555_right_eq box17503_10_gram556_checked box17503_10_gram557_checked

def box17503_10_gram551 : Tree 11 := .split 3 0xa041408184a1 8 10 (-173895602054987) box17503_10_gram552 box17503_10_gram555
private theorem box17503_10_gram551_checked : box17503_10_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram550_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram551_run box17503_10_gram551_left_eq box17503_10_gram551_right_eq box17503_10_gram552_checked box17503_10_gram555_checked

private def box17503_10_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram550_right.bind (run row17503Orientation.signs 2 0x91a484a1))).map Grid.toRows)
private def box17503_10_gram558_run0 : Option (Grid 11) := box17503_10_gram558_run0Rows.map Grid.ofRows
private theorem box17503_10_gram558_run0_eq : (box17503_10_gram550_right.bind (run row17503Orientation.signs 2 0x91a484a1)) = box17503_10_gram558_run0 := by decide +kernel

private theorem box17503_10_gram558_run : box17503_10_gram550_right.bind (run row17503Orientation.signs 2 0x91a484a1) = box17503_10_gram558_run0 :=
  box17503_10_gram558_run0_eq

private def box17503_10_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram558_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram558_left : Option (Grid 11) := box17503_10_gram558_leftRows.map Grid.ofRows
private theorem box17503_10_gram558_left_eq : splitChild? row17503Orientation.signs box17503_10_gram558_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram558_left := by decide +kernel

private def box17503_10_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram558_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram558_right : Option (Grid 11) := box17503_10_gram558_rightRows.map Grid.ofRows
private theorem box17503_10_gram558_right_eq : splitChild? row17503Orientation.signs box17503_10_gram558_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram558_right := by decide +kernel

private def box17503_10_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram558_left.bind (run row17503Orientation.signs 8 0x84a964a9a9809081a041904191a84081))).map Grid.toRows)
private def box17503_10_gram559_run0 : Option (Grid 11) := box17503_10_gram559_run0Rows.map Grid.ofRows
private theorem box17503_10_gram559_run0_eq : (box17503_10_gram558_left.bind (run row17503Orientation.signs 8 0x84a964a9a9809081a041904191a84081)) = box17503_10_gram559_run0 := by decide +kernel

private theorem box17503_10_gram559_run : box17503_10_gram558_left.bind (run row17503Orientation.signs 8 0x84a964a9a9809081a041904191a84081) = box17503_10_gram559_run0 :=
  box17503_10_gram559_run0_eq

private def box17503_10_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram559_run0 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram559_left : Option (Grid 11) := box17503_10_gram559_leftRows.map Grid.ofRows
private theorem box17503_10_gram559_left_eq : splitChild? row17503Orientation.signs box17503_10_gram559_run0 0 0 1 8 (77426478609897) false = box17503_10_gram559_left := by decide +kernel

private def box17503_10_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram559_run0 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram559_right : Option (Grid 11) := box17503_10_gram559_rightRows.map Grid.ofRows
private theorem box17503_10_gram559_right_eq : splitChild? row17503Orientation.signs box17503_10_gram559_run0 0 0 1 8 (77426478609897) true = box17503_10_gram559_right := by decide +kernel

private def box17503_10_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram559_left.bind (run row17503Orientation.signs 8 0x862082a5a285608486929281218082404210429692a1408180312180))).map Grid.toRows)
private def box17503_10_gram560_run0 : Option (Grid 11) := box17503_10_gram560_run0Rows.map Grid.ofRows
private theorem box17503_10_gram560_run0_eq : (box17503_10_gram559_left.bind (run row17503Orientation.signs 8 0x862082a5a285608486929281218082404210429692a1408180312180)) = box17503_10_gram560_run0 := by decide +kernel

private def box17503_10_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram560_run0.bind (run row17503Orientation.signs 6 0x862082a5a285608486929281))).map Grid.toRows)
private def box17503_10_gram560_run8 : Option (Grid 11) := box17503_10_gram560_run8Rows.map Grid.ofRows
private theorem box17503_10_gram560_run8_eq : (box17503_10_gram560_run0.bind (run row17503Orientation.signs 6 0x862082a5a285608486929281)) = box17503_10_gram560_run8 := by decide +kernel

private theorem box17503_10_gram560_run : box17503_10_gram559_left.bind (run row17503Orientation.signs 14 0x862082a5a285608486929281218082404210429692a1408180312180) = box17503_10_gram560_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x862082a5a285608486929281218082404210429692a1408180312180 box17503_10_gram560_run0_eq (box17503_10_gram560_run8_eq)

def box17503_10_gram560 : Tree 11 := .close 14 0x862082a5a285608486929281218082404210429692a1408180312180
private theorem box17503_10_gram560_checked : box17503_10_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram559_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram560_run (by decide +kernel)

private def box17503_10_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram559_right.bind (run row17503Orientation.signs 8 0x8420429682a5a285824064a9429692a1428142a0a9802180a098a081908140818031))).map Grid.toRows)
private def box17503_10_gram561_run0 : Option (Grid 11) := box17503_10_gram561_run0Rows.map Grid.ofRows
private theorem box17503_10_gram561_run0_eq : (box17503_10_gram559_right.bind (run row17503Orientation.signs 8 0x8420429682a5a285824064a9429692a1428142a0a9802180a098a081908140818031)) = box17503_10_gram561_run0 := by decide +kernel

private def box17503_10_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram561_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a285824064a9429692a14281))).map Grid.toRows)
private def box17503_10_gram561_run8 : Option (Grid 11) := box17503_10_gram561_run8Rows.map Grid.ofRows
private theorem box17503_10_gram561_run8_eq : (box17503_10_gram561_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a285824064a9429692a14281)) = box17503_10_gram561_run8 := by decide +kernel

private def box17503_10_gram561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram561_run8.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_10_gram561_run16 : Option (Grid 11) := box17503_10_gram561_run16Rows.map Grid.ofRows
private theorem box17503_10_gram561_run16_eq : (box17503_10_gram561_run8.bind (run row17503Orientation.signs 1 0x8420)) = box17503_10_gram561_run16 := by decide +kernel

private theorem box17503_10_gram561_run : box17503_10_gram559_right.bind (run row17503Orientation.signs 17 0x8420429682a5a285824064a9429692a1428142a0a9802180a098a081908140818031) = box17503_10_gram561_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8420429682a5a285824064a9429692a1428142a0a9802180a098a081908140818031 box17503_10_gram561_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8420429682a5a285824064a9429692a14281 box17503_10_gram561_run8_eq (box17503_10_gram561_run16_eq))

def box17503_10_gram561 : Tree 11 := .close 17 0x8420429682a5a285824064a9429692a1428142a0a9802180a098a081908140818031
private theorem box17503_10_gram561_checked : box17503_10_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram559_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram561_run (by decide +kernel)

def box17503_10_gram559 : Tree 11 := .split 8 0x84a964a9a9809081a041904191a84081 1 8 (77426478609897) box17503_10_gram560 box17503_10_gram561
private theorem box17503_10_gram559_checked : box17503_10_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram558_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram559_run box17503_10_gram559_left_eq box17503_10_gram559_right_eq box17503_10_gram560_checked box17503_10_gram561_checked

private theorem box17503_10_gram562_run : box17503_10_gram558_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram558_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram558_right

private def box17503_10_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram558_right 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram562_left : Option (Grid 11) := box17503_10_gram562_leftRows.map Grid.ofRows
private theorem box17503_10_gram562_left_eq : splitChild? row17503Orientation.signs box17503_10_gram558_right 0 0 1 8 (77426478609897) false = box17503_10_gram562_left := by decide +kernel

private def box17503_10_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram558_right 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram562_right : Option (Grid 11) := box17503_10_gram562_rightRows.map Grid.ofRows
private theorem box17503_10_gram562_right_eq : splitChild? row17503Orientation.signs box17503_10_gram558_right 0 0 1 8 (77426478609897) true = box17503_10_gram562_right := by decide +kernel

private def box17503_10_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram562_left.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a98095806420612050a882a5a2858254a08190814081a041904142802180421084a1408180312180))).map Grid.toRows)
private def box17503_10_gram563_run0 : Option (Grid 11) := box17503_10_gram563_run0Rows.map Grid.ofRows
private theorem box17503_10_gram563_run0_eq : (box17503_10_gram562_left.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a98095806420612050a882a5a2858254a08190814081a041904142802180421084a1408180312180)) = box17503_10_gram563_run0 := by decide +kernel

private def box17503_10_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram563_run0.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a98095806420612050a882a5a2858254a08190814081a041))).map Grid.toRows)
private def box17503_10_gram563_run8 : Option (Grid 11) := box17503_10_gram563_run8Rows.map Grid.ofRows
private theorem box17503_10_gram563_run8_eq : (box17503_10_gram563_run0.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a98095806420612050a882a5a2858254a08190814081a041)) = box17503_10_gram563_run8 := by decide +kernel

private def box17503_10_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram563_run8.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a980958064206120))).map Grid.toRows)
private def box17503_10_gram563_run16 : Option (Grid 11) := box17503_10_gram563_run16Rows.map Grid.ofRows
private theorem box17503_10_gram563_run16_eq : (box17503_10_gram563_run8.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a980958064206120)) = box17503_10_gram563_run16 := by decide +kernel

private def box17503_10_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram563_run16.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a29052))).map Grid.toRows)
private def box17503_10_gram563_run24 : Option (Grid 11) := box17503_10_gram563_run24Rows.map Grid.ofRows
private theorem box17503_10_gram563_run24_eq : (box17503_10_gram563_run16.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a29052)) = box17503_10_gram563_run24 := by decide +kernel

private def box17503_10_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram563_run24.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0))).map Grid.toRows)
private def box17503_10_gram563_run32 : Option (Grid 11) := box17503_10_gram563_run32Rows.map Grid.ofRows
private theorem box17503_10_gram563_run32_eq : (box17503_10_gram563_run24.bind (run row17503Orientation.signs 8 0x84626481826186218490618021806194608491a290a2869292a182a0)) = box17503_10_gram563_run32 := by decide +kernel

private def box17503_10_gram563_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram563_run32.bind (run row17503Orientation.signs 6 0x846264818261862184906180))).map Grid.toRows)
private def box17503_10_gram563_run40 : Option (Grid 11) := box17503_10_gram563_run40Rows.map Grid.ofRows
private theorem box17503_10_gram563_run40_eq : (box17503_10_gram563_run32.bind (run row17503Orientation.signs 6 0x846264818261862184906180)) = box17503_10_gram563_run40 := by decide +kernel

private theorem box17503_10_gram563_run : box17503_10_gram562_left.bind (run row17503Orientation.signs 46 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a98095806420612050a882a5a2858254a08190814081a041904142802180421084a1408180312180) = box17503_10_gram563_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a98095806420612050a882a5a2858254a08190814081a041904142802180421084a1408180312180 box17503_10_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a98095806420612050a882a5a2858254a08190814081a041 box17503_10_gram563_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a980958064206120 box17503_10_gram563_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a29052 box17503_10_gram563_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x84626481826186218490618021806194608491a290a2869292a182a0 box17503_10_gram563_run32_eq (box17503_10_gram563_run40_eq)))))

def box17503_10_gram563 : Tree 11 := .close 46 0x84626481826186218490618021806194608491a290a2869292a182a0a98021806420429682a5a28591a290526052928184a082a0a98095806420612050a882a5a2858254a08190814081a041904142802180421084a1408180312180
private theorem box17503_10_gram563_checked : box17503_10_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram562_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram563_run (by decide +kernel)

private def box17503_10_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram562_right.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5a2858231a98095804210321053a850a89081a0419041218091a8a08140818031))).map Grid.toRows)
private def box17503_10_gram564_run0 : Option (Grid 11) := box17503_10_gram564_run0Rows.map Grid.ofRows
private theorem box17503_10_gram564_run0_eq : (box17503_10_gram562_right.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5a2858231a98095804210321053a850a89081a0419041218091a8a08140818031)) = box17503_10_gram564_run0 := by decide +kernel

private def box17503_10_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run0.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5a2858231a98095804210321053a850a8))).map Grid.toRows)
private def box17503_10_gram564_run8 : Option (Grid 11) := box17503_10_gram564_run8Rows.map Grid.ofRows
private theorem box17503_10_gram564_run8_eq : (box17503_10_gram564_run0.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5a2858231a98095804210321053a850a8)) = box17503_10_gram564_run8 := by decide +kernel

private def box17503_10_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run8.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5))).map Grid.toRows)
private def box17503_10_gram564_run16 : Option (Grid 11) := box17503_10_gram564_run16Rows.map Grid.ofRows
private theorem box17503_10_gram564_run16_eq : (box17503_10_gram564_run8.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5)) = box17503_10_gram564_run16 := by decide +kernel

private def box17503_10_gram564_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run16.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a285))).map Grid.toRows)
private def box17503_10_gram564_run24 : Option (Grid 11) := box17503_10_gram564_run24Rows.map Grid.ofRows
private theorem box17503_10_gram564_run24_eq : (box17503_10_gram564_run16.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a285)) = box17503_10_gram564_run24 := by decide +kernel

private def box17503_10_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run24.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5))).map Grid.toRows)
private def box17503_10_gram564_run32 : Option (Grid 11) := box17503_10_gram564_run32Rows.map Grid.ofRows
private theorem box17503_10_gram564_run32_eq : (box17503_10_gram564_run24.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5)) = box17503_10_gram564_run32 := by decide +kernel

private def box17503_10_gram564_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run32.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231))).map Grid.toRows)
private def box17503_10_gram564_run40 : Option (Grid 11) := box17503_10_gram564_run40Rows.map Grid.ofRows
private theorem box17503_10_gram564_run40_eq : (box17503_10_gram564_run32.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231)) = box17503_10_gram564_run40 := by decide +kernel

private def box17503_10_gram564_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run40.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a980218061203210))).map Grid.toRows)
private def box17503_10_gram564_run48 : Option (Grid 11) := box17503_10_gram564_run48Rows.map Grid.ofRows
private theorem box17503_10_gram564_run48_eq : (box17503_10_gram564_run40.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a980218061203210)) = box17503_10_gram564_run48 := by decide +kernel

private def box17503_10_gram564_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run48.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a0829052))).map Grid.toRows)
private def box17503_10_gram564_run56 : Option (Grid 11) := box17503_10_gram564_run56Rows.map Grid.ofRows
private theorem box17503_10_gram564_run56_eq : (box17503_10_gram564_run48.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a0829052)) = box17503_10_gram564_run56 := by decide +kernel

private def box17503_10_gram564_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run56.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a98021803210))).map Grid.toRows)
private def box17503_10_gram564_run64 : Option (Grid 11) := box17503_10_gram564_run64Rows.map Grid.ofRows
private theorem box17503_10_gram564_run64_eq : (box17503_10_gram564_run56.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a98021803210)) = box17503_10_gram564_run64 := by decide +kernel

private def box17503_10_gram564_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run64.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082))).map Grid.toRows)
private def box17503_10_gram564_run72 : Option (Grid 11) := box17503_10_gram564_run72Rows.map Grid.ofRows
private theorem box17503_10_gram564_run72_eq : (box17503_10_gram564_run64.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082)) = box17503_10_gram564_run72 := by decide +kernel

private def box17503_10_gram564_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run72.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5))).map Grid.toRows)
private def box17503_10_gram564_run80 : Option (Grid 11) := box17503_10_gram564_run80Rows.map Grid.ofRows
private theorem box17503_10_gram564_run80_eq : (box17503_10_gram564_run72.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5)) = box17503_10_gram564_run80 := by decide +kernel

private def box17503_10_gram564_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run80.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1))).map Grid.toRows)
private def box17503_10_gram564_run88 : Option (Grid 11) := box17503_10_gram564_run88Rows.map Grid.ofRows
private theorem box17503_10_gram564_run88_eq : (box17503_10_gram564_run80.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1)) = box17503_10_gram564_run88 := by decide +kernel

private def box17503_10_gram564_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run88.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a2856194))).map Grid.toRows)
private def box17503_10_gram564_run96 : Option (Grid 11) := box17503_10_gram564_run96Rows.map Grid.ofRows
private theorem box17503_10_gram564_run96_eq : (box17503_10_gram564_run88.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a2856194)) = box17503_10_gram564_run96 := by decide +kernel

private def box17503_10_gram564_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run96.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180))).map Grid.toRows)
private def box17503_10_gram564_run104 : Option (Grid 11) := box17503_10_gram564_run104Rows.map Grid.ofRows
private theorem box17503_10_gram564_run104_eq : (box17503_10_gram564_run96.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180)) = box17503_10_gram564_run104 := by decide +kernel

private def box17503_10_gram564_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run104.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a082))).map Grid.toRows)
private def box17503_10_gram564_run112 : Option (Grid 11) := box17503_10_gram564_run112Rows.map Grid.ofRows
private theorem box17503_10_gram564_run112_eq : (box17503_10_gram564_run104.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a082)) = box17503_10_gram564_run112 := by decide +kernel

private def box17503_10_gram564_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run112.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a9))).map Grid.toRows)
private def box17503_10_gram564_run120 : Option (Grid 11) := box17503_10_gram564_run120Rows.map Grid.ofRows
private theorem box17503_10_gram564_run120_eq : (box17503_10_gram564_run112.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a9)) = box17503_10_gram564_run120 := by decide +kernel

private def box17503_10_gram564_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run120.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a692))).map Grid.toRows)
private def box17503_10_gram564_run128 : Option (Grid 11) := box17503_10_gram564_run128Rows.map Grid.ofRows
private theorem box17503_10_gram564_run128_eq : (box17503_10_gram564_run120.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a692)) = box17503_10_gram564_run128 := by decide +kernel

private def box17503_10_gram564_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run128.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a94187212180))).map Grid.toRows)
private def box17503_10_gram564_run136 : Option (Grid 11) := box17503_10_gram564_run136Rows.map Grid.ofRows
private theorem box17503_10_gram564_run136_eq : (box17503_10_gram564_run128.bind (run row17503Orientation.signs 8 0x429682a5a2856194718391a2615282717261a94187212180)) = box17503_10_gram564_run136 := by decide +kernel

private def box17503_10_gram564_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_run136.bind (run row17503Orientation.signs 4 0x429682a5a2856194))).map Grid.toRows)
private def box17503_10_gram564_run144 : Option (Grid 11) := box17503_10_gram564_run144Rows.map Grid.ofRows
private theorem box17503_10_gram564_run144_eq : (box17503_10_gram564_run136.bind (run row17503Orientation.signs 4 0x429682a5a2856194)) = box17503_10_gram564_run144 := by decide +kernel

private theorem box17503_10_gram564_run : box17503_10_gram562_right.bind (run row17503Orientation.signs 148 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5a2858231a98095804210321053a850a89081a0419041218091a8a08140818031) = box17503_10_gram564_run144 :=
  run_from_eq row17503Orientation.signs 8 140 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5a2858231a98095804210321053a850a89081a0419041218091a8a08140818031 box17503_10_gram564_run0_eq (run_from_eq row17503Orientation.signs 8 132 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5a2858231a98095804210321053a850a8 box17503_10_gram564_run8_eq (run_from_eq row17503Orientation.signs 8 124 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5 box17503_10_gram564_run16_eq (run_from_eq row17503Orientation.signs 8 116 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a285 box17503_10_gram564_run24_eq (run_from_eq row17503Orientation.signs 8 108 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5 box17503_10_gram564_run32_eq (run_from_eq row17503Orientation.signs 8 100 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231 box17503_10_gram564_run40_eq (run_from_eq row17503Orientation.signs 8 92 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a980218061203210 box17503_10_gram564_run48_eq (run_from_eq row17503Orientation.signs 8 84 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a0829052 box17503_10_gram564_run56_eq (run_from_eq row17503Orientation.signs 8 76 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a98021803210 box17503_10_gram564_run64_eq (run_from_eq row17503Orientation.signs 8 68 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082 box17503_10_gram564_run72_eq (run_from_eq row17503Orientation.signs 8 60 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5 box17503_10_gram564_run80_eq (run_from_eq row17503Orientation.signs 8 52 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1 box17503_10_gram564_run88_eq (run_from_eq row17503Orientation.signs 8 44 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a2856194 box17503_10_gram564_run96_eq (run_from_eq row17503Orientation.signs 8 36 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180 box17503_10_gram564_run104_eq (run_from_eq row17503Orientation.signs 8 28 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a082 box17503_10_gram564_run112_eq (run_from_eq row17503Orientation.signs 8 20 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a9 box17503_10_gram564_run120_eq (run_from_eq row17503Orientation.signs 8 12 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a692 box17503_10_gram564_run128_eq (run_from_eq row17503Orientation.signs 8 4 0x429682a5a2856194718391a2615282717261a94187212180 box17503_10_gram564_run136_eq (box17503_10_gram564_run144_eq))))))))))))))))))

private def box17503_10_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram564_run144 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram564_left : Option (Grid 11) := box17503_10_gram564_leftRows.map Grid.ofRows
private theorem box17503_10_gram564_left_eq : splitChild? row17503Orientation.signs box17503_10_gram564_run144 0 0 1 10 (136319630653016) false = box17503_10_gram564_left := by decide +kernel

private def box17503_10_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram564_run144 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram564_right : Option (Grid 11) := box17503_10_gram564_rightRows.map Grid.ofRows
private theorem box17503_10_gram564_right_eq : splitChild? row17503Orientation.signs box17503_10_gram564_run144 0 0 1 10 (136319630653016) true = box17503_10_gram564_right := by decide +kernel

private def box17503_10_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_left.bind (run row17503Orientation.signs 6 0xa852a2718271726121808240))).map Grid.toRows)
private def box17503_10_gram565_run0 : Option (Grid 11) := box17503_10_gram565_run0Rows.map Grid.ofRows
private theorem box17503_10_gram565_run0_eq : (box17503_10_gram564_left.bind (run row17503Orientation.signs 6 0xa852a2718271726121808240)) = box17503_10_gram565_run0 := by decide +kernel

private theorem box17503_10_gram565_run : box17503_10_gram564_left.bind (run row17503Orientation.signs 6 0xa852a2718271726121808240) = box17503_10_gram565_run0 :=
  box17503_10_gram565_run0_eq

def box17503_10_gram565 : Tree 11 := .close 6 0xa852a2718271726121808240
private theorem box17503_10_gram565_checked : box17503_10_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram564_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram565_run (by decide +kernel)

private def box17503_10_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram564_right.bind (run row17503Orientation.signs 8 0x817387a271a272a1a271726121808240))).map Grid.toRows)
private def box17503_10_gram566_run0 : Option (Grid 11) := box17503_10_gram566_run0Rows.map Grid.ofRows
private theorem box17503_10_gram566_run0_eq : (box17503_10_gram564_right.bind (run row17503Orientation.signs 8 0x817387a271a272a1a271726121808240)) = box17503_10_gram566_run0 := by decide +kernel

private theorem box17503_10_gram566_run : box17503_10_gram564_right.bind (run row17503Orientation.signs 8 0x817387a271a272a1a271726121808240) = box17503_10_gram566_run0 :=
  box17503_10_gram566_run0_eq

def box17503_10_gram566 : Tree 11 := .close 8 0x817387a271a272a1a271726121808240
private theorem box17503_10_gram566_checked : box17503_10_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram564_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram566_run (by decide +kernel)

def box17503_10_gram564 : Tree 11 := .split 148 0x429682a5a2856194718391a2615282717261a9418721218064a982a5a28561947183518391a2a69292a1827172618721a9804280218064a953a882a5a385a285619491a2a692a0826152905292a182717261a321a9802180321064a953a850a882a5a385a285619495a3518391a2a692a0826152905292a1938182717261a980218064a953a882a5a285619495a3518391a2a6926592a082905292a193818231a321a9802180321064a982a5a28595a391a2a692a082905292a193818231a321a98021806120321082a5a385a28595a391a2a08290528231a321a9802180321053a850a8729682a5a385a285938182312180321082a5a28591a2a082905292a18231a321218082a5a2858231a98095804210321053a850a89081a0419041218091a8a08140818031 1 10 (136319630653016) box17503_10_gram565 box17503_10_gram566
private theorem box17503_10_gram564_checked : box17503_10_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram562_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram564_run box17503_10_gram564_left_eq box17503_10_gram564_right_eq box17503_10_gram565_checked box17503_10_gram566_checked

def box17503_10_gram562 : Tree 11 := .split 0 0x0 1 8 (77426478609897) box17503_10_gram563 box17503_10_gram564
private theorem box17503_10_gram562_checked : box17503_10_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram558_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram562_run box17503_10_gram562_left_eq box17503_10_gram562_right_eq box17503_10_gram563_checked box17503_10_gram564_checked

def box17503_10_gram558 : Tree 11 := .split 2 0x91a484a1 8 10 (-173895602054987) box17503_10_gram559 box17503_10_gram562
private theorem box17503_10_gram558_checked : box17503_10_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram550_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram558_run box17503_10_gram558_left_eq box17503_10_gram558_right_eq box17503_10_gram559_checked box17503_10_gram562_checked

def box17503_10_gram550 : Tree 11 := .split 1 0x8031 1 10 (123794306852360) box17503_10_gram551 box17503_10_gram558
private theorem box17503_10_gram550_checked : box17503_10_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram540_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram550_run box17503_10_gram550_left_eq box17503_10_gram550_right_eq box17503_10_gram551_checked box17503_10_gram558_checked

def box17503_10_gram540 : Tree 11 := .split 8 0xa28582a5a28582a5a28582a5a28582a5 1 8 (53122524400617) box17503_10_gram541 box17503_10_gram550
theorem box17503_10_gram540_checked : box17503_10_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram539_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram540_run box17503_10_gram540_left_eq box17503_10_gram540_right_eq box17503_10_gram541_checked box17503_10_gram550_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
