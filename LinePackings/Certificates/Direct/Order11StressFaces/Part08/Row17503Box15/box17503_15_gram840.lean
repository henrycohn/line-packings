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
private def box17503_15_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram839_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_15_gram840_run0 : Option (Grid 11) := box17503_15_gram840_run0Rows.map Grid.ofRows
private theorem box17503_15_gram840_run0_eq : (box17503_15_gram839_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_15_gram840_run0 := by decide +kernel

private theorem box17503_15_gram840_run : box17503_15_gram839_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_15_gram840_run0 :=
  box17503_15_gram840_run0_eq

private def box17503_15_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram840_run0 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram840_left : Option (Grid 11) := box17503_15_gram840_leftRows.map Grid.ofRows
private theorem box17503_15_gram840_left_eq : splitChild? row17503Orientation.signs box17503_15_gram840_run0 0 0 1 8 (57881936604164) false = box17503_15_gram840_left := by decide +kernel

private def box17503_15_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram840_run0 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram840_right : Option (Grid 11) := box17503_15_gram840_rightRows.map Grid.ofRows
private theorem box17503_15_gram840_right_eq : splitChild? row17503Orientation.signs box17503_15_gram840_run0 0 0 1 8 (57881936604164) true = box17503_15_gram840_right := by decide +kernel

private def box17503_15_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram840_left.bind (run row17503Orientation.signs 4 0x6183867187312180))).map Grid.toRows)
private def box17503_15_gram841_run0 : Option (Grid 11) := box17503_15_gram841_run0Rows.map Grid.ofRows
private theorem box17503_15_gram841_run0_eq : (box17503_15_gram840_left.bind (run row17503Orientation.signs 4 0x6183867187312180)) = box17503_15_gram841_run0 := by decide +kernel

private theorem box17503_15_gram841_run : box17503_15_gram840_left.bind (run row17503Orientation.signs 4 0x6183867187312180) = box17503_15_gram841_run0 :=
  box17503_15_gram841_run0_eq

private def box17503_15_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram841_run0 0 0 1 10 (127423732327198) false).map Grid.toRows)
private def box17503_15_gram841_left : Option (Grid 11) := box17503_15_gram841_leftRows.map Grid.ofRows
private theorem box17503_15_gram841_left_eq : splitChild? row17503Orientation.signs box17503_15_gram841_run0 0 0 1 10 (127423732327198) false = box17503_15_gram841_left := by decide +kernel

private def box17503_15_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram841_run0 0 0 1 10 (127423732327198) true).map Grid.toRows)
private def box17503_15_gram841_right : Option (Grid 11) := box17503_15_gram841_rightRows.map Grid.ofRows
private theorem box17503_15_gram841_right_eq : splitChild? row17503Orientation.signs box17503_15_gram841_run0 0 0 1 10 (127423732327198) true = box17503_15_gram841_right := by decide +kernel

private def box17503_15_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram841_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_15_gram842_run0 : Option (Grid 11) := box17503_15_gram842_run0Rows.map Grid.ofRows
private theorem box17503_15_gram842_run0_eq : (box17503_15_gram841_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_15_gram842_run0 := by decide +kernel

private theorem box17503_15_gram842_run : box17503_15_gram841_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_15_gram842_run0 :=
  box17503_15_gram842_run0_eq

private def box17503_15_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram842_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram842_left : Option (Grid 11) := box17503_15_gram842_leftRows.map Grid.ofRows
private theorem box17503_15_gram842_left_eq : splitChild? row17503Orientation.signs box17503_15_gram842_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram842_left := by decide +kernel

private def box17503_15_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram842_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram842_right : Option (Grid 11) := box17503_15_gram842_rightRows.map Grid.ofRows
private theorem box17503_15_gram842_right_eq : splitChild? row17503Orientation.signs box17503_15_gram842_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram842_right := by decide +kernel

private def box17503_15_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram842_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140642092a4a9846084408184a042a042804281a0814081a04184a04210408184a0))).map Grid.toRows)
private def box17503_15_gram843_run0 : Option (Grid 11) := box17503_15_gram843_run0Rows.map Grid.ofRows
private theorem box17503_15_gram843_run0_eq : (box17503_15_gram842_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140642092a4a9846084408184a042a042804281a0814081a04184a04210408184a0)) = box17503_15_gram843_run0 := by decide +kernel

private def box17503_15_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram843_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140642092a4a9846084408184a042a04280))).map Grid.toRows)
private def box17503_15_gram843_run8 : Option (Grid 11) := box17503_15_gram843_run8Rows.map Grid.ofRows
private theorem box17503_15_gram843_run8_eq : (box17503_15_gram843_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140642092a4a9846084408184a042a04280)) = box17503_15_gram843_run8 := by decide +kernel

private def box17503_15_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram843_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140))).map Grid.toRows)
private def box17503_15_gram843_run16 : Option (Grid 11) := box17503_15_gram843_run16Rows.map Grid.ofRows
private theorem box17503_15_gram843_run16_eq : (box17503_15_gram843_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140)) = box17503_15_gram843_run16 := by decide +kernel

private def box17503_15_gram843_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram843_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a4648286714280))).map Grid.toRows)
private def box17503_15_gram843_run24 : Option (Grid 11) := box17503_15_gram843_run24Rows.map Grid.ofRows
private theorem box17503_15_gram843_run24_eq : (box17503_15_gram843_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a28592a4648286714280)) = box17503_15_gram843_run24 := by decide +kernel

private theorem box17503_15_gram843_run : box17503_15_gram842_left.bind (run row17503Orientation.signs 32 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140642092a4a9846084408184a042a042804281a0814081a04184a04210408184a0) = box17503_15_gram843_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140642092a4a9846084408184a042a042804281a0814081a04184a04210408184a0 box17503_15_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140642092a4a9846084408184a042a04280 box17503_15_gram843_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140 box17503_15_gram843_run16_eq (box17503_15_gram843_run24_eq)))

def box17503_15_gram843 : Tree 11 := .close 32 0x8420429682a5a28592a4648286714280824064206120429682a5a28582402140642092a4a9846084408184a042a042804281a0814081a04184a04210408184a0
private theorem box17503_15_gram843_checked : box17503_15_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram842_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram843_run (by decide +kernel)

private def box17503_15_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram842_right.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a281428140818671904184a0a980218021a882a5a2858240421090814081904184a042a0a081))).map Grid.toRows)
private def box17503_15_gram844_run0 : Option (Grid 11) := box17503_15_gram844_run0Rows.map Grid.ofRows
private theorem box17503_15_gram844_run0_eq : (box17503_15_gram842_right.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a281428140818671904184a0a980218021a882a5a2858240421090814081904184a042a0a081)) = box17503_15_gram844_run0 := by decide +kernel

private def box17503_15_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram844_run0.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a281428140818671904184a0a980218021a882a5a285))).map Grid.toRows)
private def box17503_15_gram844_run8 : Option (Grid 11) := box17503_15_gram844_run8Rows.map Grid.ofRows
private theorem box17503_15_gram844_run8_eq : (box17503_15_gram844_run0.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a281428140818671904184a0a980218021a882a5a285)) = box17503_15_gram844_run8 := by decide +kernel

private def box17503_15_gram844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram844_run8.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a28142814081))).map Grid.toRows)
private def box17503_15_gram844_run16 : Option (Grid 11) := box17503_15_gram844_run16Rows.map Grid.ofRows
private theorem box17503_15_gram844_run16_eq : (box17503_15_gram844_run8.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a28142814081)) = box17503_15_gram844_run16 := by decide +kernel

private def box17503_15_gram844_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram844_run16.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5))).map Grid.toRows)
private def box17503_15_gram844_run24 : Option (Grid 11) := box17503_15_gram844_run24Rows.map Grid.ofRows
private theorem box17503_15_gram844_run24_eq : (box17503_15_gram844_run16.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5)) = box17503_15_gram844_run24 := by decide +kernel

private def box17503_15_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram844_run24.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1))).map Grid.toRows)
private def box17503_15_gram844_run32 : Option (Grid 11) := box17503_15_gram844_run32Rows.map Grid.ofRows
private theorem box17503_15_gram844_run32_eq : (box17503_15_gram844_run24.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1)) = box17503_15_gram844_run32 := by decide +kernel

private def box17503_15_gram844_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram844_run32.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a980428021808240))).map Grid.toRows)
private def box17503_15_gram844_run40 : Option (Grid 11) := box17503_15_gram844_run40Rows.map Grid.ofRows
private theorem box17503_15_gram844_run40_eq : (box17503_15_gram844_run32.bind (run row17503Orientation.signs 8 0xa142213032104296a28521a4648292a1a980428021808240)) = box17503_15_gram844_run40 := by decide +kernel

private def box17503_15_gram844_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram844_run40.bind (run row17503Orientation.signs 4 0xa142213032104296))).map Grid.toRows)
private def box17503_15_gram844_run48 : Option (Grid 11) := box17503_15_gram844_run48Rows.map Grid.ofRows
private theorem box17503_15_gram844_run48_eq : (box17503_15_gram844_run40.bind (run row17503Orientation.signs 4 0xa142213032104296)) = box17503_15_gram844_run48 := by decide +kernel

private theorem box17503_15_gram844_run : box17503_15_gram842_right.bind (run row17503Orientation.signs 52 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a281428140818671904184a0a980218021a882a5a2858240421090814081904184a042a0a081) = box17503_15_gram844_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a281428140818671904184a0a980218021a882a5a2858240421090814081904184a042a0a081 box17503_15_gram844_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a281428140818671904184a0a980218021a882a5a285 box17503_15_gram844_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a28142814081 box17503_15_gram844_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5 box17503_15_gram844_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1 box17503_15_gram844_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa142213032104296a28521a4648292a1a980428021808240 box17503_15_gram844_run40_eq (box17503_15_gram844_run48_eq))))))

def box17503_15_gram844 : Tree 11 := .close 52 0xa142213032104296a28521a4648292a1a9804280218082408420429682a5a28591a26482906292a1867182a0a980428021806420612082a5a28591a49084608482a1a281428140818671904184a0a980218021a882a5a2858240421090814081904184a042a0a081
private theorem box17503_15_gram844_checked : box17503_15_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram842_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram844_run (by decide +kernel)

def box17503_15_gram842 : Tree 11 := .split 3 0xa041408184a1 8 10 (-176538294099918) box17503_15_gram843 box17503_15_gram844
private theorem box17503_15_gram842_checked : box17503_15_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram841_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram842_run box17503_15_gram842_left_eq box17503_15_gram842_right_eq box17503_15_gram843_checked box17503_15_gram844_checked

private def box17503_15_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram841_right.bind (run row17503Orientation.signs 6 0xa04190414310408191a484a1))).map Grid.toRows)
private def box17503_15_gram845_run0 : Option (Grid 11) := box17503_15_gram845_run0Rows.map Grid.ofRows
private theorem box17503_15_gram845_run0_eq : (box17503_15_gram841_right.bind (run row17503Orientation.signs 6 0xa04190414310408191a484a1)) = box17503_15_gram845_run0 := by decide +kernel

private theorem box17503_15_gram845_run : box17503_15_gram841_right.bind (run row17503Orientation.signs 6 0xa04190414310408191a484a1) = box17503_15_gram845_run0 :=
  box17503_15_gram845_run0_eq

private def box17503_15_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram845_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram845_left : Option (Grid 11) := box17503_15_gram845_leftRows.map Grid.ofRows
private theorem box17503_15_gram845_left_eq : splitChild? row17503Orientation.signs box17503_15_gram845_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram845_left := by decide +kernel

private def box17503_15_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram845_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram845_right : Option (Grid 11) := box17503_15_gram845_rightRows.map Grid.ofRows
private theorem box17503_15_gram845_right_eq : splitChild? row17503Orientation.signs box17503_15_gram845_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram845_right := by decide +kernel

private def box17503_15_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram845_left.bind (run row17503Orientation.signs 8 0x8420429682a5a285648282406420429692a4a980428064a982a5a285608482544081904184a0a9804280a08442814081904184a04210a084408184a0))).map Grid.toRows)
private def box17503_15_gram846_run0 : Option (Grid 11) := box17503_15_gram846_run0Rows.map Grid.ofRows
private theorem box17503_15_gram846_run0_eq : (box17503_15_gram845_left.bind (run row17503Orientation.signs 8 0x8420429682a5a285648282406420429692a4a980428064a982a5a285608482544081904184a0a9804280a08442814081904184a04210a084408184a0)) = box17503_15_gram846_run0 := by decide +kernel

private def box17503_15_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram846_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a285648282406420429692a4a980428064a982a5a285608482544081904184a0a9804280a084))).map Grid.toRows)
private def box17503_15_gram846_run8 : Option (Grid 11) := box17503_15_gram846_run8Rows.map Grid.ofRows
private theorem box17503_15_gram846_run8_eq : (box17503_15_gram846_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a285648282406420429692a4a980428064a982a5a285608482544081904184a0a9804280a084)) = box17503_15_gram846_run8 := by decide +kernel

private def box17503_15_gram846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram846_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a285648282406420429692a4a980428064a982a5a285))).map Grid.toRows)
private def box17503_15_gram846_run16 : Option (Grid 11) := box17503_15_gram846_run16Rows.map Grid.ofRows
private theorem box17503_15_gram846_run16_eq : (box17503_15_gram846_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a285648282406420429692a4a980428064a982a5a285)) = box17503_15_gram846_run16 := by decide +kernel

private def box17503_15_gram846_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram846_run16.bind (run row17503Orientation.signs 6 0x8420429682a5a28564828240))).map Grid.toRows)
private def box17503_15_gram846_run24 : Option (Grid 11) := box17503_15_gram846_run24Rows.map Grid.ofRows
private theorem box17503_15_gram846_run24_eq : (box17503_15_gram846_run16.bind (run row17503Orientation.signs 6 0x8420429682a5a28564828240)) = box17503_15_gram846_run24 := by decide +kernel

private theorem box17503_15_gram846_run : box17503_15_gram845_left.bind (run row17503Orientation.signs 30 0x8420429682a5a285648282406420429692a4a980428064a982a5a285608482544081904184a0a9804280a08442814081904184a04210a084408184a0) = box17503_15_gram846_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8420429682a5a285648282406420429692a4a980428064a982a5a285608482544081904184a0a9804280a08442814081904184a04210a084408184a0 box17503_15_gram846_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8420429682a5a285648282406420429692a4a980428064a982a5a285608482544081904184a0a9804280a084 box17503_15_gram846_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8420429682a5a285648282406420429692a4a980428064a982a5a285 box17503_15_gram846_run16_eq (box17503_15_gram846_run24_eq)))

def box17503_15_gram846 : Tree 11 := .close 30 0x8420429682a5a285648282406420429692a4a980428064a982a5a285608482544081904184a0a9804280a08442814081904184a04210a084408184a0
private theorem box17503_15_gram846_checked : box17503_15_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram845_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram846_run (by decide +kernel)

private def box17503_15_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram845_right.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_15_gram847_run0 : Option (Grid 11) := box17503_15_gram847_run0Rows.map Grid.ofRows
private theorem box17503_15_gram847_run0_eq : (box17503_15_gram845_right.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_15_gram847_run0 := by decide +kernel

private theorem box17503_15_gram847_run : box17503_15_gram845_right.bind (run row17503Orientation.signs 1 0x82a5) = box17503_15_gram847_run0 :=
  box17503_15_gram847_run0_eq

private def box17503_15_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram847_run0 0 0 1 8 (34012996873812) false).map Grid.toRows)
private def box17503_15_gram847_left : Option (Grid 11) := box17503_15_gram847_leftRows.map Grid.ofRows
private theorem box17503_15_gram847_left_eq : splitChild? row17503Orientation.signs box17503_15_gram847_run0 0 0 1 8 (34012996873812) false = box17503_15_gram847_left := by decide +kernel

private def box17503_15_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram847_run0 0 0 1 8 (34012996873812) true).map Grid.toRows)
private def box17503_15_gram847_right : Option (Grid 11) := box17503_15_gram847_rightRows.map Grid.ofRows
private theorem box17503_15_gram847_right_eq : splitChild? row17503Orientation.signs box17503_15_gram847_run0 0 0 1 8 (34012996873812) true = box17503_15_gram847_right := by decide +kernel

private def box17503_15_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram847_left.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a0814081867192718431618021804310421060846183a04397814381728140818671804187318431))).map Grid.toRows)
private def box17503_15_gram848_run0 : Option (Grid 11) := box17503_15_gram848_run0Rows.map Grid.ofRows
private theorem box17503_15_gram848_run0_eq : (box17503_15_gram847_left.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a0814081867192718431618021804310421060846183a04397814381728140818671804187318431)) = box17503_15_gram848_run0 := by decide +kernel

private def box17503_15_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram848_run0.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a0814081867192718431618021804310421060846183a043))).map Grid.toRows)
private def box17503_15_gram848_run8 : Option (Grid 11) := box17503_15_gram848_run8Rows.map Grid.ofRows
private theorem box17503_15_gram848_run8_eq : (box17503_15_gram848_run0.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a0814081867192718431618021804310421060846183a043)) = box17503_15_gram848_run8 := by decide +kernel

private def box17503_15_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram848_run8.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a081408186719271))).map Grid.toRows)
private def box17503_15_gram848_run16 : Option (Grid 11) := box17503_15_gram848_run16Rows.map Grid.ofRows
private theorem box17503_15_gram848_run16_eq : (box17503_15_gram848_run8.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a081408186719271)) = box17503_15_gram848_run16 := by decide +kernel

private def box17503_15_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram848_run16.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a021308420431032104296218682a5a2856184))).map Grid.toRows)
private def box17503_15_gram848_run24 : Option (Grid 11) := box17503_15_gram848_run24Rows.map Grid.ofRows
private theorem box17503_15_gram848_run24_eq : (box17503_15_gram848_run16.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a021308420431032104296218682a5a2856184)) = box17503_15_gram848_run24 := by decide +kernel

private def box17503_15_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram848_run24.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a02130))).map Grid.toRows)
private def box17503_15_gram848_run32 : Option (Grid 11) := box17503_15_gram848_run32Rows.map Grid.ofRows
private theorem box17503_15_gram848_run32_eq : (box17503_15_gram848_run24.bind (run row17503Orientation.signs 8 0x86428432648142818261862184a02130)) = box17503_15_gram848_run32 := by decide +kernel

private theorem box17503_15_gram848_run : box17503_15_gram847_left.bind (run row17503Orientation.signs 40 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a0814081867192718431618021804310421060846183a04397814381728140818671804187318431) = box17503_15_gram848_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a0814081867192718431618021804310421060846183a04397814381728140818671804187318431 box17503_15_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a0814081867192718431618021804310421060846183a043 box17503_15_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a081408186719271 box17503_15_gram848_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x86428432648142818261862184a021308420431032104296218682a5a2856184 box17503_15_gram848_run24_eq (box17503_15_gram848_run32_eq))))

def box17503_15_gram848 : Tree 11 := .close 40 0x86428432648142818261862184a021308420431032104296218682a5a28561848254618264814281a0814081867192718431618021804310421060846183a04397814381728140818671804187318431
private theorem box17503_15_gram848_checked : box17503_15_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram847_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram848_run (by decide +kernel)

private def box17503_15_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram847_right.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285608482544281a08140818671a04121806120421084a190814081873180312180))).map Grid.toRows)
private def box17503_15_gram849_run0 : Option (Grid 11) := box17503_15_gram849_run0Rows.map Grid.ofRows
private theorem box17503_15_gram849_run0_eq : (box17503_15_gram847_right.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285608482544281a08140818671a04121806120421084a190814081873180312180)) = box17503_15_gram849_run0 := by decide +kernel

private def box17503_15_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram849_run0.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285608482544281a08140818671a0412180))).map Grid.toRows)
private def box17503_15_gram849_run8 : Option (Grid 11) := box17503_15_gram849_run8Rows.map Grid.ofRows
private theorem box17503_15_gram849_run8_eq : (box17503_15_gram849_run0.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285608482544281a08140818671a0412180)) = box17503_15_gram849_run8 := by decide +kernel

private def box17503_15_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram849_run8.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285))).map Grid.toRows)
private def box17503_15_gram849_run16 : Option (Grid 11) := box17503_15_gram849_run16Rows.map Grid.ofRows
private theorem box17503_15_gram849_run16_eq : (box17503_15_gram849_run8.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285)) = box17503_15_gram849_run16 := by decide +kernel

private def box17503_15_gram849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram849_run16.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a0))).map Grid.toRows)
private def box17503_15_gram849_run24 : Option (Grid 11) := box17503_15_gram849_run24Rows.map Grid.ofRows
private theorem box17503_15_gram849_run24_eq : (box17503_15_gram849_run16.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a0)) = box17503_15_gram849_run24 := by decide +kernel

private def box17503_15_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram849_run24.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5))).map Grid.toRows)
private def box17503_15_gram849_run32 : Option (Grid 11) := box17503_15_gram849_run32Rows.map Grid.ofRows
private theorem box17503_15_gram849_run32_eq : (box17503_15_gram849_run24.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5)) = box17503_15_gram849_run32 := by decide +kernel

private def box17503_15_gram849_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram849_run32.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a2))).map Grid.toRows)
private def box17503_15_gram849_run40 : Option (Grid 11) := box17503_15_gram849_run40Rows.map Grid.ofRows
private theorem box17503_15_gram849_run40_eq : (box17503_15_gram849_run32.bind (run row17503Orientation.signs 8 0x84628621218082406140214084206420429682a5a2856194609491a2)) = box17503_15_gram849_run40 := by decide +kernel

private def box17503_15_gram849_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram849_run40.bind (run row17503Orientation.signs 6 0x846286212180824061402140))).map Grid.toRows)
private def box17503_15_gram849_run48 : Option (Grid 11) := box17503_15_gram849_run48Rows.map Grid.ofRows
private theorem box17503_15_gram849_run48_eq : (box17503_15_gram849_run40.bind (run row17503Orientation.signs 6 0x846286212180824061402140)) = box17503_15_gram849_run48 := by decide +kernel

private theorem box17503_15_gram849_run : box17503_15_gram847_right.bind (run row17503Orientation.signs 54 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285608482544281a08140818671a04121806120421084a190814081873180312180) = box17503_15_gram849_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285608482544281a08140818671a04121806120421084a190814081873180312180 box17503_15_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285608482544281a08140818671a0412180 box17503_15_gram849_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285 box17503_15_gram849_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a0 box17503_15_gram849_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5 box17503_15_gram849_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x84628621218082406140214084206420429682a5a2856194609491a2 box17503_15_gram849_run40_eq (box17503_15_gram849_run48_eq))))))

def box17503_15_gram849 : Tree 11 := .close 54 0x84628621218082406140214084206420429682a5a2856194609491a290a292a182a042802180a940642082a5a2856084906292a1a2814081867184a082a042a0a98042802180612082a5a285608482544281a08140818671a04121806120421084a190814081873180312180
private theorem box17503_15_gram849_checked : box17503_15_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram847_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram849_run (by decide +kernel)

def box17503_15_gram847 : Tree 11 := .split 1 0x82a5 1 8 (34012996873812) box17503_15_gram848 box17503_15_gram849
private theorem box17503_15_gram847_checked : box17503_15_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram845_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram847_run box17503_15_gram847_left_eq box17503_15_gram847_right_eq box17503_15_gram848_checked box17503_15_gram849_checked

def box17503_15_gram845 : Tree 11 := .split 6 0xa04190414310408191a484a1 8 10 (-176538294099918) box17503_15_gram846 box17503_15_gram847
private theorem box17503_15_gram845_checked : box17503_15_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram841_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram845_run box17503_15_gram845_left_eq box17503_15_gram845_right_eq box17503_15_gram846_checked box17503_15_gram847_checked

def box17503_15_gram841 : Tree 11 := .split 4 0x6183867187312180 1 10 (127423732327198) box17503_15_gram842 box17503_15_gram845
private theorem box17503_15_gram841_checked : box17503_15_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram840_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram841_run box17503_15_gram841_left_eq box17503_15_gram841_right_eq box17503_15_gram842_checked box17503_15_gram845_checked

private def box17503_15_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram840_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram850_run0 : Option (Grid 11) := box17503_15_gram850_run0Rows.map Grid.ofRows
private theorem box17503_15_gram850_run0_eq : (box17503_15_gram840_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram850_run0 := by decide +kernel

private theorem box17503_15_gram850_run : box17503_15_gram840_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram850_run0 :=
  box17503_15_gram850_run0_eq

private def box17503_15_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram850_run0 0 0 1 10 (127423732327198) false).map Grid.toRows)
private def box17503_15_gram850_left : Option (Grid 11) := box17503_15_gram850_leftRows.map Grid.ofRows
private theorem box17503_15_gram850_left_eq : splitChild? row17503Orientation.signs box17503_15_gram850_run0 0 0 1 10 (127423732327198) false = box17503_15_gram850_left := by decide +kernel

private def box17503_15_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram850_run0 0 0 1 10 (127423732327198) true).map Grid.toRows)
private def box17503_15_gram850_right : Option (Grid 11) := box17503_15_gram850_rightRows.map Grid.ofRows
private theorem box17503_15_gram850_right_eq : splitChild? row17503Orientation.signs box17503_15_gram850_run0 0 0 1 10 (127423732327198) true = box17503_15_gram850_right := by decide +kernel

private def box17503_15_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram850_left.bind (run row17503Orientation.signs 5 0x904184a0a041408184a1))).map Grid.toRows)
private def box17503_15_gram851_run0 : Option (Grid 11) := box17503_15_gram851_run0Rows.map Grid.ofRows
private theorem box17503_15_gram851_run0_eq : (box17503_15_gram850_left.bind (run row17503Orientation.signs 5 0x904184a0a041408184a1)) = box17503_15_gram851_run0 := by decide +kernel

private theorem box17503_15_gram851_run : box17503_15_gram850_left.bind (run row17503Orientation.signs 5 0x904184a0a041408184a1) = box17503_15_gram851_run0 :=
  box17503_15_gram851_run0_eq

private def box17503_15_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram851_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram851_left : Option (Grid 11) := box17503_15_gram851_leftRows.map Grid.ofRows
private theorem box17503_15_gram851_left_eq : splitChild? row17503Orientation.signs box17503_15_gram851_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram851_left := by decide +kernel

private def box17503_15_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram851_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram851_right : Option (Grid 11) := box17503_15_gram851_rightRows.map Grid.ofRows
private theorem box17503_15_gram851_right_eq : splitChild? row17503Orientation.signs box17503_15_gram851_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram851_right := by decide +kernel

private def box17503_15_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram851_left.bind (run row17503Orientation.signs 2 0x91a884a0))).map Grid.toRows)
private def box17503_15_gram852_run0 : Option (Grid 11) := box17503_15_gram852_run0Rows.map Grid.ofRows
private theorem box17503_15_gram852_run0_eq : (box17503_15_gram851_left.bind (run row17503Orientation.signs 2 0x91a884a0)) = box17503_15_gram852_run0 := by decide +kernel

private theorem box17503_15_gram852_run : box17503_15_gram851_left.bind (run row17503Orientation.signs 2 0x91a884a0) = box17503_15_gram852_run0 :=
  box17503_15_gram852_run0_eq

private def box17503_15_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram852_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram852_left : Option (Grid 11) := box17503_15_gram852_leftRows.map Grid.ofRows
private theorem box17503_15_gram852_left_eq : splitChild? row17503Orientation.signs box17503_15_gram852_run0 0 0 1 8 (81750876334516) false = box17503_15_gram852_left := by decide +kernel

private def box17503_15_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram852_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram852_right : Option (Grid 11) := box17503_15_gram852_rightRows.map Grid.ofRows
private theorem box17503_15_gram852_right_eq : splitChild? row17503Orientation.signs box17503_15_gram852_run0 0 0 1 8 (81750876334516) true = box17503_15_gram852_right := by decide +kernel

private def box17503_15_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram852_left.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240429682a5a28592a49184825484a0a980428064a982a5a28590848254a04184a0a98042804210a084a0819081408180312180))).map Grid.toRows)
private def box17503_15_gram853_run0 : Option (Grid 11) := box17503_15_gram853_run0Rows.map Grid.ofRows
private theorem box17503_15_gram853_run0_eq : (box17503_15_gram852_left.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240429682a5a28592a49184825484a0a980428064a982a5a28590848254a04184a0a98042804210a084a0819081408180312180)) = box17503_15_gram853_run0 := by decide +kernel

private def box17503_15_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram853_run0.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240429682a5a28592a49184825484a0a980428064a982a5a28590848254a04184a0a980))).map Grid.toRows)
private def box17503_15_gram853_run8 : Option (Grid 11) := box17503_15_gram853_run8Rows.map Grid.ofRows
private theorem box17503_15_gram853_run8_eq : (box17503_15_gram853_run0.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240429682a5a28592a49184825484a0a980428064a982a5a28590848254a04184a0a980)) = box17503_15_gram853_run8 := by decide +kernel

private def box17503_15_gram853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram853_run8.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240429682a5a28592a49184825484a0a9804280))).map Grid.toRows)
private def box17503_15_gram853_run16 : Option (Grid 11) := box17503_15_gram853_run16Rows.map Grid.ofRows
private theorem box17503_15_gram853_run16_eq : (box17503_15_gram853_run8.bind (run row17503Orientation.signs 8 0x8692864292a1428021808240429682a5a28592a49184825484a0a9804280)) = box17503_15_gram853_run16 := by decide +kernel

private def box17503_15_gram853_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram853_run16.bind (run row17503Orientation.signs 7 0x8692864292a14280218082404296))).map Grid.toRows)
private def box17503_15_gram853_run24 : Option (Grid 11) := box17503_15_gram853_run24Rows.map Grid.ofRows
private theorem box17503_15_gram853_run24_eq : (box17503_15_gram853_run16.bind (run row17503Orientation.signs 7 0x8692864292a14280218082404296)) = box17503_15_gram853_run24 := by decide +kernel

private theorem box17503_15_gram853_run : box17503_15_gram852_left.bind (run row17503Orientation.signs 31 0x8692864292a1428021808240429682a5a28592a49184825484a0a980428064a982a5a28590848254a04184a0a98042804210a084a0819081408180312180) = box17503_15_gram853_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8692864292a1428021808240429682a5a28592a49184825484a0a980428064a982a5a28590848254a04184a0a98042804210a084a0819081408180312180 box17503_15_gram853_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8692864292a1428021808240429682a5a28592a49184825484a0a980428064a982a5a28590848254a04184a0a980 box17503_15_gram853_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8692864292a1428021808240429682a5a28592a49184825484a0a9804280 box17503_15_gram853_run16_eq (box17503_15_gram853_run24_eq)))

def box17503_15_gram853 : Tree 11 := .close 31 0x8692864292a1428021808240429682a5a28592a49184825484a0a980428064a982a5a28590848254a04184a0a98042804210a084a0819081408180312180
private theorem box17503_15_gram853_checked : box17503_15_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram852_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram853_run (by decide +kernel)

private def box17503_15_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram852_right.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031))).map Grid.toRows)
private def box17503_15_gram854_run0 : Option (Grid 11) := box17503_15_gram854_run0Rows.map Grid.ofRows
private theorem box17503_15_gram854_run0_eq : (box17503_15_gram852_right.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031)) = box17503_15_gram854_run0 := by decide +kernel

private def box17503_15_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram854_run0.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a285825492a1428064a9a9804281))).map Grid.toRows)
private def box17503_15_gram854_run8 : Option (Grid 11) := box17503_15_gram854_run8Rows.map Grid.ofRows
private theorem box17503_15_gram854_run8_eq : (box17503_15_gram854_run0.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a285825492a1428064a9a9804281)) = box17503_15_gram854_run8 := by decide +kernel

private def box17503_15_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram854_run8.bind (run row17503Orientation.signs 5 0x42966482428082404296))).map Grid.toRows)
private def box17503_15_gram854_run16 : Option (Grid 11) := box17503_15_gram854_run16Rows.map Grid.ofRows
private theorem box17503_15_gram854_run16_eq : (box17503_15_gram854_run8.bind (run row17503Orientation.signs 5 0x42966482428082404296)) = box17503_15_gram854_run16 := by decide +kernel

private theorem box17503_15_gram854_run : box17503_15_gram852_right.bind (run row17503Orientation.signs 21 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031) = box17503_15_gram854_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031 box17503_15_gram854_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4296648242808240429682a5a285825492a1428064a9a9804281 box17503_15_gram854_run8_eq (box17503_15_gram854_run16_eq))

def box17503_15_gram854 : Tree 11 := .close 21 0x4296648242808240429682a5a285825492a1428064a9a9804281908184a042a0218091a8a08140818031
private theorem box17503_15_gram854_checked : box17503_15_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram852_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram854_run (by decide +kernel)

def box17503_15_gram852 : Tree 11 := .split 2 0x91a884a0 1 8 (81750876334516) box17503_15_gram853 box17503_15_gram854
private theorem box17503_15_gram852_checked : box17503_15_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram851_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram852_run box17503_15_gram852_left_eq box17503_15_gram852_right_eq box17503_15_gram853_checked box17503_15_gram854_checked

private def box17503_15_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram851_right.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_15_gram855_run0 : Option (Grid 11) := box17503_15_gram855_run0Rows.map Grid.ofRows
private theorem box17503_15_gram855_run0_eq : (box17503_15_gram851_right.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_15_gram855_run0 := by decide +kernel

private theorem box17503_15_gram855_run : box17503_15_gram851_right.bind (run row17503Orientation.signs 1 0x82a5) = box17503_15_gram855_run0 :=
  box17503_15_gram855_run0_eq

private def box17503_15_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram855_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram855_left : Option (Grid 11) := box17503_15_gram855_leftRows.map Grid.ofRows
private theorem box17503_15_gram855_left_eq : splitChild? row17503Orientation.signs box17503_15_gram855_run0 0 0 1 8 (81750876334516) false = box17503_15_gram855_left := by decide +kernel

private def box17503_15_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram855_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram855_right : Option (Grid 11) := box17503_15_gram855_rightRows.map Grid.ofRows
private theorem box17503_15_gram855_right_eq : splitChild? row17503Orientation.signs box17503_15_gram855_run0 0 0 1 8 (81750876334516) true = box17503_15_gram855_right := by decide +kernel

private def box17503_15_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram855_left.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a042a082a5a285918490848254408184a04280421050a884a1a081408180312180))).map Grid.toRows)
private def box17503_15_gram856_run0 : Option (Grid 11) := box17503_15_gram856_run0Rows.map Grid.ofRows
private theorem box17503_15_gram856_run0_eq : (box17503_15_gram855_left.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a042a082a5a285918490848254408184a04280421050a884a1a081408180312180)) = box17503_15_gram856_run0 := by decide +kernel

private def box17503_15_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram856_run0.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a042a082a5a285918490848254408184a0))).map Grid.toRows)
private def box17503_15_gram856_run8 : Option (Grid 11) := box17503_15_gram856_run8Rows.map Grid.ofRows
private theorem box17503_15_gram856_run8_eq : (box17503_15_gram856_run0.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a042a082a5a285918490848254408184a0)) = box17503_15_gram856_run8 := by decide +kernel

private def box17503_15_gram856_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram856_run8.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a0))).map Grid.toRows)
private def box17503_15_gram856_run16 : Option (Grid 11) := box17503_15_gram856_run16Rows.map Grid.ofRows
private theorem box17503_15_gram856_run16_eq : (box17503_15_gram856_run8.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a0)) = box17503_15_gram856_run16 := by decide +kernel

private def box17503_15_gram856_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram856_run16.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0))).map Grid.toRows)
private def box17503_15_gram856_run24 : Option (Grid 11) := box17503_15_gram856_run24Rows.map Grid.ofRows
private theorem box17503_15_gram856_run24_eq : (box17503_15_gram856_run16.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0)) = box17503_15_gram856_run24 := by decide +kernel

private def box17503_15_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram856_run24.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296))).map Grid.toRows)
private def box17503_15_gram856_run32 : Option (Grid 11) := box17503_15_gram856_run32Rows.map Grid.ofRows
private theorem box17503_15_gram856_run32_eq : (box17503_15_gram856_run24.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296)) = box17503_15_gram856_run32 := by decide +kernel

private def box17503_15_gram856_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram856_run32.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481))).map Grid.toRows)
private def box17503_15_gram856_run40 : Option (Grid 11) := box17503_15_gram856_run40Rows.map Grid.ofRows
private theorem box17503_15_gram856_run40_eq : (box17503_15_gram856_run32.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481)) = box17503_15_gram856_run40 := by decide +kernel

private def box17503_15_gram856_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram856_run40.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5))).map Grid.toRows)
private def box17503_15_gram856_run48 : Option (Grid 11) := box17503_15_gram856_run48Rows.map Grid.ofRows
private theorem box17503_15_gram856_run48_eq : (box17503_15_gram856_run40.bind (run row17503Orientation.signs 8 0x864284906480428082408620427682a5)) = box17503_15_gram856_run48 := by decide +kernel

private theorem box17503_15_gram856_run : box17503_15_gram855_left.bind (run row17503Orientation.signs 56 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a042a082a5a285918490848254408184a04280421050a884a1a081408180312180) = box17503_15_gram856_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a042a082a5a285918490848254408184a04280421050a884a1a081408180312180 box17503_15_gram856_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a042a082a5a285918490848254408184a0 box17503_15_gram856_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a0 box17503_15_gram856_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0 box17503_15_gram856_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296 box17503_15_gram856_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x864284906480428082408620427682a5a285608490a28692605274a172a17481 box17503_15_gram856_run40_eq (box17503_15_gram856_run48_eq))))))

def box17503_15_gram856 : Tree 11 := .close 56 0x864284906480428082408620427682a5a285608490a28692605274a172a17481408184a092a082a08490a94064207296a285608490a28692a082508292a182a0a9804280218082a5a2859081904182a042a082a5a285918490848254408184a04280421050a884a1a081408180312180
private theorem box17503_15_gram856_checked : box17503_15_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram855_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram856_run (by decide +kernel)

private def box17503_15_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram855_right.bind (run row17503Orientation.signs 8 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0a28582a0a28582a0a28582a0a28582544280421084a0a9802180a08140818031))).map Grid.toRows)
private def box17503_15_gram857_run0 : Option (Grid 11) := box17503_15_gram857_run0Rows.map Grid.ofRows
private theorem box17503_15_gram857_run0_eq : (box17503_15_gram855_right.bind (run row17503Orientation.signs 8 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0a28582a0a28582a0a28582a0a28582544280421084a0a9802180a08140818031)) = box17503_15_gram857_run0 := by decide +kernel

private def box17503_15_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram857_run0.bind (run row17503Orientation.signs 8 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0a28582a0a28582a0a28582a0a2858254))).map Grid.toRows)
private def box17503_15_gram857_run8 : Option (Grid 11) := box17503_15_gram857_run8Rows.map Grid.ofRows
private theorem box17503_15_gram857_run8_eq : (box17503_15_gram857_run0.bind (run row17503Orientation.signs 8 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0a28582a0a28582a0a28582a0a2858254)) = box17503_15_gram857_run8 := by decide +kernel

private def box17503_15_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram857_run8.bind (run row17503Orientation.signs 8 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0))).map Grid.toRows)
private def box17503_15_gram857_run16 : Option (Grid 11) := box17503_15_gram857_run16Rows.map Grid.ofRows
private theorem box17503_15_gram857_run16_eq : (box17503_15_gram857_run8.bind (run row17503Orientation.signs 8 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0)) = box17503_15_gram857_run16 := by decide +kernel

private def box17503_15_gram857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram857_run16.bind (run row17503Orientation.signs 4 0x82a5a28591a282a0))).map Grid.toRows)
private def box17503_15_gram857_run24 : Option (Grid 11) := box17503_15_gram857_run24Rows.map Grid.ofRows
private theorem box17503_15_gram857_run24_eq : (box17503_15_gram857_run16.bind (run row17503Orientation.signs 4 0x82a5a28591a282a0)) = box17503_15_gram857_run24 := by decide +kernel

private theorem box17503_15_gram857_run : box17503_15_gram855_right.bind (run row17503Orientation.signs 28 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0a28582a0a28582a0a28582a0a28582544280421084a0a9802180a08140818031) = box17503_15_gram857_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0a28582a0a28582a0a28582a0a28582544280421084a0a9802180a08140818031 box17503_15_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0a28582a0a28582a0a28582a0a2858254 box17503_15_gram857_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0 box17503_15_gram857_run16_eq (box17503_15_gram857_run24_eq)))

private def box17503_15_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram857_run24 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram857_left : Option (Grid 11) := box17503_15_gram857_leftRows.map Grid.ofRows
private theorem box17503_15_gram857_left_eq : splitChild? row17503Orientation.signs box17503_15_gram857_run24 0 0 1 10 (115145091884018) false = box17503_15_gram857_left := by decide +kernel

private def box17503_15_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram857_run24 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram857_right : Option (Grid 11) := box17503_15_gram857_rightRows.map Grid.ofRows
private theorem box17503_15_gram857_right_eq : splitChild? row17503Orientation.signs box17503_15_gram857_run24 0 0 1 10 (115145091884018) true = box17503_15_gram857_right := by decide +kernel

private def box17503_15_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram857_left.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a184a0648082a5a2858692605292a182a0a980218050a882a5a285a08282a1a0812180))).map Grid.toRows)
private def box17503_15_gram858_run0 : Option (Grid 11) := box17503_15_gram858_run0Rows.map Grid.ofRows
private theorem box17503_15_gram858_run0_eq : (box17503_15_gram857_left.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a184a0648082a5a2858692605292a182a0a980218050a882a5a285a08282a1a0812180)) = box17503_15_gram858_run0 := by decide +kernel

private def box17503_15_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram858_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a184a0648082a5a2858692605292a182a0a980))).map Grid.toRows)
private def box17503_15_gram858_run8 : Option (Grid 11) := box17503_15_gram858_run8Rows.map Grid.ofRows
private theorem box17503_15_gram858_run8_eq : (box17503_15_gram858_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a184a0648082a5a2858692605292a182a0a980)) = box17503_15_gram858_run8 := by decide +kernel

private def box17503_15_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram858_run8.bind (run row17503Orientation.signs 7 0x2176619491a2648272a142a184a0))).map Grid.toRows)
private def box17503_15_gram858_run16 : Option (Grid 11) := box17503_15_gram858_run16Rows.map Grid.ofRows
private theorem box17503_15_gram858_run16_eq : (box17503_15_gram858_run8.bind (run row17503Orientation.signs 7 0x2176619491a2648272a142a184a0)) = box17503_15_gram858_run16 := by decide +kernel

private theorem box17503_15_gram858_run : box17503_15_gram857_left.bind (run row17503Orientation.signs 23 0x2176619491a2648272a142a184a0648082a5a2858692605292a182a0a980218050a882a5a285a08282a1a0812180) = box17503_15_gram858_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x2176619491a2648272a142a184a0648082a5a2858692605292a182a0a980218050a882a5a285a08282a1a0812180 box17503_15_gram858_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619491a2648272a142a184a0648082a5a2858692605292a182a0a980 box17503_15_gram858_run8_eq (box17503_15_gram858_run16_eq))

def box17503_15_gram858 : Tree 11 := .close 23 0x2176619491a2648272a142a184a0648082a5a2858692605292a182a0a980218050a882a5a285a08282a1a0812180
private theorem box17503_15_gram858_checked : box17503_15_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram857_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram858_run (by decide +kernel)

private def box17503_15_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram857_right.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2a692605292a1a980218050a882a5a28591a2908182a0a98091a4a08290a1a081))).map Grid.toRows)
private def box17503_15_gram859_run0 : Option (Grid 11) := box17503_15_gram859_run0Rows.map Grid.ofRows
private theorem box17503_15_gram859_run0_eq : (box17503_15_gram857_right.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2a692605292a1a980218050a882a5a28591a2908182a0a98091a4a08290a1a081)) = box17503_15_gram859_run0 := by decide +kernel

private def box17503_15_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram859_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2a692605292a1a980218050a882a5a285))).map Grid.toRows)
private def box17503_15_gram859_run8 : Option (Grid 11) := box17503_15_gram859_run8Rows.map Grid.ofRows
private theorem box17503_15_gram859_run8_eq : (box17503_15_gram859_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2a692605292a1a980218050a882a5a285)) = box17503_15_gram859_run8 := by decide +kernel

private def box17503_15_gram859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram859_run8.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2))).map Grid.toRows)
private def box17503_15_gram859_run16 : Option (Grid 11) := box17503_15_gram859_run16Rows.map Grid.ofRows
private theorem box17503_15_gram859_run16_eq : (box17503_15_gram859_run8.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2)) = box17503_15_gram859_run16 := by decide +kernel

private def box17503_15_gram859_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram859_run16.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240))).map Grid.toRows)
private def box17503_15_gram859_run24 : Option (Grid 11) := box17503_15_gram859_run24Rows.map Grid.ofRows
private theorem box17503_15_gram859_run24_eq : (box17503_15_gram859_run16.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240)) = box17503_15_gram859_run24 := by decide +kernel

private def box17503_15_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram859_run24.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a2858692))).map Grid.toRows)
private def box17503_15_gram859_run32 : Option (Grid 11) := box17503_15_gram859_run32Rows.map Grid.ofRows
private theorem box17503_15_gram859_run32_eq : (box17503_15_gram859_run24.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121808240427682a5a2858692)) = box17503_15_gram859_run32 := by decide +kernel

private def box17503_15_gram859_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram859_run32.bind (run row17503Orientation.signs 4 0x2176619491a26482))).map Grid.toRows)
private def box17503_15_gram859_run40 : Option (Grid 11) := box17503_15_gram859_run40Rows.map Grid.ofRows
private theorem box17503_15_gram859_run40_eq : (box17503_15_gram859_run32.bind (run row17503Orientation.signs 4 0x2176619491a26482)) = box17503_15_gram859_run40 := by decide +kernel

private theorem box17503_15_gram859_run : box17503_15_gram857_right.bind (run row17503Orientation.signs 44 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2a692605292a1a980218050a882a5a28591a2908182a0a98091a4a08290a1a081) = box17503_15_gram859_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2a692605292a1a980218050a882a5a28591a2908182a0a98091a4a08290a1a081 box17503_15_gram859_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2a692605292a1a980218050a882a5a285 box17503_15_gram859_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2 box17503_15_gram859_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240 box17503_15_gram859_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x2176619491a2648272a142a121808240427682a5a2858692 box17503_15_gram859_run32_eq (box17503_15_gram859_run40_eq)))))

def box17503_15_gram859 : Tree 11 := .close 44 0x2176619491a2648272a142a121808240427682a5a285869274a192a172a174817261849021808240612072964296619490a2908164a991a2a692605292a1a980218050a882a5a28591a2908182a0a98091a4a08290a1a081
private theorem box17503_15_gram859_checked : box17503_15_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram857_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram859_run (by decide +kernel)

def box17503_15_gram857 : Tree 11 := .split 28 0x82a5a28591a282a02180a28582a0a28582a082a5a28582a0a28582a0a28582a0a28582a0a28582544280421084a0a9802180a08140818031 1 10 (115145091884018) box17503_15_gram858 box17503_15_gram859
private theorem box17503_15_gram857_checked : box17503_15_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram855_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram857_run box17503_15_gram857_left_eq box17503_15_gram857_right_eq box17503_15_gram858_checked box17503_15_gram859_checked

def box17503_15_gram855 : Tree 11 := .split 1 0x82a5 1 8 (81750876334516) box17503_15_gram856 box17503_15_gram857
private theorem box17503_15_gram855_checked : box17503_15_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram851_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram855_run box17503_15_gram855_left_eq box17503_15_gram855_right_eq box17503_15_gram856_checked box17503_15_gram857_checked

def box17503_15_gram851 : Tree 11 := .split 5 0x904184a0a041408184a1 8 10 (-176538294099918) box17503_15_gram852 box17503_15_gram855
private theorem box17503_15_gram851_checked : box17503_15_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram850_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram851_run box17503_15_gram851_left_eq box17503_15_gram851_right_eq box17503_15_gram852_checked box17503_15_gram855_checked

private def box17503_15_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram850_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1))).map Grid.toRows)
private def box17503_15_gram860_run0 : Option (Grid 11) := box17503_15_gram860_run0Rows.map Grid.ofRows
private theorem box17503_15_gram860_run0_eq : (box17503_15_gram850_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1)) = box17503_15_gram860_run0 := by decide +kernel

private theorem box17503_15_gram860_run : box17503_15_gram850_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1) = box17503_15_gram860_run0 :=
  box17503_15_gram860_run0_eq

private def box17503_15_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram860_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram860_left : Option (Grid 11) := box17503_15_gram860_leftRows.map Grid.ofRows
private theorem box17503_15_gram860_left_eq : splitChild? row17503Orientation.signs box17503_15_gram860_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram860_left := by decide +kernel

private def box17503_15_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram860_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram860_right : Option (Grid 11) := box17503_15_gram860_rightRows.map Grid.ofRows
private theorem box17503_15_gram860_right_eq : splitChild? row17503Orientation.signs box17503_15_gram860_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram860_right := by decide +kernel

private def box17503_15_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram860_left.bind (run row17503Orientation.signs 8 0x619464a9a980a084908184a091a8a08487a1408184a0))).map Grid.toRows)
private def box17503_15_gram861_run0 : Option (Grid 11) := box17503_15_gram861_run0Rows.map Grid.ofRows
private theorem box17503_15_gram861_run0_eq : (box17503_15_gram860_left.bind (run row17503Orientation.signs 8 0x619464a9a980a084908184a091a8a08487a1408184a0)) = box17503_15_gram861_run0 := by decide +kernel

private def box17503_15_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram861_run0.bind (run row17503Orientation.signs 3 0x619464a9a980))).map Grid.toRows)
private def box17503_15_gram861_run8 : Option (Grid 11) := box17503_15_gram861_run8Rows.map Grid.ofRows
private theorem box17503_15_gram861_run8_eq : (box17503_15_gram861_run0.bind (run row17503Orientation.signs 3 0x619464a9a980)) = box17503_15_gram861_run8 := by decide +kernel

private theorem box17503_15_gram861_run : box17503_15_gram860_left.bind (run row17503Orientation.signs 11 0x619464a9a980a084908184a091a8a08487a1408184a0) = box17503_15_gram861_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a9a980a084908184a091a8a08487a1408184a0 box17503_15_gram861_run0_eq (box17503_15_gram861_run8_eq)

private def box17503_15_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram861_run8 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram861_left : Option (Grid 11) := box17503_15_gram861_leftRows.map Grid.ofRows
private theorem box17503_15_gram861_left_eq : splitChild? row17503Orientation.signs box17503_15_gram861_run8 0 0 1 8 (81750876334516) false = box17503_15_gram861_left := by decide +kernel

private def box17503_15_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram861_run8 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram861_right : Option (Grid 11) := box17503_15_gram861_rightRows.map Grid.ofRows
private theorem box17503_15_gram861_right_eq : splitChild? row17503Orientation.signs box17503_15_gram861_run8 0 0 1 8 (81750876334516) true = box17503_15_gram861_right := by decide +kernel

private def box17503_15_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram861_left.bind (run row17503Orientation.signs 8 0x429664829281428082404210429692a14081867180312180))).map Grid.toRows)
private def box17503_15_gram862_run0 : Option (Grid 11) := box17503_15_gram862_run0Rows.map Grid.ofRows
private theorem box17503_15_gram862_run0_eq : (box17503_15_gram861_left.bind (run row17503Orientation.signs 8 0x429664829281428082404210429692a14081867180312180)) = box17503_15_gram862_run0 := by decide +kernel

private def box17503_15_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram862_run0.bind (run row17503Orientation.signs 4 0x4296648292814280))).map Grid.toRows)
private def box17503_15_gram862_run8 : Option (Grid 11) := box17503_15_gram862_run8Rows.map Grid.ofRows
private theorem box17503_15_gram862_run8_eq : (box17503_15_gram862_run0.bind (run row17503Orientation.signs 4 0x4296648292814280)) = box17503_15_gram862_run8 := by decide +kernel

private theorem box17503_15_gram862_run : box17503_15_gram861_left.bind (run row17503Orientation.signs 12 0x429664829281428082404210429692a14081867180312180) = box17503_15_gram862_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x429664829281428082404210429692a14081867180312180 box17503_15_gram862_run0_eq (box17503_15_gram862_run8_eq)

def box17503_15_gram862 : Tree 11 := .close 12 0x429664829281428082404210429692a14081867180312180
private theorem box17503_15_gram862_checked : box17503_15_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram861_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram862_run (by decide +kernel)

private def box17503_15_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram861_right.bind (run row17503Orientation.signs 8 0x86212180824081a9429682a5a28561944281408186718271726192a042a0a980218061a991a890a8a098718387a184a1a08190818031))).map Grid.toRows)
private def box17503_15_gram863_run0 : Option (Grid 11) := box17503_15_gram863_run0Rows.map Grid.ofRows
private theorem box17503_15_gram863_run0_eq : (box17503_15_gram861_right.bind (run row17503Orientation.signs 8 0x86212180824081a9429682a5a28561944281408186718271726192a042a0a980218061a991a890a8a098718387a184a1a08190818031)) = box17503_15_gram863_run0 := by decide +kernel

private def box17503_15_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram863_run0.bind (run row17503Orientation.signs 8 0x86212180824081a9429682a5a28561944281408186718271726192a042a0a980218061a991a8))).map Grid.toRows)
private def box17503_15_gram863_run8 : Option (Grid 11) := box17503_15_gram863_run8Rows.map Grid.ofRows
private theorem box17503_15_gram863_run8_eq : (box17503_15_gram863_run0.bind (run row17503Orientation.signs 8 0x86212180824081a9429682a5a28561944281408186718271726192a042a0a980218061a991a8)) = box17503_15_gram863_run8 := by decide +kernel

private def box17503_15_gram863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram863_run8.bind (run row17503Orientation.signs 8 0x86212180824081a9429682a5a2856194428140818671))).map Grid.toRows)
private def box17503_15_gram863_run16 : Option (Grid 11) := box17503_15_gram863_run16Rows.map Grid.ofRows
private theorem box17503_15_gram863_run16_eq : (box17503_15_gram863_run8.bind (run row17503Orientation.signs 8 0x86212180824081a9429682a5a2856194428140818671)) = box17503_15_gram863_run16 := by decide +kernel

private def box17503_15_gram863_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram863_run16.bind (run row17503Orientation.signs 3 0x862121808240))).map Grid.toRows)
private def box17503_15_gram863_run24 : Option (Grid 11) := box17503_15_gram863_run24Rows.map Grid.ofRows
private theorem box17503_15_gram863_run24_eq : (box17503_15_gram863_run16.bind (run row17503Orientation.signs 3 0x862121808240)) = box17503_15_gram863_run24 := by decide +kernel

private theorem box17503_15_gram863_run : box17503_15_gram861_right.bind (run row17503Orientation.signs 27 0x86212180824081a9429682a5a28561944281408186718271726192a042a0a980218061a991a890a8a098718387a184a1a08190818031) = box17503_15_gram863_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x86212180824081a9429682a5a28561944281408186718271726192a042a0a980218061a991a890a8a098718387a184a1a08190818031 box17503_15_gram863_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x86212180824081a9429682a5a28561944281408186718271726192a042a0a980218061a991a8 box17503_15_gram863_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x86212180824081a9429682a5a2856194428140818671 box17503_15_gram863_run16_eq (box17503_15_gram863_run24_eq)))

def box17503_15_gram863 : Tree 11 := .close 27 0x86212180824081a9429682a5a28561944281408186718271726192a042a0a980218061a991a890a8a098718387a184a1a08190818031
private theorem box17503_15_gram863_checked : box17503_15_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram861_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram863_run (by decide +kernel)

def box17503_15_gram861 : Tree 11 := .split 11 0x619464a9a980a084908184a091a8a08487a1408184a0 1 8 (81750876334516) box17503_15_gram862 box17503_15_gram863
private theorem box17503_15_gram861_checked : box17503_15_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram860_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram861_run box17503_15_gram861_left_eq box17503_15_gram861_right_eq box17503_15_gram862_checked box17503_15_gram863_checked

private def box17503_15_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram860_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_15_gram864_run0 : Option (Grid 11) := box17503_15_gram864_run0Rows.map Grid.ofRows
private theorem box17503_15_gram864_run0_eq : (box17503_15_gram860_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_15_gram864_run0 := by decide +kernel

private theorem box17503_15_gram864_run : box17503_15_gram860_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_15_gram864_run0 :=
  box17503_15_gram864_run0_eq

private def box17503_15_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram864_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram864_left : Option (Grid 11) := box17503_15_gram864_leftRows.map Grid.ofRows
private theorem box17503_15_gram864_left_eq : splitChild? row17503Orientation.signs box17503_15_gram864_run0 0 0 1 8 (81750876334516) false = box17503_15_gram864_left := by decide +kernel

private def box17503_15_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram864_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram864_right : Option (Grid 11) := box17503_15_gram864_rightRows.map Grid.ofRows
private theorem box17503_15_gram864_right_eq : splitChild? row17503Orientation.signs box17503_15_gram864_run0 0 0 1 8 (81750876334516) true = box17503_15_gram864_right := by decide +kernel

private def box17503_15_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram864_left.bind (run row17503Orientation.signs 8 0x2180a285908482544280321082a5a385a2858254408184a04280218082a5a2854281a0814081a041421084a19081408180312180))).map Grid.toRows)
private def box17503_15_gram865_run0 : Option (Grid 11) := box17503_15_gram865_run0Rows.map Grid.ofRows
private theorem box17503_15_gram865_run0_eq : (box17503_15_gram864_left.bind (run row17503Orientation.signs 8 0x2180a285908482544280321082a5a385a2858254408184a04280218082a5a2854281a0814081a041421084a19081408180312180)) = box17503_15_gram865_run0 := by decide +kernel

private def box17503_15_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram865_run0.bind (run row17503Orientation.signs 8 0x2180a285908482544280321082a5a385a2858254408184a04280218082a5a2854281a081))).map Grid.toRows)
private def box17503_15_gram865_run8 : Option (Grid 11) := box17503_15_gram865_run8Rows.map Grid.ofRows
private theorem box17503_15_gram865_run8_eq : (box17503_15_gram865_run0.bind (run row17503Orientation.signs 8 0x2180a285908482544280321082a5a385a2858254408184a04280218082a5a2854281a081)) = box17503_15_gram865_run8 := by decide +kernel

private def box17503_15_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram865_run8.bind (run row17503Orientation.signs 8 0x2180a285908482544280321082a5a385a2858254))).map Grid.toRows)
private def box17503_15_gram865_run16 : Option (Grid 11) := box17503_15_gram865_run16Rows.map Grid.ofRows
private theorem box17503_15_gram865_run16_eq : (box17503_15_gram865_run8.bind (run row17503Orientation.signs 8 0x2180a285908482544280321082a5a385a2858254)) = box17503_15_gram865_run16 := by decide +kernel

private def box17503_15_gram865_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram865_run16.bind (run row17503Orientation.signs 2 0x2180a285))).map Grid.toRows)
private def box17503_15_gram865_run24 : Option (Grid 11) := box17503_15_gram865_run24Rows.map Grid.ofRows
private theorem box17503_15_gram865_run24_eq : (box17503_15_gram865_run16.bind (run row17503Orientation.signs 2 0x2180a285)) = box17503_15_gram865_run24 := by decide +kernel

private theorem box17503_15_gram865_run : box17503_15_gram864_left.bind (run row17503Orientation.signs 26 0x2180a285908482544280321082a5a385a2858254408184a04280218082a5a2854281a0814081a041421084a19081408180312180) = box17503_15_gram865_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x2180a285908482544280321082a5a385a2858254408184a04280218082a5a2854281a0814081a041421084a19081408180312180 box17503_15_gram865_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x2180a285908482544280321082a5a385a2858254408184a04280218082a5a2854281a081 box17503_15_gram865_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x2180a285908482544280321082a5a385a2858254 box17503_15_gram865_run16_eq (box17503_15_gram865_run24_eq)))

private def box17503_15_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram865_run24 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram865_left : Option (Grid 11) := box17503_15_gram865_leftRows.map Grid.ofRows
private theorem box17503_15_gram865_left_eq : splitChild? row17503Orientation.signs box17503_15_gram865_run24 0 0 1 10 (139702372770378) false = box17503_15_gram865_left := by decide +kernel

private def box17503_15_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram865_run24 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram865_right : Option (Grid 11) := box17503_15_gram865_rightRows.map Grid.ofRows
private theorem box17503_15_gram865_right_eq : splitChild? row17503Orientation.signs box17503_15_gram865_run24 0 0 1 10 (139702372770378) true = box17503_15_gram865_right := by decide +kernel

private def box17503_15_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram865_left.bind (run row17503Orientation.signs 8 0x42966482648042808692605292a184a082a0a98050a8a285a08282a142a1a081))).map Grid.toRows)
private def box17503_15_gram866_run0 : Option (Grid 11) := box17503_15_gram866_run0Rows.map Grid.ofRows
private theorem box17503_15_gram866_run0_eq : (box17503_15_gram865_left.bind (run row17503Orientation.signs 8 0x42966482648042808692605292a184a082a0a98050a8a285a08282a142a1a081)) = box17503_15_gram866_run0 := by decide +kernel

private def box17503_15_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram866_run0.bind (run row17503Orientation.signs 8 0x42966482648042808692605292a184a0))).map Grid.toRows)
private def box17503_15_gram866_run8 : Option (Grid 11) := box17503_15_gram866_run8Rows.map Grid.ofRows
private theorem box17503_15_gram866_run8_eq : (box17503_15_gram866_run0.bind (run row17503Orientation.signs 8 0x42966482648042808692605292a184a0)) = box17503_15_gram866_run8 := by decide +kernel

private theorem box17503_15_gram866_run : box17503_15_gram865_left.bind (run row17503Orientation.signs 16 0x42966482648042808692605292a184a082a0a98050a8a285a08282a142a1a081) = box17503_15_gram866_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x42966482648042808692605292a184a082a0a98050a8a285a08282a142a1a081 box17503_15_gram866_run0_eq (box17503_15_gram866_run8_eq)

def box17503_15_gram866 : Tree 11 := .close 16 0x42966482648042808692605292a184a082a0a98050a8a285a08282a142a1a081
private theorem box17503_15_gram866_checked : box17503_15_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram865_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram866_run (by decide +kernel)

private def box17503_15_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram865_right.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a391a2a69292a19381908184a082a0a98053a850a891a491a292a1a041a321a980))).map Grid.toRows)
private def box17503_15_gram867_run0 : Option (Grid 11) := box17503_15_gram867_run0Rows.map Grid.ofRows
private theorem box17503_15_gram867_run0_eq : (box17503_15_gram865_right.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a391a2a69292a19381908184a082a0a98053a850a891a491a292a1a041a321a980)) = box17503_15_gram867_run0 := by decide +kernel

private def box17503_15_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram867_run0.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a391a2a69292a19381908184a082a0a980))).map Grid.toRows)
private def box17503_15_gram867_run8 : Option (Grid 11) := box17503_15_gram867_run8Rows.map Grid.ofRows
private theorem box17503_15_gram867_run8_eq : (box17503_15_gram867_run0.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a391a2a69292a19381908184a082a0a980)) = box17503_15_gram867_run8 := by decide +kernel

private def box17503_15_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram867_run8.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a3))).map Grid.toRows)
private def box17503_15_gram867_run16 : Option (Grid 11) := box17503_15_gram867_run16Rows.map Grid.ofRows
private theorem box17503_15_gram867_run16_eq : (box17503_15_gram867_run8.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a3)) = box17503_15_gram867_run16 := by decide +kernel

private def box17503_15_gram867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram867_run16.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490))).map Grid.toRows)
private def box17503_15_gram867_run24 : Option (Grid 11) := box17503_15_gram867_run24Rows.map Grid.ofRows
private theorem box17503_15_gram867_run24_eq : (box17503_15_gram867_run16.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490)) = box17503_15_gram867_run24 := by decide +kernel

private def box17503_15_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram867_run24.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a2855183))).map Grid.toRows)
private def box17503_15_gram867_run32 : Option (Grid 11) := box17503_15_gram867_run32Rows.map Grid.ofRows
private theorem box17503_15_gram867_run32_eq : (box17503_15_gram867_run24.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a2855183)) = box17503_15_gram867_run32 := by decide +kernel

private def box17503_15_gram867_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram867_run32.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490))).map Grid.toRows)
private def box17503_15_gram867_run40 : Option (Grid 11) := box17503_15_gram867_run40Rows.map Grid.ofRows
private theorem box17503_15_gram867_run40_eq : (box17503_15_gram867_run32.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490)) = box17503_15_gram867_run40 := by decide +kernel

private def box17503_15_gram867_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram867_run40.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5))).map Grid.toRows)
private def box17503_15_gram867_run48 : Option (Grid 11) := box17503_15_gram867_run48Rows.map Grid.ofRows
private theorem box17503_15_gram867_run48_eq : (box17503_15_gram867_run40.bind (run row17503Orientation.signs 8 0x1083806260818621618021808240429682a5)) = box17503_15_gram867_run48 := by decide +kernel

private def box17503_15_gram867_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram867_run48.bind (run row17503Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17503_15_gram867_run56 : Option (Grid 11) := box17503_15_gram867_run56Rows.map Grid.ofRows
private theorem box17503_15_gram867_run56_eq : (box17503_15_gram867_run48.bind (run row17503Orientation.signs 1 0x1083)) = box17503_15_gram867_run56 := by decide +kernel

private theorem box17503_15_gram867_run : box17503_15_gram865_right.bind (run row17503Orientation.signs 57 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a391a2a69292a19381908184a082a0a98053a850a891a491a292a1a041a321a980) = box17503_15_gram867_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a391a2a69292a19381908184a082a0a98053a850a891a491a292a1a041a321a980 box17503_15_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a391a2a69292a19381908184a082a0a980 box17503_15_gram867_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a3 box17503_15_gram867_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490 box17503_15_gram867_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a2855183 box17503_15_gram867_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490 box17503_15_gram867_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x1083806260818621618021808240429682a5 box17503_15_gram867_run48_eq (box17503_15_gram867_run56_eq)))))))

def box17503_15_gram867 : Tree 11 := .close 57 0x1083806260818621618021808240429682a5a2856194608491a28692615292a18490a9802180824064a9429682a5a285518390a2a6926592905292a1408182a08490a980218064a953a882a5a385a28595a391a2a69292a19381908184a082a0a98053a850a891a491a292a1a041a321a980
private theorem box17503_15_gram867_checked : box17503_15_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram865_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram867_run (by decide +kernel)

def box17503_15_gram865 : Tree 11 := .split 26 0x2180a285908482544280321082a5a385a2858254408184a04280218082a5a2854281a0814081a041421084a19081408180312180 1 10 (139702372770378) box17503_15_gram866 box17503_15_gram867
private theorem box17503_15_gram865_checked : box17503_15_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram864_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram865_run box17503_15_gram865_left_eq box17503_15_gram865_right_eq box17503_15_gram866_checked box17503_15_gram867_checked

private def box17503_15_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram864_right.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a2858254428042964281421064a992a140818490a980218091a884a1a08190818031))).map Grid.toRows)
private def box17503_15_gram868_run0 : Option (Grid 11) := box17503_15_gram868_run0Rows.map Grid.ofRows
private theorem box17503_15_gram868_run0_eq : (box17503_15_gram864_right.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a2858254428042964281421064a992a140818490a980218091a884a1a08190818031)) = box17503_15_gram868_run0 := by decide +kernel

private def box17503_15_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram868_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a2858254428042964281421064a992a14081))).map Grid.toRows)
private def box17503_15_gram868_run8 : Option (Grid 11) := box17503_15_gram868_run8Rows.map Grid.ofRows
private theorem box17503_15_gram868_run8_eq : (box17503_15_gram868_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a2858254428042964281421064a992a14081)) = box17503_15_gram868_run8 := by decide +kernel

private def box17503_15_gram868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram868_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a285))).map Grid.toRows)
private def box17503_15_gram868_run16 : Option (Grid 11) := box17503_15_gram868_run16Rows.map Grid.ofRows
private theorem box17503_15_gram868_run16_eq : (box17503_15_gram868_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a285)) = box17503_15_gram868_run16 := by decide +kernel

private def box17503_15_gram868_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram868_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482869292a1428021808240429664a9))).map Grid.toRows)
private def box17503_15_gram868_run24 : Option (Grid 11) := box17503_15_gram868_run24Rows.map Grid.ofRows
private theorem box17503_15_gram868_run24_eq : (box17503_15_gram868_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482869292a1428021808240429664a9)) = box17503_15_gram868_run24 := by decide +kernel

private def box17503_15_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram868_run24.bind (run row17503Orientation.signs 4 0x8420429682a5a285))).map Grid.toRows)
private def box17503_15_gram868_run32 : Option (Grid 11) := box17503_15_gram868_run32Rows.map Grid.ofRows
private theorem box17503_15_gram868_run32_eq : (box17503_15_gram868_run24.bind (run row17503Orientation.signs 4 0x8420429682a5a285)) = box17503_15_gram868_run32 := by decide +kernel

private theorem box17503_15_gram868_run : box17503_15_gram864_right.bind (run row17503Orientation.signs 36 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a2858254428042964281421064a992a140818490a980218091a884a1a08190818031) = box17503_15_gram868_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a2858254428042964281421064a992a140818490a980218091a884a1a08190818031 box17503_15_gram868_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a2858254428042964281421064a992a14081 box17503_15_gram868_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a285 box17503_15_gram868_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8420429682a5a2856482869292a1428021808240429664a9 box17503_15_gram868_run24_eq (box17503_15_gram868_run32_eq))))

def box17503_15_gram868 : Tree 11 := .close 36 0x8420429682a5a2856482869292a1428021808240429664a9a69292a1218082a5a285824082a5a2858254428042964281421064a992a140818490a980218091a884a1a08190818031
private theorem box17503_15_gram868_checked : box17503_15_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram864_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram868_run (by decide +kernel)

def box17503_15_gram864 : Tree 11 := .split 1 0x91a8 1 8 (81750876334516) box17503_15_gram865 box17503_15_gram868
private theorem box17503_15_gram864_checked : box17503_15_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram860_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram864_run box17503_15_gram864_left_eq box17503_15_gram864_right_eq box17503_15_gram865_checked box17503_15_gram868_checked

def box17503_15_gram860 : Tree 11 := .split 5 0xa0419041408191a484a1 8 10 (-176538294099918) box17503_15_gram861 box17503_15_gram864
private theorem box17503_15_gram860_checked : box17503_15_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram850_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram860_run box17503_15_gram860_left_eq box17503_15_gram860_right_eq box17503_15_gram861_checked box17503_15_gram864_checked

def box17503_15_gram850 : Tree 11 := .split 1 0x8031 1 10 (127423732327198) box17503_15_gram851 box17503_15_gram860
private theorem box17503_15_gram850_checked : box17503_15_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram840_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram850_run box17503_15_gram850_left_eq box17503_15_gram850_right_eq box17503_15_gram851_checked box17503_15_gram860_checked

def box17503_15_gram840 : Tree 11 := .split 5 0x82a5a28582a5a28582a5 1 8 (57881936604164) box17503_15_gram841 box17503_15_gram850
theorem box17503_15_gram840_checked : box17503_15_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram839_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram840_run box17503_15_gram840_left_eq box17503_15_gram840_right_eq box17503_15_gram841_checked box17503_15_gram850_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
