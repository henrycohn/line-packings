module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram429_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_8_gram430_run0 : Option (Grid 11) := box17503_8_gram430_run0Rows.map Grid.ofRows
private theorem box17503_8_gram430_run0_eq : (box17503_8_gram429_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_8_gram430_run0 := by decide +kernel

private theorem box17503_8_gram430_run : box17503_8_gram429_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_8_gram430_run0 :=
  box17503_8_gram430_run0_eq

private def box17503_8_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram430_run0 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram430_left : Option (Grid 11) := box17503_8_gram430_leftRows.map Grid.ofRows
private theorem box17503_8_gram430_left_eq : splitChild? row17503Orientation.signs box17503_8_gram430_run0 0 0 1 8 (51238083071855) false = box17503_8_gram430_left := by decide +kernel

private def box17503_8_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram430_run0 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram430_right : Option (Grid 11) := box17503_8_gram430_rightRows.map Grid.ofRows
private theorem box17503_8_gram430_right_eq : splitChild? row17503Orientation.signs box17503_8_gram430_run0 0 0 1 8 (51238083071855) true = box17503_8_gram430_right := by decide +kernel

private def box17503_8_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram430_left.bind (run row17503Orientation.signs 3 0x867187312180))).map Grid.toRows)
private def box17503_8_gram431_run0 : Option (Grid 11) := box17503_8_gram431_run0Rows.map Grid.ofRows
private theorem box17503_8_gram431_run0_eq : (box17503_8_gram430_left.bind (run row17503Orientation.signs 3 0x867187312180)) = box17503_8_gram431_run0 := by decide +kernel

private theorem box17503_8_gram431_run : box17503_8_gram430_left.bind (run row17503Orientation.signs 3 0x867187312180) = box17503_8_gram431_run0 :=
  box17503_8_gram431_run0_eq

private def box17503_8_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram431_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
private def box17503_8_gram431_left : Option (Grid 11) := box17503_8_gram431_leftRows.map Grid.ofRows
private theorem box17503_8_gram431_left_eq : splitChild? row17503Orientation.signs box17503_8_gram431_run0 0 0 1 10 (122349429750258) false = box17503_8_gram431_left := by decide +kernel

private def box17503_8_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram431_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
private def box17503_8_gram431_right : Option (Grid 11) := box17503_8_gram431_rightRows.map Grid.ofRows
private theorem box17503_8_gram431_right_eq : splitChild? row17503Orientation.signs box17503_8_gram431_run0 0 0 1 10 (122349429750258) true = box17503_8_gram431_right := by decide +kernel

private def box17503_8_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram431_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_8_gram432_run0 : Option (Grid 11) := box17503_8_gram432_run0Rows.map Grid.ofRows
private theorem box17503_8_gram432_run0_eq : (box17503_8_gram431_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_8_gram432_run0 := by decide +kernel

private theorem box17503_8_gram432_run : box17503_8_gram431_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_8_gram432_run0 :=
  box17503_8_gram432_run0_eq

private def box17503_8_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram432_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram432_left : Option (Grid 11) := box17503_8_gram432_leftRows.map Grid.ofRows
private theorem box17503_8_gram432_left_eq : splitChild? row17503Orientation.signs box17503_8_gram432_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram432_left := by decide +kernel

private def box17503_8_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram432_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram432_right : Option (Grid 11) := box17503_8_gram432_rightRows.map Grid.ofRows
private theorem box17503_8_gram432_right_eq : splitChild? row17503Orientation.signs box17503_8_gram432_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram432_right := by decide +kernel

private def box17503_8_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram432_left.bind (run row17503Orientation.signs 8 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a042a0a980428064205420a0814081a041904184a0428042819081408184a04210))).map Grid.toRows)
private def box17503_8_gram433_run0 : Option (Grid 11) := box17503_8_gram433_run0Rows.map Grid.ofRows
private theorem box17503_8_gram433_run0_eq : (box17503_8_gram432_left.bind (run row17503Orientation.signs 8 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a042a0a980428064205420a0814081a041904184a0428042819081408184a04210)) = box17503_8_gram433_run0 := by decide +kernel

private def box17503_8_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram433_run0.bind (run row17503Orientation.signs 8 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a042a0a980428064205420a0814081a041))).map Grid.toRows)
private def box17503_8_gram433_run8 : Option (Grid 11) := box17503_8_gram433_run8Rows.map Grid.ofRows
private theorem box17503_8_gram433_run8_eq : (box17503_8_gram433_run0.bind (run row17503Orientation.signs 8 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a042a0a980428064205420a0814081a041)) = box17503_8_gram433_run8 := by decide +kernel

private def box17503_8_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram433_run8.bind (run row17503Orientation.signs 8 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a0))).map Grid.toRows)
private def box17503_8_gram433_run16 : Option (Grid 11) := box17503_8_gram433_run16Rows.map Grid.ofRows
private theorem box17503_8_gram433_run16_eq : (box17503_8_gram433_run8.bind (run row17503Orientation.signs 8 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a0)) = box17503_8_gram433_run16 := by decide +kernel

private def box17503_8_gram433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram433_run16.bind (run row17503Orientation.signs 8 0x429692a1a28142802180a24082406420))).map Grid.toRows)
private def box17503_8_gram433_run24 : Option (Grid 11) := box17503_8_gram433_run24Rows.map Grid.ofRows
private theorem box17503_8_gram433_run24_eq : (box17503_8_gram433_run16.bind (run row17503Orientation.signs 8 0x429692a1a28142802180a24082406420)) = box17503_8_gram433_run24 := by decide +kernel

private theorem box17503_8_gram433_run : box17503_8_gram432_left.bind (run row17503Orientation.signs 32 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a042a0a980428064205420a0814081a041904184a0428042819081408184a04210) = box17503_8_gram433_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a042a0a980428064205420a0814081a041904184a0428042819081408184a04210 box17503_8_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a042a0a980428064205420a0814081a041 box17503_8_gram433_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a0 box17503_8_gram433_run16_eq (box17503_8_gram433_run24_eq)))

def box17503_8_gram433 : Tree 11 := .close 32 0x429692a1a28142802180a24082406420429682a5a28592a460848254408184a042a0a980428064205420a0814081a041904184a0428042819081408184a04210
private theorem box17503_8_gram433_checked : box17503_8_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram433_run (by decide +kernel)

private def box17503_8_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram432_right.bind (run row17503Orientation.signs 8 0xa382a3212180321021a882a5a28582a1))).map Grid.toRows)
private def box17503_8_gram434_run0 : Option (Grid 11) := box17503_8_gram434_run0Rows.map Grid.ofRows
private theorem box17503_8_gram434_run0_eq : (box17503_8_gram432_right.bind (run row17503Orientation.signs 8 0xa382a3212180321021a882a5a28582a1)) = box17503_8_gram434_run0 := by decide +kernel

private theorem box17503_8_gram434_run : box17503_8_gram432_right.bind (run row17503Orientation.signs 8 0xa382a3212180321021a882a5a28582a1) = box17503_8_gram434_run0 :=
  box17503_8_gram434_run0_eq

def box17503_8_gram434 : Tree 11 := .close 8 0xa382a3212180321021a882a5a28582a1
private theorem box17503_8_gram434_checked : box17503_8_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram432_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram434_run (by decide +kernel)

def box17503_8_gram432 : Tree 11 := .split 3 0xa041408184a1 8 10 (-172840822932960) box17503_8_gram433 box17503_8_gram434
private theorem box17503_8_gram432_checked : box17503_8_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram431_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram432_run box17503_8_gram432_left_eq box17503_8_gram432_right_eq box17503_8_gram433_checked box17503_8_gram434_checked

private def box17503_8_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram431_right.bind (run row17503Orientation.signs 7 0xa980a04190414310408191a484a1))).map Grid.toRows)
private def box17503_8_gram435_run0 : Option (Grid 11) := box17503_8_gram435_run0Rows.map Grid.ofRows
private theorem box17503_8_gram435_run0_eq : (box17503_8_gram431_right.bind (run row17503Orientation.signs 7 0xa980a04190414310408191a484a1)) = box17503_8_gram435_run0 := by decide +kernel

private theorem box17503_8_gram435_run : box17503_8_gram431_right.bind (run row17503Orientation.signs 7 0xa980a04190414310408191a484a1) = box17503_8_gram435_run0 :=
  box17503_8_gram435_run0_eq

private def box17503_8_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram435_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram435_left : Option (Grid 11) := box17503_8_gram435_leftRows.map Grid.ofRows
private theorem box17503_8_gram435_left_eq : splitChild? row17503Orientation.signs box17503_8_gram435_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram435_left := by decide +kernel

private def box17503_8_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram435_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram435_right : Option (Grid 11) := box17503_8_gram435_rightRows.map Grid.ofRows
private theorem box17503_8_gram435_right_eq : splitChild? row17503Orientation.signs box17503_8_gram435_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram435_right := by decide +kernel

private def box17503_8_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram435_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28582406420429692a46084408184a0a980428064204081a041904184a0428042814081a04184a04210408184a0))).map Grid.toRows)
private def box17503_8_gram436_run0 : Option (Grid 11) := box17503_8_gram436_run0Rows.map Grid.ofRows
private theorem box17503_8_gram436_run0_eq : (box17503_8_gram435_left.bind (run row17503Orientation.signs 8 0x8420429682a5a28582406420429692a46084408184a0a980428064204081a041904184a0428042814081a04184a04210408184a0)) = box17503_8_gram436_run0 := by decide +kernel

private def box17503_8_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram436_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28582406420429692a46084408184a0a980428064204081a041904184a0))).map Grid.toRows)
private def box17503_8_gram436_run8 : Option (Grid 11) := box17503_8_gram436_run8Rows.map Grid.ofRows
private theorem box17503_8_gram436_run8_eq : (box17503_8_gram436_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a28582406420429692a46084408184a0a980428064204081a041904184a0)) = box17503_8_gram436_run8 := by decide +kernel

private def box17503_8_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram436_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28582406420429692a460844081))).map Grid.toRows)
private def box17503_8_gram436_run16 : Option (Grid 11) := box17503_8_gram436_run16Rows.map Grid.ofRows
private theorem box17503_8_gram436_run16_eq : (box17503_8_gram436_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a28582406420429692a460844081)) = box17503_8_gram436_run16 := by decide +kernel

private def box17503_8_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram436_run16.bind (run row17503Orientation.signs 2 0x84204296))).map Grid.toRows)
private def box17503_8_gram436_run24 : Option (Grid 11) := box17503_8_gram436_run24Rows.map Grid.ofRows
private theorem box17503_8_gram436_run24_eq : (box17503_8_gram436_run16.bind (run row17503Orientation.signs 2 0x84204296)) = box17503_8_gram436_run24 := by decide +kernel

private theorem box17503_8_gram436_run : box17503_8_gram435_left.bind (run row17503Orientation.signs 26 0x8420429682a5a28582406420429692a46084408184a0a980428064204081a041904184a0428042814081a04184a04210408184a0) = box17503_8_gram436_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8420429682a5a28582406420429692a46084408184a0a980428064204081a041904184a0428042814081a04184a04210408184a0 box17503_8_gram436_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8420429682a5a28582406420429692a46084408184a0a980428064204081a041904184a0 box17503_8_gram436_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8420429682a5a28582406420429692a460844081 box17503_8_gram436_run16_eq (box17503_8_gram436_run24_eq)))

def box17503_8_gram436 : Tree 11 := .close 26 0x8420429682a5a28582406420429692a46084408184a0a980428064204081a041904184a0428042814081a04184a04210408184a0
private theorem box17503_8_gram436_checked : box17503_8_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram435_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram436_run (by decide +kernel)

private def box17503_8_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram435_right.bind (run row17503Orientation.signs 4 0xa28592a186716120))).map Grid.toRows)
private def box17503_8_gram437_run0 : Option (Grid 11) := box17503_8_gram437_run0Rows.map Grid.ofRows
private theorem box17503_8_gram437_run0_eq : (box17503_8_gram435_right.bind (run row17503Orientation.signs 4 0xa28592a186716120)) = box17503_8_gram437_run0 := by decide +kernel

private theorem box17503_8_gram437_run : box17503_8_gram435_right.bind (run row17503Orientation.signs 4 0xa28592a186716120) = box17503_8_gram437_run0 :=
  box17503_8_gram437_run0_eq

private def box17503_8_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram437_run0 0 0 1 8 (26763343663112) false).map Grid.toRows)
private def box17503_8_gram437_left : Option (Grid 11) := box17503_8_gram437_leftRows.map Grid.ofRows
private theorem box17503_8_gram437_left_eq : splitChild? row17503Orientation.signs box17503_8_gram437_run0 0 0 1 8 (26763343663112) false = box17503_8_gram437_left := by decide +kernel

private def box17503_8_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram437_run0 0 0 1 8 (26763343663112) true).map Grid.toRows)
private def box17503_8_gram437_right : Option (Grid 11) := box17503_8_gram437_rightRows.map Grid.ofRows
private theorem box17503_8_gram437_right_eq : splitChild? row17503Orientation.signs box17503_8_gram437_run0 0 0 1 8 (26763343663112) true = box17503_8_gram437_right := by decide +kernel

private def box17503_8_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram437_left.bind (run row17503Orientation.signs 8 0x8042428140818041843184a021804310421021a882a5a28582a1a0814081804184312180))).map Grid.toRows)
private def box17503_8_gram438_run0 : Option (Grid 11) := box17503_8_gram438_run0Rows.map Grid.ofRows
private theorem box17503_8_gram438_run0_eq : (box17503_8_gram437_left.bind (run row17503Orientation.signs 8 0x8042428140818041843184a021804310421021a882a5a28582a1a0814081804184312180)) = box17503_8_gram438_run0 := by decide +kernel

private def box17503_8_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram438_run0.bind (run row17503Orientation.signs 8 0x8042428140818041843184a021804310421021a8))).map Grid.toRows)
private def box17503_8_gram438_run8 : Option (Grid 11) := box17503_8_gram438_run8Rows.map Grid.ofRows
private theorem box17503_8_gram438_run8_eq : (box17503_8_gram438_run0.bind (run row17503Orientation.signs 8 0x8042428140818041843184a021804310421021a8)) = box17503_8_gram438_run8 := by decide +kernel

private def box17503_8_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram438_run8.bind (run row17503Orientation.signs 2 0x80424281))).map Grid.toRows)
private def box17503_8_gram438_run16 : Option (Grid 11) := box17503_8_gram438_run16Rows.map Grid.ofRows
private theorem box17503_8_gram438_run16_eq : (box17503_8_gram438_run8.bind (run row17503Orientation.signs 2 0x80424281)) = box17503_8_gram438_run16 := by decide +kernel

private theorem box17503_8_gram438_run : box17503_8_gram437_left.bind (run row17503Orientation.signs 18 0x8042428140818041843184a021804310421021a882a5a28582a1a0814081804184312180) = box17503_8_gram438_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8042428140818041843184a021804310421021a882a5a28582a1a0814081804184312180 box17503_8_gram438_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8042428140818041843184a021804310421021a8 box17503_8_gram438_run8_eq (box17503_8_gram438_run16_eq))

def box17503_8_gram438 : Tree 11 := .close 18 0x8042428140818041843184a021804310421021a882a5a28582a1a0814081804184312180
private theorem box17503_8_gram438_checked : box17503_8_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram437_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram438_run (by decide +kernel)

private def box17503_8_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram437_right.bind (run row17503Orientation.signs 8 0x108380a2a092a082a28192a0a2802180a940824082a5a285908482549062605292814281408184a042a0218050a8608484a1a081908140818031))).map Grid.toRows)
private def box17503_8_gram439_run0 : Option (Grid 11) := box17503_8_gram439_run0Rows.map Grid.ofRows
private theorem box17503_8_gram439_run0_eq : (box17503_8_gram437_right.bind (run row17503Orientation.signs 8 0x108380a2a092a082a28192a0a2802180a940824082a5a285908482549062605292814281408184a042a0218050a8608484a1a081908140818031)) = box17503_8_gram439_run0 := by decide +kernel

private def box17503_8_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram439_run0.bind (run row17503Orientation.signs 8 0x108380a2a092a082a28192a0a2802180a940824082a5a285908482549062605292814281408184a042a0))).map Grid.toRows)
private def box17503_8_gram439_run8 : Option (Grid 11) := box17503_8_gram439_run8Rows.map Grid.ofRows
private theorem box17503_8_gram439_run8_eq : (box17503_8_gram439_run0.bind (run row17503Orientation.signs 8 0x108380a2a092a082a28192a0a2802180a940824082a5a285908482549062605292814281408184a042a0)) = box17503_8_gram439_run8 := by decide +kernel

private def box17503_8_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram439_run8.bind (run row17503Orientation.signs 8 0x108380a2a092a082a28192a0a2802180a940824082a5a2859084))).map Grid.toRows)
private def box17503_8_gram439_run16 : Option (Grid 11) := box17503_8_gram439_run16Rows.map Grid.ofRows
private theorem box17503_8_gram439_run16_eq : (box17503_8_gram439_run8.bind (run row17503Orientation.signs 8 0x108380a2a092a082a28192a0a2802180a940824082a5a2859084)) = box17503_8_gram439_run16 := by decide +kernel

private def box17503_8_gram439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram439_run16.bind (run row17503Orientation.signs 5 0x108380a2a092a082a281))).map Grid.toRows)
private def box17503_8_gram439_run24 : Option (Grid 11) := box17503_8_gram439_run24Rows.map Grid.ofRows
private theorem box17503_8_gram439_run24_eq : (box17503_8_gram439_run16.bind (run row17503Orientation.signs 5 0x108380a2a092a082a281)) = box17503_8_gram439_run24 := by decide +kernel

private theorem box17503_8_gram439_run : box17503_8_gram437_right.bind (run row17503Orientation.signs 29 0x108380a2a092a082a28192a0a2802180a940824082a5a285908482549062605292814281408184a042a0218050a8608484a1a081908140818031) = box17503_8_gram439_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x108380a2a092a082a28192a0a2802180a940824082a5a285908482549062605292814281408184a042a0218050a8608484a1a081908140818031 box17503_8_gram439_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x108380a2a092a082a28192a0a2802180a940824082a5a285908482549062605292814281408184a042a0 box17503_8_gram439_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x108380a2a092a082a28192a0a2802180a940824082a5a2859084 box17503_8_gram439_run16_eq (box17503_8_gram439_run24_eq)))

def box17503_8_gram439 : Tree 11 := .close 29 0x108380a2a092a082a28192a0a2802180a940824082a5a285908482549062605292814281408184a042a0218050a8608484a1a081908140818031
private theorem box17503_8_gram439_checked : box17503_8_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram437_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram439_run (by decide +kernel)

def box17503_8_gram437 : Tree 11 := .split 4 0xa28592a186716120 1 8 (26763343663112) box17503_8_gram438 box17503_8_gram439
private theorem box17503_8_gram437_checked : box17503_8_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram435_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram437_run box17503_8_gram437_left_eq box17503_8_gram437_right_eq box17503_8_gram438_checked box17503_8_gram439_checked

def box17503_8_gram435 : Tree 11 := .split 7 0xa980a04190414310408191a484a1 8 10 (-172840822932960) box17503_8_gram436 box17503_8_gram437
private theorem box17503_8_gram435_checked : box17503_8_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram431_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram435_run box17503_8_gram435_left_eq box17503_8_gram435_right_eq box17503_8_gram436_checked box17503_8_gram437_checked

def box17503_8_gram431 : Tree 11 := .split 3 0x867187312180 1 10 (122349429750258) box17503_8_gram432 box17503_8_gram435
private theorem box17503_8_gram431_checked : box17503_8_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram430_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram431_run box17503_8_gram431_left_eq box17503_8_gram431_right_eq box17503_8_gram432_checked box17503_8_gram435_checked

private def box17503_8_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram430_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_8_gram440_run0 : Option (Grid 11) := box17503_8_gram440_run0Rows.map Grid.ofRows
private theorem box17503_8_gram440_run0_eq : (box17503_8_gram430_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_8_gram440_run0 := by decide +kernel

private theorem box17503_8_gram440_run : box17503_8_gram430_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_8_gram440_run0 :=
  box17503_8_gram440_run0_eq

private def box17503_8_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram440_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
private def box17503_8_gram440_left : Option (Grid 11) := box17503_8_gram440_leftRows.map Grid.ofRows
private theorem box17503_8_gram440_left_eq : splitChild? row17503Orientation.signs box17503_8_gram440_run0 0 0 1 10 (122349429750258) false = box17503_8_gram440_left := by decide +kernel

private def box17503_8_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram440_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
private def box17503_8_gram440_right : Option (Grid 11) := box17503_8_gram440_rightRows.map Grid.ofRows
private theorem box17503_8_gram440_right_eq : splitChild? row17503Orientation.signs box17503_8_gram440_run0 0 0 1 10 (122349429750258) true = box17503_8_gram440_right := by decide +kernel

private def box17503_8_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram440_left.bind (run row17503Orientation.signs 4 0xa0414210408184a1))).map Grid.toRows)
private def box17503_8_gram441_run0 : Option (Grid 11) := box17503_8_gram441_run0Rows.map Grid.ofRows
private theorem box17503_8_gram441_run0_eq : (box17503_8_gram440_left.bind (run row17503Orientation.signs 4 0xa0414210408184a1)) = box17503_8_gram441_run0 := by decide +kernel

private theorem box17503_8_gram441_run : box17503_8_gram440_left.bind (run row17503Orientation.signs 4 0xa0414210408184a1) = box17503_8_gram441_run0 :=
  box17503_8_gram441_run0_eq

private def box17503_8_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram441_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram441_left : Option (Grid 11) := box17503_8_gram441_leftRows.map Grid.ofRows
private theorem box17503_8_gram441_left_eq : splitChild? row17503Orientation.signs box17503_8_gram441_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram441_left := by decide +kernel

private def box17503_8_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram441_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram441_right : Option (Grid 11) := box17503_8_gram441_rightRows.map Grid.ofRows
private theorem box17503_8_gram441_right_eq : splitChild? row17503Orientation.signs box17503_8_gram441_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram441_right := by decide +kernel

private def box17503_8_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram441_left.bind (run row17503Orientation.signs 5 0x84a0a0419041408184a0))).map Grid.toRows)
private def box17503_8_gram442_run0 : Option (Grid 11) := box17503_8_gram442_run0Rows.map Grid.ofRows
private theorem box17503_8_gram442_run0_eq : (box17503_8_gram441_left.bind (run row17503Orientation.signs 5 0x84a0a0419041408184a0)) = box17503_8_gram442_run0 := by decide +kernel

private theorem box17503_8_gram442_run : box17503_8_gram441_left.bind (run row17503Orientation.signs 5 0x84a0a0419041408184a0) = box17503_8_gram442_run0 :=
  box17503_8_gram442_run0_eq

private def box17503_8_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram442_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram442_left : Option (Grid 11) := box17503_8_gram442_leftRows.map Grid.ofRows
private theorem box17503_8_gram442_left_eq : splitChild? row17503Orientation.signs box17503_8_gram442_run0 0 0 1 8 (75712822480597) false = box17503_8_gram442_left := by decide +kernel

private def box17503_8_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram442_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram442_right : Option (Grid 11) := box17503_8_gram442_rightRows.map Grid.ofRows
private theorem box17503_8_gram442_right_eq : splitChild? row17503Orientation.signs box17503_8_gram442_run0 0 0 1 8 (75712822480597) true = box17503_8_gram442_right := by decide +kernel

private def box17503_8_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram442_left.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5a28592a490848254543284a0a980428084a174a197817481a081408187318031))).map Grid.toRows)
private def box17503_8_gram443_run0 : Option (Grid 11) := box17503_8_gram443_run0Rows.map Grid.ofRows
private theorem box17503_8_gram443_run0_eq : (box17503_8_gram442_left.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5a28592a490848254543284a0a980428084a174a197817481a081408187318031)) = box17503_8_gram443_run0 := by decide +kernel

private def box17503_8_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram443_run0.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5a28592a490848254543284a0a9804280))).map Grid.toRows)
private def box17503_8_gram443_run8 : Option (Grid 11) := box17503_8_gram443_run8Rows.map Grid.ofRows
private theorem box17503_8_gram443_run8_eq : (box17503_8_gram443_run0.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5a28592a490848254543284a0a9804280)) = box17503_8_gram443_run8 := by decide +kernel

private def box17503_8_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram443_run8.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5))).map Grid.toRows)
private def box17503_8_gram443_run16 : Option (Grid 11) := box17503_8_gram443_run16Rows.map Grid.ofRows
private theorem box17503_8_gram443_run16_eq : (box17503_8_gram443_run8.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5)) = box17503_8_gram443_run16 := by decide +kernel

private def box17503_8_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram443_run16.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a461948254))).map Grid.toRows)
private def box17503_8_gram443_run24 : Option (Grid 11) := box17503_8_gram443_run24Rows.map Grid.ofRows
private theorem box17503_8_gram443_run24_eq : (box17503_8_gram443_run16.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a461948254)) = box17503_8_gram443_run24 := by decide +kernel

private def box17503_8_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram443_run24.bind (run row17503Orientation.signs 7 0x8642867187214280218082408420))).map Grid.toRows)
private def box17503_8_gram443_run32 : Option (Grid 11) := box17503_8_gram443_run32Rows.map Grid.ofRows
private theorem box17503_8_gram443_run32_eq : (box17503_8_gram443_run24.bind (run row17503Orientation.signs 7 0x8642867187214280218082408420)) = box17503_8_gram443_run32 := by decide +kernel

private theorem box17503_8_gram443_run : box17503_8_gram442_left.bind (run row17503Orientation.signs 39 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5a28592a490848254543284a0a980428084a174a197817481a081408187318031) = box17503_8_gram443_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5a28592a490848254543284a0a980428084a174a197817481a081408187318031 box17503_8_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5a28592a490848254543284a0a9804280 box17503_8_gram443_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5 box17503_8_gram443_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x864286718721428021808240842061207296427682a5a28592a461948254 box17503_8_gram443_run24_eq (box17503_8_gram443_run32_eq))))

def box17503_8_gram443 : Tree 11 := .close 39 0x864286718721428021808240842061207296427682a5a28592a46194825491a27281a980428021806420729682a5a28592a490848254543284a0a980428084a174a197817481a081408187318031
private theorem box17503_8_gram443_checked : box17503_8_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram442_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram443_run (by decide +kernel)

private def box17503_8_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram442_right.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180321082a5a28590a18231a980218091a882a5a28574a17481a081408182318031))).map Grid.toRows)
private def box17503_8_gram444_run0 : Option (Grid 11) := box17503_8_gram444_run0Rows.map Grid.ofRows
private theorem box17503_8_gram444_run0_eq : (box17503_8_gram442_right.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180321082a5a28590a18231a980218091a882a5a28574a17481a081408182318031)) = box17503_8_gram444_run0 := by decide +kernel

private def box17503_8_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram444_run0.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180321082a5a28590a18231a980218091a8))).map Grid.toRows)
private def box17503_8_gram444_run8 : Option (Grid 11) := box17503_8_gram444_run8Rows.map Grid.ofRows
private theorem box17503_8_gram444_run8_eq : (box17503_8_gram444_run0.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180321082a5a28590a18231a980218091a8)) = box17503_8_gram444_run8 := by decide +kernel

private def box17503_8_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram444_run8.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180))).map Grid.toRows)
private def box17503_8_gram444_run16 : Option (Grid 11) := box17503_8_gram444_run16Rows.map Grid.ofRows
private theorem box17503_8_gram444_run16_eq : (box17503_8_gram444_run8.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180)) = box17503_8_gram444_run16 := by decide +kernel

private def box17503_8_gram444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram444_run16.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5))).map Grid.toRows)
private def box17503_8_gram444_run24 : Option (Grid 11) := box17503_8_gram444_run24Rows.map Grid.ofRows
private theorem box17503_8_gram444_run24_eq : (box17503_8_gram444_run16.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5)) = box17503_8_gram444_run24 := by decide +kernel

private def box17503_8_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram444_run24.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a1))).map Grid.toRows)
private def box17503_8_gram444_run32 : Option (Grid 11) := box17503_8_gram444_run32Rows.map Grid.ofRows
private theorem box17503_8_gram444_run32_eq : (box17503_8_gram444_run24.bind (run row17503Orientation.signs 8 0x629492646492648282406420427682a5a2856084869292a172a1)) = box17503_8_gram444_run32 := by decide +kernel

private def box17503_8_gram444_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram444_run32.bind (run row17503Orientation.signs 5 0x62949264649264828240))).map Grid.toRows)
private def box17503_8_gram444_run40 : Option (Grid 11) := box17503_8_gram444_run40Rows.map Grid.ofRows
private theorem box17503_8_gram444_run40_eq : (box17503_8_gram444_run32.bind (run row17503Orientation.signs 5 0x62949264649264828240)) = box17503_8_gram444_run40 := by decide +kernel

private theorem box17503_8_gram444_run : box17503_8_gram442_right.bind (run row17503Orientation.signs 45 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180321082a5a28590a18231a980218091a882a5a28574a17481a081408182318031) = box17503_8_gram444_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180321082a5a28590a18231a980218091a882a5a28574a17481a081408182318031 box17503_8_gram444_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180321082a5a28590a18231a980218091a8 box17503_8_gram444_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180 box17503_8_gram444_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5 box17503_8_gram444_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x629492646492648282406420427682a5a2856084869292a172a1 box17503_8_gram444_run32_eq (box17503_8_gram444_run40_eq)))))

def box17503_8_gram444 : Tree 11 := .close 45 0x629492646492648282406420427682a5a2856084869292a172a18231a9804280218064203210729682a5a28591a292a190818231a98042802180321082a5a28590a18231a980218091a882a5a28574a17481a081408182318031
private theorem box17503_8_gram444_checked : box17503_8_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram442_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram444_run (by decide +kernel)

def box17503_8_gram442 : Tree 11 := .split 5 0x84a0a0419041408184a0 1 8 (75712822480597) box17503_8_gram443 box17503_8_gram444
private theorem box17503_8_gram442_checked : box17503_8_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram441_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram442_run box17503_8_gram442_left_eq box17503_8_gram442_right_eq box17503_8_gram443_checked box17503_8_gram444_checked

private theorem box17503_8_gram445_run : box17503_8_gram441_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram441_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram441_right

private def box17503_8_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram441_right 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram445_left : Option (Grid 11) := box17503_8_gram445_leftRows.map Grid.ofRows
private theorem box17503_8_gram445_left_eq : splitChild? row17503Orientation.signs box17503_8_gram441_right 0 0 1 8 (75712822480597) false = box17503_8_gram445_left := by decide +kernel

private def box17503_8_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram441_right 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram445_right : Option (Grid 11) := box17503_8_gram445_rightRows.map Grid.ofRows
private theorem box17503_8_gram445_right_eq : splitChild? row17503Orientation.signs box17503_8_gram441_right 0 0 1 8 (75712822480597) true = box17503_8_gram445_right := by decide +kernel

private def box17503_8_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram445_left.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a182a172a1a281408184a0a9802180642021a882a5a28582546052408184a0428050a884a142a1a08140818031))).map Grid.toRows)
private def box17503_8_gram446_run0 : Option (Grid 11) := box17503_8_gram446_run0Rows.map Grid.ofRows
private theorem box17503_8_gram446_run0_eq : (box17503_8_gram445_left.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a182a172a1a281408184a0a9802180642021a882a5a28582546052408184a0428050a884a142a1a08140818031)) = box17503_8_gram446_run0 := by decide +kernel

private def box17503_8_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram446_run0.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a182a172a1a281408184a0a9802180642021a882a5a285825460524081))).map Grid.toRows)
private def box17503_8_gram446_run8 : Option (Grid 11) := box17503_8_gram446_run8Rows.map Grid.ofRows
private theorem box17503_8_gram446_run8_eq : (box17503_8_gram446_run0.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a182a172a1a281408184a0a9802180642021a882a5a285825460524081)) = box17503_8_gram446_run8 := by decide +kernel

private def box17503_8_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram446_run8.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a182a172a1a281408184a0a980))).map Grid.toRows)
private def box17503_8_gram446_run16 : Option (Grid 11) := box17503_8_gram446_run16Rows.map Grid.ofRows
private theorem box17503_8_gram446_run16_eq : (box17503_8_gram446_run8.bind (run row17503Orientation.signs 8 0x84204296927682a5a28592a182a172a1a281408184a0a980)) = box17503_8_gram446_run16 := by decide +kernel

private def box17503_8_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram446_run16.bind (run row17503Orientation.signs 4 0x84204296927682a5))).map Grid.toRows)
private def box17503_8_gram446_run24 : Option (Grid 11) := box17503_8_gram446_run24Rows.map Grid.ofRows
private theorem box17503_8_gram446_run24_eq : (box17503_8_gram446_run16.bind (run row17503Orientation.signs 4 0x84204296927682a5)) = box17503_8_gram446_run24 := by decide +kernel

private theorem box17503_8_gram446_run : box17503_8_gram445_left.bind (run row17503Orientation.signs 28 0x84204296927682a5a28592a182a172a1a281408184a0a9802180642021a882a5a28582546052408184a0428050a884a142a1a08140818031) = box17503_8_gram446_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84204296927682a5a28592a182a172a1a281408184a0a9802180642021a882a5a28582546052408184a0428050a884a142a1a08140818031 box17503_8_gram446_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84204296927682a5a28592a182a172a1a281408184a0a9802180642021a882a5a285825460524081 box17503_8_gram446_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84204296927682a5a28592a182a172a1a281408184a0a980 box17503_8_gram446_run16_eq (box17503_8_gram446_run24_eq)))

def box17503_8_gram446 : Tree 11 := .close 28 0x84204296927682a5a28592a182a172a1a281408184a0a9802180642021a882a5a28582546052408184a0428050a884a142a1a08140818031
private theorem box17503_8_gram446_checked : box17503_8_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram445_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram446_run (by decide +kernel)

private def box17503_8_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram445_right.bind (run row17503Orientation.signs 8 0x1083806282a5a2856084869292a182a0218082a5a28591a2a28182a0a980218082a5a28590849041823184a0218082a5a285a081408182318031))).map Grid.toRows)
private def box17503_8_gram447_run0 : Option (Grid 11) := box17503_8_gram447_run0Rows.map Grid.ofRows
private theorem box17503_8_gram447_run0_eq : (box17503_8_gram445_right.bind (run row17503Orientation.signs 8 0x1083806282a5a2856084869292a182a0218082a5a28591a2a28182a0a980218082a5a28590849041823184a0218082a5a285a081408182318031)) = box17503_8_gram447_run0 := by decide +kernel

private def box17503_8_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram447_run0.bind (run row17503Orientation.signs 8 0x1083806282a5a2856084869292a182a0218082a5a28591a2a28182a0a980218082a5a285908490418231))).map Grid.toRows)
private def box17503_8_gram447_run8 : Option (Grid 11) := box17503_8_gram447_run8Rows.map Grid.ofRows
private theorem box17503_8_gram447_run8_eq : (box17503_8_gram447_run0.bind (run row17503Orientation.signs 8 0x1083806282a5a2856084869292a182a0218082a5a28591a2a28182a0a980218082a5a285908490418231)) = box17503_8_gram447_run8 := by decide +kernel

private def box17503_8_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram447_run8.bind (run row17503Orientation.signs 8 0x1083806282a5a2856084869292a182a0218082a5a28591a2a281))).map Grid.toRows)
private def box17503_8_gram447_run16 : Option (Grid 11) := box17503_8_gram447_run16Rows.map Grid.ofRows
private theorem box17503_8_gram447_run16_eq : (box17503_8_gram447_run8.bind (run row17503Orientation.signs 8 0x1083806282a5a2856084869292a182a0218082a5a28591a2a281)) = box17503_8_gram447_run16 := by decide +kernel

private def box17503_8_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram447_run16.bind (run row17503Orientation.signs 5 0x1083806282a5a2856084))).map Grid.toRows)
private def box17503_8_gram447_run24 : Option (Grid 11) := box17503_8_gram447_run24Rows.map Grid.ofRows
private theorem box17503_8_gram447_run24_eq : (box17503_8_gram447_run16.bind (run row17503Orientation.signs 5 0x1083806282a5a2856084)) = box17503_8_gram447_run24 := by decide +kernel

private theorem box17503_8_gram447_run : box17503_8_gram445_right.bind (run row17503Orientation.signs 29 0x1083806282a5a2856084869292a182a0218082a5a28591a2a28182a0a980218082a5a28590849041823184a0218082a5a285a081408182318031) = box17503_8_gram447_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x1083806282a5a2856084869292a182a0218082a5a28591a2a28182a0a980218082a5a28590849041823184a0218082a5a285a081408182318031 box17503_8_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x1083806282a5a2856084869292a182a0218082a5a28591a2a28182a0a980218082a5a285908490418231 box17503_8_gram447_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x1083806282a5a2856084869292a182a0218082a5a28591a2a281 box17503_8_gram447_run16_eq (box17503_8_gram447_run24_eq)))

def box17503_8_gram447 : Tree 11 := .close 29 0x1083806282a5a2856084869292a182a0218082a5a28591a2a28182a0a980218082a5a28590849041823184a0218082a5a285a081408182318031
private theorem box17503_8_gram447_checked : box17503_8_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram445_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram447_run (by decide +kernel)

def box17503_8_gram445 : Tree 11 := .split 0 0x0 1 8 (75712822480597) box17503_8_gram446 box17503_8_gram447
private theorem box17503_8_gram445_checked : box17503_8_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram441_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram445_run box17503_8_gram445_left_eq box17503_8_gram445_right_eq box17503_8_gram446_checked box17503_8_gram447_checked

def box17503_8_gram441 : Tree 11 := .split 4 0xa0414210408184a1 8 10 (-172840822932960) box17503_8_gram442 box17503_8_gram445
private theorem box17503_8_gram441_checked : box17503_8_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram440_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram441_run box17503_8_gram441_left_eq box17503_8_gram441_right_eq box17503_8_gram442_checked box17503_8_gram445_checked

private def box17503_8_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram440_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1))).map Grid.toRows)
private def box17503_8_gram448_run0 : Option (Grid 11) := box17503_8_gram448_run0Rows.map Grid.ofRows
private theorem box17503_8_gram448_run0_eq : (box17503_8_gram440_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1)) = box17503_8_gram448_run0 := by decide +kernel

private theorem box17503_8_gram448_run : box17503_8_gram440_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1) = box17503_8_gram448_run0 :=
  box17503_8_gram448_run0_eq

private def box17503_8_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram448_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram448_left : Option (Grid 11) := box17503_8_gram448_leftRows.map Grid.ofRows
private theorem box17503_8_gram448_left_eq : splitChild? row17503Orientation.signs box17503_8_gram448_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram448_left := by decide +kernel

private def box17503_8_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram448_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram448_right : Option (Grid 11) := box17503_8_gram448_rightRows.map Grid.ofRows
private theorem box17503_8_gram448_right_eq : splitChild? row17503Orientation.signs box17503_8_gram448_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram448_right := by decide +kernel

private def box17503_8_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram448_left.bind (run row17503Orientation.signs 8 0x4296619464a992a184a0a9809081a041904191a8408184a0))).map Grid.toRows)
private def box17503_8_gram449_run0 : Option (Grid 11) := box17503_8_gram449_run0Rows.map Grid.ofRows
private theorem box17503_8_gram449_run0_eq : (box17503_8_gram448_left.bind (run row17503Orientation.signs 8 0x4296619464a992a184a0a9809081a041904191a8408184a0)) = box17503_8_gram449_run0 := by decide +kernel

private def box17503_8_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram449_run0.bind (run row17503Orientation.signs 4 0x4296619464a992a1))).map Grid.toRows)
private def box17503_8_gram449_run8 : Option (Grid 11) := box17503_8_gram449_run8Rows.map Grid.ofRows
private theorem box17503_8_gram449_run8_eq : (box17503_8_gram449_run0.bind (run row17503Orientation.signs 4 0x4296619464a992a1)) = box17503_8_gram449_run8 := by decide +kernel

private theorem box17503_8_gram449_run : box17503_8_gram448_left.bind (run row17503Orientation.signs 12 0x4296619464a992a184a0a9809081a041904191a8408184a0) = box17503_8_gram449_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x4296619464a992a184a0a9809081a041904191a8408184a0 box17503_8_gram449_run0_eq (box17503_8_gram449_run8_eq)

private def box17503_8_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram449_run8 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram449_left : Option (Grid 11) := box17503_8_gram449_leftRows.map Grid.ofRows
private theorem box17503_8_gram449_left_eq : splitChild? row17503Orientation.signs box17503_8_gram449_run8 0 0 1 8 (75712822480597) false = box17503_8_gram449_left := by decide +kernel

private def box17503_8_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram449_run8 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram449_right : Option (Grid 11) := box17503_8_gram449_rightRows.map Grid.ofRows
private theorem box17503_8_gram449_right_eq : splitChild? row17503Orientation.signs box17503_8_gram449_run8 0 0 1 8 (75712822480597) true = box17503_8_gram449_right := by decide +kernel

private def box17503_8_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram449_left.bind (run row17503Orientation.signs 8 0x806286428671872184a04280218064206120729682a5a285608486929281a04184a021808240a08484a197814281408187318031))).map Grid.toRows)
private def box17503_8_gram450_run0 : Option (Grid 11) := box17503_8_gram450_run0Rows.map Grid.ofRows
private theorem box17503_8_gram450_run0_eq : (box17503_8_gram449_left.bind (run row17503Orientation.signs 8 0x806286428671872184a04280218064206120729682a5a285608486929281a04184a021808240a08484a197814281408187318031)) = box17503_8_gram450_run0 := by decide +kernel

private def box17503_8_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram450_run0.bind (run row17503Orientation.signs 8 0x806286428671872184a04280218064206120729682a5a285608486929281a04184a02180))).map Grid.toRows)
private def box17503_8_gram450_run8 : Option (Grid 11) := box17503_8_gram450_run8Rows.map Grid.ofRows
private theorem box17503_8_gram450_run8_eq : (box17503_8_gram450_run0.bind (run row17503Orientation.signs 8 0x806286428671872184a04280218064206120729682a5a285608486929281a04184a02180)) = box17503_8_gram450_run8 := by decide +kernel

private def box17503_8_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram450_run8.bind (run row17503Orientation.signs 8 0x806286428671872184a042802180642061207296))).map Grid.toRows)
private def box17503_8_gram450_run16 : Option (Grid 11) := box17503_8_gram450_run16Rows.map Grid.ofRows
private theorem box17503_8_gram450_run16_eq : (box17503_8_gram450_run8.bind (run row17503Orientation.signs 8 0x806286428671872184a042802180642061207296)) = box17503_8_gram450_run16 := by decide +kernel

private def box17503_8_gram450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram450_run16.bind (run row17503Orientation.signs 2 0x80628642))).map Grid.toRows)
private def box17503_8_gram450_run24 : Option (Grid 11) := box17503_8_gram450_run24Rows.map Grid.ofRows
private theorem box17503_8_gram450_run24_eq : (box17503_8_gram450_run16.bind (run row17503Orientation.signs 2 0x80628642)) = box17503_8_gram450_run24 := by decide +kernel

private theorem box17503_8_gram450_run : box17503_8_gram449_left.bind (run row17503Orientation.signs 26 0x806286428671872184a04280218064206120729682a5a285608486929281a04184a021808240a08484a197814281408187318031) = box17503_8_gram450_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x806286428671872184a04280218064206120729682a5a285608486929281a04184a021808240a08484a197814281408187318031 box17503_8_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x806286428671872184a04280218064206120729682a5a285608486929281a04184a02180 box17503_8_gram450_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x806286428671872184a042802180642061207296 box17503_8_gram450_run16_eq (box17503_8_gram450_run24_eq)))

def box17503_8_gram450 : Tree 11 := .close 26 0x806286428671872184a04280218064206120729682a5a285608486929281a04184a021808240a08484a197814281408187318031
private theorem box17503_8_gram450_checked : box17503_8_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram449_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram450_run (by decide +kernel)

private def box17503_8_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram449_right.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28561946084869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a8a081908140818031))).map Grid.toRows)
private def box17503_8_gram451_run0 : Option (Grid 11) := box17503_8_gram451_run0Rows.map Grid.ofRows
private theorem box17503_8_gram451_run0_eq : (box17503_8_gram449_right.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28561946084869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a8a081908140818031)) = box17503_8_gram451_run0 := by decide +kernel

private def box17503_8_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram451_run0.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28561946084869292a1827172612180612064a9729682a5a2856194825492a1))).map Grid.toRows)
private def box17503_8_gram451_run8 : Option (Grid 11) := box17503_8_gram451_run8Rows.map Grid.ofRows
private theorem box17503_8_gram451_run8_eq : (box17503_8_gram451_run0.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28561946084869292a1827172612180612064a9729682a5a2856194825492a1)) = box17503_8_gram451_run8 := by decide +kernel

private def box17503_8_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram451_run8.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28561946084869292a1827172612180))).map Grid.toRows)
private def box17503_8_gram451_run16 : Option (Grid 11) := box17503_8_gram451_run16Rows.map Grid.ofRows
private theorem box17503_8_gram451_run16_eq : (box17503_8_gram451_run8.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28561946084869292a1827172612180)) = box17503_8_gram451_run16 := by decide +kernel

private def box17503_8_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram451_run16.bind (run row17503Orientation.signs 7 0x862121808240612021a9429682a5))).map Grid.toRows)
private def box17503_8_gram451_run24 : Option (Grid 11) := box17503_8_gram451_run24Rows.map Grid.ofRows
private theorem box17503_8_gram451_run24_eq : (box17503_8_gram451_run16.bind (run row17503Orientation.signs 7 0x862121808240612021a9429682a5)) = box17503_8_gram451_run24 := by decide +kernel

private theorem box17503_8_gram451_run : box17503_8_gram449_right.bind (run row17503Orientation.signs 31 0x862121808240612021a9429682a5a28561946084869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a8a081908140818031) = box17503_8_gram451_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x862121808240612021a9429682a5a28561946084869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a8a081908140818031 box17503_8_gram451_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x862121808240612021a9429682a5a28561946084869292a1827172612180612064a9729682a5a2856194825492a1 box17503_8_gram451_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x862121808240612021a9429682a5a28561946084869292a1827172612180 box17503_8_gram451_run16_eq (box17503_8_gram451_run24_eq)))

def box17503_8_gram451 : Tree 11 := .close 31 0x862121808240612021a9429682a5a28561946084869292a1827172612180612064a9729682a5a2856194825492a1a9804280218091a8a081908140818031
private theorem box17503_8_gram451_checked : box17503_8_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram449_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram451_run (by decide +kernel)

def box17503_8_gram449 : Tree 11 := .split 12 0x4296619464a992a184a0a9809081a041904191a8408184a0 1 8 (75712822480597) box17503_8_gram450 box17503_8_gram451
private theorem box17503_8_gram449_checked : box17503_8_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram448_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram449_run box17503_8_gram449_left_eq box17503_8_gram449_right_eq box17503_8_gram450_checked box17503_8_gram451_checked

private def box17503_8_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram448_right.bind (run row17503Orientation.signs 4 0x53a8a32182a5a285))).map Grid.toRows)
private def box17503_8_gram452_run0 : Option (Grid 11) := box17503_8_gram452_run0Rows.map Grid.ofRows
private theorem box17503_8_gram452_run0_eq : (box17503_8_gram448_right.bind (run row17503Orientation.signs 4 0x53a8a32182a5a285)) = box17503_8_gram452_run0 := by decide +kernel

private theorem box17503_8_gram452_run : box17503_8_gram448_right.bind (run row17503Orientation.signs 4 0x53a8a32182a5a285) = box17503_8_gram452_run0 :=
  box17503_8_gram452_run0_eq

private def box17503_8_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram452_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram452_left : Option (Grid 11) := box17503_8_gram452_leftRows.map Grid.ofRows
private theorem box17503_8_gram452_left_eq : splitChild? row17503Orientation.signs box17503_8_gram452_run0 0 0 1 8 (75712822480597) false = box17503_8_gram452_left := by decide +kernel

private def box17503_8_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram452_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram452_right : Option (Grid 11) := box17503_8_gram452_rightRows.map Grid.ofRows
private theorem box17503_8_gram452_right_eq : splitChild? row17503Orientation.signs box17503_8_gram452_run0 0 0 1 8 (75712822480597) true = box17503_8_gram452_right := by decide +kernel

private def box17503_8_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram452_left.bind (run row17503Orientation.signs 8 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a98042802180642050a882a5a285825454a1a0814081a04190414280518384a140818031))).map Grid.toRows)
private def box17503_8_gram453_run0 : Option (Grid 11) := box17503_8_gram453_run0Rows.map Grid.ofRows
private theorem box17503_8_gram453_run0_eq : (box17503_8_gram452_left.bind (run row17503Orientation.signs 8 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a98042802180642050a882a5a285825454a1a0814081a04190414280518384a140818031)) = box17503_8_gram453_run0 := by decide +kernel

private def box17503_8_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram453_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a98042802180642050a882a5a285825454a1a081))).map Grid.toRows)
private def box17503_8_gram453_run8 : Option (Grid 11) := box17503_8_gram453_run8Rows.map Grid.ofRows
private theorem box17503_8_gram453_run8_eq : (box17503_8_gram453_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a98042802180642050a882a5a285825454a1a081)) = box17503_8_gram453_run8 := by decide +kernel

private def box17503_8_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram453_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a9804280))).map Grid.toRows)
private def box17503_8_gram453_run16 : Option (Grid 11) := box17503_8_gram453_run16Rows.map Grid.ofRows
private theorem box17503_8_gram453_run16_eq : (box17503_8_gram453_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a9804280)) = box17503_8_gram453_run16 := by decide +kernel

private def box17503_8_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram453_run16.bind (run row17503Orientation.signs 8 0x2176619491a272a12180824064206120429682a5a2856084))).map Grid.toRows)
private def box17503_8_gram453_run24 : Option (Grid 11) := box17503_8_gram453_run24Rows.map Grid.ofRows
private theorem box17503_8_gram453_run24_eq : (box17503_8_gram453_run16.bind (run row17503Orientation.signs 8 0x2176619491a272a12180824064206120429682a5a2856084)) = box17503_8_gram453_run24 := by decide +kernel

private def box17503_8_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram453_run24.bind (run row17503Orientation.signs 4 0x2176619491a272a1))).map Grid.toRows)
private def box17503_8_gram453_run32 : Option (Grid 11) := box17503_8_gram453_run32Rows.map Grid.ofRows
private theorem box17503_8_gram453_run32_eq : (box17503_8_gram453_run24.bind (run row17503Orientation.signs 4 0x2176619491a272a1)) = box17503_8_gram453_run32 := by decide +kernel

private theorem box17503_8_gram453_run : box17503_8_gram452_left.bind (run row17503Orientation.signs 36 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a98042802180642050a882a5a285825454a1a0814081a04190414280518384a140818031) = box17503_8_gram453_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a98042802180642050a882a5a285825454a1a0814081a04190414280518384a140818031 box17503_8_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a98042802180642050a882a5a285825454a1a081 box17503_8_gram453_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a9804280 box17503_8_gram453_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x2176619491a272a12180824064206120429682a5a2856084 box17503_8_gram453_run24_eq (box17503_8_gram453_run32_eq))))

def box17503_8_gram453 : Tree 11 := .close 36 0x2176619491a272a12180824064206120429682a5a2856084869260529281408184a082a0a98042802180642050a882a5a285825454a1a0814081a04190414280518384a140818031
private theorem box17503_8_gram453_checked : box17503_8_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram452_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram453_run (by decide +kernel)

private def box17503_8_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram452_right.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a882a5a28590814081a04190418231218091a882a5a28584a1a081408182318031))).map Grid.toRows)
private def box17503_8_gram454_run0 : Option (Grid 11) := box17503_8_gram454_run0Rows.map Grid.ofRows
private theorem box17503_8_gram454_run0_eq : (box17503_8_gram452_right.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a882a5a28590814081a04190418231218091a882a5a28584a1a081408182318031)) = box17503_8_gram454_run0 := by decide +kernel

private def box17503_8_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run0.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a882a5a28590814081a041904182312180))).map Grid.toRows)
private def box17503_8_gram454_run8 : Option (Grid 11) := box17503_8_gram454_run8Rows.map Grid.ofRows
private theorem box17503_8_gram454_run8_eq : (box17503_8_gram454_run0.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a882a5a28590814081a041904182312180)) = box17503_8_gram454_run8 := by decide +kernel

private def box17503_8_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run8.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a8))).map Grid.toRows)
private def box17503_8_gram454_run16 : Option (Grid 11) := box17503_8_gram454_run16Rows.map Grid.ofRows
private theorem box17503_8_gram454_run16_eq : (box17503_8_gram454_run8.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a8)) = box17503_8_gram454_run16 := by decide +kernel

private def box17503_8_gram454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run16.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1))).map Grid.toRows)
private def box17503_8_gram454_run24 : Option (Grid 11) := box17503_8_gram454_run24Rows.map Grid.ofRows
private theorem box17503_8_gram454_run24_eq : (box17503_8_gram454_run16.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1)) = box17503_8_gram454_run24 := by decide +kernel

private def box17503_8_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run24.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180))).map Grid.toRows)
private def box17503_8_gram454_run32 : Option (Grid 11) := box17503_8_gram454_run32Rows.map Grid.ofRows
private theorem box17503_8_gram454_run32_eq : (box17503_8_gram454_run24.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180)) = box17503_8_gram454_run32 := by decide +kernel

private def box17503_8_gram454_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run32.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2))).map Grid.toRows)
private def box17503_8_gram454_run40 : Option (Grid 11) := box17503_8_gram454_run40Rows.map Grid.ofRows
private theorem box17503_8_gram454_run40_eq : (box17503_8_gram454_run32.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2)) = box17503_8_gram454_run40 := by decide +kernel

private def box17503_8_gram454_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run40.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a9))).map Grid.toRows)
private def box17503_8_gram454_run48 : Option (Grid 11) := box17503_8_gram454_run48Rows.map Grid.ofRows
private theorem box17503_8_gram454_run48_eq : (box17503_8_gram454_run40.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a9)) = box17503_8_gram454_run48 := by decide +kernel

private def box17503_8_gram454_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run48.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592))).map Grid.toRows)
private def box17503_8_gram454_run56 : Option (Grid 11) := box17503_8_gram454_run56Rows.map Grid.ofRows
private theorem box17503_8_gram454_run56_eq : (box17503_8_gram454_run48.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592)) = box17503_8_gram454_run56 := by decide +kernel

private def box17503_8_gram454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run56.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280))).map Grid.toRows)
private def box17503_8_gram454_run64 : Option (Grid 11) := box17503_8_gram454_run64Rows.map Grid.ofRows
private theorem box17503_8_gram454_run64_eq : (box17503_8_gram454_run56.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280)) = box17503_8_gram454_run64 := by decide +kernel

private def box17503_8_gram454_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram454_run64.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a2856194))).map Grid.toRows)
private def box17503_8_gram454_run72 : Option (Grid 11) := box17503_8_gram454_run72Rows.map Grid.ofRows
private theorem box17503_8_gram454_run72_eq : (box17503_8_gram454_run64.bind (run row17503Orientation.signs 8 0x8621218082408420429682a5a2856194)) = box17503_8_gram454_run72 := by decide +kernel

private theorem box17503_8_gram454_run : box17503_8_gram452_right.bind (run row17503Orientation.signs 80 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a882a5a28590814081a04190418231218091a882a5a28584a1a081408182318031) = box17503_8_gram454_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a882a5a28590814081a04190418231218091a882a5a28584a1a081408182318031 box17503_8_gram454_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a882a5a28590814081a041904182312180 box17503_8_gram454_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a8 box17503_8_gram454_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1 box17503_8_gram454_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180 box17503_8_gram454_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2 box17503_8_gram454_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a9 box17503_8_gram454_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592 box17503_8_gram454_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x8621218082408420429682a5a285619491a28692615282717261a94164804280 box17503_8_gram454_run64_eq (box17503_8_gram454_run72_eq)))))))))

def box17503_8_gram454 : Tree 11 := .close 80 0x8621218082408420429682a5a285619491a28692615282717261a94164804280218082a5a2856194518391a286926592605292a1a941823121806120321064a953a850a8729682a5a385a28595a391a2a692a08292a193818231a321a9802180321053a882a5a28591a2a082905292a1a0418231a321a98095802180321050a882a5a28590814081a04190418231218091a882a5a28584a1a081408182318031
private theorem box17503_8_gram454_checked : box17503_8_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram452_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram454_run (by decide +kernel)

def box17503_8_gram452 : Tree 11 := .split 4 0x53a8a32182a5a285 1 8 (75712822480597) box17503_8_gram453 box17503_8_gram454
private theorem box17503_8_gram452_checked : box17503_8_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram448_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram452_run box17503_8_gram452_left_eq box17503_8_gram452_right_eq box17503_8_gram453_checked box17503_8_gram454_checked

def box17503_8_gram448 : Tree 11 := .split 6 0x42a1a0414210408191a484a1 8 10 (-172840822932960) box17503_8_gram449 box17503_8_gram452
private theorem box17503_8_gram448_checked : box17503_8_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram440_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram448_run box17503_8_gram448_left_eq box17503_8_gram448_right_eq box17503_8_gram449_checked box17503_8_gram452_checked

def box17503_8_gram440 : Tree 11 := .split 3 0x321021808031 1 10 (122349429750258) box17503_8_gram441 box17503_8_gram448
private theorem box17503_8_gram440_checked : box17503_8_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram430_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram440_run box17503_8_gram440_left_eq box17503_8_gram440_right_eq box17503_8_gram441_checked box17503_8_gram448_checked

def box17503_8_gram430 : Tree 11 := .split 5 0x82a5a28582a5a28582a5 1 8 (51238083071855) box17503_8_gram431 box17503_8_gram440
theorem box17503_8_gram430_checked : box17503_8_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram429_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram430_run box17503_8_gram430_left_eq box17503_8_gram430_right_eq box17503_8_gram431_checked box17503_8_gram440_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
