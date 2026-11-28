module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram423_right.bind (run row30328Orientation.signs 8 0xb0a5a0b572a065a7b0a7a0b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram433_run0 : Option (Grid 12) := box30328_24_gram433_run0Rows.map Grid.ofRows
private theorem box30328_24_gram433_run0_eq : (box30328_24_gram423_right.bind (run row30328Orientation.signs 8 0xb0a5a0b572a065a7b0a7a0b5b2a5ba75)) = box30328_24_gram433_run0 := by decide +kernel

private theorem box30328_24_gram433_run : box30328_24_gram423_right.bind (run row30328Orientation.signs 8 0xb0a5a0b572a065a7b0a7a0b5b2a5ba75) = box30328_24_gram433_run0 :=
  box30328_24_gram433_run0_eq

private def box30328_24_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram433_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram433_left : Option (Grid 12) := box30328_24_gram433_leftRows.map Grid.ofRows
private theorem box30328_24_gram433_left_eq : splitChild? row30328Orientation.signs box30328_24_gram433_run0 0 0 0 7 (106133392324145) false = box30328_24_gram433_left := by decide +kernel

private def box30328_24_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram433_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram433_right : Option (Grid 12) := box30328_24_gram433_rightRows.map Grid.ofRows
private theorem box30328_24_gram433_right_eq : splitChild? row30328Orientation.signs box30328_24_gram433_run0 0 0 0 7 (106133392324145) true = box30328_24_gram433_right := by decide +kernel

private def box30328_24_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram433_left.bind (run row30328Orientation.signs 5 0x6372327072b5b2a072a0))).map Grid.toRows)
private def box30328_24_gram434_run0 : Option (Grid 12) := box30328_24_gram434_run0Rows.map Grid.ofRows
private theorem box30328_24_gram434_run0_eq : (box30328_24_gram433_left.bind (run row30328Orientation.signs 5 0x6372327072b5b2a072a0)) = box30328_24_gram434_run0 := by decide +kernel

private theorem box30328_24_gram434_run : box30328_24_gram433_left.bind (run row30328Orientation.signs 5 0x6372327072b5b2a072a0) = box30328_24_gram434_run0 :=
  box30328_24_gram434_run0_eq

private def box30328_24_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram434_run0 0 0 0 5 (174315018758163) false).map Grid.toRows)
private def box30328_24_gram434_left : Option (Grid 12) := box30328_24_gram434_leftRows.map Grid.ofRows
private theorem box30328_24_gram434_left_eq : splitChild? row30328Orientation.signs box30328_24_gram434_run0 0 0 0 5 (174315018758163) false = box30328_24_gram434_left := by decide +kernel

private def box30328_24_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram434_run0 0 0 0 5 (174315018758163) true).map Grid.toRows)
private def box30328_24_gram434_right : Option (Grid 12) := box30328_24_gram434_rightRows.map Grid.ofRows
private theorem box30328_24_gram434_right_eq : splitChild? row30328Orientation.signs box30328_24_gram434_run0 0 0 0 5 (174315018758163) true = box30328_24_gram434_right := by decide +kernel

private def box30328_24_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram434_left.bind (run row30328Orientation.signs 8 0xb052b2a0a0b5b052b2a0a0b5b0522150))).map Grid.toRows)
private def box30328_24_gram435_run0 : Option (Grid 12) := box30328_24_gram435_run0Rows.map Grid.ofRows
private theorem box30328_24_gram435_run0_eq : (box30328_24_gram434_left.bind (run row30328Orientation.signs 8 0xb052b2a0a0b5b052b2a0a0b5b0522150)) = box30328_24_gram435_run0 := by decide +kernel

private theorem box30328_24_gram435_run : box30328_24_gram434_left.bind (run row30328Orientation.signs 8 0xb052b2a0a0b5b052b2a0a0b5b0522150) = box30328_24_gram435_run0 :=
  box30328_24_gram435_run0_eq

private def box30328_24_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram435_run0 0 0 5 7 (-136175542232478) false).map Grid.toRows)
private def box30328_24_gram435_left : Option (Grid 12) := box30328_24_gram435_leftRows.map Grid.ofRows
private theorem box30328_24_gram435_left_eq : splitChild? row30328Orientation.signs box30328_24_gram435_run0 0 0 5 7 (-136175542232478) false = box30328_24_gram435_left := by decide +kernel

private def box30328_24_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram435_run0 0 0 5 7 (-136175542232478) true).map Grid.toRows)
private def box30328_24_gram435_right : Option (Grid 12) := box30328_24_gram435_rightRows.map Grid.ofRows
private theorem box30328_24_gram435_right_eq : splitChild? row30328Orientation.signs box30328_24_gram435_run0 0 0 5 7 (-136175542232478) true = box30328_24_gram435_right := by decide +kernel

private def box30328_24_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram435_left.bind (run row30328Orientation.signs 32 0x76535382653282a032a063b8a8b7a3b782b6a2b5b2758073a85387538653a372a0726532a05172a0b3706370b3105310321063b8a2b58675b275a1756572a0726072b052b271b071a05171b03170b3107210a2b572b5b1a571a5b275a1753172b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram436_run0 : Option (Grid 12) := box30328_24_gram436_run0Rows.map Grid.ofRows
private theorem box30328_24_gram436_run0_eq : (box30328_24_gram435_left.bind (run row30328Orientation.signs 32 0x76535382653282a032a063b8a8b7a3b782b6a2b5b2758073a85387538653a372a0726532a05172a0b3706370b3105310321063b8a2b58675b275a1756572a0726072b052b271b071a05171b03170b3107210a2b572b5b1a571a5b275a1753172b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75)) = box30328_24_gram436_run0 := by decide +kernel

private def box30328_24_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram436_run0.bind (run row30328Orientation.signs 31 0x76535382653282a032a063b8a8b7a3b782b6a2b5b2758073a85387538653a372a0726532a05172a0b3706370b3105310321063b8a2b58675b275a1756572))).map Grid.toRows)
private def box30328_24_gram436_run32 : Option (Grid 12) := box30328_24_gram436_run32Rows.map Grid.ofRows
private theorem box30328_24_gram436_run32_eq : (box30328_24_gram436_run0.bind (run row30328Orientation.signs 31 0x76535382653282a032a063b8a8b7a3b782b6a2b5b2758073a85387538653a372a0726532a05172a0b3706370b3105310321063b8a2b58675b275a1756572)) = box30328_24_gram436_run32 := by decide +kernel

private theorem box30328_24_gram436_run : box30328_24_gram435_left.bind (run row30328Orientation.signs 63 0x76535382653282a032a063b8a8b7a3b782b6a2b5b2758073a85387538653a372a0726532a05172a0b3706370b3105310321063b8a2b58675b275a1756572a0726072b052b271b071a05171b03170b3107210a2b572b5b1a571a5b275a1753172b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75) = box30328_24_gram436_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x76535382653282a032a063b8a8b7a3b782b6a2b5b2758073a85387538653a372a0726532a05172a0b3706370b3105310321063b8a2b58675b275a1756572a0726072b052b271b071a05171b03170b3107210a2b572b5b1a571a5b275a1753172b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75 box30328_24_gram436_run0_eq (box30328_24_gram436_run32_eq)

def box30328_24_gram436 : Tree 12 := .close 63 0x76535382653282a032a063b8a8b7a3b782b6a2b5b2758073a85387538653a372a0726532a05172a0b3706370b3105310321063b8a2b58675b275a1756572a0726072b052b271b071a05171b03170b3107210a2b572b5b1a571a5b275a1753172b052b271b07132707120721072b5b1a571a5a1b0b2a0b3a7a0b5b0a5ba75
private theorem box30328_24_gram436_checked : box30328_24_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram435_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram436_run (by decide +kernel)

private def box30328_24_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram435_right.bind (run row30328Orientation.signs 32 0x763063b860738653b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a2b572b5a0b571a5b275b052a1b072a0b3a7b2a7b0a7a2b572b5a0b5ba75b2a072a0))).map Grid.toRows)
private def box30328_24_gram437_run0 : Option (Grid 12) := box30328_24_gram437_run0Rows.map Grid.ofRows
private theorem box30328_24_gram437_run0_eq : (box30328_24_gram435_right.bind (run row30328Orientation.signs 32 0x763063b860738653b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a2b572b5a0b571a5b275b052a1b072a0b3a7b2a7b0a7a2b572b5a0b5ba75b2a072a0)) = box30328_24_gram437_run0 := by decide +kernel

private def box30328_24_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram437_run0.bind (run row30328Orientation.signs 9 0x763063b860738653b3706370b310531063b8))).map Grid.toRows)
private def box30328_24_gram437_run32 : Option (Grid 12) := box30328_24_gram437_run32Rows.map Grid.ofRows
private theorem box30328_24_gram437_run32_eq : (box30328_24_gram437_run0.bind (run row30328Orientation.signs 9 0x763063b860738653b3706370b310531063b8)) = box30328_24_gram437_run32 := by decide +kernel

private theorem box30328_24_gram437_run : box30328_24_gram435_right.bind (run row30328Orientation.signs 41 0x763063b860738653b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a2b572b5a0b571a5b275b052a1b072a0b3a7b2a7b0a7a2b572b5a0b5ba75b2a072a0) = box30328_24_gram437_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x763063b860738653b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a2b572b5a0b571a5b275b052a1b072a0b3a7b2a7b0a7a2b572b5a0b5ba75b2a072a0 box30328_24_gram437_run0_eq (box30328_24_gram437_run32_eq)

def box30328_24_gram437 : Tree 12 := .close 41 0x763063b860738653b3706370b310531063b8b0a7b1a58675a175b3a26572a37231726072b052a0513270a12071207210a2b572b5a0b571a5b275b052a1b072a0b3a7b2a7b0a7a2b572b5a0b5ba75b2a072a0
private theorem box30328_24_gram437_checked : box30328_24_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram435_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram437_run (by decide +kernel)

def box30328_24_gram435 : Tree 12 := .split 8 0xb052b2a0a0b5b052b2a0a0b5b0522150 5 7 (-136175542232478) box30328_24_gram436 box30328_24_gram437
private theorem box30328_24_gram435_checked : box30328_24_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram434_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram435_run box30328_24_gram435_left_eq box30328_24_gram435_right_eq box30328_24_gram436_checked box30328_24_gram437_checked

private def box30328_24_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram434_right.bind (run row30328Orientation.signs 32 0xb1a5a1723172b052b2a072a0637032707130a2b5a0b571a5b0a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a032707130a2b572b5a0b5b1a571a5b0a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b0a58073b05287b0a1b0b2a0327072b5a0b5b0a58073b05287b0b2a072a0a0b5b0a52150))).map Grid.toRows)
private def box30328_24_gram438_run0 : Option (Grid 12) := box30328_24_gram438_run0Rows.map Grid.ofRows
private theorem box30328_24_gram438_run0_eq : (box30328_24_gram434_right.bind (run row30328Orientation.signs 32 0xb1a5a1723172b052b2a072a0637032707130a2b5a0b571a5b0a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a032707130a2b572b5a0b5b1a571a5b0a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b0a58073b05287b0a1b0b2a0327072b5a0b5b0a58073b05287b0b2a072a0a0b5b0a52150)) = box30328_24_gram438_run0 := by decide +kernel

private def box30328_24_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram438_run0.bind (run row30328Orientation.signs 32 0xb1a5a1723172b052b2a072a0637032707130a2b5a0b571a5b0a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a032707130a2b572b5a0b5b1a5))).map Grid.toRows)
private def box30328_24_gram438_run32 : Option (Grid 12) := box30328_24_gram438_run32Rows.map Grid.ofRows
private theorem box30328_24_gram438_run32_eq : (box30328_24_gram438_run0.bind (run row30328Orientation.signs 32 0xb1a5a1723172b052b2a072a0637032707130a2b5a0b571a5b0a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a032707130a2b572b5a0b5b1a5)) = box30328_24_gram438_run32 := by decide +kernel

private def box30328_24_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram438_run32.bind (run row30328Orientation.signs 10 0xb1a5a1723172b052b2a072a0637032707130a2b5))).map Grid.toRows)
private def box30328_24_gram438_run64 : Option (Grid 12) := box30328_24_gram438_run64Rows.map Grid.ofRows
private theorem box30328_24_gram438_run64_eq : (box30328_24_gram438_run32.bind (run row30328Orientation.signs 10 0xb1a5a1723172b052b2a072a0637032707130a2b5)) = box30328_24_gram438_run64 := by decide +kernel

private theorem box30328_24_gram438_run : box30328_24_gram434_right.bind (run row30328Orientation.signs 74 0xb1a5a1723172b052b2a072a0637032707130a2b5a0b571a5b0a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a032707130a2b572b5a0b5b1a571a5b0a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b0a58073b05287b0a1b0b2a0327072b5a0b5b0a58073b05287b0b2a072a0a0b5b0a52150) = box30328_24_gram438_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0xb1a5a1723172b052b2a072a0637032707130a2b5a0b571a5b0a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a032707130a2b572b5a0b5b1a571a5b0a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b0a58073b05287b0a1b0b2a0327072b5a0b5b0a58073b05287b0b2a072a0a0b5b0a52150 box30328_24_gram438_run0_eq (run_from_eq row30328Orientation.signs 32 10 0xb1a5a1723172b052b2a072a0637032707130a2b5a0b571a5b0a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a032707130a2b572b5a0b5b1a5 box30328_24_gram438_run32_eq (box30328_24_gram438_run64_eq))

private def box30328_24_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram438_run64 0 0 5 7 (-136175542232478) false).map Grid.toRows)
private def box30328_24_gram438_left : Option (Grid 12) := box30328_24_gram438_leftRows.map Grid.ofRows
private theorem box30328_24_gram438_left_eq : splitChild? row30328Orientation.signs box30328_24_gram438_run64 0 0 5 7 (-136175542232478) false = box30328_24_gram438_left := by decide +kernel

private def box30328_24_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram438_run64 0 0 5 7 (-136175542232478) true).map Grid.toRows)
private def box30328_24_gram438_right : Option (Grid 12) := box30328_24_gram438_rightRows.map Grid.ofRows
private theorem box30328_24_gram438_right_eq : splitChild? row30328Orientation.signs box30328_24_gram438_run64 0 0 5 7 (-136175542232478) true = box30328_24_gram438_right := by decide +kernel

private def box30328_24_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram438_left.bind (run row30328Orientation.signs 32 0x652065878765607387638732653287305310321063b882b68673805282a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a85331726072b05287b0a1b0b2a03270b31063b8b3a772b5a0b5b1a571a5b0a5ba75867387535370b3105310))).map Grid.toRows)
private def box30328_24_gram439_run0 : Option (Grid 12) := box30328_24_gram439_run0Rows.map Grid.ofRows
private theorem box30328_24_gram439_run0_eq : (box30328_24_gram438_left.bind (run row30328Orientation.signs 32 0x652065878765607387638732653287305310321063b882b68673805282a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a85331726072b05287b0a1b0b2a03270b31063b8b3a772b5a0b5b1a571a5b0a5ba75867387535370b3105310)) = box30328_24_gram439_run0 := by decide +kernel

private def box30328_24_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram439_run0.bind (run row30328Orientation.signs 17 0x652065878765607387638732653287305310321063b882b68673805282a072a06370))).map Grid.toRows)
private def box30328_24_gram439_run32 : Option (Grid 12) := box30328_24_gram439_run32Rows.map Grid.ofRows
private theorem box30328_24_gram439_run32_eq : (box30328_24_gram439_run0.bind (run row30328Orientation.signs 17 0x652065878765607387638732653287305310321063b882b68673805282a072a06370)) = box30328_24_gram439_run32 := by decide +kernel

private theorem box30328_24_gram439_run : box30328_24_gram438_left.bind (run row30328Orientation.signs 49 0x652065878765607387638732653287305310321063b882b68673805282a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a85331726072b05287b0a1b0b2a03270b31063b8b3a772b5a0b5b1a571a5b0a5ba75867387535370b3105310) = box30328_24_gram439_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x652065878765607387638732653287305310321063b882b68673805282a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a85331726072b05287b0a1b0b2a03270b31063b8b3a772b5a0b5b1a571a5b0a5ba75867387535370b3105310 box30328_24_gram439_run0_eq (box30328_24_gram439_run32_eq)

def box30328_24_gram439 : Tree 12 := .close 49 0x652065878765607387638732653287305310321063b882b68673805282a072a063703170b31063b8a8b782b6a2b5a0b5b1a586738073a85331726072b05287b0a1b0b2a03270b31063b8b3a772b5a0b5b1a571a5b0a5ba75867387535370b3105310
private theorem box30328_24_gram439_checked : box30328_24_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram438_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram439_run (by decide +kernel)

private def box30328_24_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram438_right.bind (run row30328Orientation.signs 32 0x76535382857287323270726076306520531063b882b66073865382536572607282a072a0637032703170b310531063b8a8b7a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba758675b275a175657253707130b310))).map Grid.toRows)
private def box30328_24_gram440_run0 : Option (Grid 12) := box30328_24_gram440_run0Rows.map Grid.ofRows
private theorem box30328_24_gram440_run0_eq : (box30328_24_gram438_right.bind (run row30328Orientation.signs 32 0x76535382857287323270726076306520531063b882b66073865382536572607282a072a0637032703170b310531063b8a8b7a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba758675b275a175657253707130b310)) = box30328_24_gram440_run0 := by decide +kernel

private def box30328_24_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram440_run0.bind (run row30328Orientation.signs 27 0x76535382857287323270726076306520531063b882b66073865382536572607282a072a0637032703170b310531063b8a8b7a2b5b1a5))).map Grid.toRows)
private def box30328_24_gram440_run32 : Option (Grid 12) := box30328_24_gram440_run32Rows.map Grid.ofRows
private theorem box30328_24_gram440_run32_eq : (box30328_24_gram440_run0.bind (run row30328Orientation.signs 27 0x76535382857287323270726076306520531063b882b66073865382536572607282a072a0637032703170b310531063b8a8b7a2b5b1a5)) = box30328_24_gram440_run32 := by decide +kernel

private theorem box30328_24_gram440_run : box30328_24_gram438_right.bind (run row30328Orientation.signs 59 0x76535382857287323270726076306520531063b882b66073865382536572607282a072a0637032703170b310531063b8a8b7a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba758675b275a175657253707130b310) = box30328_24_gram440_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x76535382857287323270726076306520531063b882b66073865382536572607282a072a0637032703170b310531063b8a8b7a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba758675b275a175657253707130b310 box30328_24_gram440_run0_eq (box30328_24_gram440_run32_eq)

def box30328_24_gram440 : Tree 12 := .close 59 0x76535382857287323270726076306520531063b882b66073865382536572607282a072a0637032703170b310531063b8a8b7a2b5b1a5b275a17586738073a8533172a0726072b05287b072a032707120b31063b865b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba758675b275a175657253707130b310
private theorem box30328_24_gram440_checked : box30328_24_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram438_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram440_run (by decide +kernel)

def box30328_24_gram438 : Tree 12 := .split 74 0xb1a5a1723172b052b2a072a0637032707130a2b5a0b571a5b0a5807363a231726072b05287b0a1b0b2a072a032707130a2b5a0b5b1a571a5b0a580733172b05287b0a1b0b2a072a032707130a2b572b5a0b5b1a571a5b0a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b0a58073b05287b0a1b0b2a0327072b5a0b5b0a58073b05287b0b2a072a0a0b5b0a52150 5 7 (-136175542232478) box30328_24_gram439 box30328_24_gram440
private theorem box30328_24_gram438_checked : box30328_24_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram434_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram438_run box30328_24_gram438_left_eq box30328_24_gram438_right_eq box30328_24_gram439_checked box30328_24_gram440_checked

def box30328_24_gram434 : Tree 12 := .split 5 0x6372327072b5b2a072a0 0 5 (174315018758163) box30328_24_gram435 box30328_24_gram438
private theorem box30328_24_gram434_checked : box30328_24_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram433_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram434_run box30328_24_gram434_left_eq box30328_24_gram434_right_eq box30328_24_gram435_checked box30328_24_gram438_checked

private def box30328_24_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram433_right.bind (run row30328Orientation.signs 32 0xa2b572b5a0b5a3723172b052b2a072a032a07130a2b572b5a0b5b0a5a3723172b052b2a072a032a0a2b572b5a0b571a5b0a5b052b2a0b052a1b0b2a0a2b5a0b5b0a58073a372b05287b0b2a072a0a2b572b5a0b5b0a58073b05287b0b2a071303120a2b5b052b2a03270a2b572b5a0b5b052b2a072a0a0b5b0a5b052b2a0b3a7b0a7a0b5b0a5a0738073637232707230))).map Grid.toRows)
private def box30328_24_gram441_run0 : Option (Grid 12) := box30328_24_gram441_run0Rows.map Grid.ofRows
private theorem box30328_24_gram441_run0_eq : (box30328_24_gram433_right.bind (run row30328Orientation.signs 32 0xa2b572b5a0b5a3723172b052b2a072a032a07130a2b572b5a0b5b0a5a3723172b052b2a072a032a0a2b572b5a0b571a5b0a5b052b2a0b052a1b0b2a0a2b5a0b5b0a58073a372b05287b0b2a072a0a2b572b5a0b5b0a58073b05287b0b2a071303120a2b5b052b2a03270a2b572b5a0b5b052b2a072a0a0b5b0a5b052b2a0b3a7b0a7a0b5b0a5a0738073637232707230)) = box30328_24_gram441_run0 := by decide +kernel

private def box30328_24_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram441_run0.bind (run row30328Orientation.signs 32 0xa2b572b5a0b5a3723172b052b2a072a032a07130a2b572b5a0b5b0a5a3723172b052b2a072a032a0a2b572b5a0b571a5b0a5b052b2a0b052a1b0b2a0a2b5a0b5b0a58073a372b05287b0b2a072a0a2b5))).map Grid.toRows)
private def box30328_24_gram441_run32 : Option (Grid 12) := box30328_24_gram441_run32Rows.map Grid.ofRows
private theorem box30328_24_gram441_run32_eq : (box30328_24_gram441_run0.bind (run row30328Orientation.signs 32 0xa2b572b5a0b5a3723172b052b2a072a032a07130a2b572b5a0b5b0a5a3723172b052b2a072a032a0a2b572b5a0b571a5b0a5b052b2a0b052a1b0b2a0a2b5a0b5b0a58073a372b05287b0b2a072a0a2b5)) = box30328_24_gram441_run32 := by decide +kernel

private def box30328_24_gram441_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram441_run32.bind (run row30328Orientation.signs 8 0xa2b572b5a0b5a3723172b052b2a072a0))).map Grid.toRows)
private def box30328_24_gram441_run64 : Option (Grid 12) := box30328_24_gram441_run64Rows.map Grid.ofRows
private theorem box30328_24_gram441_run64_eq : (box30328_24_gram441_run32.bind (run row30328Orientation.signs 8 0xa2b572b5a0b5a3723172b052b2a072a0)) = box30328_24_gram441_run64 := by decide +kernel

private theorem box30328_24_gram441_run : box30328_24_gram433_right.bind (run row30328Orientation.signs 72 0xa2b572b5a0b5a3723172b052b2a072a032a07130a2b572b5a0b5b0a5a3723172b052b2a072a032a0a2b572b5a0b571a5b0a5b052b2a0b052a1b0b2a0a2b5a0b5b0a58073a372b05287b0b2a072a0a2b572b5a0b5b0a58073b05287b0b2a071303120a2b5b052b2a03270a2b572b5a0b5b052b2a072a0a0b5b0a5b052b2a0b3a7b0a7a0b5b0a5a0738073637232707230) = box30328_24_gram441_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0xa2b572b5a0b5a3723172b052b2a072a032a07130a2b572b5a0b5b0a5a3723172b052b2a072a032a0a2b572b5a0b571a5b0a5b052b2a0b052a1b0b2a0a2b5a0b5b0a58073a372b05287b0b2a072a0a2b572b5a0b5b0a58073b05287b0b2a071303120a2b5b052b2a03270a2b572b5a0b5b052b2a072a0a0b5b0a5b052b2a0b3a7b0a7a0b5b0a5a0738073637232707230 box30328_24_gram441_run0_eq (run_from_eq row30328Orientation.signs 32 8 0xa2b572b5a0b5a3723172b052b2a072a032a07130a2b572b5a0b5b0a5a3723172b052b2a072a032a0a2b572b5a0b571a5b0a5b052b2a0b052a1b0b2a0a2b5a0b5b0a58073a372b05287b0b2a072a0a2b5 box30328_24_gram441_run32_eq (box30328_24_gram441_run64_eq))

private def box30328_24_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram441_run64 0 0 0 5 (174315018758163) false).map Grid.toRows)
private def box30328_24_gram441_left : Option (Grid 12) := box30328_24_gram441_leftRows.map Grid.ofRows
private theorem box30328_24_gram441_left_eq : splitChild? row30328Orientation.signs box30328_24_gram441_run64 0 0 0 5 (174315018758163) false = box30328_24_gram441_left := by decide +kernel

private def box30328_24_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram441_run64 0 0 0 5 (174315018758163) true).map Grid.toRows)
private def box30328_24_gram441_right : Option (Grid 12) := box30328_24_gram441_rightRows.map Grid.ofRows
private theorem box30328_24_gram441_right_eq : splitChild? row30328Orientation.signs box30328_24_gram441_run64 0 0 0 5 (174315018758163) true = box30328_24_gram441_right := by decide +kernel

private def box30328_24_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram441_left.bind (run row30328Orientation.signs 32 0x72867685728586758765825353828730652082b6607386538052653263b882b6867382538230b31063b8b1a5a1758673807387537130b3105310321063b8b1a5b0a5a172b052b3a063703170713071a58675b2756572a372a17231726072b05272a032a07130a2b572b5a0b571a5b275a372a1723172b052b2a072a032a0713072b5a0b571a5a372a1723172b052b2a032a021507130))).map Grid.toRows)
private def box30328_24_gram442_run0 : Option (Grid 12) := box30328_24_gram442_run0Rows.map Grid.ofRows
private theorem box30328_24_gram442_run0_eq : (box30328_24_gram441_left.bind (run row30328Orientation.signs 32 0x72867685728586758765825353828730652082b6607386538052653263b882b6867382538230b31063b8b1a5a1758673807387537130b3105310321063b8b1a5b0a5a172b052b3a063703170713071a58675b2756572a372a17231726072b05272a032a07130a2b572b5a0b571a5b275a372a1723172b052b2a072a032a0713072b5a0b571a5a372a1723172b052b2a032a021507130)) = box30328_24_gram442_run0 := by decide +kernel

private def box30328_24_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram442_run0.bind (run row30328Orientation.signs 32 0x72867685728586758765825353828730652082b6607386538052653263b882b6867382538230b31063b8b1a5a1758673807387537130b3105310321063b8b1a5b0a5a172b052b3a063703170713071a58675b2756572))).map Grid.toRows)
private def box30328_24_gram442_run32 : Option (Grid 12) := box30328_24_gram442_run32Rows.map Grid.ofRows
private theorem box30328_24_gram442_run32_eq : (box30328_24_gram442_run0.bind (run row30328Orientation.signs 32 0x72867685728586758765825353828730652082b6607386538052653263b882b6867382538230b31063b8b1a5a1758673807387537130b3105310321063b8b1a5b0a5a172b052b3a063703170713071a58675b2756572)) = box30328_24_gram442_run32 := by decide +kernel

private def box30328_24_gram442_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram442_run32.bind (run row30328Orientation.signs 11 0x72867685728586758765825353828730652082b66073))).map Grid.toRows)
private def box30328_24_gram442_run64 : Option (Grid 12) := box30328_24_gram442_run64Rows.map Grid.ofRows
private theorem box30328_24_gram442_run64_eq : (box30328_24_gram442_run32.bind (run row30328Orientation.signs 11 0x72867685728586758765825353828730652082b66073)) = box30328_24_gram442_run64 := by decide +kernel

private theorem box30328_24_gram442_run : box30328_24_gram441_left.bind (run row30328Orientation.signs 75 0x72867685728586758765825353828730652082b6607386538052653263b882b6867382538230b31063b8b1a5a1758673807387537130b3105310321063b8b1a5b0a5a172b052b3a063703170713071a58675b2756572a372a17231726072b05272a032a07130a2b572b5a0b571a5b275a372a1723172b052b2a072a032a0713072b5a0b571a5a372a1723172b052b2a032a021507130) = box30328_24_gram442_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x72867685728586758765825353828730652082b6607386538052653263b882b6867382538230b31063b8b1a5a1758673807387537130b3105310321063b8b1a5b0a5a172b052b3a063703170713071a58675b2756572a372a17231726072b05272a032a07130a2b572b5a0b571a5b275a372a1723172b052b2a072a032a0713072b5a0b571a5a372a1723172b052b2a032a021507130 box30328_24_gram442_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x72867685728586758765825353828730652082b6607386538052653263b882b6867382538230b31063b8b1a5a1758673807387537130b3105310321063b8b1a5b0a5a172b052b3a063703170713071a58675b2756572 box30328_24_gram442_run32_eq (box30328_24_gram442_run64_eq))

def box30328_24_gram442 : Tree 12 := .close 75 0x72867685728586758765825353828730652082b6607386538052653263b882b6867382538230b31063b8b1a5a1758673807387537130b3105310321063b8b1a5b0a5a172b052b3a063703170713071a58675b2756572a372a17231726072b05272a032a07130a2b572b5a0b571a5b275a372a1723172b052b2a072a032a0713072b5a0b571a5a372a1723172b052b2a032a021507130
private theorem box30328_24_gram442_checked : box30328_24_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram441_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram442_run (by decide +kernel)

private def box30328_24_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram441_right.bind (run row30328Orientation.signs 32 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b0528052b2a082a072a032a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58073a853a3726072b05287b0a1b0b2a072a032a0867031707130b3105310a2b572b5a0b5b1a571a5b0a58073a37231726072b05287b0a1b0b2a072a032a071303120a2b572b5a0b571a5b0a58073a372a172b05287b0b2a072a032a0537021507130))).map Grid.toRows)
private def box30328_24_gram443_run0 : Option (Grid 12) := box30328_24_gram443_run0Rows.map Grid.ofRows
private theorem box30328_24_gram443_run0_eq : (box30328_24_gram441_right.bind (run row30328Orientation.signs 32 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b0528052b2a082a072a032a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58073a853a3726072b05287b0a1b0b2a072a032a0867031707130b3105310a2b572b5a0b5b1a571a5b0a58073a37231726072b05287b0a1b0b2a072a032a071303120a2b572b5a0b571a5b0a58073a372a172b05287b0b2a072a032a0537021507130)) = box30328_24_gram443_run0 := by decide +kernel

private def box30328_24_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram443_run0.bind (run row30328Orientation.signs 32 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b0528052b2a082a072a032a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58073a853a3726072b05287b0a1b0b2a072a032a0867031707130b3105310a2b572b5))).map Grid.toRows)
private def box30328_24_gram443_run32 : Option (Grid 12) := box30328_24_gram443_run32Rows.map Grid.ofRows
private theorem box30328_24_gram443_run32_eq : (box30328_24_gram443_run0.bind (run row30328Orientation.signs 32 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b0528052b2a082a072a032a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58073a853a3726072b05287b0a1b0b2a072a032a0867031707130b3105310a2b572b5)) = box30328_24_gram443_run32 := by decide +kernel

private def box30328_24_gram443_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram443_run32.bind (run row30328Orientation.signs 24 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b052))).map Grid.toRows)
private def box30328_24_gram443_run64 : Option (Grid 12) := box30328_24_gram443_run64Rows.map Grid.ofRows
private theorem box30328_24_gram443_run64_eq : (box30328_24_gram443_run32.bind (run row30328Orientation.signs 24 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b052)) = box30328_24_gram443_run64 := by decide +kernel

private theorem box30328_24_gram443_run : box30328_24_gram441_right.bind (run row30328Orientation.signs 88 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b0528052b2a082a072a032a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58073a853a3726072b05287b0a1b0b2a072a032a0867031707130b3105310a2b572b5a0b5b1a571a5b0a58073a37231726072b05287b0a1b0b2a072a032a071303120a2b572b5a0b571a5b0a58073a372a172b05287b0b2a072a032a0537021507130) = box30328_24_gram443_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b0528052b2a082a072a032a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58073a853a3726072b05287b0a1b0b2a072a032a0867031707130b3105310a2b572b5a0b5b1a571a5b0a58073a37231726072b05287b0a1b0b2a072a032a071303120a2b572b5a0b571a5b0a58073a372a172b05287b0b2a072a032a0537021507130 box30328_24_gram443_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b0528052b2a082a072a032a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58073a853a3726072b05287b0a1b0b2a072a032a0867031707130b3105310a2b572b5 box30328_24_gram443_run32_eq (box30328_24_gram443_run64_eq))

def box30328_24_gram443 : Tree 12 := .close 88 0x852082b6857676858675807382538052653287b032a0873063b882b6a2b5a0b5b0a586738073875382536572a372b0528052b2a082a072a032a06370b310531063b8a8b782b6a2b5a0b5b1a5b0a58073a853a3726072b05287b0a1b0b2a072a032a0867031707130b3105310a2b572b5a0b5b1a571a5b0a58073a37231726072b05287b0a1b0b2a072a032a071303120a2b572b5a0b571a5b0a58073a372a172b05287b0b2a072a032a0537021507130
private theorem box30328_24_gram443_checked : box30328_24_gram443.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram441_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram443_run (by decide +kernel)

def box30328_24_gram441 : Tree 12 := .split 72 0xa2b572b5a0b5a3723172b052b2a072a032a07130a2b572b5a0b5b0a5a3723172b052b2a072a032a0a2b572b5a0b571a5b0a5b052b2a0b052a1b0b2a0a2b5a0b5b0a58073a372b05287b0b2a072a0a2b572b5a0b5b0a58073b05287b0b2a071303120a2b5b052b2a03270a2b572b5a0b5b052b2a072a0a0b5b0a5b052b2a0b3a7b0a7a0b5b0a5a0738073637232707230 0 5 (174315018758163) box30328_24_gram442 box30328_24_gram443
private theorem box30328_24_gram441_checked : box30328_24_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram433_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram441_run box30328_24_gram441_left_eq box30328_24_gram441_right_eq box30328_24_gram442_checked box30328_24_gram443_checked

def box30328_24_gram433 : Tree 12 := .split 8 0xb0a5a0b572a065a7b0a7a0b5b2a5ba75 0 7 (106133392324145) box30328_24_gram434 box30328_24_gram441
theorem box30328_24_gram433_checked : box30328_24_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram423_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram433_run box30328_24_gram433_left_eq box30328_24_gram433_right_eq box30328_24_gram434_checked box30328_24_gram441_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
