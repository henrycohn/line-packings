module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram467_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_26_gram485_run0 : Option (Grid 12) := box30328_26_gram485_run0Rows.map Grid.ofRows
private theorem box30328_26_gram485_run0_eq : (box30328_26_gram467_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_26_gram485_run0 := by decide +kernel

private theorem box30328_26_gram485_run : box30328_26_gram467_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_26_gram485_run0 :=
  box30328_26_gram485_run0_eq

private def box30328_26_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram485_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram485_left : Option (Grid 12) := box30328_26_gram485_leftRows.map Grid.ofRows
private theorem box30328_26_gram485_left_eq : splitChild? row30328Orientation.signs box30328_26_gram485_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram485_left := by decide +kernel

private def box30328_26_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram485_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram485_right : Option (Grid 12) := box30328_26_gram485_rightRows.map Grid.ofRows
private theorem box30328_26_gram485_right_eq : splitChild? row30328Orientation.signs box30328_26_gram485_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram485_right := by decide +kernel

private def box30328_26_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram485_left.bind (run row30328Orientation.signs 14 0x6372327072b5a0b5b052b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_26_gram486_run0 : Option (Grid 12) := box30328_26_gram486_run0Rows.map Grid.ofRows
private theorem box30328_26_gram486_run0_eq : (box30328_26_gram485_left.bind (run row30328Orientation.signs 14 0x6372327072b5a0b5b052b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075)) = box30328_26_gram486_run0 := by decide +kernel

private theorem box30328_26_gram486_run : box30328_26_gram485_left.bind (run row30328Orientation.signs 14 0x6372327072b5a0b5b052b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075) = box30328_26_gram486_run0 :=
  box30328_26_gram486_run0_eq

private def box30328_26_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram486_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram486_left : Option (Grid 12) := box30328_26_gram486_leftRows.map Grid.ofRows
private theorem box30328_26_gram486_left_eq : splitChild? row30328Orientation.signs box30328_26_gram486_run0 0 0 0 7 (106910469005980) false = box30328_26_gram486_left := by decide +kernel

private def box30328_26_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram486_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram486_right : Option (Grid 12) := box30328_26_gram486_rightRows.map Grid.ofRows
private theorem box30328_26_gram486_right_eq : splitChild? row30328Orientation.signs box30328_26_gram486_run0 0 0 0 7 (106910469005980) true = box30328_26_gram486_right := by decide +kernel

private def box30328_26_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram486_left.bind (run row30328Orientation.signs 2 0x63706072))).map Grid.toRows)
private def box30328_26_gram487_run0 : Option (Grid 12) := box30328_26_gram487_run0Rows.map Grid.ofRows
private theorem box30328_26_gram487_run0_eq : (box30328_26_gram486_left.bind (run row30328Orientation.signs 2 0x63706072)) = box30328_26_gram487_run0 := by decide +kernel

private theorem box30328_26_gram487_run : box30328_26_gram486_left.bind (run row30328Orientation.signs 2 0x63706072) = box30328_26_gram487_run0 :=
  box30328_26_gram487_run0_eq

private def box30328_26_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram487_run0 0 0 0 5 (174820334923397) false).map Grid.toRows)
private def box30328_26_gram487_left : Option (Grid 12) := box30328_26_gram487_leftRows.map Grid.ofRows
private theorem box30328_26_gram487_left_eq : splitChild? row30328Orientation.signs box30328_26_gram487_run0 0 0 0 5 (174820334923397) false = box30328_26_gram487_left := by decide +kernel

private def box30328_26_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram487_run0 0 0 0 5 (174820334923397) true).map Grid.toRows)
private def box30328_26_gram487_right : Option (Grid 12) := box30328_26_gram487_rightRows.map Grid.ofRows
private theorem box30328_26_gram487_right_eq : splitChild? row30328Orientation.signs box30328_26_gram487_run0 0 0 0 5 (174820334923397) true = box30328_26_gram487_right := by decide +kernel

private def box30328_26_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram487_left.bind (run row30328Orientation.signs 19 0xa8b787b0b0a58073a05187b0a1b0a0b571a5b0a58073b052a05187b0a1b0b2a0b05272502150))).map Grid.toRows)
private def box30328_26_gram488_run0 : Option (Grid 12) := box30328_26_gram488_run0Rows.map Grid.ofRows
private theorem box30328_26_gram488_run0_eq : (box30328_26_gram487_left.bind (run row30328Orientation.signs 19 0xa8b787b0b0a58073a05187b0a1b0a0b571a5b0a58073b052a05187b0a1b0b2a0b05272502150)) = box30328_26_gram488_run0 := by decide +kernel

private theorem box30328_26_gram488_run : box30328_26_gram487_left.bind (run row30328Orientation.signs 19 0xa8b787b0b0a58073a05187b0a1b0a0b571a5b0a58073b052a05187b0a1b0b2a0b05272502150) = box30328_26_gram488_run0 :=
  box30328_26_gram488_run0_eq

private def box30328_26_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram488_run0 0 0 5 7 (-157834064921689) false).map Grid.toRows)
private def box30328_26_gram488_left : Option (Grid 12) := box30328_26_gram488_leftRows.map Grid.ofRows
private theorem box30328_26_gram488_left_eq : splitChild? row30328Orientation.signs box30328_26_gram488_run0 0 0 5 7 (-157834064921689) false = box30328_26_gram488_left := by decide +kernel

private def box30328_26_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram488_run0 0 0 5 7 (-157834064921689) true).map Grid.toRows)
private def box30328_26_gram488_right : Option (Grid 12) := box30328_26_gram488_rightRows.map Grid.ofRows
private theorem box30328_26_gram488_right_eq : splitChild? row30328Orientation.signs box30328_26_gram488_run0 0 0 5 7 (-157834064921689) true = box30328_26_gram488_right := by decide +kernel

private def box30328_26_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram488_left.bind (run row30328Orientation.signs 32 0x87508730852082b6807387538253805286b0867087305310321082b680b68653825365726072b0526571867063703270317063b872b5b3a571a5b0a5ba758673827380738753a372617231726072b2715370327072507150))).map Grid.toRows)
private def box30328_26_gram489_run0 : Option (Grid 12) := box30328_26_gram489_run0Rows.map Grid.ofRows
private theorem box30328_26_gram489_run0_eq : (box30328_26_gram488_left.bind (run row30328Orientation.signs 32 0x87508730852082b6807387538253805286b0867087305310321082b680b68653825365726072b0526571867063703270317063b872b5b3a571a5b0a5ba758673827380738753a372617231726072b2715370327072507150)) = box30328_26_gram489_run0 := by decide +kernel

private def box30328_26_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram489_run0.bind (run row30328Orientation.signs 12 0x87508730852082b6807387538253805286b0867087305310))).map Grid.toRows)
private def box30328_26_gram489_run32 : Option (Grid 12) := box30328_26_gram489_run32Rows.map Grid.ofRows
private theorem box30328_26_gram489_run32_eq : (box30328_26_gram489_run0.bind (run row30328Orientation.signs 12 0x87508730852082b6807387538253805286b0867087305310)) = box30328_26_gram489_run32 := by decide +kernel

private theorem box30328_26_gram489_run : box30328_26_gram488_left.bind (run row30328Orientation.signs 44 0x87508730852082b6807387538253805286b0867087305310321082b680b68653825365726072b0526571867063703270317063b872b5b3a571a5b0a5ba758673827380738753a372617231726072b2715370327072507150) = box30328_26_gram489_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x87508730852082b6807387538253805286b0867087305310321082b680b68653825365726072b0526571867063703270317063b872b5b3a571a5b0a5ba758673827380738753a372617231726072b2715370327072507150 box30328_26_gram489_run0_eq (box30328_26_gram489_run32_eq)

def box30328_26_gram489 : Tree 12 := .close 44 0x87508730852082b6807387538253805286b0867087305310321082b680b68653825365726072b0526571867063703270317063b872b5b3a571a5b0a5ba758673827380738753a372617231726072b2715370327072507150
private theorem box30328_26_gram489_checked : box30328_26_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram488_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram489_run (by decide +kernel)

private def box30328_26_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram488_right.bind (run row30328Orientation.signs 32 0x7063605263b8658786758765657287326532873063b882b680b6b3a5867380738753825382a072a063706520b3105310321063b882b6a051a1b086a03170b310a2b5a0b5b1a5b0a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875a85387535370))).map Grid.toRows)
private def box30328_26_gram490_run0 : Option (Grid 12) := box30328_26_gram490_run0Rows.map Grid.ofRows
private theorem box30328_26_gram490_run0_eq : (box30328_26_gram488_right.bind (run row30328Orientation.signs 32 0x7063605263b8658786758765657287326532873063b882b680b6b3a5867380738753825382a072a063706520b3105310321063b882b6a051a1b086a03170b310a2b5a0b5b1a5b0a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875a85387535370)) = box30328_26_gram490_run0 := by decide +kernel

private def box30328_26_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram490_run0.bind (run row30328Orientation.signs 28 0x7063605263b8658786758765657287326532873063b882b680b6b3a5867380738753825382a072a063706520b3105310321063b882b6a051))).map Grid.toRows)
private def box30328_26_gram490_run32 : Option (Grid 12) := box30328_26_gram490_run32Rows.map Grid.ofRows
private theorem box30328_26_gram490_run32_eq : (box30328_26_gram490_run0.bind (run row30328Orientation.signs 28 0x7063605263b8658786758765657287326532873063b882b680b6b3a5867380738753825382a072a063706520b3105310321063b882b6a051)) = box30328_26_gram490_run32 := by decide +kernel

private theorem box30328_26_gram490_run : box30328_26_gram488_right.bind (run row30328Orientation.signs 60 0x7063605263b8658786758765657287326532873063b882b680b6b3a5867380738753825382a072a063706520b3105310321063b882b6a051a1b086a03170b310a2b5a0b5b1a5b0a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875a85387535370) = box30328_26_gram490_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x7063605263b8658786758765657287326532873063b882b680b6b3a5867380738753825382a072a063706520b3105310321063b882b6a051a1b086a03170b310a2b5a0b5b1a5b0a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875a85387535370 box30328_26_gram490_run0_eq (box30328_26_gram490_run32_eq)

def box30328_26_gram490 : Tree 12 := .close 60 0x7063605263b8658786758765657287326532873063b882b680b6b3a5867380738753825382a072a063706520b3105310321063b882b6a051a1b086a03170b310a2b5a0b5b1a5b0a58073a67231726072b052a05187b0a1b071b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75a875a85387535370
private theorem box30328_26_gram490_checked : box30328_26_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram488_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram490_run (by decide +kernel)

def box30328_26_gram488 : Tree 12 := .split 19 0xa8b787b0b0a58073a05187b0a1b0a0b571a5b0a58073b052a05187b0a1b0b2a0b05272502150 5 7 (-157834064921689) box30328_26_gram489 box30328_26_gram490
private theorem box30328_26_gram488_checked : box30328_26_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram487_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram488_run box30328_26_gram488_left_eq box30328_26_gram488_right_eq box30328_26_gram489_checked box30328_26_gram490_checked

private def box30328_26_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram487_right.bind (run row30328Orientation.signs 29 0x852082b68073865382535382876280528532653263b882b686538253637063b8b3a586738273875365726072b352b27153703270725071506520))).map Grid.toRows)
private def box30328_26_gram491_run0 : Option (Grid 12) := box30328_26_gram491_run0Rows.map Grid.ofRows
private theorem box30328_26_gram491_run0_eq : (box30328_26_gram487_right.bind (run row30328Orientation.signs 29 0x852082b68073865382535382876280528532653263b882b686538253637063b8b3a586738273875365726072b352b27153703270725071506520)) = box30328_26_gram491_run0 := by decide +kernel

private theorem box30328_26_gram491_run : box30328_26_gram487_right.bind (run row30328Orientation.signs 29 0x852082b68073865382535382876280528532653263b882b686538253637063b8b3a586738273875365726072b352b27153703270725071506520) = box30328_26_gram491_run0 :=
  box30328_26_gram491_run0_eq

def box30328_26_gram491 : Tree 12 := .close 29 0x852082b68073865382535382876280528532653263b882b686538253637063b8b3a586738273875365726072b352b27153703270725071506520
private theorem box30328_26_gram491_checked : box30328_26_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram487_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram491_run (by decide +kernel)

def box30328_26_gram487 : Tree 12 := .split 2 0x63706072 0 5 (174820334923397) box30328_26_gram488 box30328_26_gram491
private theorem box30328_26_gram487_checked : box30328_26_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram486_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram487_run box30328_26_gram487_left_eq box30328_26_gram487_right_eq box30328_26_gram488_checked box30328_26_gram491_checked

private def box30328_26_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram486_right.bind (run row30328Orientation.signs 32 0x8052853232a082508520a3b7b38782768073805287b08670873082b68052867082b68073825387b032a08670a3708730805282b6a0b58253b05286a0b2a082a0a8b7b0a58273a0738073a8538753a672a37260725370327072507230))).map Grid.toRows)
private def box30328_26_gram492_run0 : Option (Grid 12) := box30328_26_gram492_run0Rows.map Grid.ofRows
private theorem box30328_26_gram492_run0_eq : (box30328_26_gram486_right.bind (run row30328Orientation.signs 32 0x8052853232a082508520a3b7b38782768073805287b08670873082b68052867082b68073825387b032a08670a3708730805282b6a0b58253b05286a0b2a082a0a8b7b0a58273a0738073a8538753a672a37260725370327072507230)) = box30328_26_gram492_run0 := by decide +kernel

private def box30328_26_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram492_run0.bind (run row30328Orientation.signs 14 0x8052853232a082508520a3b7b38782768073805287b08670873082b6))).map Grid.toRows)
private def box30328_26_gram492_run32 : Option (Grid 12) := box30328_26_gram492_run32Rows.map Grid.ofRows
private theorem box30328_26_gram492_run32_eq : (box30328_26_gram492_run0.bind (run row30328Orientation.signs 14 0x8052853232a082508520a3b7b38782768073805287b08670873082b6)) = box30328_26_gram492_run32 := by decide +kernel

private theorem box30328_26_gram492_run : box30328_26_gram486_right.bind (run row30328Orientation.signs 46 0x8052853232a082508520a3b7b38782768073805287b08670873082b68052867082b68073825387b032a08670a3708730805282b6a0b58253b05286a0b2a082a0a8b7b0a58273a0738073a8538753a672a37260725370327072507230) = box30328_26_gram492_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x8052853232a082508520a3b7b38782768073805287b08670873082b68052867082b68073825387b032a08670a3708730805282b6a0b58253b05286a0b2a082a0a8b7b0a58273a0738073a8538753a672a37260725370327072507230 box30328_26_gram492_run0_eq (box30328_26_gram492_run32_eq)

def box30328_26_gram492 : Tree 12 := .close 46 0x8052853232a082508520a3b7b38782768073805287b08670873082b68052867082b68073825387b032a08670a3708730805282b6a0b58253b05286a0b2a082a0a8b7b0a58273a0738073a8538753a672a37260725370327072507230
private theorem box30328_26_gram492_checked : box30328_26_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram486_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram492_run (by decide +kernel)

def box30328_26_gram486 : Tree 12 := .split 14 0x6372327072b5a0b5b052b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075 0 7 (106910469005980) box30328_26_gram487 box30328_26_gram492
private theorem box30328_26_gram486_checked : box30328_26_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram485_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram486_run box30328_26_gram486_left_eq box30328_26_gram486_right_eq box30328_26_gram487_checked box30328_26_gram492_checked

private def box30328_26_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram485_right.bind (run row30328Orientation.signs 9 0xb2a072a0a0b565a7b0a7a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram493_run0 : Option (Grid 12) := box30328_26_gram493_run0Rows.map Grid.ofRows
private theorem box30328_26_gram493_run0_eq : (box30328_26_gram485_right.bind (run row30328Orientation.signs 9 0xb2a072a0a0b565a7b0a7a0b5b2a5b0a5ba75)) = box30328_26_gram493_run0 := by decide +kernel

private theorem box30328_26_gram493_run : box30328_26_gram485_right.bind (run row30328Orientation.signs 9 0xb2a072a0a0b565a7b0a7a0b5b2a5b0a5ba75) = box30328_26_gram493_run0 :=
  box30328_26_gram493_run0_eq

private def box30328_26_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram493_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram493_left : Option (Grid 12) := box30328_26_gram493_leftRows.map Grid.ofRows
private theorem box30328_26_gram493_left_eq : splitChild? row30328Orientation.signs box30328_26_gram493_run0 0 0 0 7 (106910469005980) false = box30328_26_gram493_left := by decide +kernel

private def box30328_26_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram493_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram493_right : Option (Grid 12) := box30328_26_gram493_rightRows.map Grid.ofRows
private theorem box30328_26_gram493_right_eq : splitChild? row30328Orientation.signs box30328_26_gram493_run0 0 0 0 7 (106910469005980) true = box30328_26_gram493_right := by decide +kernel

private def box30328_26_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram493_left.bind (run row30328Orientation.signs 4 0x6372327072b572a0))).map Grid.toRows)
private def box30328_26_gram494_run0 : Option (Grid 12) := box30328_26_gram494_run0Rows.map Grid.ofRows
private theorem box30328_26_gram494_run0_eq : (box30328_26_gram493_left.bind (run row30328Orientation.signs 4 0x6372327072b572a0)) = box30328_26_gram494_run0 := by decide +kernel

private theorem box30328_26_gram494_run : box30328_26_gram493_left.bind (run row30328Orientation.signs 4 0x6372327072b572a0) = box30328_26_gram494_run0 :=
  box30328_26_gram494_run0_eq

private def box30328_26_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram494_run0 0 0 0 5 (174820334923397) false).map Grid.toRows)
private def box30328_26_gram494_left : Option (Grid 12) := box30328_26_gram494_leftRows.map Grid.ofRows
private theorem box30328_26_gram494_left_eq : splitChild? row30328Orientation.signs box30328_26_gram494_run0 0 0 0 5 (174820334923397) false = box30328_26_gram494_left := by decide +kernel

private def box30328_26_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram494_run0 0 0 0 5 (174820334923397) true).map Grid.toRows)
private def box30328_26_gram494_right : Option (Grid 12) := box30328_26_gram494_rightRows.map Grid.ofRows
private theorem box30328_26_gram494_right_eq : splitChild? row30328Orientation.signs box30328_26_gram494_run0 0 0 0 5 (174820334923397) true = box30328_26_gram494_right := by decide +kernel

private def box30328_26_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram494_left.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_26_gram495_run0 : Option (Grid 12) := box30328_26_gram495_run0Rows.map Grid.ofRows
private theorem box30328_26_gram495_run0_eq : (box30328_26_gram494_left.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150)) = box30328_26_gram495_run0 := by decide +kernel

private theorem box30328_26_gram495_run : box30328_26_gram494_left.bind (run row30328Orientation.signs 11 0xa0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150) = box30328_26_gram495_run0 :=
  box30328_26_gram495_run0_eq

private def box30328_26_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram495_run0 0 0 5 7 (-137457583737521) false).map Grid.toRows)
private def box30328_26_gram495_left : Option (Grid 12) := box30328_26_gram495_leftRows.map Grid.ofRows
private theorem box30328_26_gram495_left_eq : splitChild? row30328Orientation.signs box30328_26_gram495_run0 0 0 5 7 (-137457583737521) false = box30328_26_gram495_left := by decide +kernel

private def box30328_26_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram495_run0 0 0 5 7 (-137457583737521) true).map Grid.toRows)
private def box30328_26_gram495_right : Option (Grid 12) := box30328_26_gram495_rightRows.map Grid.ofRows
private theorem box30328_26_gram495_right_eq : splitChild? row30328Orientation.signs box30328_26_gram495_run0 0 0 5 7 (-137457583737521) true = box30328_26_gram495_right := by decide +kernel

private def box30328_26_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram495_left.bind (run row30328Orientation.signs 32 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275876587637263873265326370873063b882b680b68673827380738753607272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b0b2a072a03170b310a2b5b1a571a5b0a5b275a1753172a072b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram496_run0 : Option (Grid 12) := box30328_26_gram496_run0Rows.map Grid.ofRows
private theorem box30328_26_gram496_run0_eq : (box30328_26_gram495_left.bind (run row30328Orientation.signs 32 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275876587637263873265326370873063b882b680b68673827380738753607272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b0b2a072a03170b310a2b5b1a571a5b0a5b275a1753172a072b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a0b5b0a5ba75)) = box30328_26_gram496_run0 := by decide +kernel

private def box30328_26_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram496_run0.bind (run row30328Orientation.signs 32 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275876587637263873265326370873063b882b680b68673827380738753607272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a051))).map Grid.toRows)
private def box30328_26_gram496_run32 : Option (Grid 12) := box30328_26_gram496_run32Rows.map Grid.ofRows
private theorem box30328_26_gram496_run32_eq : (box30328_26_gram496_run0.bind (run row30328Orientation.signs 32 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275876587637263873265326370873063b882b680b68673827380738753607272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a051)) = box30328_26_gram496_run32 := by decide +kernel

private def box30328_26_gram496_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram496_run32.bind (run row30328Orientation.signs 13 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275))).map Grid.toRows)
private def box30328_26_gram496_run64 : Option (Grid 12) := box30328_26_gram496_run64Rows.map Grid.ofRows
private theorem box30328_26_gram496_run64_eq : (box30328_26_gram496_run32.bind (run row30328Orientation.signs 13 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275)) = box30328_26_gram496_run64 := by decide +kernel

private theorem box30328_26_gram496_run : box30328_26_gram495_left.bind (run row30328Orientation.signs 77 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275876587637263873265326370873063b882b680b68673827380738753607272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b0b2a072a03170b310a2b5b1a571a5b0a5b275a1753172a072b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a0b5b0a5ba75) = box30328_26_gram496_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275876587637263873265326370873063b882b680b68673827380738753607272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b0b2a072a03170b310a2b5b1a571a5b0a5b275a1753172a072b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a0b5b0a5ba75 box30328_26_gram496_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275876587637263873265326370873063b882b680b68673827380738753607272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a051 box30328_26_gram496_run32_eq (box30328_26_gram496_run64_eq))

def box30328_26_gram496 : Tree 12 := .close 77 0x532032a8a8b7a3b7b387538685768276a2b5768572858675b275876587637263873265326370873063b882b680b68673827380738753607272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b0b2a072a03170b310a2b5b1a571a5b0a5b275a1753172a072b052a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b052a1b0b2a0b3a7a0b5b0a5ba75
private theorem box30328_26_gram496_checked : box30328_26_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram495_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram496_run (by decide +kernel)

private def box30328_26_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram495_right.bind (run row30328Orientation.signs 32 0x7063607272a06370763063b8a2b5b275607386536572a0726072a0516370b3105310721063b853a7b0a7b1a571a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b5a0b571a5ba75a1b0b2a072a0))).map Grid.toRows)
private def box30328_26_gram497_run0 : Option (Grid 12) := box30328_26_gram497_run0Rows.map Grid.ofRows
private theorem box30328_26_gram497_run0_eq : (box30328_26_gram495_right.bind (run row30328Orientation.signs 32 0x7063607272a06370763063b8a2b5b275607386536572a0726072a0516370b3105310721063b853a7b0a7b1a571a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b5a0b571a5ba75a1b0b2a072a0)) = box30328_26_gram497_run0 := by decide +kernel

private def box30328_26_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram497_run0.bind (run row30328Orientation.signs 23 0x7063607272a06370763063b8a2b5b275607386536572a0726072a0516370b3105310721063b853a7b0a7b1a571a5))).map Grid.toRows)
private def box30328_26_gram497_run32 : Option (Grid 12) := box30328_26_gram497_run32Rows.map Grid.ofRows
private theorem box30328_26_gram497_run32_eq : (box30328_26_gram497_run0.bind (run row30328Orientation.signs 23 0x7063607272a06370763063b8a2b5b275607386536572a0726072a0516370b3105310721063b853a7b0a7b1a571a5)) = box30328_26_gram497_run32 := by decide +kernel

private theorem box30328_26_gram497_run : box30328_26_gram495_right.bind (run row30328Orientation.signs 55 0x7063607272a06370763063b8a2b5b275607386536572a0726072a0516370b3105310721063b853a7b0a7b1a571a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b5a0b571a5ba75a1b0b2a072a0) = box30328_26_gram497_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x7063607272a06370763063b8a2b5b275607386536572a0726072a0516370b3105310721063b853a7b0a7b1a571a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b5a0b571a5ba75a1b0b2a072a0 box30328_26_gram497_run0_eq (box30328_26_gram497_run32_eq)

def box30328_26_gram497 : Tree 12 := .close 55 0x7063607272a06370763063b8a2b5b275607386536572a0726072a0516370b3105310721063b853a7b0a7b1a571a58675a175b3a26572a37231726072b052a0513270a12071207210a0b7a2b572b571a5b275a172b05272a07120b3a7b2a7a2b572b5a0b571a5ba75a1b0b2a072a0
private theorem box30328_26_gram497_checked : box30328_26_gram497.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram495_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram497_run (by decide +kernel)

def box30328_26_gram495 : Tree 12 := .split 11 0xa0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b0522150 5 7 (-137457583737521) box30328_26_gram496 box30328_26_gram497
private theorem box30328_26_gram495_checked : box30328_26_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram494_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram495_run box30328_26_gram495_left_eq box30328_26_gram495_right_eq box30328_26_gram496_checked box30328_26_gram497_checked

private def box30328_26_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram494_right.bind (run row30328Orientation.signs 32 0x3172b052b2a072a0637032707130a2b5b1a571a5b0a5807363a231726072b052a1b0b2a072a032707130a2b5a0b5b1a571a5b052a1b0b2a072a0a2b572b5a0b5b0a5b052b2a03120a8b7a0b5b05287b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_26_gram498_run0 : Option (Grid 12) := box30328_26_gram498_run0Rows.map Grid.ofRows
private theorem box30328_26_gram498_run0_eq : (box30328_26_gram494_right.bind (run row30328Orientation.signs 32 0x3172b052b2a072a0637032707130a2b5b1a571a5b0a5807363a231726072b052a1b0b2a072a032707130a2b5a0b5b1a571a5b052a1b0b2a072a0a2b572b5a0b5b0a5b052b2a03120a8b7a0b5b05287b0b2a0a0b5b0a52150)) = box30328_26_gram498_run0 := by decide +kernel

private def box30328_26_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram498_run0.bind (run row30328Orientation.signs 12 0x3172b052b2a072a0637032707130a2b5b1a571a5b0a58073))).map Grid.toRows)
private def box30328_26_gram498_run32 : Option (Grid 12) := box30328_26_gram498_run32Rows.map Grid.ofRows
private theorem box30328_26_gram498_run32_eq : (box30328_26_gram498_run0.bind (run row30328Orientation.signs 12 0x3172b052b2a072a0637032707130a2b5b1a571a5b0a58073)) = box30328_26_gram498_run32 := by decide +kernel

private theorem box30328_26_gram498_run : box30328_26_gram494_right.bind (run row30328Orientation.signs 44 0x3172b052b2a072a0637032707130a2b5b1a571a5b0a5807363a231726072b052a1b0b2a072a032707130a2b5a0b5b1a571a5b052a1b0b2a072a0a2b572b5a0b5b0a5b052b2a03120a8b7a0b5b05287b0b2a0a0b5b0a52150) = box30328_26_gram498_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x3172b052b2a072a0637032707130a2b5b1a571a5b0a5807363a231726072b052a1b0b2a072a032707130a2b5a0b5b1a571a5b052a1b0b2a072a0a2b572b5a0b5b0a5b052b2a03120a8b7a0b5b05287b0b2a0a0b5b0a52150 box30328_26_gram498_run0_eq (box30328_26_gram498_run32_eq)

private def box30328_26_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram498_run32 0 0 5 7 (-137457583737521) false).map Grid.toRows)
private def box30328_26_gram498_left : Option (Grid 12) := box30328_26_gram498_leftRows.map Grid.ofRows
private theorem box30328_26_gram498_left_eq : splitChild? row30328Orientation.signs box30328_26_gram498_run32 0 0 5 7 (-137457583737521) false = box30328_26_gram498_left := by decide +kernel

private def box30328_26_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram498_run32 0 0 5 7 (-137457583737521) true).map Grid.toRows)
private def box30328_26_gram498_right : Option (Grid 12) := box30328_26_gram498_rightRows.map Grid.ofRows
private theorem box30328_26_gram498_right_eq : splitChild? row30328Orientation.signs box30328_26_gram498_run32 0 0 5 7 (-137457583737521) true = box30328_26_gram498_right := by decide +kernel

private def box30328_26_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram498_left.bind (run row30328Orientation.signs 32 0x70636052652063b86587b3a58675876560738732653282a072a087306520b3105310321063b882b6a2b5a0b5b1a58673b0528052a1b0b2a082a0637031707130b31063b8a8b782b6a2b5a0b586738073a853b3a2a37231726072b05287b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba75867387535370b310))).map Grid.toRows)
private def box30328_26_gram499_run0 : Option (Grid 12) := box30328_26_gram499_run0Rows.map Grid.ofRows
private theorem box30328_26_gram499_run0_eq : (box30328_26_gram498_left.bind (run row30328Orientation.signs 32 0x70636052652063b86587b3a58675876560738732653282a072a087306520b3105310321063b882b6a2b5a0b5b1a58673b0528052a1b0b2a082a0637031707130b31063b8a8b782b6a2b5a0b586738073a853b3a2a37231726072b05287b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba75867387535370b310)) = box30328_26_gram499_run0 := by decide +kernel

private def box30328_26_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram499_run0.bind (run row30328Orientation.signs 30 0x70636052652063b86587b3a58675876560738732653282a072a087306520b3105310321063b882b6a2b5a0b5b1a58673b0528052a1b0b2a082a06370))).map Grid.toRows)
private def box30328_26_gram499_run32 : Option (Grid 12) := box30328_26_gram499_run32Rows.map Grid.ofRows
private theorem box30328_26_gram499_run32_eq : (box30328_26_gram499_run0.bind (run row30328Orientation.signs 30 0x70636052652063b86587b3a58675876560738732653282a072a087306520b3105310321063b882b6a2b5a0b5b1a58673b0528052a1b0b2a082a06370)) = box30328_26_gram499_run32 := by decide +kernel

private theorem box30328_26_gram499_run : box30328_26_gram498_left.bind (run row30328Orientation.signs 62 0x70636052652063b86587b3a58675876560738732653282a072a087306520b3105310321063b882b6a2b5a0b5b1a58673b0528052a1b0b2a082a0637031707130b31063b8a8b782b6a2b5a0b586738073a853b3a2a37231726072b05287b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba75867387535370b310) = box30328_26_gram499_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x70636052652063b86587b3a58675876560738732653282a072a087306520b3105310321063b882b6a2b5a0b5b1a58673b0528052a1b0b2a082a0637031707130b31063b8a8b782b6a2b5a0b586738073a853b3a2a37231726072b05287b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba75867387535370b310 box30328_26_gram499_run0_eq (box30328_26_gram499_run32_eq)

def box30328_26_gram499 : Tree 12 := .close 62 0x70636052652063b86587b3a58675876560738732653282a072a087306520b3105310321063b882b6a2b5a0b5b1a58673b0528052a1b0b2a082a0637031707130b31063b8a8b782b6a2b5a0b586738073a853b3a2a37231726072b05287b0b2a072a0327063b8b3a7a2b572b5a0b571a5b0a5ba75867387535370b310
private theorem box30328_26_gram499_checked : box30328_26_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram498_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram499_run (by decide +kernel)

private def box30328_26_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram498_right.bind (run row30328Orientation.signs 32 0x7685867587658763873265326370873076305310321063b882b660738653805282a063703170b310531063b882b686738073a8536572a37231726072b05287b072a032707120b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a1756572b3105310))).map Grid.toRows)
private def box30328_26_gram500_run0 : Option (Grid 12) := box30328_26_gram500_run0Rows.map Grid.ofRows
private theorem box30328_26_gram500_run0_eq : (box30328_26_gram498_right.bind (run row30328Orientation.signs 32 0x7685867587658763873265326370873076305310321063b882b660738653805282a063703170b310531063b882b686738073a8536572a37231726072b05287b072a032707120b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a1756572b3105310)) = box30328_26_gram500_run0 := by decide +kernel

private def box30328_26_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram500_run0.bind (run row30328Orientation.signs 20 0x7685867587658763873265326370873076305310321063b882b660738653805282a063703170b310))).map Grid.toRows)
private def box30328_26_gram500_run32 : Option (Grid 12) := box30328_26_gram500_run32Rows.map Grid.ofRows
private theorem box30328_26_gram500_run32_eq : (box30328_26_gram500_run0.bind (run row30328Orientation.signs 20 0x7685867587658763873265326370873076305310321063b882b660738653805282a063703170b310)) = box30328_26_gram500_run32 := by decide +kernel

private theorem box30328_26_gram500_run : box30328_26_gram498_right.bind (run row30328Orientation.signs 52 0x7685867587658763873265326370873076305310321063b882b660738653805282a063703170b310531063b882b686738073a8536572a37231726072b05287b072a032707120b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a1756572b3105310) = box30328_26_gram500_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x7685867587658763873265326370873076305310321063b882b660738653805282a063703170b310531063b882b686738073a8536572a37231726072b05287b072a032707120b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a1756572b3105310 box30328_26_gram500_run0_eq (box30328_26_gram500_run32_eq)

def box30328_26_gram500 : Tree 12 := .close 52 0x7685867587658763873265326370873076305310321063b882b660738653805282a063703170b310531063b882b686738073a8536572a37231726072b05287b072a032707120b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8758675b275a1756572b3105310
private theorem box30328_26_gram500_checked : box30328_26_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram498_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram500_run (by decide +kernel)

def box30328_26_gram498 : Tree 12 := .split 44 0x3172b052b2a072a0637032707130a2b5b1a571a5b0a5807363a231726072b052a1b0b2a072a032707130a2b5a0b5b1a571a5b052a1b0b2a072a0a2b572b5a0b5b0a5b052b2a03120a8b7a0b5b05287b0b2a0a0b5b0a52150 5 7 (-137457583737521) box30328_26_gram499 box30328_26_gram500
private theorem box30328_26_gram498_checked : box30328_26_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram494_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram498_run box30328_26_gram498_left_eq box30328_26_gram498_right_eq box30328_26_gram499_checked box30328_26_gram500_checked

def box30328_26_gram494 : Tree 12 := .split 4 0x6372327072b572a0 0 5 (174820334923397) box30328_26_gram495 box30328_26_gram498
private theorem box30328_26_gram494_checked : box30328_26_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram493_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram494_run box30328_26_gram494_left_eq box30328_26_gram494_right_eq box30328_26_gram495_checked box30328_26_gram498_checked

private def box30328_26_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram493_right.bind (run row30328Orientation.signs 32 0xa2b5b275a372317272a032a0a2b5a0b571a5b275a372b052a1b072a032a071303120a2b572b5a0b5b275a372b052b2a072a032a0a2b572b5a0b5a372b052b2a072a03270a2b572b5a0b5b052b2a072a0a2b5a0b5b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230))).map Grid.toRows)
private def box30328_26_gram501_run0 : Option (Grid 12) := box30328_26_gram501_run0Rows.map Grid.ofRows
private theorem box30328_26_gram501_run0_eq : (box30328_26_gram493_right.bind (run row30328Orientation.signs 32 0xa2b5b275a372317272a032a0a2b5a0b571a5b275a372b052a1b072a032a071303120a2b572b5a0b5b275a372b052b2a072a032a0a2b572b5a0b5a372b052b2a072a03270a2b572b5a0b5b052b2a072a0a2b5a0b5b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230)) = box30328_26_gram501_run0 := by decide +kernel

private def box30328_26_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram501_run0.bind (run row30328Orientation.signs 21 0xa2b5b275a372317272a032a0a2b5a0b571a5b275a372b052a1b072a032a071303120a2b572b5a0b5b275))).map Grid.toRows)
private def box30328_26_gram501_run32 : Option (Grid 12) := box30328_26_gram501_run32Rows.map Grid.ofRows
private theorem box30328_26_gram501_run32_eq : (box30328_26_gram501_run0.bind (run row30328Orientation.signs 21 0xa2b5b275a372317272a032a0a2b5a0b571a5b275a372b052a1b072a032a071303120a2b572b5a0b5b275)) = box30328_26_gram501_run32 := by decide +kernel

private theorem box30328_26_gram501_run : box30328_26_gram493_right.bind (run row30328Orientation.signs 53 0xa2b5b275a372317272a032a0a2b5a0b571a5b275a372b052a1b072a032a071303120a2b572b5a0b5b275a372b052b2a072a032a0a2b572b5a0b5a372b052b2a072a03270a2b572b5a0b5b052b2a072a0a2b5a0b5b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230) = box30328_26_gram501_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0xa2b5b275a372317272a032a0a2b5a0b571a5b275a372b052a1b072a032a071303120a2b572b5a0b5b275a372b052b2a072a032a0a2b572b5a0b5a372b052b2a072a03270a2b572b5a0b5b052b2a072a0a2b5a0b5b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230 box30328_26_gram501_run0_eq (box30328_26_gram501_run32_eq)

private def box30328_26_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram501_run32 0 0 0 5 (174820334923397) false).map Grid.toRows)
private def box30328_26_gram501_left : Option (Grid 12) := box30328_26_gram501_leftRows.map Grid.ofRows
private theorem box30328_26_gram501_left_eq : splitChild? row30328Orientation.signs box30328_26_gram501_run32 0 0 0 5 (174820334923397) false = box30328_26_gram501_left := by decide +kernel

private def box30328_26_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram501_run32 0 0 0 5 (174820334923397) true).map Grid.toRows)
private def box30328_26_gram501_right : Option (Grid 12) := box30328_26_gram501_rightRows.map Grid.ofRows
private theorem box30328_26_gram501_right_eq : splitChild? row30328Orientation.signs box30328_26_gram501_run32 0 0 0 5 (174820334923397) true = box30328_26_gram501_right := by decide +kernel

private def box30328_26_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram501_left.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b8658786728052873082b68673805263b882b6867382538230b310321063b8b1a586738073875363a2b31053103170713071a53172a1b072a032a063707130a2b5b1a571a5b0a5b275a37231726072a1b072a032a07130a2b5a0b571a5b0a5b275a372a1723172b05272a032a021507130))).map Grid.toRows)
private def box30328_26_gram502_run0 : Option (Grid 12) := box30328_26_gram502_run0Rows.map Grid.ofRows
private theorem box30328_26_gram502_run0_eq : (box30328_26_gram501_left.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b8658786728052873082b68673805263b882b6867382538230b310321063b8b1a586738073875363a2b31053103170713071a53172a1b072a032a063707130a2b5b1a571a5b0a5b275a37231726072a1b072a032a07130a2b5a0b571a5b0a5b275a372a1723172b05272a032a021507130)) = box30328_26_gram502_run0 := by decide +kernel

private def box30328_26_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram502_run0.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b8658786728052873082b68673805263b882b6867382538230b310321063b8b1a586738073875363a2b310531031707130))).map Grid.toRows)
private def box30328_26_gram502_run32 : Option (Grid 12) := box30328_26_gram502_run32Rows.map Grid.ofRows
private theorem box30328_26_gram502_run32_eq : (box30328_26_gram502_run0.bind (run row30328Orientation.signs 32 0x652065878765607360526532873063b8658786728052873082b68673805263b882b6867382538230b310321063b8b1a586738073875363a2b310531031707130)) = box30328_26_gram502_run32 := by decide +kernel

private theorem box30328_26_gram502_run : box30328_26_gram501_left.bind (run row30328Orientation.signs 64 0x652065878765607360526532873063b8658786728052873082b68673805263b882b6867382538230b310321063b8b1a586738073875363a2b31053103170713071a53172a1b072a032a063707130a2b5b1a571a5b0a5b275a37231726072a1b072a032a07130a2b5a0b571a5b0a5b275a372a1723172b05272a032a021507130) = box30328_26_gram502_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x652065878765607360526532873063b8658786728052873082b68673805263b882b6867382538230b310321063b8b1a586738073875363a2b31053103170713071a53172a1b072a032a063707130a2b5b1a571a5b0a5b275a37231726072a1b072a032a07130a2b5a0b571a5b0a5b275a372a1723172b05272a032a021507130 box30328_26_gram502_run0_eq (box30328_26_gram502_run32_eq)

def box30328_26_gram502 : Tree 12 := .close 64 0x652065878765607360526532873063b8658786728052873082b68673805263b882b6867382538230b310321063b8b1a586738073875363a2b31053103170713071a53172a1b072a032a063707130a2b5b1a571a5b0a5b275a37231726072a1b072a032a07130a2b5a0b571a5b0a5b275a372a1723172b05272a032a021507130
private theorem box30328_26_gram502_checked : box30328_26_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram501_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram502_run (by decide +kernel)

private def box30328_26_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram501_right.bind (run row30328Orientation.signs 32 0x652060b865878675807387b087306072b0528052b2a082a072a082b6a2b5a0b5b0a5b05286a0b2a0a8b7a2b5a0b58073a853a6726072b05287b0b2a0b0a55370))).map Grid.toRows)
private def box30328_26_gram503_run0 : Option (Grid 12) := box30328_26_gram503_run0Rows.map Grid.ofRows
private theorem box30328_26_gram503_run0_eq : (box30328_26_gram501_right.bind (run row30328Orientation.signs 32 0x652060b865878675807387b087306072b0528052b2a082a072a082b6a2b5a0b5b0a5b05286a0b2a0a8b7a2b5a0b58073a853a6726072b05287b0b2a0b0a55370)) = box30328_26_gram503_run0 := by decide +kernel

private theorem box30328_26_gram503_run : box30328_26_gram501_right.bind (run row30328Orientation.signs 32 0x652060b865878675807387b087306072b0528052b2a082a072a082b6a2b5a0b5b0a5b05286a0b2a0a8b7a2b5a0b58073a853a6726072b05287b0b2a0b0a55370) = box30328_26_gram503_run0 :=
  box30328_26_gram503_run0_eq

def box30328_26_gram503 : Tree 12 := .close 32 0x652060b865878675807387b087306072b0528052b2a082a072a082b6a2b5a0b5b0a5b05286a0b2a0a8b7a2b5a0b58073a853a6726072b05287b0b2a0b0a55370
private theorem box30328_26_gram503_checked : box30328_26_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram501_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram503_run (by decide +kernel)

def box30328_26_gram501 : Tree 12 := .split 53 0xa2b5b275a372317272a032a0a2b5a0b571a5b275a372b052a1b072a032a071303120a2b572b5a0b5b275a372b052b2a072a032a0a2b572b5a0b5a372b052b2a072a03270a2b572b5a0b5b052b2a072a0a2b5a0b5b052b2a0b3a7b0a7a0b5b0a5a0736372b05232707230 0 5 (174820334923397) box30328_26_gram502 box30328_26_gram503
private theorem box30328_26_gram501_checked : box30328_26_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram493_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram501_run box30328_26_gram501_left_eq box30328_26_gram501_right_eq box30328_26_gram502_checked box30328_26_gram503_checked

def box30328_26_gram493 : Tree 12 := .split 9 0xb2a072a0a0b565a7b0a7a0b5b2a5b0a5ba75 0 7 (106910469005980) box30328_26_gram494 box30328_26_gram501
private theorem box30328_26_gram493_checked : box30328_26_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram485_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram493_run box30328_26_gram493_left_eq box30328_26_gram493_right_eq box30328_26_gram494_checked box30328_26_gram501_checked

def box30328_26_gram485 : Tree 12 := .split 1 0xa073 5 7 (-147645824329605) box30328_26_gram486 box30328_26_gram493
theorem box30328_26_gram485_checked : box30328_26_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram467_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram485_run box30328_26_gram485_left_eq box30328_26_gram485_right_eq box30328_26_gram486_checked box30328_26_gram493_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
