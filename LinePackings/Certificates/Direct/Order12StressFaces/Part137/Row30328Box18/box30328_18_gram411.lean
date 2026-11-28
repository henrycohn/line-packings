module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram393_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_18_gram411_run0 : Option (Grid 12) := box30328_18_gram411_run0Rows.map Grid.ofRows
private theorem box30328_18_gram411_run0_eq : (box30328_18_gram393_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_18_gram411_run0 := by decide +kernel

private theorem box30328_18_gram411_run : box30328_18_gram393_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_18_gram411_run0 :=
  box30328_18_gram411_run0_eq

private def box30328_18_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram411_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram411_left : Option (Grid 12) := box30328_18_gram411_leftRows.map Grid.ofRows
private theorem box30328_18_gram411_left_eq : splitChild? row30328Orientation.signs box30328_18_gram411_run0 0 0 0 7 (138304980232201) false = box30328_18_gram411_left := by decide +kernel

private def box30328_18_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram411_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram411_right : Option (Grid 12) := box30328_18_gram411_rightRows.map Grid.ofRows
private theorem box30328_18_gram411_right_eq : splitChild? row30328Orientation.signs box30328_18_gram411_run0 0 0 0 7 (138304980232201) true = box30328_18_gram411_right := by decide +kernel

private def box30328_18_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram411_left.bind (run row30328Orientation.signs 3 0x637272a03270))).map Grid.toRows)
private def box30328_18_gram412_run0 : Option (Grid 12) := box30328_18_gram412_run0Rows.map Grid.ofRows
private theorem box30328_18_gram412_run0_eq : (box30328_18_gram411_left.bind (run row30328Orientation.signs 3 0x637272a03270)) = box30328_18_gram412_run0 := by decide +kernel

private theorem box30328_18_gram412_run : box30328_18_gram411_left.bind (run row30328Orientation.signs 3 0x637272a03270) = box30328_18_gram412_run0 :=
  box30328_18_gram412_run0_eq

private def box30328_18_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram412_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram412_left : Option (Grid 12) := box30328_18_gram412_leftRows.map Grid.ofRows
private theorem box30328_18_gram412_left_eq : splitChild? row30328Orientation.signs box30328_18_gram412_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram412_left := by decide +kernel

private def box30328_18_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram412_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram412_right : Option (Grid 12) := box30328_18_gram412_rightRows.map Grid.ofRows
private theorem box30328_18_gram412_right_eq : splitChild? row30328Orientation.signs box30328_18_gram412_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram412_right := by decide +kernel

private def box30328_18_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram412_left.bind (run row30328Orientation.signs 22 0xa372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_18_gram413_run0 : Option (Grid 12) := box30328_18_gram413_run0Rows.map Grid.ofRows
private theorem box30328_18_gram413_run0_eq : (box30328_18_gram412_left.bind (run row30328Orientation.signs 22 0xa372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0a7a0b5b0a5ba75b075)) = box30328_18_gram413_run0 := by decide +kernel

private theorem box30328_18_gram413_run : box30328_18_gram412_left.bind (run row30328Orientation.signs 22 0xa372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0a7a0b5b0a5ba75b075) = box30328_18_gram413_run0 :=
  box30328_18_gram413_run0_eq

private def box30328_18_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram413_run0 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram413_left : Option (Grid 12) := box30328_18_gram413_leftRows.map Grid.ofRows
private theorem box30328_18_gram413_left_eq : splitChild? row30328Orientation.signs box30328_18_gram413_run0 0 0 0 5 (149803737569230) false = box30328_18_gram413_left := by decide +kernel

private def box30328_18_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram413_run0 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram413_right : Option (Grid 12) := box30328_18_gram413_rightRows.map Grid.ofRows
private theorem box30328_18_gram413_right_eq : splitChild? row30328Orientation.signs box30328_18_gram413_run0 0 0 0 5 (149803737569230) true = box30328_18_gram413_right := by decide +kernel

private def box30328_18_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram413_left.bind (run row30328Orientation.signs 32 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a8538753317286a0b3a032a082305310a3b78073a85387533172a8b0b3a0b2a032a05310a8b7a3b753b7b073807387533172b3a032a071305310a3b753b731726052b3a0a3b7a6726572b3a072a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a032a02150))).map Grid.toRows)
private def box30328_18_gram414_run0 : Option (Grid 12) := box30328_18_gram414_run0Rows.map Grid.ofRows
private theorem box30328_18_gram414_run0_eq : (box30328_18_gram413_left.bind (run row30328Orientation.signs 32 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a8538753317286a0b3a032a082305310a3b78073a85387533172a8b0b3a0b2a032a05310a8b7a3b753b7b073807387533172b3a032a071305310a3b753b731726052b3a0a3b7a6726572b3a072a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a032a02150)) = box30328_18_gram414_run0 := by decide +kernel

private def box30328_18_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram414_run0.bind (run row30328Orientation.signs 32 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a8538753317286a0b3a032a082305310a3b78073a85387533172a8b0b3a0b2a032a05310a8b7a3b753b7b073807387533172b3a032a071305310a3b753b731726052))).map Grid.toRows)
private def box30328_18_gram414_run32 : Option (Grid 12) := box30328_18_gram414_run32Rows.map Grid.ofRows
private theorem box30328_18_gram414_run32_eq : (box30328_18_gram414_run0.bind (run row30328Orientation.signs 32 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a8538753317286a0b3a032a082305310a3b78073a85387533172a8b0b3a0b2a032a05310a8b7a3b753b7b073807387533172b3a032a071305310a3b753b731726052)) = box30328_18_gram414_run32 := by decide +kernel

private def box30328_18_gram414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram414_run32.bind (run row30328Orientation.signs 23 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a853))).map Grid.toRows)
private def box30328_18_gram414_run64 : Option (Grid 12) := box30328_18_gram414_run64Rows.map Grid.ofRows
private theorem box30328_18_gram414_run64_eq : (box30328_18_gram414_run32.bind (run row30328Orientation.signs 23 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a853)) = box30328_18_gram414_run64 := by decide +kernel

private theorem box30328_18_gram414_run : box30328_18_gram413_left.bind (run row30328Orientation.signs 87 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a8538753317286a0b3a032a082305310a3b78073a85387533172a8b0b3a0b2a032a05310a8b7a3b753b7b073807387533172b3a032a071305310a3b753b731726052b3a0a3b7a6726572b3a072a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a032a02150) = box30328_18_gram414_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a8538753317286a0b3a032a082305310a3b78073a85387533172a8b0b3a0b2a032a05310a8b7a3b753b7b073807387533172b3a032a071305310a3b753b731726052b3a0a3b7a6726572b3a072a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a032a02150 box30328_18_gram414_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a8538753317286a0b3a032a082305310a3b78073a85387533172a8b0b3a0b2a032a05310a8b7a3b753b7b073807387533172b3a032a071305310a3b753b731726052 box30328_18_gram414_run32_eq (box30328_18_gram414_run64_eq))

private def box30328_18_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram414_run64 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram414_left : Option (Grid 12) := box30328_18_gram414_leftRows.map Grid.ofRows
private theorem box30328_18_gram414_left_eq : splitChild? row30328Orientation.signs box30328_18_gram414_run64 0 0 0 7 (126806222895172) false = box30328_18_gram414_left := by decide +kernel

private def box30328_18_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram414_run64 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram414_right : Option (Grid 12) := box30328_18_gram414_rightRows.map Grid.ofRows
private theorem box30328_18_gram414_right_eq : splitChild? row30328Orientation.signs box30328_18_gram414_run64 0 0 0 7 (126806222895172) true = box30328_18_gram414_right := by decide +kernel

private def box30328_18_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram414_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_18_gram415_run0 : Option (Grid 12) := box30328_18_gram415_run0Rows.map Grid.ofRows
private theorem box30328_18_gram415_run0_eq : (box30328_18_gram414_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_18_gram415_run0 := by decide +kernel

private theorem box30328_18_gram415_run : box30328_18_gram414_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_18_gram415_run0 :=
  box30328_18_gram415_run0_eq

def box30328_18_gram415 : Tree 12 := .close 1 0x6052
private theorem box30328_18_gram415_checked : box30328_18_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram414_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram415_run (by decide +kernel)

private def box30328_18_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram414_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_18_gram416_run0 : Option (Grid 12) := box30328_18_gram416_run0Rows.map Grid.ofRows
private theorem box30328_18_gram416_run0_eq : (box30328_18_gram414_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_18_gram416_run0 := by decide +kernel

private theorem box30328_18_gram416_run : box30328_18_gram414_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_18_gram416_run0 :=
  box30328_18_gram416_run0_eq

def box30328_18_gram416 : Tree 12 := .close 1 0x6052
private theorem box30328_18_gram416_checked : box30328_18_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram414_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram416_run (by decide +kernel)

def box30328_18_gram414 : Tree 12 := .split 87 0x65876073873263b882b6865386a0652063b8a875607386a06370873063b8a853805286a05310a3b782b68073a8538753317286a0b3a032a082305310a3b78073a85387533172a8b0b3a0b2a032a05310a8b7a3b753b7b073807387533172b3a032a071305310a3b753b731726052b3a0a3b7a6726572b3a072a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a032a02150 0 7 (126806222895172) box30328_18_gram415 box30328_18_gram416
private theorem box30328_18_gram414_checked : box30328_18_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram413_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram414_run box30328_18_gram414_left_eq box30328_18_gram414_right_eq box30328_18_gram415_checked box30328_18_gram416_checked

private def box30328_18_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram413_right.bind (run row30328Orientation.signs 32 0x63b886a0a85332a05310a8b753b78073a372317287b0b3a032a08073a372605287b072a032a0a0b571a58073a6726572a372b05287b0a1b0b2a072a032a0a0b5b0a52150))).map Grid.toRows)
private def box30328_18_gram417_run0 : Option (Grid 12) := box30328_18_gram417_run0Rows.map Grid.ofRows
private theorem box30328_18_gram417_run0_eq : (box30328_18_gram413_right.bind (run row30328Orientation.signs 32 0x63b886a0a85332a05310a8b753b78073a372317287b0b3a032a08073a372605287b072a032a0a0b571a58073a6726572a372b05287b0a1b0b2a072a032a0a0b5b0a52150)) = box30328_18_gram417_run0 := by decide +kernel

private def box30328_18_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram417_run0.bind (run row30328Orientation.signs 2 0x63b886a0))).map Grid.toRows)
private def box30328_18_gram417_run32 : Option (Grid 12) := box30328_18_gram417_run32Rows.map Grid.ofRows
private theorem box30328_18_gram417_run32_eq : (box30328_18_gram417_run0.bind (run row30328Orientation.signs 2 0x63b886a0)) = box30328_18_gram417_run32 := by decide +kernel

private theorem box30328_18_gram417_run : box30328_18_gram413_right.bind (run row30328Orientation.signs 34 0x63b886a0a85332a05310a8b753b78073a372317287b0b3a032a08073a372605287b072a032a0a0b571a58073a6726572a372b05287b0a1b0b2a072a032a0a0b5b0a52150) = box30328_18_gram417_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x63b886a0a85332a05310a8b753b78073a372317287b0b3a032a08073a372605287b072a032a0a0b571a58073a6726572a372b05287b0a1b0b2a072a032a0a0b5b0a52150 box30328_18_gram417_run0_eq (box30328_18_gram417_run32_eq)

private def box30328_18_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram417_run32 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram417_left : Option (Grid 12) := box30328_18_gram417_leftRows.map Grid.ofRows
private theorem box30328_18_gram417_left_eq : splitChild? row30328Orientation.signs box30328_18_gram417_run32 0 0 0 7 (126806222895172) false = box30328_18_gram417_left := by decide +kernel

private def box30328_18_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram417_run32 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram417_right : Option (Grid 12) := box30328_18_gram417_rightRows.map Grid.ofRows
private theorem box30328_18_gram417_right_eq : splitChild? row30328Orientation.signs box30328_18_gram417_run32 0 0 0 7 (126806222895172) true = box30328_18_gram417_right := by decide +kernel

private def box30328_18_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram417_left.bind (run row30328Orientation.signs 17 0x7063605263b865838673637063b88673875360525310657272a0b370637031707130))).map Grid.toRows)
private def box30328_18_gram418_run0 : Option (Grid 12) := box30328_18_gram418_run0Rows.map Grid.ofRows
private theorem box30328_18_gram418_run0_eq : (box30328_18_gram417_left.bind (run row30328Orientation.signs 17 0x7063605263b865838673637063b88673875360525310657272a0b370637031707130)) = box30328_18_gram418_run0 := by decide +kernel

private theorem box30328_18_gram418_run : box30328_18_gram417_left.bind (run row30328Orientation.signs 17 0x7063605263b865838673637063b88673875360525310657272a0b370637031707130) = box30328_18_gram418_run0 :=
  box30328_18_gram418_run0_eq

def box30328_18_gram418 : Tree 12 := .close 17 0x7063605263b865838673637063b88673875360525310657272a0b370637031707130
private theorem box30328_18_gram418_checked : box30328_18_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram417_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram418_run (by decide +kernel)

private def box30328_18_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram417_right.bind (run row30328Orientation.signs 21 0x80738762805287b086b086a082b680b68673a0738073a853875382536372607253703270725082307230))).map Grid.toRows)
private def box30328_18_gram419_run0 : Option (Grid 12) := box30328_18_gram419_run0Rows.map Grid.ofRows
private theorem box30328_18_gram419_run0_eq : (box30328_18_gram417_right.bind (run row30328Orientation.signs 21 0x80738762805287b086b086a082b680b68673a0738073a853875382536372607253703270725082307230)) = box30328_18_gram419_run0 := by decide +kernel

private theorem box30328_18_gram419_run : box30328_18_gram417_right.bind (run row30328Orientation.signs 21 0x80738762805287b086b086a082b680b68673a0738073a853875382536372607253703270725082307230) = box30328_18_gram419_run0 :=
  box30328_18_gram419_run0_eq

def box30328_18_gram419 : Tree 12 := .close 21 0x80738762805287b086b086a082b680b68673a0738073a853875382536372607253703270725082307230
private theorem box30328_18_gram419_checked : box30328_18_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram417_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram419_run (by decide +kernel)

def box30328_18_gram417 : Tree 12 := .split 34 0x63b886a0a85332a05310a8b753b78073a372317287b0b3a032a08073a372605287b072a032a0a0b571a58073a6726572a372b05287b0a1b0b2a072a032a0a0b5b0a52150 0 7 (126806222895172) box30328_18_gram418 box30328_18_gram419
private theorem box30328_18_gram417_checked : box30328_18_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram413_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram417_run box30328_18_gram417_left_eq box30328_18_gram417_right_eq box30328_18_gram418_checked box30328_18_gram419_checked

def box30328_18_gram413 : Tree 12 := .split 22 0xa372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0a7a0b5b0a5ba75b075 0 5 (149803737569230) box30328_18_gram414 box30328_18_gram417
private theorem box30328_18_gram413_checked : box30328_18_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram412_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram413_run box30328_18_gram413_left_eq box30328_18_gram413_right_eq box30328_18_gram414_checked box30328_18_gram417_checked

private def box30328_18_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram412_right.bind (run row30328Orientation.signs 8 0x8073a8b765a7b3a7b2a687b5ba75a672))).map Grid.toRows)
private def box30328_18_gram420_run0 : Option (Grid 12) := box30328_18_gram420_run0Rows.map Grid.ofRows
private theorem box30328_18_gram420_run0_eq : (box30328_18_gram412_right.bind (run row30328Orientation.signs 8 0x8073a8b765a7b3a7b2a687b5ba75a672)) = box30328_18_gram420_run0 := by decide +kernel

private theorem box30328_18_gram420_run : box30328_18_gram412_right.bind (run row30328Orientation.signs 8 0x8073a8b765a7b3a7b2a687b5ba75a672) = box30328_18_gram420_run0 :=
  box30328_18_gram420_run0_eq

private def box30328_18_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram420_run0 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram420_left : Option (Grid 12) := box30328_18_gram420_leftRows.map Grid.ofRows
private theorem box30328_18_gram420_left_eq : splitChild? row30328Orientation.signs box30328_18_gram420_run0 0 0 0 5 (149803737569230) false = box30328_18_gram420_left := by decide +kernel

private def box30328_18_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram420_run0 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram420_right : Option (Grid 12) := box30328_18_gram420_rightRows.map Grid.ofRows
private theorem box30328_18_gram420_right_eq : splitChild? row30328Orientation.signs box30328_18_gram420_run0 0 0 0 5 (149803737569230) true = box30328_18_gram420_right := by decide +kernel

private def box30328_18_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram420_left.bind (run row30328Orientation.signs 11 0x71a5a17271a5a17272a071203120a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_18_gram421_run0 : Option (Grid 12) := box30328_18_gram421_run0Rows.map Grid.ofRows
private theorem box30328_18_gram421_run0_eq : (box30328_18_gram420_left.bind (run row30328Orientation.signs 11 0x71a5a17271a5a17272a071203120a0b5b0a5b0522150)) = box30328_18_gram421_run0 := by decide +kernel

private theorem box30328_18_gram421_run : box30328_18_gram420_left.bind (run row30328Orientation.signs 11 0x71a5a17271a5a17272a071203120a0b5b0a5b0522150) = box30328_18_gram421_run0 :=
  box30328_18_gram421_run0_eq

private def box30328_18_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram421_run0 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram421_left : Option (Grid 12) := box30328_18_gram421_leftRows.map Grid.ofRows
private theorem box30328_18_gram421_left_eq : splitChild? row30328Orientation.signs box30328_18_gram421_run0 0 0 0 7 (126806222895172) false = box30328_18_gram421_left := by decide +kernel

private def box30328_18_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram421_run0 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram421_right : Option (Grid 12) := box30328_18_gram421_rightRows.map Grid.ofRows
private theorem box30328_18_gram421_right_eq : splitChild? row30328Orientation.signs box30328_18_gram421_run0 0 0 0 7 (126806222895172) true = box30328_18_gram421_right := by decide +kernel

private def box30328_18_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram421_left.bind (run row30328Orientation.signs 32 0x8053538280528532321053b782b686538253657272a032a0b370637031708230b3105310321063b8a0b753a7b0a7a2b5b1a58675b275a1756572a372a17231726072b052b271b3a072a032a071a5a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_18_gram422_run0 : Option (Grid 12) := box30328_18_gram422_run0Rows.map Grid.ofRows
private theorem box30328_18_gram422_run0_eq : (box30328_18_gram421_left.bind (run row30328Orientation.signs 32 0x8053538280528532321053b782b686538253657272a032a0b370637031708230b3105310321063b8a0b753a7b0a7a2b5b1a58675b275a1756572a372a17231726072b052b271b3a072a032a071a5a372a172a072b052b27172a032707120)) = box30328_18_gram422_run0 := by decide +kernel

private def box30328_18_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram422_run0.bind (run row30328Orientation.signs 15 0x8053538280528532321053b782b686538253657272a032a0b37063703170))).map Grid.toRows)
private def box30328_18_gram422_run32 : Option (Grid 12) := box30328_18_gram422_run32Rows.map Grid.ofRows
private theorem box30328_18_gram422_run32_eq : (box30328_18_gram422_run0.bind (run row30328Orientation.signs 15 0x8053538280528532321053b782b686538253657272a032a0b37063703170)) = box30328_18_gram422_run32 := by decide +kernel

private theorem box30328_18_gram422_run : box30328_18_gram421_left.bind (run row30328Orientation.signs 47 0x8053538280528532321053b782b686538253657272a032a0b370637031708230b3105310321063b8a0b753a7b0a7a2b5b1a58675b275a1756572a372a17231726072b052b271b3a072a032a071a5a372a172a072b052b27172a032707120) = box30328_18_gram422_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x8053538280528532321053b782b686538253657272a032a0b370637031708230b3105310321063b8a0b753a7b0a7a2b5b1a58675b275a1756572a372a17231726072b052b271b3a072a032a071a5a372a172a072b052b27172a032707120 box30328_18_gram422_run0_eq (box30328_18_gram422_run32_eq)

def box30328_18_gram422 : Tree 12 := .close 47 0x8053538280528532321053b782b686538253657272a032a0b370637031708230b3105310321063b8a0b753a7b0a7a2b5b1a58675b275a1756572a372a17231726072b052b271b3a072a032a071a5a372a172a072b052b27172a032707120
private theorem box30328_18_gram422_checked : box30328_18_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram421_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram422_run (by decide +kernel)

private def box30328_18_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram421_right.bind (run row30328Orientation.signs 32 0x763063b8607386536572b3a072a063708650531063b853a7a2b5b3a56572a3723172a0726072b05272a032a086505320b210b0a7a07380736572a372a0726072327072307120))).map Grid.toRows)
private def box30328_18_gram423_run0 : Option (Grid 12) := box30328_18_gram423_run0Rows.map Grid.ofRows
private theorem box30328_18_gram423_run0_eq : (box30328_18_gram421_right.bind (run row30328Orientation.signs 32 0x763063b8607386536572b3a072a063708650531063b853a7a2b5b3a56572a3723172a0726072b05272a032a086505320b210b0a7a07380736572a372a0726072327072307120)) = box30328_18_gram423_run0 := by decide +kernel

private def box30328_18_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram423_run0.bind (run row30328Orientation.signs 3 0x763063b86073))).map Grid.toRows)
private def box30328_18_gram423_run32 : Option (Grid 12) := box30328_18_gram423_run32Rows.map Grid.ofRows
private theorem box30328_18_gram423_run32_eq : (box30328_18_gram423_run0.bind (run row30328Orientation.signs 3 0x763063b86073)) = box30328_18_gram423_run32 := by decide +kernel

private theorem box30328_18_gram423_run : box30328_18_gram421_right.bind (run row30328Orientation.signs 35 0x763063b8607386536572b3a072a063708650531063b853a7a2b5b3a56572a3723172a0726072b05272a032a086505320b210b0a7a07380736572a372a0726072327072307120) = box30328_18_gram423_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x763063b8607386536572b3a072a063708650531063b853a7a2b5b3a56572a3723172a0726072b05272a032a086505320b210b0a7a07380736572a372a0726072327072307120 box30328_18_gram423_run0_eq (box30328_18_gram423_run32_eq)

def box30328_18_gram423 : Tree 12 := .close 35 0x763063b8607386536572b3a072a063708650531063b853a7a2b5b3a56572a3723172a0726072b05272a032a086505320b210b0a7a07380736572a372a0726072327072307120
private theorem box30328_18_gram423_checked : box30328_18_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram421_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram423_run (by decide +kernel)

def box30328_18_gram421 : Tree 12 := .split 11 0x71a5a17271a5a17272a071203120a0b5b0a5b0522150 0 7 (126806222895172) box30328_18_gram422 box30328_18_gram423
private theorem box30328_18_gram421_checked : box30328_18_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram420_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram421_run box30328_18_gram421_left_eq box30328_18_gram421_right_eq box30328_18_gram422_checked box30328_18_gram423_checked

private def box30328_18_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram420_right.bind (run row30328Orientation.signs 32 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a3723172b052b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b052b2a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_18_gram424_run0 : Option (Grid 12) := box30328_18_gram424_run0Rows.map Grid.ofRows
private theorem box30328_18_gram424_run0_eq : (box30328_18_gram420_right.bind (run row30328Orientation.signs 32 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a3723172b052b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b052b2a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150)) = box30328_18_gram424_run0 := by decide +kernel

private def box30328_18_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram424_run0.bind (run row30328Orientation.signs 32 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5))).map Grid.toRows)
private def box30328_18_gram424_run32 : Option (Grid 12) := box30328_18_gram424_run32Rows.map Grid.ofRows
private theorem box30328_18_gram424_run32_eq : (box30328_18_gram424_run0.bind (run row30328Orientation.signs 32 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5)) = box30328_18_gram424_run32 := by decide +kernel

private def box30328_18_gram424_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram424_run32.bind (run row30328Orientation.signs 25 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5))).map Grid.toRows)
private def box30328_18_gram424_run64 : Option (Grid 12) := box30328_18_gram424_run64Rows.map Grid.ofRows
private theorem box30328_18_gram424_run64_eq : (box30328_18_gram424_run32.bind (run row30328Orientation.signs 25 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5)) = box30328_18_gram424_run64 := by decide +kernel

private theorem box30328_18_gram424_run : box30328_18_gram420_right.bind (run row30328Orientation.signs 89 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a3723172b052b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b052b2a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150) = box30328_18_gram424_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a3723172b052b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b052b2a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 box30328_18_gram424_run0_eq (run_from_eq row30328Orientation.signs 32 25 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5 box30328_18_gram424_run32_eq (box30328_18_gram424_run64_eq))

private def box30328_18_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram424_run64 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram424_left : Option (Grid 12) := box30328_18_gram424_leftRows.map Grid.ofRows
private theorem box30328_18_gram424_left_eq : splitChild? row30328Orientation.signs box30328_18_gram424_run64 0 0 0 7 (126806222895172) false = box30328_18_gram424_left := by decide +kernel

private def box30328_18_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram424_run64 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram424_right : Option (Grid 12) := box30328_18_gram424_rightRows.map Grid.ofRows
private theorem box30328_18_gram424_right_eq : splitChild? row30328Orientation.signs box30328_18_gram424_run64 0 0 0 7 (126806222895172) true = box30328_18_gram424_right := by decide +kernel

private def box30328_18_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram424_left.bind (run row30328Orientation.signs 29 0x8052853282b68073865382536372653272a032a0531063b853a7a2b58675b275876582a3a8536572a372a072b3a072a032a03170823071305310))).map Grid.toRows)
private def box30328_18_gram425_run0 : Option (Grid 12) := box30328_18_gram425_run0Rows.map Grid.ofRows
private theorem box30328_18_gram425_run0_eq : (box30328_18_gram424_left.bind (run row30328Orientation.signs 29 0x8052853282b68073865382536372653272a032a0531063b853a7a2b58675b275876582a3a8536572a372a072b3a072a032a03170823071305310)) = box30328_18_gram425_run0 := by decide +kernel

private theorem box30328_18_gram425_run : box30328_18_gram424_left.bind (run row30328Orientation.signs 29 0x8052853282b68073865382536372653272a032a0531063b853a7a2b58675b275876582a3a8536572a372a072b3a072a032a03170823071305310) = box30328_18_gram425_run0 :=
  box30328_18_gram425_run0_eq

def box30328_18_gram425 : Tree 12 := .close 29 0x8052853282b68073865382536372653272a032a0531063b853a7a2b58675b275876582a3a8536572a372a072b3a072a032a03170823071305310
private theorem box30328_18_gram425_checked : box30328_18_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram424_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram425_run (by decide +kernel)

private def box30328_18_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram424_right.bind (run row30328Orientation.signs 32 0x85638653538263727632653272a032a0531063b853a782b6a2b5b3a5b27582536572a372a07286a072a032a031708230531053b7a2b5a0b5b073a0738073a853a672a37231726072b3a0b2a072a032a0723071305310))).map Grid.toRows)
private def box30328_18_gram426_run0 : Option (Grid 12) := box30328_18_gram426_run0Rows.map Grid.ofRows
private theorem box30328_18_gram426_run0_eq : (box30328_18_gram424_right.bind (run row30328Orientation.signs 32 0x85638653538263727632653272a032a0531063b853a782b6a2b5b3a5b27582536572a372a07286a072a032a031708230531053b7a2b5a0b5b073a0738073a853a672a37231726072b3a0b2a072a032a0723071305310)) = box30328_18_gram426_run0 := by decide +kernel

private def box30328_18_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram426_run0.bind (run row30328Orientation.signs 11 0x85638653538263727632653272a032a0531063b853a7))).map Grid.toRows)
private def box30328_18_gram426_run32 : Option (Grid 12) := box30328_18_gram426_run32Rows.map Grid.ofRows
private theorem box30328_18_gram426_run32_eq : (box30328_18_gram426_run0.bind (run row30328Orientation.signs 11 0x85638653538263727632653272a032a0531063b853a7)) = box30328_18_gram426_run32 := by decide +kernel

private theorem box30328_18_gram426_run : box30328_18_gram424_right.bind (run row30328Orientation.signs 43 0x85638653538263727632653272a032a0531063b853a782b6a2b5b3a5b27582536572a372a07286a072a032a031708230531053b7a2b5a0b5b073a0738073a853a672a37231726072b3a0b2a072a032a0723071305310) = box30328_18_gram426_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x85638653538263727632653272a032a0531063b853a782b6a2b5b3a5b27582536572a372a07286a072a032a031708230531053b7a2b5a0b5b073a0738073a853a672a37231726072b3a0b2a072a032a0723071305310 box30328_18_gram426_run0_eq (box30328_18_gram426_run32_eq)

def box30328_18_gram426 : Tree 12 := .close 43 0x85638653538263727632653272a032a0531063b853a782b6a2b5b3a5b27582536572a372a07286a072a032a031708230531053b7a2b5a0b5b073a0738073a853a672a37231726072b3a0b2a072a032a0723071305310
private theorem box30328_18_gram426_checked : box30328_18_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram424_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram426_run (by decide +kernel)

def box30328_18_gram424 : Tree 12 := .split 89 0xa3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a032a07130a3b7a2b5a0b571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a3723172b052b2a072a032a0a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5a372b052b2a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 0 7 (126806222895172) box30328_18_gram425 box30328_18_gram426
private theorem box30328_18_gram424_checked : box30328_18_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram420_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram424_run box30328_18_gram424_left_eq box30328_18_gram424_right_eq box30328_18_gram425_checked box30328_18_gram426_checked

def box30328_18_gram420 : Tree 12 := .split 8 0x8073a8b765a7b3a7b2a687b5ba75a672 0 5 (149803737569230) box30328_18_gram421 box30328_18_gram424
private theorem box30328_18_gram420_checked : box30328_18_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram412_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram420_run box30328_18_gram420_left_eq box30328_18_gram420_right_eq box30328_18_gram421_checked box30328_18_gram424_checked

def box30328_18_gram412 : Tree 12 := .split 3 0x637272a03270 5 7 (-143175304169175) box30328_18_gram413 box30328_18_gram420
private theorem box30328_18_gram412_checked : box30328_18_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram411_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram412_run box30328_18_gram412_left_eq box30328_18_gram412_right_eq box30328_18_gram413_checked box30328_18_gram420_checked

private def box30328_18_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram411_right.bind (run row30328Orientation.signs 11 0xb076a07260526572637272a03270a850a07380737230))).map Grid.toRows)
private def box30328_18_gram427_run0 : Option (Grid 12) := box30328_18_gram427_run0Rows.map Grid.ofRows
private theorem box30328_18_gram427_run0_eq : (box30328_18_gram411_right.bind (run row30328Orientation.signs 11 0xb076a07260526572637272a03270a850a07380737230)) = box30328_18_gram427_run0 := by decide +kernel

private theorem box30328_18_gram427_run : box30328_18_gram411_right.bind (run row30328Orientation.signs 11 0xb076a07260526572637272a03270a850a07380737230) = box30328_18_gram427_run0 :=
  box30328_18_gram427_run0_eq

private def box30328_18_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram427_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram427_left : Option (Grid 12) := box30328_18_gram427_leftRows.map Grid.ofRows
private theorem box30328_18_gram427_left_eq : splitChild? row30328Orientation.signs box30328_18_gram427_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram427_left := by decide +kernel

private def box30328_18_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram427_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram427_right : Option (Grid 12) := box30328_18_gram427_rightRows.map Grid.ofRows
private theorem box30328_18_gram427_right_eq : splitChild? row30328Orientation.signs box30328_18_gram427_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram427_right := by decide +kernel

private def box30328_18_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram427_left.bind (run row30328Orientation.signs 17 0x60b880b68073b052605287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75a67265727250))).map Grid.toRows)
private def box30328_18_gram428_run0 : Option (Grid 12) := box30328_18_gram428_run0Rows.map Grid.ofRows
private theorem box30328_18_gram428_run0_eq : (box30328_18_gram427_left.bind (run row30328Orientation.signs 17 0x60b880b68073b052605287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75a67265727250)) = box30328_18_gram428_run0 := by decide +kernel

private theorem box30328_18_gram428_run : box30328_18_gram427_left.bind (run row30328Orientation.signs 17 0x60b880b68073b052605287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75a67265727250) = box30328_18_gram428_run0 :=
  box30328_18_gram428_run0_eq

def box30328_18_gram428 : Tree 12 := .close 17 0x60b880b68073b052605287b086a0b2a0a8b7b2a7b0a7a0b5b0a5ba75a67265727250
private theorem box30328_18_gram428_checked : box30328_18_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram427_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram428_run (by decide +kernel)

private def box30328_18_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram427_right.bind (run row30328Orientation.signs 31 0x70636370763063b8605286a0b3a0a0b58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270))).map Grid.toRows)
private def box30328_18_gram429_run0 : Option (Grid 12) := box30328_18_gram429_run0Rows.map Grid.ofRows
private theorem box30328_18_gram429_run0_eq : (box30328_18_gram427_right.bind (run row30328Orientation.signs 31 0x70636370763063b8605286a0b3a0a0b58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270)) = box30328_18_gram429_run0 := by decide +kernel

private theorem box30328_18_gram429_run : box30328_18_gram427_right.bind (run row30328Orientation.signs 31 0x70636370763063b8605286a0b3a0a0b58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270) = box30328_18_gram429_run0 :=
  box30328_18_gram429_run0_eq

def box30328_18_gram429 : Tree 12 := .close 31 0x70636370763063b8605286a0b3a0a0b58073a6726572a372b0526052a8b0b2a072a032a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a372a07272a03270
private theorem box30328_18_gram429_checked : box30328_18_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram427_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram429_run (by decide +kernel)

def box30328_18_gram427 : Tree 12 := .split 11 0xb076a07260526572637272a03270a850a07380737230 5 7 (-143175304169175) box30328_18_gram428 box30328_18_gram429
private theorem box30328_18_gram427_checked : box30328_18_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram411_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram427_run box30328_18_gram427_left_eq box30328_18_gram427_right_eq box30328_18_gram428_checked box30328_18_gram429_checked

def box30328_18_gram411 : Tree 12 := .split 1 0xa052 0 7 (138304980232201) box30328_18_gram412 box30328_18_gram427
theorem box30328_18_gram411_checked : box30328_18_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram393_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram411_run box30328_18_gram411_left_eq box30328_18_gram411_right_eq box30328_18_gram412_checked box30328_18_gram427_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
