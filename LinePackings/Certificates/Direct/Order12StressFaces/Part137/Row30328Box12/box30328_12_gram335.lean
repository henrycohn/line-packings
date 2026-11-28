module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram319_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_12_gram335_run0 : Option (Grid 12) := box30328_12_gram335_run0Rows.map Grid.ofRows
private theorem box30328_12_gram335_run0_eq : (box30328_12_gram319_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_12_gram335_run0 := by decide +kernel

private theorem box30328_12_gram335_run : box30328_12_gram319_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_12_gram335_run0 :=
  box30328_12_gram335_run0_eq

private def box30328_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram335_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram335_left : Option (Grid 12) := box30328_12_gram335_leftRows.map Grid.ofRows
private theorem box30328_12_gram335_left_eq : splitChild? row30328Orientation.signs box30328_12_gram335_run0 0 0 0 7 (136392300865726) false = box30328_12_gram335_left := by decide +kernel

private def box30328_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram335_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram335_right : Option (Grid 12) := box30328_12_gram335_rightRows.map Grid.ofRows
private theorem box30328_12_gram335_right_eq : splitChild? row30328Orientation.signs box30328_12_gram335_run0 0 0 0 7 (136392300865726) true = box30328_12_gram335_right := by decide +kernel

private def box30328_12_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram335_left.bind (run row30328Orientation.signs 1 0x6372))).map Grid.toRows)
private def box30328_12_gram336_run0 : Option (Grid 12) := box30328_12_gram336_run0Rows.map Grid.ofRows
private theorem box30328_12_gram336_run0_eq : (box30328_12_gram335_left.bind (run row30328Orientation.signs 1 0x6372)) = box30328_12_gram336_run0 := by decide +kernel

private theorem box30328_12_gram336_run : box30328_12_gram335_left.bind (run row30328Orientation.signs 1 0x6372) = box30328_12_gram336_run0 :=
  box30328_12_gram336_run0_eq

private def box30328_12_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram336_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram336_left : Option (Grid 12) := box30328_12_gram336_leftRows.map Grid.ofRows
private theorem box30328_12_gram336_left_eq : splitChild? row30328Orientation.signs box30328_12_gram336_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram336_left := by decide +kernel

private def box30328_12_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram336_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram336_right : Option (Grid 12) := box30328_12_gram336_rightRows.map Grid.ofRows
private theorem box30328_12_gram336_right_eq : splitChild? row30328Orientation.signs box30328_12_gram336_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram336_right := by decide +kernel

private def box30328_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram336_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75))).map Grid.toRows)
private def box30328_12_gram337_run0 : Option (Grid 12) := box30328_12_gram337_run0Rows.map Grid.ofRows
private theorem box30328_12_gram337_run0_eq : (box30328_12_gram336_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75)) = box30328_12_gram337_run0 := by decide +kernel

private def box30328_12_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram337_run0.bind (run row30328Orientation.signs 1 0xa0b5))).map Grid.toRows)
private def box30328_12_gram337_run32 : Option (Grid 12) := box30328_12_gram337_run32Rows.map Grid.ofRows
private theorem box30328_12_gram337_run32_eq : (box30328_12_gram337_run0.bind (run row30328Orientation.signs 1 0xa0b5)) = box30328_12_gram337_run32 := by decide +kernel

private theorem box30328_12_gram337_run : box30328_12_gram336_left.bind (run row30328Orientation.signs 33 0xa0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75) = box30328_12_gram337_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75 box30328_12_gram337_run0_eq (box30328_12_gram337_run32_eq)

private def box30328_12_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram337_run32 0 0 0 5 (148025120143701) false).map Grid.toRows)
private def box30328_12_gram337_left : Option (Grid 12) := box30328_12_gram337_leftRows.map Grid.ofRows
private theorem box30328_12_gram337_left_eq : splitChild? row30328Orientation.signs box30328_12_gram337_run32 0 0 0 5 (148025120143701) false = box30328_12_gram337_left := by decide +kernel

private def box30328_12_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram337_run32 0 0 0 5 (148025120143701) true).map Grid.toRows)
private def box30328_12_gram337_right : Option (Grid 12) := box30328_12_gram337_rightRows.map Grid.ofRows
private theorem box30328_12_gram337_right_eq : splitChild? row30328Orientation.signs box30328_12_gram337_run32 0 0 0 5 (148025120143701) true = box30328_12_gram337_right := by decide +kernel

private def box30328_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram337_left.bind (run row30328Orientation.signs 32 0x87628732763263b882b672638653653263b88253637286a0531032108073a8538753a8b03170315082305310a8b7a3b753b7b07380738753a67231726072b3a072a032a05310a3b753b7a0b571a53172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a03120a0b571a5b073a372b052a1b0b3a0b2a032a02150))).map Grid.toRows)
private def box30328_12_gram338_run0 : Option (Grid 12) := box30328_12_gram338_run0Rows.map Grid.ofRows
private theorem box30328_12_gram338_run0_eq : (box30328_12_gram337_left.bind (run row30328Orientation.signs 32 0x87628732763263b882b672638653653263b88253637286a0531032108073a8538753a8b03170315082305310a8b7a3b753b7b07380738753a67231726072b3a072a032a05310a3b753b7a0b571a53172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a03120a0b571a5b073a372b052a1b0b3a0b2a032a02150)) = box30328_12_gram338_run0 := by decide +kernel

private def box30328_12_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram338_run0.bind (run row30328Orientation.signs 32 0x87628732763263b882b672638653653263b88253637286a0531032108073a8538753a8b03170315082305310a8b7a3b753b7b07380738753a67231726072b3a072a032a05310a3b753b7a0b571a5))).map Grid.toRows)
private def box30328_12_gram338_run32 : Option (Grid 12) := box30328_12_gram338_run32Rows.map Grid.ofRows
private theorem box30328_12_gram338_run32_eq : (box30328_12_gram338_run0.bind (run row30328Orientation.signs 32 0x87628732763263b882b672638653653263b88253637286a0531032108073a8538753a8b03170315082305310a8b7a3b753b7b07380738753a67231726072b3a072a032a05310a3b753b7a0b571a5)) = box30328_12_gram338_run32 := by decide +kernel

private def box30328_12_gram338_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram338_run32.bind (run row30328Orientation.signs 7 0x87628732763263b882b672638653))).map Grid.toRows)
private def box30328_12_gram338_run64 : Option (Grid 12) := box30328_12_gram338_run64Rows.map Grid.ofRows
private theorem box30328_12_gram338_run64_eq : (box30328_12_gram338_run32.bind (run row30328Orientation.signs 7 0x87628732763263b882b672638653)) = box30328_12_gram338_run64 := by decide +kernel

private theorem box30328_12_gram338_run : box30328_12_gram337_left.bind (run row30328Orientation.signs 71 0x87628732763263b882b672638653653263b88253637286a0531032108073a8538753a8b03170315082305310a8b7a3b753b7b07380738753a67231726072b3a072a032a05310a3b753b7a0b571a53172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a03120a0b571a5b073a372b052a1b0b3a0b2a032a02150) = box30328_12_gram338_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x87628732763263b882b672638653653263b88253637286a0531032108073a8538753a8b03170315082305310a8b7a3b753b7b07380738753a67231726072b3a072a032a05310a3b753b7a0b571a53172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a03120a0b571a5b073a372b052a1b0b3a0b2a032a02150 box30328_12_gram338_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x87628732763263b882b672638653653263b88253637286a0531032108073a8538753a8b03170315082305310a8b7a3b753b7b07380738753a67231726072b3a072a032a05310a3b753b7a0b571a5 box30328_12_gram338_run32_eq (box30328_12_gram338_run64_eq))

def box30328_12_gram338 : Tree 12 := .close 71 0x87628732763263b882b672638653653263b88253637286a0531032108073a8538753a8b03170315082305310a8b7a3b753b7b07380738753a67231726072b3a072a032a05310a3b753b7a0b571a53172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a03120a0b571a5b073a372b052a1b0b3a0b2a032a02150
private theorem box30328_12_gram338_checked : box30328_12_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram337_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram338_run (by decide +kernel)

private def box30328_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram337_right.bind (run row30328Orientation.signs 22 0x8230a8b78073875332a05310a3b753b73172b3a032a0a37272a032a0a0b571a5b052a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_12_gram339_run0 : Option (Grid 12) := box30328_12_gram339_run0Rows.map Grid.ofRows
private theorem box30328_12_gram339_run0_eq : (box30328_12_gram337_right.bind (run row30328Orientation.signs 22 0x8230a8b78073875332a05310a3b753b73172b3a032a0a37272a032a0a0b571a5b052a1b0b2a0a0b5b0a52150)) = box30328_12_gram339_run0 := by decide +kernel

private theorem box30328_12_gram339_run : box30328_12_gram337_right.bind (run row30328Orientation.signs 22 0x8230a8b78073875332a05310a3b753b73172b3a032a0a37272a032a0a0b571a5b052a1b0b2a0a0b5b0a52150) = box30328_12_gram339_run0 :=
  box30328_12_gram339_run0_eq

private def box30328_12_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram339_run0 0 0 0 7 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram339_left : Option (Grid 12) := box30328_12_gram339_leftRows.map Grid.ofRows
private theorem box30328_12_gram339_left_eq : splitChild? row30328Orientation.signs box30328_12_gram339_run0 0 0 0 7 (124759481587751) false = box30328_12_gram339_left := by decide +kernel

private def box30328_12_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram339_run0 0 0 0 7 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram339_right : Option (Grid 12) := box30328_12_gram339_rightRows.map Grid.ofRows
private theorem box30328_12_gram339_right_eq : splitChild? row30328Orientation.signs box30328_12_gram339_run0 0 0 0 7 (124759481587751) true = box30328_12_gram339_right := by decide +kernel

private def box30328_12_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram339_left.bind (run row30328Orientation.signs 21 0x60b880b68073876286a082b686738073a85387538253a372637053103210a6726372607272a031707130))).map Grid.toRows)
private def box30328_12_gram340_run0 : Option (Grid 12) := box30328_12_gram340_run0Rows.map Grid.ofRows
private theorem box30328_12_gram340_run0_eq : (box30328_12_gram339_left.bind (run row30328Orientation.signs 21 0x60b880b68073876286a082b686738073a85387538253a372637053103210a6726372607272a031707130)) = box30328_12_gram340_run0 := by decide +kernel

private theorem box30328_12_gram340_run : box30328_12_gram339_left.bind (run row30328Orientation.signs 21 0x60b880b68073876286a082b686738073a85387538253a372637053103210a6726372607272a031707130) = box30328_12_gram340_run0 :=
  box30328_12_gram340_run0_eq

def box30328_12_gram340 : Tree 12 := .close 21 0x60b880b68073876286a082b686738073a85387538253a372637053103210a6726372607272a031707130
private theorem box30328_12_gram340_checked : box30328_12_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram339_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram340_run (by decide +kernel)

private def box30328_12_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram339_right.bind (run row30328Orientation.signs 16 0x80738762805282b6825386a072a032a0a0738073a853a672a372607272507230))).map Grid.toRows)
private def box30328_12_gram341_run0 : Option (Grid 12) := box30328_12_gram341_run0Rows.map Grid.ofRows
private theorem box30328_12_gram341_run0_eq : (box30328_12_gram339_right.bind (run row30328Orientation.signs 16 0x80738762805282b6825386a072a032a0a0738073a853a672a372607272507230)) = box30328_12_gram341_run0 := by decide +kernel

private theorem box30328_12_gram341_run : box30328_12_gram339_right.bind (run row30328Orientation.signs 16 0x80738762805282b6825386a072a032a0a0738073a853a672a372607272507230) = box30328_12_gram341_run0 :=
  box30328_12_gram341_run0_eq

def box30328_12_gram341 : Tree 12 := .close 16 0x80738762805282b6825386a072a032a0a0738073a853a672a372607272507230
private theorem box30328_12_gram341_checked : box30328_12_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram339_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram341_run (by decide +kernel)

def box30328_12_gram339 : Tree 12 := .split 22 0x8230a8b78073875332a05310a3b753b73172b3a032a0a37272a032a0a0b571a5b052a1b0b2a0a0b5b0a52150 0 7 (124759481587751) box30328_12_gram340 box30328_12_gram341
private theorem box30328_12_gram339_checked : box30328_12_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram337_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram339_run box30328_12_gram339_left_eq box30328_12_gram339_right_eq box30328_12_gram340_checked box30328_12_gram341_checked

def box30328_12_gram337 : Tree 12 := .split 33 0xa0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0523270b2a5b0a5ba75 0 5 (148025120143701) box30328_12_gram338 box30328_12_gram339
private theorem box30328_12_gram337_checked : box30328_12_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram336_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram337_run box30328_12_gram337_left_eq box30328_12_gram337_right_eq box30328_12_gram338_checked box30328_12_gram339_checked

private def box30328_12_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram336_right.bind (run row30328Orientation.signs 15 0xa0b5b05272a0b2a7a0b5b05272a0a0b565b765a7b3a7b0a787b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram342_run0 : Option (Grid 12) := box30328_12_gram342_run0Rows.map Grid.ofRows
private theorem box30328_12_gram342_run0_eq : (box30328_12_gram336_right.bind (run row30328Orientation.signs 15 0xa0b5b05272a0b2a7a0b5b05272a0a0b565b765a7b3a7b0a787b5b2a5ba75)) = box30328_12_gram342_run0 := by decide +kernel

private theorem box30328_12_gram342_run : box30328_12_gram336_right.bind (run row30328Orientation.signs 15 0xa0b5b05272a0b2a7a0b5b05272a0a0b565b765a7b3a7b0a787b5b2a5ba75) = box30328_12_gram342_run0 :=
  box30328_12_gram342_run0_eq

private def box30328_12_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram342_run0 0 0 0 5 (148025120143701) false).map Grid.toRows)
private def box30328_12_gram342_left : Option (Grid 12) := box30328_12_gram342_leftRows.map Grid.ofRows
private theorem box30328_12_gram342_left_eq : splitChild? row30328Orientation.signs box30328_12_gram342_run0 0 0 0 5 (148025120143701) false = box30328_12_gram342_left := by decide +kernel

private def box30328_12_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram342_run0 0 0 0 5 (148025120143701) true).map Grid.toRows)
private def box30328_12_gram342_right : Option (Grid 12) := box30328_12_gram342_rightRows.map Grid.ofRows
private theorem box30328_12_gram342_right_eq : splitChild? row30328Orientation.signs box30328_12_gram342_run0 0 0 0 5 (148025120143701) true = box30328_12_gram342_right := by decide +kernel

private def box30328_12_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram342_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150))).map Grid.toRows)
private def box30328_12_gram343_run0 : Option (Grid 12) := box30328_12_gram343_run0Rows.map Grid.ofRows
private theorem box30328_12_gram343_run0_eq : (box30328_12_gram342_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150)) = box30328_12_gram343_run0 := by decide +kernel

private theorem box30328_12_gram343_run : box30328_12_gram342_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b5b05271203120b2102150) = box30328_12_gram343_run0 :=
  box30328_12_gram343_run0_eq

private def box30328_12_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram343_run0 0 0 0 7 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram343_left : Option (Grid 12) := box30328_12_gram343_leftRows.map Grid.ofRows
private theorem box30328_12_gram343_left_eq : splitChild? row30328Orientation.signs box30328_12_gram343_run0 0 0 0 7 (124759481587751) false = box30328_12_gram343_left := by decide +kernel

private def box30328_12_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram343_run0 0 0 0 7 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram343_right : Option (Grid 12) := box30328_12_gram343_rightRows.map Grid.ofRows
private theorem box30328_12_gram343_right_eq : splitChild? row30328Orientation.signs box30328_12_gram343_run0 0 0 0 7 (124759481587751) true = box30328_12_gram343_right := by decide +kernel

private def box30328_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram343_left.bind (run row30328Orientation.signs 32 0x8563865363727632653265b072a032a0531063b8a3b753b7a0b7a2b572b58675b275657231726072b052b271a051b3a032a07210a0b7b0a771a5a372a172b052b27172a032707120))).map Grid.toRows)
private def box30328_12_gram344_run0 : Option (Grid 12) := box30328_12_gram344_run0Rows.map Grid.ofRows
private theorem box30328_12_gram344_run0_eq : (box30328_12_gram343_left.bind (run row30328Orientation.signs 32 0x8563865363727632653265b072a032a0531063b8a3b753b7a0b7a2b572b58675b275657231726072b052b271a051b3a032a07210a0b7b0a771a5a372a172b052b27172a032707120)) = box30328_12_gram344_run0 := by decide +kernel

private def box30328_12_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram344_run0.bind (run row30328Orientation.signs 4 0x8563865363727632))).map Grid.toRows)
private def box30328_12_gram344_run32 : Option (Grid 12) := box30328_12_gram344_run32Rows.map Grid.ofRows
private theorem box30328_12_gram344_run32_eq : (box30328_12_gram344_run0.bind (run row30328Orientation.signs 4 0x8563865363727632)) = box30328_12_gram344_run32 := by decide +kernel

private theorem box30328_12_gram344_run : box30328_12_gram343_left.bind (run row30328Orientation.signs 36 0x8563865363727632653265b072a032a0531063b8a3b753b7a0b7a2b572b58675b275657231726072b052b271a051b3a032a07210a0b7b0a771a5a372a172b052b27172a032707120) = box30328_12_gram344_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x8563865363727632653265b072a032a0531063b8a3b753b7a0b7a2b572b58675b275657231726072b052b271a051b3a032a07210a0b7b0a771a5a372a172b052b27172a032707120 box30328_12_gram344_run0_eq (box30328_12_gram344_run32_eq)

def box30328_12_gram344 : Tree 12 := .close 36 0x8563865363727632653265b072a032a0531063b8a3b753b7a0b7a2b572b58675b275657231726072b052b271a051b3a032a07210a0b7b0a771a5a372a172b052b27172a032707120
private theorem box30328_12_gram344_checked : box30328_12_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram343_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram344_run (by decide +kernel)

private def box30328_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram343_right.bind (run row30328Orientation.signs 32 0x876565838763865363728732653272a032a08730531063b853a782b680b6a2b5b3a58675b2756572a3723172a0726072b05272a032a05320b210b0a771a5a073a372a172a07232707230))).map Grid.toRows)
private def box30328_12_gram345_run0 : Option (Grid 12) := box30328_12_gram345_run0Rows.map Grid.ofRows
private theorem box30328_12_gram345_run0_eq : (box30328_12_gram343_right.bind (run row30328Orientation.signs 32 0x876565838763865363728732653272a032a08730531063b853a782b680b6a2b5b3a58675b2756572a3723172a0726072b05272a032a05320b210b0a771a5a073a372a172a07232707230)) = box30328_12_gram345_run0 := by decide +kernel

private def box30328_12_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram345_run0.bind (run row30328Orientation.signs 5 0x87656583876386536372))).map Grid.toRows)
private def box30328_12_gram345_run32 : Option (Grid 12) := box30328_12_gram345_run32Rows.map Grid.ofRows
private theorem box30328_12_gram345_run32_eq : (box30328_12_gram345_run0.bind (run row30328Orientation.signs 5 0x87656583876386536372)) = box30328_12_gram345_run32 := by decide +kernel

private theorem box30328_12_gram345_run : box30328_12_gram343_right.bind (run row30328Orientation.signs 37 0x876565838763865363728732653272a032a08730531063b853a782b680b6a2b5b3a58675b2756572a3723172a0726072b05272a032a05320b210b0a771a5a073a372a172a07232707230) = box30328_12_gram345_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x876565838763865363728732653272a032a08730531063b853a782b680b6a2b5b3a58675b2756572a3723172a0726072b05272a032a05320b210b0a771a5a073a372a172a07232707230 box30328_12_gram345_run0_eq (box30328_12_gram345_run32_eq)

def box30328_12_gram345 : Tree 12 := .close 37 0x876565838763865363728732653272a032a08730531063b853a782b680b6a2b5b3a58675b2756572a3723172a0726072b05272a032a05320b210b0a771a5a073a372a172a07232707230
private theorem box30328_12_gram345_checked : box30328_12_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram343_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram345_run (by decide +kernel)

def box30328_12_gram343 : Tree 12 := .split 9 0x71a572a0a1b7a0b5b05271203120b2102150 0 7 (124759481587751) box30328_12_gram344 box30328_12_gram345
private theorem box30328_12_gram343_checked : box30328_12_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram342_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram343_run box30328_12_gram343_left_eq box30328_12_gram343_right_eq box30328_12_gram344_checked box30328_12_gram345_checked

private def box30328_12_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram342_right.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b25172a032702150))).map Grid.toRows)
private def box30328_12_gram346_run0 : Option (Grid 12) := box30328_12_gram346_run0Rows.map Grid.ofRows
private theorem box30328_12_gram346_run0_eq : (box30328_12_gram342_right.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b25172a032702150)) = box30328_12_gram346_run0 := by decide +kernel

private def box30328_12_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram346_run0.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a372))).map Grid.toRows)
private def box30328_12_gram346_run32 : Option (Grid 12) := box30328_12_gram346_run32Rows.map Grid.ofRows
private theorem box30328_12_gram346_run32_eq : (box30328_12_gram346_run0.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a372)) = box30328_12_gram346_run32 := by decide +kernel

private def box30328_12_gram346_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram346_run32.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052))).map Grid.toRows)
private def box30328_12_gram346_run64 : Option (Grid 12) := box30328_12_gram346_run64Rows.map Grid.ofRows
private theorem box30328_12_gram346_run64_eq : (box30328_12_gram346_run32.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052)) = box30328_12_gram346_run64 := by decide +kernel

private def box30328_12_gram346_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram346_run64.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a0))).map Grid.toRows)
private def box30328_12_gram346_run96 : Option (Grid 12) := box30328_12_gram346_run96Rows.map Grid.ofRows
private theorem box30328_12_gram346_run96_eq : (box30328_12_gram346_run64.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a0)) = box30328_12_gram346_run96 := by decide +kernel

private def box30328_12_gram346_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram346_run96.bind (run row30328Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box30328_12_gram346_run128 : Option (Grid 12) := box30328_12_gram346_run128Rows.map Grid.ofRows
private theorem box30328_12_gram346_run128_eq : (box30328_12_gram346_run96.bind (run row30328Orientation.signs 1 0xa3b7)) = box30328_12_gram346_run128 := by decide +kernel

private theorem box30328_12_gram346_run : box30328_12_gram342_right.bind (run row30328Orientation.signs 129 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b25172a032702150) = box30328_12_gram346_run128 :=
  run_from_eq row30328Orientation.signs 32 97 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b25172a032702150 box30328_12_gram346_run0_eq (run_from_eq row30328Orientation.signs 32 65 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a372 box30328_12_gram346_run32_eq (run_from_eq row30328Orientation.signs 32 33 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052 box30328_12_gram346_run64_eq (run_from_eq row30328Orientation.signs 32 1 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a0 box30328_12_gram346_run96_eq (box30328_12_gram346_run128_eq))))

private def box30328_12_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram346_run128 0 0 0 7 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram346_left : Option (Grid 12) := box30328_12_gram346_leftRows.map Grid.ofRows
private theorem box30328_12_gram346_left_eq : splitChild? row30328Orientation.signs box30328_12_gram346_run128 0 0 0 7 (124759481587751) false = box30328_12_gram346_left := by decide +kernel

private def box30328_12_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram346_run128 0 0 0 7 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram346_right : Option (Grid 12) := box30328_12_gram346_rightRows.map Grid.ofRows
private theorem box30328_12_gram346_right_eq : splitChild? row30328Orientation.signs box30328_12_gram346_run128 0 0 0 7 (124759481587751) true = box30328_12_gram346_right := by decide +kernel

private def box30328_12_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram346_left.bind (run row30328Orientation.signs 28 0x652060b880b66583b07380736073865363726072b05272a05310321063b8a2b572b5b3a58675b27587656572a372b27172a0317071305310))).map Grid.toRows)
private def box30328_12_gram347_run0 : Option (Grid 12) := box30328_12_gram347_run0Rows.map Grid.ofRows
private theorem box30328_12_gram347_run0_eq : (box30328_12_gram346_left.bind (run row30328Orientation.signs 28 0x652060b880b66583b07380736073865363726072b05272a05310321063b8a2b572b5b3a58675b27587656572a372b27172a0317071305310)) = box30328_12_gram347_run0 := by decide +kernel

private theorem box30328_12_gram347_run : box30328_12_gram346_left.bind (run row30328Orientation.signs 28 0x652060b880b66583b07380736073865363726072b05272a05310321063b8a2b572b5b3a58675b27587656572a372b27172a0317071305310) = box30328_12_gram347_run0 :=
  box30328_12_gram347_run0_eq

def box30328_12_gram347 : Tree 12 := .close 28 0x652060b880b66583b07380736073865363726072b05272a05310321063b8a2b572b5b3a58675b27587656572a372b27172a0317071305310
private theorem box30328_12_gram347_checked : box30328_12_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram346_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram347_run (by decide +kernel)

private def box30328_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram346_right.bind (run row30328Orientation.signs 32 0x826386538253538263727632653272a032a063b8a3b753b782b6a2b5b3a58675b27582536572a372a07272a032a08230531053b7a2b5a0b5b073a0738073a3723172b052b3a0b2a072a032a07230))).map Grid.toRows)
private def box30328_12_gram348_run0 : Option (Grid 12) := box30328_12_gram348_run0Rows.map Grid.ofRows
private theorem box30328_12_gram348_run0_eq : (box30328_12_gram346_right.bind (run row30328Orientation.signs 32 0x826386538253538263727632653272a032a063b8a3b753b782b6a2b5b3a58675b27582536572a372a07272a032a08230531053b7a2b5a0b5b073a0738073a3723172b052b3a0b2a072a032a07230)) = box30328_12_gram348_run0 := by decide +kernel

private def box30328_12_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram348_run0.bind (run row30328Orientation.signs 7 0x8263865382535382637276326532))).map Grid.toRows)
private def box30328_12_gram348_run32 : Option (Grid 12) := box30328_12_gram348_run32Rows.map Grid.ofRows
private theorem box30328_12_gram348_run32_eq : (box30328_12_gram348_run0.bind (run row30328Orientation.signs 7 0x8263865382535382637276326532)) = box30328_12_gram348_run32 := by decide +kernel

private theorem box30328_12_gram348_run : box30328_12_gram346_right.bind (run row30328Orientation.signs 39 0x826386538253538263727632653272a032a063b8a3b753b782b6a2b5b3a58675b27582536572a372a07272a032a08230531053b7a2b5a0b5b073a0738073a3723172b052b3a0b2a072a032a07230) = box30328_12_gram348_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x826386538253538263727632653272a032a063b8a3b753b782b6a2b5b3a58675b27582536572a372a07272a032a08230531053b7a2b5a0b5b073a0738073a3723172b052b3a0b2a072a032a07230 box30328_12_gram348_run0_eq (box30328_12_gram348_run32_eq)

def box30328_12_gram348 : Tree 12 := .close 39 0x826386538253538263727632653272a032a063b8a3b753b782b6a2b5b3a58675b27582536572a372a07272a032a08230531053b7a2b5a0b5b073a0738073a3723172b052b3a0b2a072a032a07230
private theorem box30328_12_gram348_checked : box30328_12_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram346_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram348_run (by decide +kernel)

def box30328_12_gram346 : Tree 12 := .split 129 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b25172a032702150 0 7 (124759481587751) box30328_12_gram347 box30328_12_gram348
private theorem box30328_12_gram346_checked : box30328_12_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram342_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram346_run box30328_12_gram346_left_eq box30328_12_gram346_right_eq box30328_12_gram347_checked box30328_12_gram348_checked

def box30328_12_gram342 : Tree 12 := .split 15 0xa0b5b05272a0b2a7a0b5b05272a0a0b565b765a7b3a7b0a787b5b2a5ba75 0 5 (148025120143701) box30328_12_gram343 box30328_12_gram346
private theorem box30328_12_gram342_checked : box30328_12_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram336_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram342_run box30328_12_gram342_left_eq box30328_12_gram342_right_eq box30328_12_gram343_checked box30328_12_gram346_checked

def box30328_12_gram336 : Tree 12 := .split 1 0x6372 5 7 (-140054615874931) box30328_12_gram337 box30328_12_gram342
private theorem box30328_12_gram336_checked : box30328_12_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram335_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram336_run box30328_12_gram336_left_eq box30328_12_gram336_right_eq box30328_12_gram337_checked box30328_12_gram342_checked

private def box30328_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram335_right.bind (run row30328Orientation.signs 20 0xb076a072605272a06572a07272a0a07272a0a07272a0a07272a0a072a07380736372327072507230))).map Grid.toRows)
private def box30328_12_gram349_run0 : Option (Grid 12) := box30328_12_gram349_run0Rows.map Grid.ofRows
private theorem box30328_12_gram349_run0_eq : (box30328_12_gram335_right.bind (run row30328Orientation.signs 20 0xb076a072605272a06572a07272a0a07272a0a07272a0a07272a0a072a07380736372327072507230)) = box30328_12_gram349_run0 := by decide +kernel

private theorem box30328_12_gram349_run : box30328_12_gram335_right.bind (run row30328Orientation.signs 20 0xb076a072605272a06572a07272a0a07272a0a07272a0a07272a0a072a07380736372327072507230) = box30328_12_gram349_run0 :=
  box30328_12_gram349_run0_eq

private def box30328_12_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram349_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram349_left : Option (Grid 12) := box30328_12_gram349_leftRows.map Grid.ofRows
private theorem box30328_12_gram349_left_eq : splitChild? row30328Orientation.signs box30328_12_gram349_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram349_left := by decide +kernel

private def box30328_12_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram349_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram349_right : Option (Grid 12) := box30328_12_gram349_rightRows.map Grid.ofRows
private theorem box30328_12_gram349_right_eq : splitChild? row30328Orientation.signs box30328_12_gram349_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram349_right := by decide +kernel

private def box30328_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram349_left.bind (run row30328Orientation.signs 23 0xb0868073b052605287b086b0b2a0865080736572b052605287b065a0b2a072a0b2a7b0a7a0b5b0a5ba75b0756572))).map Grid.toRows)
private def box30328_12_gram350_run0 : Option (Grid 12) := box30328_12_gram350_run0Rows.map Grid.ofRows
private theorem box30328_12_gram350_run0_eq : (box30328_12_gram349_left.bind (run row30328Orientation.signs 23 0xb0868073b052605287b086b0b2a0865080736572b052605287b065a0b2a072a0b2a7b0a7a0b5b0a5ba75b0756572)) = box30328_12_gram350_run0 := by decide +kernel

private theorem box30328_12_gram350_run : box30328_12_gram349_left.bind (run row30328Orientation.signs 23 0xb0868073b052605287b086b0b2a0865080736572b052605287b065a0b2a072a0b2a7b0a7a0b5b0a5ba75b0756572) = box30328_12_gram350_run0 :=
  box30328_12_gram350_run0_eq

def box30328_12_gram350 : Tree 12 := .close 23 0xb0868073b052605287b086b0b2a0865080736572b052605287b065a0b2a072a0b2a7b0a7a0b5b0a5ba75b0756572
private theorem box30328_12_gram350_checked : box30328_12_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram349_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram350_run (by decide +kernel)

private def box30328_12_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram349_right.bind (run row30328Orientation.signs 32 0x856386538572657263725372538032707260873076306520531063b853a782b660738052605286a0b3a063b882b6a0b5b0a5a6726572a3723172b0526052a8b086a0b3a0b2a072a032a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a032707120))).map Grid.toRows)
private def box30328_12_gram351_run0 : Option (Grid 12) := box30328_12_gram351_run0Rows.map Grid.ofRows
private theorem box30328_12_gram351_run0_eq : (box30328_12_gram349_right.bind (run row30328Orientation.signs 32 0x856386538572657263725372538032707260873076306520531063b853a782b660738052605286a0b3a063b882b6a0b5b0a5a6726572a3723172b0526052a8b086a0b3a0b2a072a032a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a032707120)) = box30328_12_gram351_run0 := by decide +kernel

private def box30328_12_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram351_run0.bind (run row30328Orientation.signs 32 0x856386538572657263725372538032707260873076306520531063b853a782b660738052605286a0b3a063b882b6a0b5b0a5a6726572a3723172b0526052a8b0))).map Grid.toRows)
private def box30328_12_gram351_run32 : Option (Grid 12) := box30328_12_gram351_run32Rows.map Grid.ofRows
private theorem box30328_12_gram351_run32_eq : (box30328_12_gram351_run0.bind (run row30328Orientation.signs 32 0x856386538572657263725372538032707260873076306520531063b853a782b660738052605286a0b3a063b882b6a0b5b0a5a6726572a3723172b0526052a8b0)) = box30328_12_gram351_run32 := by decide +kernel

private theorem box30328_12_gram351_run : box30328_12_gram349_right.bind (run row30328Orientation.signs 64 0x856386538572657263725372538032707260873076306520531063b853a782b660738052605286a0b3a063b882b6a0b5b0a5a6726572a3723172b0526052a8b086a0b3a0b2a072a032a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a032707120) = box30328_12_gram351_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x856386538572657263725372538032707260873076306520531063b853a782b660738052605286a0b3a063b882b6a0b5b0a5a6726572a3723172b0526052a8b086a0b3a0b2a072a032a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a032707120 box30328_12_gram351_run0_eq (box30328_12_gram351_run32_eq)

def box30328_12_gram351 : Tree 12 := .close 64 0x856386538572657263725372538032707260873076306520531063b853a782b660738052605286a0b3a063b882b6a0b5b0a5a6726572a3723172b0526052a8b086a0b3a0b2a072a032a0637082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a0a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a032707120
private theorem box30328_12_gram351_checked : box30328_12_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram349_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram351_run (by decide +kernel)

def box30328_12_gram349 : Tree 12 := .split 20 0xb076a072605272a06572a07272a0a07272a0a07272a0a07272a0a072a07380736372327072507230 5 7 (-140054615874931) box30328_12_gram350 box30328_12_gram351
private theorem box30328_12_gram349_checked : box30328_12_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram335_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram349_run box30328_12_gram349_left_eq box30328_12_gram349_right_eq box30328_12_gram350_checked box30328_12_gram351_checked

def box30328_12_gram335 : Tree 12 := .split 1 0x2150 0 7 (136392300865726) box30328_12_gram336 box30328_12_gram349
theorem box30328_12_gram335_checked : box30328_12_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram319_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram335_run box30328_12_gram335_left_eq box30328_12_gram335_right_eq box30328_12_gram336_checked box30328_12_gram349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
