module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram369_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_22_gram385_run0 : Option (Grid 12) := box30328_22_gram385_run0Rows.map Grid.ofRows
private theorem box30328_22_gram385_run0_eq : (box30328_22_gram369_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_22_gram385_run0 := by decide +kernel

private theorem box30328_22_gram385_run : box30328_22_gram369_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_22_gram385_run0 :=
  box30328_22_gram385_run0_eq

private def box30328_22_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram385_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram385_left : Option (Grid 12) := box30328_22_gram385_leftRows.map Grid.ofRows
private theorem box30328_22_gram385_left_eq : splitChild? row30328Orientation.signs box30328_22_gram385_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram385_left := by decide +kernel

private def box30328_22_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram385_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram385_right : Option (Grid 12) := box30328_22_gram385_rightRows.map Grid.ofRows
private theorem box30328_22_gram385_right_eq : splitChild? row30328Orientation.signs box30328_22_gram385_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram385_right := by decide +kernel

private def box30328_22_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram385_left.bind (run row30328Orientation.signs 7 0x72b5b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_22_gram386_run0 : Option (Grid 12) := box30328_22_gram386_run0Rows.map Grid.ofRows
private theorem box30328_22_gram386_run0_eq : (box30328_22_gram385_left.bind (run row30328Orientation.signs 7 0x72b5b2a0b0a7a0b5b0a5ba75b075)) = box30328_22_gram386_run0 := by decide +kernel

private theorem box30328_22_gram386_run : box30328_22_gram385_left.bind (run row30328Orientation.signs 7 0x72b5b2a0b0a7a0b5b0a5ba75b075) = box30328_22_gram386_run0 :=
  box30328_22_gram386_run0_eq

private def box30328_22_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram386_run0 0 0 0 5 (173810066256400) false).map Grid.toRows)
private def box30328_22_gram386_left : Option (Grid 12) := box30328_22_gram386_leftRows.map Grid.ofRows
private theorem box30328_22_gram386_left_eq : splitChild? row30328Orientation.signs box30328_22_gram386_run0 0 0 0 5 (173810066256400) false = box30328_22_gram386_left := by decide +kernel

private def box30328_22_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram386_run0 0 0 0 5 (173810066256400) true).map Grid.toRows)
private def box30328_22_gram386_right : Option (Grid 12) := box30328_22_gram386_rightRows.map Grid.ofRows
private theorem box30328_22_gram386_right_eq : splitChild? row30328Orientation.signs box30328_22_gram386_run0 0 0 0 5 (173810066256400) true = box30328_22_gram386_right := by decide +kernel

private def box30328_22_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram386_left.bind (run row30328Orientation.signs 19 0xb0a5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052327072502150))).map Grid.toRows)
private def box30328_22_gram387_run0 : Option (Grid 12) := box30328_22_gram387_run0Rows.map Grid.ofRows
private theorem box30328_22_gram387_run0_eq : (box30328_22_gram386_left.bind (run row30328Orientation.signs 19 0xb0a5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052327072502150)) = box30328_22_gram387_run0 := by decide +kernel

private theorem box30328_22_gram387_run : box30328_22_gram386_left.bind (run row30328Orientation.signs 19 0xb0a5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052327072502150) = box30328_22_gram387_run0 :=
  box30328_22_gram387_run0_eq

private def box30328_22_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram387_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram387_left : Option (Grid 12) := box30328_22_gram387_leftRows.map Grid.ofRows
private theorem box30328_22_gram387_left_eq : splitChild? row30328Orientation.signs box30328_22_gram387_run0 0 0 0 7 (105357406632722) false = box30328_22_gram387_left := by decide +kernel

private def box30328_22_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram387_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram387_right : Option (Grid 12) := box30328_22_gram387_rightRows.map Grid.ofRows
private theorem box30328_22_gram387_right_eq : splitChild? row30328Orientation.signs box30328_22_gram387_run0 0 0 0 7 (105357406632722) true = box30328_22_gram387_right := by decide +kernel

private def box30328_22_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram387_left.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073875382535382805265328730652063b882b68673805263b882b686738253823063b8b3a5867380738753b310531032103170317263703270607271b072a0))).map Grid.toRows)
private def box30328_22_gram388_run0 : Option (Grid 12) := box30328_22_gram388_run0Rows.map Grid.ofRows
private theorem box30328_22_gram388_run0_eq : (box30328_22_gram387_left.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073875382535382805265328730652063b882b68673805263b882b686738253823063b8b3a5867380738753b310531032103170317263703270607271b072a0)) = box30328_22_gram388_run0 := by decide +kernel

private def box30328_22_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram388_run0.bind (run row30328Orientation.signs 6 0x852085768276768572858675))).map Grid.toRows)
private def box30328_22_gram388_run32 : Option (Grid 12) := box30328_22_gram388_run32Rows.map Grid.ofRows
private theorem box30328_22_gram388_run32_eq : (box30328_22_gram388_run0.bind (run row30328Orientation.signs 6 0x852085768276768572858675)) = box30328_22_gram388_run32 := by decide +kernel

private theorem box30328_22_gram388_run : box30328_22_gram387_left.bind (run row30328Orientation.signs 38 0x8520857682767685728586758073875382535382805265328730652063b882b68673805263b882b686738253823063b8b3a5867380738753b310531032103170317263703270607271b072a0) = box30328_22_gram388_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x8520857682767685728586758073875382535382805265328730652063b882b68673805263b882b686738253823063b8b3a5867380738753b310531032103170317263703270607271b072a0 box30328_22_gram388_run0_eq (box30328_22_gram388_run32_eq)

def box30328_22_gram388 : Tree 12 := .close 38 0x8520857682767685728586758073875382535382805265328730652063b882b68673805263b882b686738253823063b8b3a5867380738753b310531032103170317263703270607271b072a0
private theorem box30328_22_gram388_checked : box30328_22_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram387_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram388_run (by decide +kernel)

private def box30328_22_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram387_right.bind (run row30328Orientation.signs 25 0x32a063b8b3a08670a3706370807387b08250a0b580736072b05287b0b2a082a072a08230a8b7b0a5a0738073a85387535370))).map Grid.toRows)
private def box30328_22_gram389_run0 : Option (Grid 12) := box30328_22_gram389_run0Rows.map Grid.ofRows
private theorem box30328_22_gram389_run0_eq : (box30328_22_gram387_right.bind (run row30328Orientation.signs 25 0x32a063b8b3a08670a3706370807387b08250a0b580736072b05287b0b2a082a072a08230a8b7b0a5a0738073a85387535370)) = box30328_22_gram389_run0 := by decide +kernel

private theorem box30328_22_gram389_run : box30328_22_gram387_right.bind (run row30328Orientation.signs 25 0x32a063b8b3a08670a3706370807387b08250a0b580736072b05287b0b2a082a072a08230a8b7b0a5a0738073a85387535370) = box30328_22_gram389_run0 :=
  box30328_22_gram389_run0_eq

private def box30328_22_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram389_run0 0 0 5 7 (-155810546406538) false).map Grid.toRows)
private def box30328_22_gram389_left : Option (Grid 12) := box30328_22_gram389_leftRows.map Grid.ofRows
private theorem box30328_22_gram389_left_eq : splitChild? row30328Orientation.signs box30328_22_gram389_run0 0 0 5 7 (-155810546406538) false = box30328_22_gram389_left := by decide +kernel

private def box30328_22_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram389_run0 0 0 5 7 (-155810546406538) true).map Grid.toRows)
private def box30328_22_gram389_right : Option (Grid 12) := box30328_22_gram389_rightRows.map Grid.ofRows
private theorem box30328_22_gram389_right_eq : splitChild? row30328Orientation.signs box30328_22_gram389_run0 0 0 5 7 (-155810546406538) true = box30328_22_gram389_right := by decide +kernel

private def box30328_22_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram389_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram390_run0 : Option (Grid 12) := box30328_22_gram390_run0Rows.map Grid.ofRows
private theorem box30328_22_gram390_run0_eq : (box30328_22_gram389_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram390_run0 := by decide +kernel

private theorem box30328_22_gram390_run : box30328_22_gram389_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram390_run0 :=
  box30328_22_gram390_run0_eq

def box30328_22_gram390 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram390_checked : box30328_22_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram389_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram390_run (by decide +kernel)

private def box30328_22_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram389_right.bind (run row30328Orientation.signs 32 0x53203287538672868576827676856385867587657263825365728732653232a08730531063b8a3b782b6a2b5a0b58673b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a58673807331726072b052805287b0a1b0b3a0b2a072a0a37063b8b3a782b6a2b572b5a0b571a5b0a5ba7586738073875382535370))).map Grid.toRows)
private def box30328_22_gram391_run0 : Option (Grid 12) := box30328_22_gram391_run0Rows.map Grid.ofRows
private theorem box30328_22_gram391_run0_eq : (box30328_22_gram389_right.bind (run row30328Orientation.signs 32 0x53203287538672868576827676856385867587657263825365728732653232a08730531063b8a3b782b6a2b5a0b58673b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a58673807331726072b052805287b0a1b0b3a0b2a072a0a37063b8b3a782b6a2b572b5a0b571a5b0a5ba7586738073875382535370)) = box30328_22_gram391_run0 := by decide +kernel

private def box30328_22_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram391_run0.bind (run row30328Orientation.signs 31 0x53203287538672868576827676856385867587657263825365728732653232a08730531063b8a3b782b6a2b5a0b58673b052805287b0b2a0b37063703170))).map Grid.toRows)
private def box30328_22_gram391_run32 : Option (Grid 12) := box30328_22_gram391_run32Rows.map Grid.ofRows
private theorem box30328_22_gram391_run32_eq : (box30328_22_gram391_run0.bind (run row30328Orientation.signs 31 0x53203287538672868576827676856385867587657263825365728732653232a08730531063b8a3b782b6a2b5a0b58673b052805287b0b2a0b37063703170)) = box30328_22_gram391_run32 := by decide +kernel

private theorem box30328_22_gram391_run : box30328_22_gram389_right.bind (run row30328Orientation.signs 63 0x53203287538672868576827676856385867587657263825365728732653232a08730531063b8a3b782b6a2b5a0b58673b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a58673807331726072b052805287b0a1b0b3a0b2a072a0a37063b8b3a782b6a2b572b5a0b571a5b0a5ba7586738073875382535370) = box30328_22_gram391_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x53203287538672868576827676856385867587657263825365728732653232a08730531063b8a3b782b6a2b5a0b58673b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a58673807331726072b052805287b0a1b0b3a0b2a072a0a37063b8b3a782b6a2b572b5a0b571a5b0a5ba7586738073875382535370 box30328_22_gram391_run0_eq (box30328_22_gram391_run32_eq)

def box30328_22_gram391 : Tree 12 := .close 63 0x53203287538672868576827676856385867587657263825365728732653232a08730531063b8a3b782b6a2b5a0b58673b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a58673807331726072b052805287b0a1b0b3a0b2a072a0a37063b8b3a782b6a2b572b5a0b571a5b0a5ba7586738073875382535370
private theorem box30328_22_gram391_checked : box30328_22_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram389_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram391_run (by decide +kernel)

def box30328_22_gram389 : Tree 12 := .split 25 0x32a063b8b3a08670a3706370807387b08250a0b580736072b05287b0b2a082a072a08230a8b7b0a5a0738073a85387535370 5 7 (-155810546406538) box30328_22_gram390 box30328_22_gram391
private theorem box30328_22_gram389_checked : box30328_22_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram387_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram389_run box30328_22_gram389_left_eq box30328_22_gram389_right_eq box30328_22_gram390_checked box30328_22_gram391_checked

def box30328_22_gram387 : Tree 12 := .split 19 0xb0a5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052327072502150 0 7 (105357406632722) box30328_22_gram388 box30328_22_gram389
private theorem box30328_22_gram387_checked : box30328_22_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram386_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram387_run box30328_22_gram387_left_eq box30328_22_gram387_right_eq box30328_22_gram388_checked box30328_22_gram389_checked

private def box30328_22_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram386_right.bind (run row30328Orientation.signs 21 0x82a0a8b772b5a0b571a58073b05287b0a1b0b2a08230a0b5b0a58073a8536372b0525370327072502150))).map Grid.toRows)
private def box30328_22_gram392_run0 : Option (Grid 12) := box30328_22_gram392_run0Rows.map Grid.ofRows
private theorem box30328_22_gram392_run0_eq : (box30328_22_gram386_right.bind (run row30328Orientation.signs 21 0x82a0a8b772b5a0b571a58073b05287b0a1b0b2a08230a0b5b0a58073a8536372b0525370327072502150)) = box30328_22_gram392_run0 := by decide +kernel

private theorem box30328_22_gram392_run : box30328_22_gram386_right.bind (run row30328Orientation.signs 21 0x82a0a8b772b5a0b571a58073b05287b0a1b0b2a08230a0b5b0a58073a8536372b0525370327072502150) = box30328_22_gram392_run0 :=
  box30328_22_gram392_run0_eq

private def box30328_22_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram392_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram392_left : Option (Grid 12) := box30328_22_gram392_leftRows.map Grid.ofRows
private theorem box30328_22_gram392_left_eq : splitChild? row30328Orientation.signs box30328_22_gram392_run0 0 0 0 7 (105357406632722) false = box30328_22_gram392_left := by decide +kernel

private def box30328_22_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram392_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram392_right : Option (Grid 12) := box30328_22_gram392_rightRows.map Grid.ofRows
private theorem box30328_22_gram392_right_eq : splitChild? row30328Orientation.signs box30328_22_gram392_run0 0 0 0 7 (105357406632722) true = box30328_22_gram392_right := by decide +kernel

private def box30328_22_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram392_left.bind (run row30328Orientation.signs 32 0x20656583607353826370652063b882b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310807387538253317260725370327072507150))).map Grid.toRows)
private def box30328_22_gram393_run0 : Option (Grid 12) := box30328_22_gram393_run0Rows.map Grid.ofRows
private theorem box30328_22_gram393_run0_eq : (box30328_22_gram392_left.bind (run row30328Orientation.signs 32 0x20656583607353826370652063b882b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310807387538253317260725370327072507150)) = box30328_22_gram393_run0 := by decide +kernel

private def box30328_22_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram393_run0.bind (run row30328Orientation.signs 5 0x20656583607353826370))).map Grid.toRows)
private def box30328_22_gram393_run32 : Option (Grid 12) := box30328_22_gram393_run32Rows.map Grid.ofRows
private theorem box30328_22_gram393_run32_eq : (box30328_22_gram393_run0.bind (run row30328Orientation.signs 5 0x20656583607353826370)) = box30328_22_gram393_run32 := by decide +kernel

private theorem box30328_22_gram393_run : box30328_22_gram392_left.bind (run row30328Orientation.signs 37 0x20656583607353826370652063b882b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310807387538253317260725370327072507150) = box30328_22_gram393_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x20656583607353826370652063b882b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310807387538253317260725370327072507150 box30328_22_gram393_run0_eq (box30328_22_gram393_run32_eq)

def box30328_22_gram393 : Tree 12 := .close 37 0x20656583607353826370652063b882b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310807387538253317260725370327072507150
private theorem box30328_22_gram393_checked : box30328_22_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram392_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram393_run (by decide +kernel)

private def box30328_22_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram392_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram394_run0 : Option (Grid 12) := box30328_22_gram394_run0Rows.map Grid.ofRows
private theorem box30328_22_gram394_run0_eq : (box30328_22_gram392_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram394_run0 := by decide +kernel

private theorem box30328_22_gram394_run : box30328_22_gram392_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram394_run0 :=
  box30328_22_gram394_run0_eq

def box30328_22_gram394 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram394_checked : box30328_22_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram392_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram394_run (by decide +kernel)

def box30328_22_gram392 : Tree 12 := .split 21 0x82a0a8b772b5a0b571a58073b05287b0a1b0b2a08230a0b5b0a58073a8536372b0525370327072502150 0 7 (105357406632722) box30328_22_gram393 box30328_22_gram394
private theorem box30328_22_gram392_checked : box30328_22_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram386_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram392_run box30328_22_gram392_left_eq box30328_22_gram392_right_eq box30328_22_gram393_checked box30328_22_gram394_checked

def box30328_22_gram386 : Tree 12 := .split 7 0x72b5b2a0b0a7a0b5b0a5ba75b075 0 5 (173810066256400) box30328_22_gram387 box30328_22_gram392
private theorem box30328_22_gram386_checked : box30328_22_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram385_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram386_run box30328_22_gram386_left_eq box30328_22_gram386_right_eq box30328_22_gram387_checked box30328_22_gram392_checked

private def box30328_22_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram385_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75))).map Grid.toRows)
private def box30328_22_gram395_run0 : Option (Grid 12) := box30328_22_gram395_run0Rows.map Grid.ofRows
private theorem box30328_22_gram395_run0_eq : (box30328_22_gram385_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75)) = box30328_22_gram395_run0 := by decide +kernel

private theorem box30328_22_gram395_run : box30328_22_gram385_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75) = box30328_22_gram395_run0 :=
  box30328_22_gram395_run0_eq

private def box30328_22_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram395_run0 0 0 0 5 (173810066256400) false).map Grid.toRows)
private def box30328_22_gram395_left : Option (Grid 12) := box30328_22_gram395_leftRows.map Grid.ofRows
private theorem box30328_22_gram395_left_eq : splitChild? row30328Orientation.signs box30328_22_gram395_run0 0 0 0 5 (173810066256400) false = box30328_22_gram395_left := by decide +kernel

private def box30328_22_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram395_run0 0 0 0 5 (173810066256400) true).map Grid.toRows)
private def box30328_22_gram395_right : Option (Grid 12) := box30328_22_gram395_rightRows.map Grid.ofRows
private theorem box30328_22_gram395_right_eq : splitChild? row30328Orientation.signs box30328_22_gram395_run0 0 0 0 5 (173810066256400) true = box30328_22_gram395_right := by decide +kernel

private def box30328_22_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram395_left.bind (run row30328Orientation.signs 12 0xa0b5b052b2a072a072b5b052b2a0a0b5b0a5b052a0b52150))).map Grid.toRows)
private def box30328_22_gram396_run0 : Option (Grid 12) := box30328_22_gram396_run0Rows.map Grid.ofRows
private theorem box30328_22_gram396_run0_eq : (box30328_22_gram395_left.bind (run row30328Orientation.signs 12 0xa0b5b052b2a072a072b5b052b2a0a0b5b0a5b052a0b52150)) = box30328_22_gram396_run0 := by decide +kernel

private theorem box30328_22_gram396_run : box30328_22_gram395_left.bind (run row30328Orientation.signs 12 0xa0b5b052b2a072a072b5b052b2a0a0b5b0a5b052a0b52150) = box30328_22_gram396_run0 :=
  box30328_22_gram396_run0_eq

private def box30328_22_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram396_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram396_left : Option (Grid 12) := box30328_22_gram396_leftRows.map Grid.ofRows
private theorem box30328_22_gram396_left_eq : splitChild? row30328Orientation.signs box30328_22_gram396_run0 0 0 0 7 (105357406632722) false = box30328_22_gram396_left := by decide +kernel

private def box30328_22_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram396_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram396_right : Option (Grid 12) := box30328_22_gram396_rightRows.map Grid.ofRows
private theorem box30328_22_gram396_right_eq : splitChild? row30328Orientation.signs box30328_22_gram396_run0 0 0 0 7 (105357406632722) true = box30328_22_gram396_right := by decide +kernel

private def box30328_22_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram396_left.bind (run row30328Orientation.signs 32 0xa17271a5a17271a5a172712072b571a5b2a072a0a0b5a172b052b2a0712072b5a0b571a5b0a5b052b2a0a0b5b052b2a0a0b5b0a56372b052a1b0b2a072a03270))).map Grid.toRows)
private def box30328_22_gram397_run0 : Option (Grid 12) := box30328_22_gram397_run0Rows.map Grid.ofRows
private theorem box30328_22_gram397_run0_eq : (box30328_22_gram396_left.bind (run row30328Orientation.signs 32 0xa17271a5a17271a5a172712072b571a5b2a072a0a0b5a172b052b2a0712072b5a0b571a5b0a5b052b2a0a0b5b052b2a0a0b5b0a56372b052a1b0b2a072a03270)) = box30328_22_gram397_run0 := by decide +kernel

private theorem box30328_22_gram397_run : box30328_22_gram396_left.bind (run row30328Orientation.signs 32 0xa17271a5a17271a5a172712072b571a5b2a072a0a0b5a172b052b2a0712072b5a0b571a5b0a5b052b2a0a0b5b052b2a0a0b5b0a56372b052a1b0b2a072a03270) = box30328_22_gram397_run0 :=
  box30328_22_gram397_run0_eq

private def box30328_22_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram397_run0 0 0 5 7 (-134920206541857) false).map Grid.toRows)
private def box30328_22_gram397_left : Option (Grid 12) := box30328_22_gram397_leftRows.map Grid.ofRows
private theorem box30328_22_gram397_left_eq : splitChild? row30328Orientation.signs box30328_22_gram397_run0 0 0 5 7 (-134920206541857) false = box30328_22_gram397_left := by decide +kernel

private def box30328_22_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram397_run0 0 0 5 7 (-134920206541857) true).map Grid.toRows)
private def box30328_22_gram397_right : Option (Grid 12) := box30328_22_gram397_rightRows.map Grid.ofRows
private theorem box30328_22_gram397_right_eq : splitChild? row30328Orientation.signs box30328_22_gram397_run0 0 0 5 7 (-134920206541857) true = box30328_22_gram397_right := by decide +kernel

private def box30328_22_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram397_left.bind (run row30328Orientation.signs 32 0x763063b886536072653272a0b3706370b3105310321063b88673a0726072b052b271b071a05163703170b310721063b872b5b1a571a58675b275a1758765b3a263a2a6726572a37231726072b05271207210a2b572b571a5a1b0b2a03270b3a772b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_22_gram398_run0 : Option (Grid 12) := box30328_22_gram398_run0Rows.map Grid.ofRows
private theorem box30328_22_gram398_run0_eq : (box30328_22_gram397_left.bind (run row30328Orientation.signs 32 0x763063b886536072653272a0b3706370b3105310321063b88673a0726072b052b271b071a05163703170b310721063b872b5b1a571a58675b275a1758765b3a263a2a6726572a37231726072b05271207210a2b572b571a5a1b0b2a03270b3a772b5a0b5b0a5ba75)) = box30328_22_gram398_run0 := by decide +kernel

private def box30328_22_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram398_run0.bind (run row30328Orientation.signs 20 0x763063b886536072653272a0b3706370b3105310321063b88673a0726072b052b271b071a0516370))).map Grid.toRows)
private def box30328_22_gram398_run32 : Option (Grid 12) := box30328_22_gram398_run32Rows.map Grid.ofRows
private theorem box30328_22_gram398_run32_eq : (box30328_22_gram398_run0.bind (run row30328Orientation.signs 20 0x763063b886536072653272a0b3706370b3105310321063b88673a0726072b052b271b071a0516370)) = box30328_22_gram398_run32 := by decide +kernel

private theorem box30328_22_gram398_run : box30328_22_gram397_left.bind (run row30328Orientation.signs 52 0x763063b886536072653272a0b3706370b3105310321063b88673a0726072b052b271b071a05163703170b310721063b872b5b1a571a58675b275a1758765b3a263a2a6726572a37231726072b05271207210a2b572b571a5a1b0b2a03270b3a772b5a0b5b0a5ba75) = box30328_22_gram398_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x763063b886536072653272a0b3706370b3105310321063b88673a0726072b052b271b071a05163703170b310721063b872b5b1a571a58675b275a1758765b3a263a2a6726572a37231726072b05271207210a2b572b571a5a1b0b2a03270b3a772b5a0b5b0a5ba75 box30328_22_gram398_run0_eq (box30328_22_gram398_run32_eq)

def box30328_22_gram398 : Tree 12 := .close 52 0x763063b886536072653272a0b3706370b3105310321063b88673a0726072b052b271b071a05163703170b310721063b872b5b1a571a58675b275a1758765b3a263a2a6726572a37231726072b05271207210a2b572b571a5a1b0b2a03270b3a772b5a0b5b0a5ba75
private theorem box30328_22_gram398_checked : box30328_22_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram397_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram398_run (by decide +kernel)

private def box30328_22_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram397_right.bind (run row30328Orientation.signs 32 0x207676857285867560738763726360728732653282a072a032a0637087307630531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a37231726072b052b271b071a0513270a12071207210a0b7a2b572b5b1a571a5b2758073a172b0527120721065b7b3a7b2a772b571a5ba75))).map Grid.toRows)
private def box30328_22_gram399_run0 : Option (Grid 12) := box30328_22_gram399_run0Rows.map Grid.ofRows
private theorem box30328_22_gram399_run0_eq : (box30328_22_gram397_right.bind (run row30328Orientation.signs 32 0x207676857285867560738763726360728732653282a072a032a0637087307630531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a37231726072b052b271b071a0513270a12071207210a0b7a2b572b5b1a571a5b2758073a172b0527120721065b7b3a7b2a772b571a5ba75)) = box30328_22_gram399_run0 := by decide +kernel

private def box30328_22_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram399_run0.bind (run row30328Orientation.signs 25 0x207676857285867560738763726360728732653282a072a032a0637087307630531063b8a8b7a0b753a782b680b6a2b58675))).map Grid.toRows)
private def box30328_22_gram399_run32 : Option (Grid 12) := box30328_22_gram399_run32Rows.map Grid.ofRows
private theorem box30328_22_gram399_run32_eq : (box30328_22_gram399_run0.bind (run row30328Orientation.signs 25 0x207676857285867560738763726360728732653282a072a032a0637087307630531063b8a8b7a0b753a782b680b6a2b58675)) = box30328_22_gram399_run32 := by decide +kernel

private theorem box30328_22_gram399_run : box30328_22_gram397_right.bind (run row30328Orientation.signs 57 0x207676857285867560738763726360728732653282a072a032a0637087307630531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a37231726072b052b271b071a0513270a12071207210a0b7a2b572b5b1a571a5b2758073a172b0527120721065b7b3a7b2a772b571a5ba75) = box30328_22_gram399_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x207676857285867560738763726360728732653282a072a032a0637087307630531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a37231726072b052b271b071a0513270a12071207210a0b7a2b572b5b1a571a5b2758073a172b0527120721065b7b3a7b2a772b571a5ba75 box30328_22_gram399_run0_eq (box30328_22_gram399_run32_eq)

def box30328_22_gram399 : Tree 12 := .close 57 0x207676857285867560738763726360728732653282a072a032a0637087307630531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a37231726072b052b271b071a0513270a12071207210a0b7a2b572b5b1a571a5b2758073a172b0527120721065b7b3a7b2a772b571a5ba75
private theorem box30328_22_gram399_checked : box30328_22_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram397_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram399_run (by decide +kernel)

def box30328_22_gram397 : Tree 12 := .split 32 0xa17271a5a17271a5a172712072b571a5b2a072a0a0b5a172b052b2a0712072b5a0b571a5b0a5b052b2a0a0b5b052b2a0a0b5b0a56372b052a1b0b2a072a03270 5 7 (-134920206541857) box30328_22_gram398 box30328_22_gram399
private theorem box30328_22_gram397_checked : box30328_22_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram396_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram397_run box30328_22_gram397_left_eq box30328_22_gram397_right_eq box30328_22_gram398_checked box30328_22_gram399_checked

private def box30328_22_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram396_right.bind (run row30328Orientation.signs 32 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a3867382738073a85387537130b3105310321063b8a8b7a0b5b1a5b0a586756572a372a172b05272a0637031707130b310a2b5a0b5b1a571a5b0a5b275a17231726072b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b3a7b0a5a073637232707230))).map Grid.toRows)
private def box30328_22_gram400_run0 : Option (Grid 12) := box30328_22_gram400_run0Rows.map Grid.ofRows
private theorem box30328_22_gram400_run0_eq : (box30328_22_gram396_right.bind (run row30328Orientation.signs 32 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a3867382738073a85387537130b3105310321063b8a8b7a0b5b1a5b0a586756572a372a172b05272a0637031707130b310a2b5a0b5b1a571a5b0a5b275a17231726072b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b3a7b0a5a073637232707230)) = box30328_22_gram400_run0 := by decide +kernel

private def box30328_22_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram400_run0.bind (run row30328Orientation.signs 32 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a3867382738073a85387537130b3105310321063b8a8b7a0b5b1a5b0a586756572a372a172b05272a0637031707130b310a2b5a0b5b1a571a5b0a5b275a17231726072b052))).map Grid.toRows)
private def box30328_22_gram400_run32 : Option (Grid 12) := box30328_22_gram400_run32Rows.map Grid.ofRows
private theorem box30328_22_gram400_run32_eq : (box30328_22_gram400_run0.bind (run row30328Orientation.signs 32 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a3867382738073a85387537130b3105310321063b8a8b7a0b5b1a5b0a586756572a372a172b05272a0637031707130b310a2b5a0b5b1a571a5b0a5b275a17231726072b052)) = box30328_22_gram400_run32 := by decide +kernel

private def box30328_22_gram400_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram400_run32.bind (run row30328Orientation.signs 32 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a386738273))).map Grid.toRows)
private def box30328_22_gram400_run64 : Option (Grid 12) := box30328_22_gram400_run64Rows.map Grid.ofRows
private theorem box30328_22_gram400_run64_eq : (box30328_22_gram400_run32.bind (run row30328Orientation.signs 32 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a386738273)) = box30328_22_gram400_run64 := by decide +kernel

private def box30328_22_gram400_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram400_run64.bind (run row30328Orientation.signs 5 0x20767685728586758765))).map Grid.toRows)
private def box30328_22_gram400_run96 : Option (Grid 12) := box30328_22_gram400_run96Rows.map Grid.ofRows
private theorem box30328_22_gram400_run96_eq : (box30328_22_gram400_run64.bind (run row30328Orientation.signs 5 0x20767685728586758765)) = box30328_22_gram400_run96 := by decide +kernel

private theorem box30328_22_gram400_run : box30328_22_gram396_right.bind (run row30328Orientation.signs 101 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a3867382738073a85387537130b3105310321063b8a8b7a0b5b1a5b0a586756572a372a172b05272a0637031707130b310a2b5a0b5b1a571a5b0a5b275a17231726072b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b3a7b0a5a073637232707230) = box30328_22_gram400_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a3867382738073a85387537130b3105310321063b8a8b7a0b5b1a5b0a586756572a372a172b05272a0637031707130b310a2b5a0b5b1a571a5b0a5b275a17231726072b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b3a7b0a5a073637232707230 box30328_22_gram400_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a3867382738073a85387537130b3105310321063b8a8b7a0b5b1a5b0a586756572a372a172b05272a0637031707130b310a2b5a0b5b1a571a5b0a5b275a17231726072b052 box30328_22_gram400_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a386738273 box30328_22_gram400_run64_eq (box30328_22_gram400_run96_eq)))

def box30328_22_gram400 : Tree 12 := .close 101 0x2076768572858675876582656583708360737263875386535382805285326532637063b882b687656073865382536072653272a08250b31063b8a2b5b1a5b0a5b275a17582a3867382738073a85387537130b3105310321063b8a8b7a0b5b1a5b0a586756572a372a172b05272a0637031707130b310a2b5a0b5b1a571a5b0a5b275a17231726072b05272a032a07130a2b572b5a0b571a5b275a3723172b052a1b0b2a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b3a7b0a5a073637232707230
private theorem box30328_22_gram400_checked : box30328_22_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram396_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram400_run (by decide +kernel)

def box30328_22_gram396 : Tree 12 := .split 12 0xa0b5b052b2a072a072b5b052b2a0a0b5b0a5b052a0b52150 0 7 (105357406632722) box30328_22_gram397 box30328_22_gram400
private theorem box30328_22_gram396_checked : box30328_22_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram395_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram396_run box30328_22_gram396_left_eq box30328_22_gram396_right_eq box30328_22_gram397_checked box30328_22_gram400_checked

private def box30328_22_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram395_right.bind (run row30328Orientation.signs 32 0xa2b5a0b5b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b0a5b052a1b0b2a0b3a7a2b56372b052b2a072a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_22_gram401_run0 : Option (Grid 12) := box30328_22_gram401_run0Rows.map Grid.ofRows
private theorem box30328_22_gram401_run0_eq : (box30328_22_gram395_right.bind (run row30328Orientation.signs 32 0xa2b5a0b5b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b0a5b052a1b0b2a0b3a7a2b56372b052b2a072a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150)) = box30328_22_gram401_run0 := by decide +kernel

private def box30328_22_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram401_run0.bind (run row30328Orientation.signs 5 0xa2b5a0b5b1a571a5b0a5))).map Grid.toRows)
private def box30328_22_gram401_run32 : Option (Grid 12) := box30328_22_gram401_run32Rows.map Grid.ofRows
private theorem box30328_22_gram401_run32_eq : (box30328_22_gram401_run0.bind (run row30328Orientation.signs 5 0xa2b5a0b5b1a571a5b0a5)) = box30328_22_gram401_run32 := by decide +kernel

private theorem box30328_22_gram401_run : box30328_22_gram395_right.bind (run row30328Orientation.signs 37 0xa2b5a0b5b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b0a5b052a1b0b2a0b3a7a2b56372b052b2a072a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150) = box30328_22_gram401_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa2b5a0b5b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b0a5b052a1b0b2a0b3a7a2b56372b052b2a072a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150 box30328_22_gram401_run0_eq (box30328_22_gram401_run32_eq)

private def box30328_22_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram401_run32 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram401_left : Option (Grid 12) := box30328_22_gram401_leftRows.map Grid.ofRows
private theorem box30328_22_gram401_left_eq : splitChild? row30328Orientation.signs box30328_22_gram401_run32 0 0 0 7 (105357406632722) false = box30328_22_gram401_left := by decide +kernel

private def box30328_22_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram401_run32 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram401_right : Option (Grid 12) := box30328_22_gram401_rightRows.map Grid.ofRows
private theorem box30328_22_gram401_right_eq : splitChild? row30328Orientation.signs box30328_22_gram401_run32 0 0 0 7 (105357406632722) true = box30328_22_gram401_right := by decide +kernel

private def box30328_22_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram401_left.bind (run row30328Orientation.signs 32 0x6052652065878765607387326532873063b882b6867382538052b31063b882b6b1a5a17582a3867382738073a8538753a372b052b2717130b3105310321063b831707130b310a8b7b1a571a58675a1723172637032707130652071a531726072a1b072a0327071207210))).map Grid.toRows)
private def box30328_22_gram402_run0 : Option (Grid 12) := box30328_22_gram402_run0Rows.map Grid.ofRows
private theorem box30328_22_gram402_run0_eq : (box30328_22_gram401_left.bind (run row30328Orientation.signs 32 0x6052652065878765607387326532873063b882b6867382538052b31063b882b6b1a5a17582a3867382738073a8538753a372b052b2717130b3105310321063b831707130b310a8b7b1a571a58675a1723172637032707130652071a531726072a1b072a0327071207210)) = box30328_22_gram402_run0 := by decide +kernel

private def box30328_22_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram402_run0.bind (run row30328Orientation.signs 21 0x6052652065878765607387326532873063b882b6867382538052b31063b882b6b1a5a17582a386738273))).map Grid.toRows)
private def box30328_22_gram402_run32 : Option (Grid 12) := box30328_22_gram402_run32Rows.map Grid.ofRows
private theorem box30328_22_gram402_run32_eq : (box30328_22_gram402_run0.bind (run row30328Orientation.signs 21 0x6052652065878765607387326532873063b882b6867382538052b31063b882b6b1a5a17582a386738273)) = box30328_22_gram402_run32 := by decide +kernel

private theorem box30328_22_gram402_run : box30328_22_gram401_left.bind (run row30328Orientation.signs 53 0x6052652065878765607387326532873063b882b6867382538052b31063b882b6b1a5a17582a3867382738073a8538753a372b052b2717130b3105310321063b831707130b310a8b7b1a571a58675a1723172637032707130652071a531726072a1b072a0327071207210) = box30328_22_gram402_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x6052652065878765607387326532873063b882b6867382538052b31063b882b6b1a5a17582a3867382738073a8538753a372b052b2717130b3105310321063b831707130b310a8b7b1a571a58675a1723172637032707130652071a531726072a1b072a0327071207210 box30328_22_gram402_run0_eq (box30328_22_gram402_run32_eq)

def box30328_22_gram402 : Tree 12 := .close 53 0x6052652065878765607387326532873063b882b6867382538052b31063b882b6b1a5a17582a3867382738073a8538753a372b052b2717130b3105310321063b831707130b310a8b7b1a571a58675a1723172637032707130652071a531726072a1b072a0327071207210
private theorem box30328_22_gram402_checked : box30328_22_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram401_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram402_run (by decide +kernel)

private def box30328_22_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram401_right.bind (run row30328Orientation.signs 32 0x632032877286827676857285867587656073726382538732653232a06370873063b882b6a2b5a0b58653a3726072b05280526532b2a072a032a0b310531063b882b6a2b5b1a5b0a56572a372a1b0b2a082a072a032a08670637031707130b310a8b7a2b5a0b5b1a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b03270))).map Grid.toRows)
private def box30328_22_gram403_run0 : Option (Grid 12) := box30328_22_gram403_run0Rows.map Grid.ofRows
private theorem box30328_22_gram403_run0_eq : (box30328_22_gram401_right.bind (run row30328Orientation.signs 32 0x632032877286827676857285867587656073726382538732653232a06370873063b882b6a2b5a0b58653a3726072b05280526532b2a072a032a0b310531063b882b6a2b5b1a5b0a56572a372a1b0b2a082a072a032a08670637031707130b310a8b7a2b5a0b5b1a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b03270)) = box30328_22_gram403_run0 := by decide +kernel

private def box30328_22_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram403_run0.bind (run row30328Orientation.signs 32 0x632032877286827676857285867587656073726382538732653232a06370873063b882b6a2b5a0b58653a3726072b05280526532b2a072a032a0b310531063b882b6a2b5b1a5b0a56572a372a1b0b2a082a0))).map Grid.toRows)
private def box30328_22_gram403_run32 : Option (Grid 12) := box30328_22_gram403_run32Rows.map Grid.ofRows
private theorem box30328_22_gram403_run32_eq : (box30328_22_gram403_run0.bind (run row30328Orientation.signs 32 0x632032877286827676857285867587656073726382538732653232a06370873063b882b6a2b5a0b58653a3726072b05280526532b2a072a032a0b310531063b882b6a2b5b1a5b0a56572a372a1b0b2a082a0)) = box30328_22_gram403_run32 := by decide +kernel

private def box30328_22_gram403_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram403_run32.bind (run row30328Orientation.signs 9 0x632032877286827676857285867587656073))).map Grid.toRows)
private def box30328_22_gram403_run64 : Option (Grid 12) := box30328_22_gram403_run64Rows.map Grid.ofRows
private theorem box30328_22_gram403_run64_eq : (box30328_22_gram403_run32.bind (run row30328Orientation.signs 9 0x632032877286827676857285867587656073)) = box30328_22_gram403_run64 := by decide +kernel

private theorem box30328_22_gram403_run : box30328_22_gram401_right.bind (run row30328Orientation.signs 73 0x632032877286827676857285867587656073726382538732653232a06370873063b882b6a2b5a0b58653a3726072b05280526532b2a072a032a0b310531063b882b6a2b5b1a5b0a56572a372a1b0b2a082a072a032a08670637031707130b310a8b7a2b5a0b5b1a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b03270) = box30328_22_gram403_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x632032877286827676857285867587656073726382538732653232a06370873063b882b6a2b5a0b58653a3726072b05280526532b2a072a032a0b310531063b882b6a2b5b1a5b0a56572a372a1b0b2a082a072a032a08670637031707130b310a8b7a2b5a0b5b1a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b03270 box30328_22_gram403_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x632032877286827676857285867587656073726382538732653232a06370873063b882b6a2b5a0b58653a3726072b05280526532b2a072a032a0b310531063b882b6a2b5b1a5b0a56572a372a1b0b2a082a0 box30328_22_gram403_run32_eq (box30328_22_gram403_run64_eq))

def box30328_22_gram403 : Tree 12 := .close 73 0x632032877286827676857285867587656073726382538732653232a06370873063b882b6a2b5a0b58653a3726072b05280526532b2a072a032a0b310531063b882b6a2b5b1a5b0a56572a372a1b0b2a082a072a032a08670637031707130b310a8b7a2b5a0b5b1a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b03270
private theorem box30328_22_gram403_checked : box30328_22_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram401_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram403_run (by decide +kernel)

def box30328_22_gram401 : Tree 12 := .split 37 0xa2b5a0b5b1a571a5b0a5b052a1b0b2a0a2b572b5a0b5b1a5b0a5b052a1b0b2a0b3a7a2b56372b052b2a072a03270a2b572b5a0b5b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150 0 7 (105357406632722) box30328_22_gram402 box30328_22_gram403
private theorem box30328_22_gram401_checked : box30328_22_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram395_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram401_run box30328_22_gram401_left_eq box30328_22_gram401_right_eq box30328_22_gram402_checked box30328_22_gram403_checked

def box30328_22_gram395 : Tree 12 := .split 3 0x65a7b2a5ba75 0 5 (173810066256400) box30328_22_gram396 box30328_22_gram401
private theorem box30328_22_gram395_checked : box30328_22_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram385_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram395_run box30328_22_gram395_left_eq box30328_22_gram395_right_eq box30328_22_gram396_checked box30328_22_gram401_checked

def box30328_22_gram385 : Tree 12 := .split 1 0xa073 5 7 (-145365376474197) box30328_22_gram386 box30328_22_gram395
theorem box30328_22_gram385_checked : box30328_22_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram369_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram385_run box30328_22_gram385_left_eq box30328_22_gram385_right_eq box30328_22_gram386_checked box30328_22_gram395_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
