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
private def box30328_24_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram423_left.bind (run row30328Orientation.signs 17 0x72b571a5a1b06372b052b2a0327072b5a0b5b052b2a072a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_24_gram424_run0 : Option (Grid 12) := box30328_24_gram424_run0Rows.map Grid.ofRows
private theorem box30328_24_gram424_run0_eq : (box30328_24_gram423_left.bind (run row30328Orientation.signs 17 0x72b571a5a1b06372b052b2a0327072b5a0b5b052b2a072a0b0a7a0b5b0a5ba75b075)) = box30328_24_gram424_run0 := by decide +kernel

private theorem box30328_24_gram424_run : box30328_24_gram423_left.bind (run row30328Orientation.signs 17 0x72b571a5a1b06372b052b2a0327072b5a0b5b052b2a072a0b0a7a0b5b0a5ba75b075) = box30328_24_gram424_run0 :=
  box30328_24_gram424_run0_eq

private def box30328_24_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram424_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram424_left : Option (Grid 12) := box30328_24_gram424_leftRows.map Grid.ofRows
private theorem box30328_24_gram424_left_eq : splitChild? row30328Orientation.signs box30328_24_gram424_run0 0 0 0 7 (106133392324145) false = box30328_24_gram424_left := by decide +kernel

private def box30328_24_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram424_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram424_right : Option (Grid 12) := box30328_24_gram424_rightRows.map Grid.ofRows
private theorem box30328_24_gram424_right_eq : splitChild? row30328Orientation.signs box30328_24_gram424_run0 0 0 0 7 (106133392324145) true = box30328_24_gram424_right := by decide +kernel

private theorem box30328_24_gram425_run : box30328_24_gram424_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram424_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram424_left

private def box30328_24_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram424_left 0 0 0 5 (174315018758163) false).map Grid.toRows)
private def box30328_24_gram425_left : Option (Grid 12) := box30328_24_gram425_leftRows.map Grid.ofRows
private theorem box30328_24_gram425_left_eq : splitChild? row30328Orientation.signs box30328_24_gram424_left 0 0 0 5 (174315018758163) false = box30328_24_gram425_left := by decide +kernel

private def box30328_24_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram424_left 0 0 0 5 (174315018758163) true).map Grid.toRows)
private def box30328_24_gram425_right : Option (Grid 12) := box30328_24_gram425_rightRows.map Grid.ofRows
private theorem box30328_24_gram425_right_eq : splitChild? row30328Orientation.signs box30328_24_gram424_left 0 0 0 5 (174315018758163) true = box30328_24_gram425_right := by decide +kernel

private def box30328_24_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram425_left.bind (run row30328Orientation.signs 8 0x72a0b052a051a1b0b2a0a0b5b0522150))).map Grid.toRows)
private def box30328_24_gram426_run0 : Option (Grid 12) := box30328_24_gram426_run0Rows.map Grid.ofRows
private theorem box30328_24_gram426_run0_eq : (box30328_24_gram425_left.bind (run row30328Orientation.signs 8 0x72a0b052a051a1b0b2a0a0b5b0522150)) = box30328_24_gram426_run0 := by decide +kernel

private theorem box30328_24_gram426_run : box30328_24_gram425_left.bind (run row30328Orientation.signs 8 0x72a0b052a051a1b0b2a0a0b5b0522150) = box30328_24_gram426_run0 :=
  box30328_24_gram426_run0_eq

private def box30328_24_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram426_run0 0 0 5 7 (-156812767873248) false).map Grid.toRows)
private def box30328_24_gram426_left : Option (Grid 12) := box30328_24_gram426_leftRows.map Grid.ofRows
private theorem box30328_24_gram426_left_eq : splitChild? row30328Orientation.signs box30328_24_gram426_run0 0 0 5 7 (-156812767873248) false = box30328_24_gram426_left := by decide +kernel

private def box30328_24_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram426_run0 0 0 5 7 (-156812767873248) true).map Grid.toRows)
private def box30328_24_gram426_right : Option (Grid 12) := box30328_24_gram426_rightRows.map Grid.ofRows
private theorem box30328_24_gram426_right_eq : splitChild? row30328Orientation.signs box30328_24_gram426_run0 0 0 5 7 (-156812767873248) true = box30328_24_gram426_right := by decide +kernel

private def box30328_24_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram426_left.bind (run row30328Orientation.signs 32 0x2065658360738653538285326532637063b860b882b6b3a58673807387538253b3706370b3105310321063b8b1a56072b052a1b0b3a0b2a0867031708230a2b572b5a0b571a5b0a5ba75807387536572a37231726072b052b2715370327072507150))).map Grid.toRows)
private def box30328_24_gram427_run0 : Option (Grid 12) := box30328_24_gram427_run0Rows.map Grid.ofRows
private theorem box30328_24_gram427_run0_eq : (box30328_24_gram426_left.bind (run row30328Orientation.signs 32 0x2065658360738653538285326532637063b860b882b6b3a58673807387538253b3706370b3105310321063b8b1a56072b052a1b0b3a0b2a0867031708230a2b572b5a0b571a5b0a5ba75807387536572a37231726072b052b2715370327072507150)) = box30328_24_gram427_run0 := by decide +kernel

private def box30328_24_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram427_run0.bind (run row30328Orientation.signs 17 0x2065658360738653538285326532637063b860b882b6b3a58673807387538253b370))).map Grid.toRows)
private def box30328_24_gram427_run32 : Option (Grid 12) := box30328_24_gram427_run32Rows.map Grid.ofRows
private theorem box30328_24_gram427_run32_eq : (box30328_24_gram427_run0.bind (run row30328Orientation.signs 17 0x2065658360738653538285326532637063b860b882b6b3a58673807387538253b370)) = box30328_24_gram427_run32 := by decide +kernel

private theorem box30328_24_gram427_run : box30328_24_gram426_left.bind (run row30328Orientation.signs 49 0x2065658360738653538285326532637063b860b882b6b3a58673807387538253b3706370b3105310321063b8b1a56072b052a1b0b3a0b2a0867031708230a2b572b5a0b571a5b0a5ba75807387536572a37231726072b052b2715370327072507150) = box30328_24_gram427_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x2065658360738653538285326532637063b860b882b6b3a58673807387538253b3706370b3105310321063b8b1a56072b052a1b0b3a0b2a0867031708230a2b572b5a0b571a5b0a5ba75807387536572a37231726072b052b2715370327072507150 box30328_24_gram427_run0_eq (box30328_24_gram427_run32_eq)

def box30328_24_gram427 : Tree 12 := .close 49 0x2065658360738653538285326532637063b860b882b6b3a58673807387538253b3706370b3105310321063b8b1a56072b052a1b0b3a0b2a0867031708230a2b572b5a0b571a5b0a5ba75807387536572a37231726072b052b2715370327072507150
private theorem box30328_24_gram427_checked : box30328_24_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram426_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram427_run (by decide +kernel)

private def box30328_24_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram426_right.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b882b6a2b5b1a5b0a56072b052a051a1b086a0b2a072a03170b310a2b5a0b5b1a5b0a5a8758073a853a672a37231726072b052a05187b0a1b071b0b2a072a03270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_24_gram428_run0 : Option (Grid 12) := box30328_24_gram428_run0Rows.map Grid.ofRows
private theorem box30328_24_gram428_run0_eq : (box30328_24_gram426_right.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b882b6a2b5b1a5b0a56072b052a051a1b086a0b2a072a03170b310a2b5a0b5b1a5b0a5a8758073a853a672a37231726072b052a05187b0a1b071b0b2a072a03270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370)) = box30328_24_gram428_run0 := by decide +kernel

private def box30328_24_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram428_run0.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b882b6a2b5b1a5b0a56072b052a051a1b086a0b2a072a03170))).map Grid.toRows)
private def box30328_24_gram428_run32 : Option (Grid 12) := box30328_24_gram428_run32Rows.map Grid.ofRows
private theorem box30328_24_gram428_run32_eq : (box30328_24_gram428_run0.bind (run row30328Orientation.signs 32 0x206565836073865353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b882b6a2b5b1a5b0a56072b052a051a1b086a0b2a072a03170)) = box30328_24_gram428_run32 := by decide +kernel

private theorem box30328_24_gram428_run : box30328_24_gram426_right.bind (run row30328Orientation.signs 64 0x206565836073865353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b882b6a2b5b1a5b0a56072b052a051a1b086a0b2a072a03170b310a2b5a0b5b1a5b0a5a8758073a853a672a37231726072b052a05187b0a1b071b0b2a072a03270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370) = box30328_24_gram428_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x206565836073865353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b882b6a2b5b1a5b0a56072b052a051a1b086a0b2a072a03170b310a2b5a0b5b1a5b0a5a8758073a853a672a37231726072b052a05187b0a1b071b0b2a072a03270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370 box30328_24_gram428_run0_eq (box30328_24_gram428_run32_eq)

def box30328_24_gram428 : Tree 12 := .close 64 0x206565836073865353828532653263b882b6b3a586738753825382a0b3706370b3105310321063b882b6a2b5b1a5b0a56072b052a051a1b086a0b2a072a03170b310a2b5a0b5b1a5b0a5a8758073a853a672a37231726072b052a05187b0a1b071b0b2a072a03270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370
private theorem box30328_24_gram428_checked : box30328_24_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram426_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram428_run (by decide +kernel)

def box30328_24_gram426 : Tree 12 := .split 8 0x72a0b052a051a1b0b2a0a0b5b0522150 5 7 (-156812767873248) box30328_24_gram427 box30328_24_gram428
private theorem box30328_24_gram426_checked : box30328_24_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram425_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram426_run box30328_24_gram426_left_eq box30328_24_gram426_right_eq box30328_24_gram427_checked box30328_24_gram428_checked

private def box30328_24_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram425_right.bind (run row30328Orientation.signs 32 0x70636052652063b86587b38760738670873063b8b3a58673807387538052b310531063b882b68253b352b052b2a08670637031708230b3a571a5b0a580738753a1723172607253703270725071502150))).map Grid.toRows)
private def box30328_24_gram429_run0 : Option (Grid 12) := box30328_24_gram429_run0Rows.map Grid.ofRows
private theorem box30328_24_gram429_run0_eq : (box30328_24_gram425_right.bind (run row30328Orientation.signs 32 0x70636052652063b86587b38760738670873063b8b3a58673807387538052b310531063b882b68253b352b052b2a08670637031708230b3a571a5b0a580738753a1723172607253703270725071502150)) = box30328_24_gram429_run0 := by decide +kernel

private def box30328_24_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram429_run0.bind (run row30328Orientation.signs 8 0x70636052652063b86587b38760738670))).map Grid.toRows)
private def box30328_24_gram429_run32 : Option (Grid 12) := box30328_24_gram429_run32Rows.map Grid.ofRows
private theorem box30328_24_gram429_run32_eq : (box30328_24_gram429_run0.bind (run row30328Orientation.signs 8 0x70636052652063b86587b38760738670)) = box30328_24_gram429_run32 := by decide +kernel

private theorem box30328_24_gram429_run : box30328_24_gram425_right.bind (run row30328Orientation.signs 40 0x70636052652063b86587b38760738670873063b8b3a58673807387538052b310531063b882b68253b352b052b2a08670637031708230b3a571a5b0a580738753a1723172607253703270725071502150) = box30328_24_gram429_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x70636052652063b86587b38760738670873063b8b3a58673807387538052b310531063b882b68253b352b052b2a08670637031708230b3a571a5b0a580738753a1723172607253703270725071502150 box30328_24_gram429_run0_eq (box30328_24_gram429_run32_eq)

def box30328_24_gram429 : Tree 12 := .close 40 0x70636052652063b86587b38760738670873063b8b3a58673807387538052b310531063b882b68253b352b052b2a08670637031708230b3a571a5b0a580738753a1723172607253703270725071502150
private theorem box30328_24_gram429_checked : box30328_24_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram425_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram429_run (by decide +kernel)

def box30328_24_gram425 : Tree 12 := .split 0 0x0 0 5 (174315018758163) box30328_24_gram426 box30328_24_gram429
private theorem box30328_24_gram425_checked : box30328_24_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram424_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram425_run box30328_24_gram425_left_eq box30328_24_gram425_right_eq box30328_24_gram426_checked box30328_24_gram429_checked

private def box30328_24_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram424_right.bind (run row30328Orientation.signs 23 0x82a082b68670a8b78073607287b072a0a0b58073a853b05287b0b2a0b0a58273a073807387535370327072507230))).map Grid.toRows)
private def box30328_24_gram430_run0 : Option (Grid 12) := box30328_24_gram430_run0Rows.map Grid.ofRows
private theorem box30328_24_gram430_run0_eq : (box30328_24_gram424_right.bind (run row30328Orientation.signs 23 0x82a082b68670a8b78073607287b072a0a0b58073a853b05287b0b2a0b0a58273a073807387535370327072507230)) = box30328_24_gram430_run0 := by decide +kernel

private theorem box30328_24_gram430_run : box30328_24_gram424_right.bind (run row30328Orientation.signs 23 0x82a082b68670a8b78073607287b072a0a0b58073a853b05287b0b2a0b0a58273a073807387535370327072507230) = box30328_24_gram430_run0 :=
  box30328_24_gram430_run0_eq

private def box30328_24_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram430_run0 0 0 0 5 (174315018758163) false).map Grid.toRows)
private def box30328_24_gram430_left : Option (Grid 12) := box30328_24_gram430_leftRows.map Grid.ofRows
private theorem box30328_24_gram430_left_eq : splitChild? row30328Orientation.signs box30328_24_gram430_run0 0 0 0 5 (174315018758163) false = box30328_24_gram430_left := by decide +kernel

private def box30328_24_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram430_run0 0 0 0 5 (174315018758163) true).map Grid.toRows)
private def box30328_24_gram430_right : Option (Grid 12) := box30328_24_gram430_rightRows.map Grid.ofRows
private theorem box30328_24_gram430_right_eq : splitChild? row30328Orientation.signs box30328_24_gram430_run0 0 0 0 5 (174315018758163) true = box30328_24_gram430_right := by decide +kernel

private def box30328_24_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram430_left.bind (run row30328Orientation.signs 32 0x80b6b086867580736073605287b063708730652063b860b86587b3878073b052805287b0b2a086708250873082b68073805287b08670873082b680738253805287b032a08670a370873082b6a2b5a0b58073b052805287b0b2a08670a0b58073875382536072b05280525370327082507250))).map Grid.toRows)
private def box30328_24_gram431_run0 : Option (Grid 12) := box30328_24_gram431_run0Rows.map Grid.ofRows
private theorem box30328_24_gram431_run0_eq : (box30328_24_gram430_left.bind (run row30328Orientation.signs 32 0x80b6b086867580736073605287b063708730652063b860b86587b3878073b052805287b0b2a086708250873082b68073805287b08670873082b680738253805287b032a08670a370873082b6a2b5a0b58073b052805287b0b2a08670a0b58073875382536072b05280525370327082507250)) = box30328_24_gram431_run0 := by decide +kernel

private def box30328_24_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram431_run0.bind (run row30328Orientation.signs 25 0x80b6b086867580736073605287b063708730652063b860b86587b3878073b052805287b0b2a086708250873082b680738052))).map Grid.toRows)
private def box30328_24_gram431_run32 : Option (Grid 12) := box30328_24_gram431_run32Rows.map Grid.ofRows
private theorem box30328_24_gram431_run32_eq : (box30328_24_gram431_run0.bind (run row30328Orientation.signs 25 0x80b6b086867580736073605287b063708730652063b860b86587b3878073b052805287b0b2a086708250873082b680738052)) = box30328_24_gram431_run32 := by decide +kernel

private theorem box30328_24_gram431_run : box30328_24_gram430_left.bind (run row30328Orientation.signs 57 0x80b6b086867580736073605287b063708730652063b860b86587b3878073b052805287b0b2a086708250873082b68073805287b08670873082b680738253805287b032a08670a370873082b6a2b5a0b58073b052805287b0b2a08670a0b58073875382536072b05280525370327082507250) = box30328_24_gram431_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x80b6b086867580736073605287b063708730652063b860b86587b3878073b052805287b0b2a086708250873082b68073805287b08670873082b680738253805287b032a08670a370873082b6a2b5a0b58073b052805287b0b2a08670a0b58073875382536072b05280525370327082507250 box30328_24_gram431_run0_eq (box30328_24_gram431_run32_eq)

def box30328_24_gram431 : Tree 12 := .close 57 0x80b6b086867580736073605287b063708730652063b860b86587b3878073b052805287b0b2a086708250873082b68073805287b08670873082b680738253805287b032a08670a370873082b6a2b5a0b58073b052805287b0b2a08670a0b58073875382536072b05280525370327082507250
private theorem box30328_24_gram431_checked : box30328_24_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram430_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram431_run (by decide +kernel)

private def box30328_24_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram430_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram432_run0 : Option (Grid 12) := box30328_24_gram432_run0Rows.map Grid.ofRows
private theorem box30328_24_gram432_run0_eq : (box30328_24_gram430_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram432_run0 := by decide +kernel

private theorem box30328_24_gram432_run : box30328_24_gram430_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram432_run0 :=
  box30328_24_gram432_run0_eq

def box30328_24_gram432 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram432_checked : box30328_24_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram430_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram432_run (by decide +kernel)

def box30328_24_gram430 : Tree 12 := .split 23 0x82a082b68670a8b78073607287b072a0a0b58073a853b05287b0b2a0b0a58273a073807387535370327072507230 0 5 (174315018758163) box30328_24_gram431 box30328_24_gram432
private theorem box30328_24_gram430_checked : box30328_24_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram424_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram430_run box30328_24_gram430_left_eq box30328_24_gram430_right_eq box30328_24_gram431_checked box30328_24_gram432_checked

def box30328_24_gram424 : Tree 12 := .split 17 0x72b571a5a1b06372b052b2a0327072b5a0b5b052b2a072a0b0a7a0b5b0a5ba75b075 0 7 (106133392324145) box30328_24_gram425 box30328_24_gram430
theorem box30328_24_gram424_checked : box30328_24_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram423_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram424_run box30328_24_gram424_left_eq box30328_24_gram424_right_eq box30328_24_gram425_checked box30328_24_gram430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
