module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram393_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_23_gram411_run0 : Option (Grid 12) := box30328_23_gram411_run0Rows.map Grid.ofRows
private theorem box30328_23_gram411_run0_eq : (box30328_23_gram393_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_23_gram411_run0 := by decide +kernel

private theorem box30328_23_gram411_run : box30328_23_gram393_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_23_gram411_run0 :=
  box30328_23_gram411_run0_eq

private def box30328_23_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram411_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram411_left : Option (Grid 12) := box30328_23_gram411_leftRows.map Grid.ofRows
private theorem box30328_23_gram411_left_eq : splitChild? row30328Orientation.signs box30328_23_gram411_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram411_left := by decide +kernel

private def box30328_23_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram411_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram411_right : Option (Grid 12) := box30328_23_gram411_rightRows.map Grid.ofRows
private theorem box30328_23_gram411_right_eq : splitChild? row30328Orientation.signs box30328_23_gram411_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram411_right := by decide +kernel

private def box30328_23_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram411_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_23_gram412_run0 : Option (Grid 12) := box30328_23_gram412_run0Rows.map Grid.ofRows
private theorem box30328_23_gram412_run0_eq : (box30328_23_gram411_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075)) = box30328_23_gram412_run0 := by decide +kernel

private theorem box30328_23_gram412_run : box30328_23_gram411_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075) = box30328_23_gram412_run0 :=
  box30328_23_gram412_run0_eq

private def box30328_23_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram412_run0 0 0 0 5 (174062497049348) false).map Grid.toRows)
private def box30328_23_gram412_left : Option (Grid 12) := box30328_23_gram412_leftRows.map Grid.ofRows
private theorem box30328_23_gram412_left_eq : splitChild? row30328Orientation.signs box30328_23_gram412_run0 0 0 0 5 (174062497049348) false = box30328_23_gram412_left := by decide +kernel

private def box30328_23_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram412_run0 0 0 0 5 (174062497049348) true).map Grid.toRows)
private def box30328_23_gram412_right : Option (Grid 12) := box30328_23_gram412_rightRows.map Grid.ofRows
private theorem box30328_23_gram412_right_eq : splitChild? row30328Orientation.signs box30328_23_gram412_run0 0 0 0 5 (174062497049348) true = box30328_23_gram412_right := by decide +kernel

private def box30328_23_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram412_left.bind (run row30328Orientation.signs 23 0xa0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a06372b05232702150))).map Grid.toRows)
private def box30328_23_gram413_run0 : Option (Grid 12) := box30328_23_gram413_run0Rows.map Grid.ofRows
private theorem box30328_23_gram413_run0_eq : (box30328_23_gram412_left.bind (run row30328Orientation.signs 23 0xa0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a06372b05232702150)) = box30328_23_gram413_run0 := by decide +kernel

private theorem box30328_23_gram413_run : box30328_23_gram412_left.bind (run row30328Orientation.signs 23 0xa0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a06372b05232702150) = box30328_23_gram413_run0 :=
  box30328_23_gram413_run0_eq

private def box30328_23_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram413_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram413_left : Option (Grid 12) := box30328_23_gram413_leftRows.map Grid.ofRows
private theorem box30328_23_gram413_left_eq : splitChild? row30328Orientation.signs box30328_23_gram413_run0 0 0 0 7 (105745263104631) false = box30328_23_gram413_left := by decide +kernel

private def box30328_23_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram413_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram413_right : Option (Grid 12) := box30328_23_gram413_rightRows.map Grid.ofRows
private theorem box30328_23_gram413_right_eq : splitChild? row30328Orientation.signs box30328_23_gram413_run0 0 0 0 7 (105745263104631) true = box30328_23_gram413_right := by decide +kernel

private def box30328_23_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram413_left.bind (run row30328Orientation.signs 9 0x31726370327082308073607287b071b072a0))).map Grid.toRows)
private def box30328_23_gram414_run0 : Option (Grid 12) := box30328_23_gram414_run0Rows.map Grid.ofRows
private theorem box30328_23_gram414_run0_eq : (box30328_23_gram413_left.bind (run row30328Orientation.signs 9 0x31726370327082308073607287b071b072a0)) = box30328_23_gram414_run0 := by decide +kernel

private theorem box30328_23_gram414_run : box30328_23_gram413_left.bind (run row30328Orientation.signs 9 0x31726370327082308073607287b071b072a0) = box30328_23_gram414_run0 :=
  box30328_23_gram414_run0_eq

private def box30328_23_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram414_run0 0 0 5 7 (-156309288355104) false).map Grid.toRows)
private def box30328_23_gram414_left : Option (Grid 12) := box30328_23_gram414_leftRows.map Grid.ofRows
private theorem box30328_23_gram414_left_eq : splitChild? row30328Orientation.signs box30328_23_gram414_run0 0 0 5 7 (-156309288355104) false = box30328_23_gram414_left := by decide +kernel

private def box30328_23_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram414_run0 0 0 5 7 (-156309288355104) true).map Grid.toRows)
private def box30328_23_gram414_right : Option (Grid 12) := box30328_23_gram414_rightRows.map Grid.ofRows
private theorem box30328_23_gram414_right_eq : splitChild? row30328Orientation.signs box30328_23_gram414_run0 0 0 5 7 (-156309288355104) true = box30328_23_gram414_right := by decide +kernel

private def box30328_23_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram414_left.bind (run row30328Orientation.signs 32 0x8532852082b680738762805286b08670873082b680b686738073875382536072b052b2a082305310321063b8b3a772b5a0b5b0a5ba75867380738753a37253703270317072507150))).map Grid.toRows)
private def box30328_23_gram415_run0 : Option (Grid 12) := box30328_23_gram415_run0Rows.map Grid.ofRows
private theorem box30328_23_gram415_run0_eq : (box30328_23_gram414_left.bind (run row30328Orientation.signs 32 0x8532852082b680738762805286b08670873082b680b686738073875382536072b052b2a082305310321063b8b3a772b5a0b5b0a5ba75867380738753a37253703270317072507150)) = box30328_23_gram415_run0 := by decide +kernel

private def box30328_23_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram415_run0.bind (run row30328Orientation.signs 4 0x8532852082b68073))).map Grid.toRows)
private def box30328_23_gram415_run32 : Option (Grid 12) := box30328_23_gram415_run32Rows.map Grid.ofRows
private theorem box30328_23_gram415_run32_eq : (box30328_23_gram415_run0.bind (run row30328Orientation.signs 4 0x8532852082b68073)) = box30328_23_gram415_run32 := by decide +kernel

private theorem box30328_23_gram415_run : box30328_23_gram414_left.bind (run row30328Orientation.signs 36 0x8532852082b680738762805286b08670873082b680b686738073875382536072b052b2a082305310321063b8b3a772b5a0b5b0a5ba75867380738753a37253703270317072507150) = box30328_23_gram415_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x8532852082b680738762805286b08670873082b680b686738073875382536072b052b2a082305310321063b8b3a772b5a0b5b0a5ba75867380738753a37253703270317072507150 box30328_23_gram415_run0_eq (box30328_23_gram415_run32_eq)

def box30328_23_gram415 : Tree 12 := .close 36 0x8532852082b680738762805286b08670873082b680b686738073875382536072b052b2a082305310321063b8b3a772b5a0b5b0a5ba75867380738753a37253703270317072507150
private theorem box30328_23_gram415_checked : box30328_23_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram414_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram415_run (by decide +kernel)

private def box30328_23_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram414_right.bind (run row30328Orientation.signs 32 0x852082b680b68673807360738762873063b882b680b6b3a5867380738753825382a072a06370b3105310321063b8a2b586738073a853b3a263a2a3726072b05287b0b2a072a032703170a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370))).map Grid.toRows)
private def box30328_23_gram416_run0 : Option (Grid 12) := box30328_23_gram416_run0Rows.map Grid.ofRows
private theorem box30328_23_gram416_run0_eq : (box30328_23_gram414_right.bind (run row30328Orientation.signs 32 0x852082b680b68673807360738762873063b882b680b6b3a5867380738753825382a072a06370b3105310321063b8a2b586738073a853b3a263a2a3726072b05287b0b2a072a032703170a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370)) = box30328_23_gram416_run0 := by decide +kernel

private def box30328_23_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram416_run0.bind (run row30328Orientation.signs 16 0x852082b680b68673807360738762873063b882b680b6b3a58673807387538253))).map Grid.toRows)
private def box30328_23_gram416_run32 : Option (Grid 12) := box30328_23_gram416_run32Rows.map Grid.ofRows
private theorem box30328_23_gram416_run32_eq : (box30328_23_gram416_run0.bind (run row30328Orientation.signs 16 0x852082b680b68673807360738762873063b882b680b6b3a58673807387538253)) = box30328_23_gram416_run32 := by decide +kernel

private theorem box30328_23_gram416_run : box30328_23_gram414_right.bind (run row30328Orientation.signs 48 0x852082b680b68673807360738762873063b882b680b6b3a5867380738753825382a072a06370b3105310321063b8a2b586738073a853b3a263a2a3726072b05287b0b2a072a032703170a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370) = box30328_23_gram416_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x852082b680b68673807360738762873063b882b680b6b3a5867380738753825382a072a06370b3105310321063b8a2b586738073a853b3a263a2a3726072b05287b0b2a072a032703170a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370 box30328_23_gram416_run0_eq (box30328_23_gram416_run32_eq)

def box30328_23_gram416 : Tree 12 := .close 48 0x852082b680b68673807360738762873063b882b680b6b3a5867380738753825382a072a06370b3105310321063b8a2b586738073a853b3a263a2a3726072b05287b0b2a072a032703170a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370
private theorem box30328_23_gram416_checked : box30328_23_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram414_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram416_run (by decide +kernel)

def box30328_23_gram414 : Tree 12 := .split 9 0x31726370327082308073607287b071b072a0 5 7 (-156309288355104) box30328_23_gram415 box30328_23_gram416
private theorem box30328_23_gram414_checked : box30328_23_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram413_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram414_run box30328_23_gram414_left_eq box30328_23_gram414_right_eq box30328_23_gram415_checked box30328_23_gram416_checked

private def box30328_23_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram413_right.bind (run row30328Orientation.signs 32 0x80b6b086867580736073605287b08730652063b860b86587b3878073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b686738073805287b063b882b68253805286a0b3a032a0a37082b6a2b5a0b58073a8538253a672b052a8b087b0b2a032a08670a370a8b7a2b5a0b58073b05287b0b2a082a063708230a8b7b0a5a0738073a8538753607253707250))).map Grid.toRows)
private def box30328_23_gram417_run0 : Option (Grid 12) := box30328_23_gram417_run0Rows.map Grid.ofRows
private theorem box30328_23_gram417_run0_eq : (box30328_23_gram413_right.bind (run row30328Orientation.signs 32 0x80b6b086867580736073605287b08730652063b860b86587b3878073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b686738073805287b063b882b68253805286a0b3a032a0a37082b6a2b5a0b58073a8538253a672b052a8b087b0b2a032a08670a370a8b7a2b5a0b58073b05287b0b2a082a063708230a8b7b0a5a0738073a8538753607253707250)) = box30328_23_gram417_run0 := by decide +kernel

private def box30328_23_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram417_run0.bind (run row30328Orientation.signs 32 0x80b6b086867580736073605287b08730652063b860b86587b3878073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b686738073805287b063b882b68253805286a0b3a032a0a37082b6))).map Grid.toRows)
private def box30328_23_gram417_run32 : Option (Grid 12) := box30328_23_gram417_run32Rows.map Grid.ofRows
private theorem box30328_23_gram417_run32_eq : (box30328_23_gram417_run0.bind (run row30328Orientation.signs 32 0x80b6b086867580736073605287b08730652063b860b86587b3878073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b686738073805287b063b882b68253805286a0b3a032a0a37082b6)) = box30328_23_gram417_run32 := by decide +kernel

private def box30328_23_gram417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram417_run32.bind (run row30328Orientation.signs 13 0x80b6b086867580736073605287b08730652063b860b86587b387))).map Grid.toRows)
private def box30328_23_gram417_run64 : Option (Grid 12) := box30328_23_gram417_run64Rows.map Grid.ofRows
private theorem box30328_23_gram417_run64_eq : (box30328_23_gram417_run32.bind (run row30328Orientation.signs 13 0x80b6b086867580736073605287b08730652063b860b86587b387)) = box30328_23_gram417_run64 := by decide +kernel

private theorem box30328_23_gram417_run : box30328_23_gram413_right.bind (run row30328Orientation.signs 77 0x80b6b086867580736073605287b08730652063b860b86587b3878073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b686738073805287b063b882b68253805286a0b3a032a0a37082b6a2b5a0b58073a8538253a672b052a8b087b0b2a032a08670a370a8b7a2b5a0b58073b05287b0b2a082a063708230a8b7b0a5a0738073a8538753607253707250) = box30328_23_gram417_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x80b6b086867580736073605287b08730652063b860b86587b3878073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b686738073805287b063b882b68253805286a0b3a032a0a37082b6a2b5a0b58073a8538253a672b052a8b087b0b2a032a08670a370a8b7a2b5a0b58073b05287b0b2a082a063708230a8b7b0a5a0738073a8538753607253707250 box30328_23_gram417_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x80b6b086867580736073605287b08730652063b860b86587b3878073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b686738073805287b063b882b68253805286a0b3a032a0a37082b6 box30328_23_gram417_run32_eq (box30328_23_gram417_run64_eq))

def box30328_23_gram417 : Tree 12 := .close 77 0x80b6b086867580736073605287b08730652063b860b86587b3878073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b686738073805287b063b882b68253805286a0b3a032a0a37082b6a2b5a0b58073a8538253a672b052a8b087b0b2a032a08670a370a8b7a2b5a0b58073b05287b0b2a082a063708230a8b7b0a5a0738073a8538753607253707250
private theorem box30328_23_gram417_checked : box30328_23_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram413_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram417_run (by decide +kernel)

def box30328_23_gram413 : Tree 12 := .split 23 0xa0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a06372b05232702150 0 7 (105745263104631) box30328_23_gram414 box30328_23_gram417
private theorem box30328_23_gram413_checked : box30328_23_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram412_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram413_run box30328_23_gram413_left_eq box30328_23_gram413_right_eq box30328_23_gram414_checked box30328_23_gram417_checked

private def box30328_23_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram412_right.bind (run row30328Orientation.signs 20 0xb052b2a0a8b78073a85387b0823072b5a0b571a5b0a580736372a172b27153703270725071502150))).map Grid.toRows)
private def box30328_23_gram418_run0 : Option (Grid 12) := box30328_23_gram418_run0Rows.map Grid.ofRows
private theorem box30328_23_gram418_run0_eq : (box30328_23_gram412_right.bind (run row30328Orientation.signs 20 0xb052b2a0a8b78073a85387b0823072b5a0b571a5b0a580736372a172b27153703270725071502150)) = box30328_23_gram418_run0 := by decide +kernel

private theorem box30328_23_gram418_run : box30328_23_gram412_right.bind (run row30328Orientation.signs 20 0xb052b2a0a8b78073a85387b0823072b5a0b571a5b0a580736372a172b27153703270725071502150) = box30328_23_gram418_run0 :=
  box30328_23_gram418_run0_eq

private def box30328_23_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram418_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram418_left : Option (Grid 12) := box30328_23_gram418_leftRows.map Grid.ofRows
private theorem box30328_23_gram418_left_eq : splitChild? row30328Orientation.signs box30328_23_gram418_run0 0 0 0 7 (105745263104631) false = box30328_23_gram418_left := by decide +kernel

private def box30328_23_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram418_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram418_right : Option (Grid 12) := box30328_23_gram418_rightRows.map Grid.ofRows
private theorem box30328_23_gram418_right_eq : splitChild? row30328Orientation.signs box30328_23_gram418_run0 0 0 0 7 (105745263104631) true = box30328_23_gram418_right := by decide +kernel

private def box30328_23_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram418_left.bind (run row30328Orientation.signs 32 0x2065658360738653538260526370652063b8658782b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310b3a58073875382533172607282a05370327072507150))).map Grid.toRows)
private def box30328_23_gram419_run0 : Option (Grid 12) := box30328_23_gram419_run0Rows.map Grid.ofRows
private theorem box30328_23_gram419_run0_eq : (box30328_23_gram418_left.bind (run row30328Orientation.signs 32 0x2065658360738653538260526370652063b8658782b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310b3a58073875382533172607282a05370327072507150)) = box30328_23_gram419_run0 := by decide +kernel

private def box30328_23_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram419_run0.bind (run row30328Orientation.signs 10 0x2065658360738653538260526370652063b86587))).map Grid.toRows)
private def box30328_23_gram419_run32 : Option (Grid 12) := box30328_23_gram419_run32Rows.map Grid.ofRows
private theorem box30328_23_gram419_run32_eq : (box30328_23_gram419_run0.bind (run row30328Orientation.signs 10 0x2065658360738653538260526370652063b86587)) = box30328_23_gram419_run32 := by decide +kernel

private theorem box30328_23_gram419_run : box30328_23_gram418_left.bind (run row30328Orientation.signs 42 0x2065658360738653538260526370652063b8658782b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310b3a58073875382533172607282a05370327072507150) = box30328_23_gram419_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x2065658360738653538260526370652063b8658782b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310b3a58073875382533172607282a05370327072507150 box30328_23_gram419_run0_eq (box30328_23_gram419_run32_eq)

def box30328_23_gram419 : Tree 12 := .close 42 0x2065658360738653538260526370652063b8658782b6607386b08670873063b8b3a586738073875382538052b3105310321063b882b6867063703170b310b3a58073875382533172607282a05370327072507150
private theorem box30328_23_gram419_checked : box30328_23_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram418_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram419_run (by decide +kernel)

private def box30328_23_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram418_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram420_run0 : Option (Grid 12) := box30328_23_gram420_run0Rows.map Grid.ofRows
private theorem box30328_23_gram420_run0_eq : (box30328_23_gram418_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram420_run0 := by decide +kernel

private theorem box30328_23_gram420_run : box30328_23_gram418_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram420_run0 :=
  box30328_23_gram420_run0_eq

def box30328_23_gram420 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram420_checked : box30328_23_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram418_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram420_run (by decide +kernel)

def box30328_23_gram418 : Tree 12 := .split 20 0xb052b2a0a8b78073a85387b0823072b5a0b571a5b0a580736372a172b27153703270725071502150 0 7 (105745263104631) box30328_23_gram419 box30328_23_gram420
private theorem box30328_23_gram418_checked : box30328_23_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram412_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram418_run box30328_23_gram418_left_eq box30328_23_gram418_right_eq box30328_23_gram419_checked box30328_23_gram420_checked

def box30328_23_gram412 : Tree 12 := .split 12 0x72b571a5a1b0b2a0a0b5b052b2a0b0a7a0b5b0a5ba75b075 0 5 (174062497049348) box30328_23_gram413 box30328_23_gram418
private theorem box30328_23_gram412_checked : box30328_23_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram411_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram412_run box30328_23_gram412_left_eq box30328_23_gram412_right_eq box30328_23_gram413_checked box30328_23_gram418_checked

private def box30328_23_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram411_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75))).map Grid.toRows)
private def box30328_23_gram421_run0 : Option (Grid 12) := box30328_23_gram421_run0Rows.map Grid.ofRows
private theorem box30328_23_gram421_run0_eq : (box30328_23_gram411_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75)) = box30328_23_gram421_run0 := by decide +kernel

private theorem box30328_23_gram421_run : box30328_23_gram411_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75) = box30328_23_gram421_run0 :=
  box30328_23_gram421_run0_eq

private def box30328_23_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram421_run0 0 0 0 5 (174062497049348) false).map Grid.toRows)
private def box30328_23_gram421_left : Option (Grid 12) := box30328_23_gram421_leftRows.map Grid.ofRows
private theorem box30328_23_gram421_left_eq : splitChild? row30328Orientation.signs box30328_23_gram421_run0 0 0 0 5 (174062497049348) false = box30328_23_gram421_left := by decide +kernel

private def box30328_23_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram421_run0 0 0 0 5 (174062497049348) true).map Grid.toRows)
private def box30328_23_gram421_right : Option (Grid 12) := box30328_23_gram421_rightRows.map Grid.ofRows
private theorem box30328_23_gram421_right_eq : splitChild? row30328Orientation.signs box30328_23_gram421_run0 0 0 0 5 (174062497049348) true = box30328_23_gram421_right := by decide +kernel

private def box30328_23_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram421_left.bind (run row30328Orientation.signs 12 0xa0b5b052b2a072b5a0b5b052b2a072a0b0a5a0b5b0522150))).map Grid.toRows)
private def box30328_23_gram422_run0 : Option (Grid 12) := box30328_23_gram422_run0Rows.map Grid.ofRows
private theorem box30328_23_gram422_run0_eq : (box30328_23_gram421_left.bind (run row30328Orientation.signs 12 0xa0b5b052b2a072b5a0b5b052b2a072a0b0a5a0b5b0522150)) = box30328_23_gram422_run0 := by decide +kernel

private theorem box30328_23_gram422_run : box30328_23_gram421_left.bind (run row30328Orientation.signs 12 0xa0b5b052b2a072b5a0b5b052b2a072a0b0a5a0b5b0522150) = box30328_23_gram422_run0 :=
  box30328_23_gram422_run0_eq

private def box30328_23_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram422_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram422_left : Option (Grid 12) := box30328_23_gram422_leftRows.map Grid.ofRows
private theorem box30328_23_gram422_left_eq : splitChild? row30328Orientation.signs box30328_23_gram422_run0 0 0 0 7 (105745263104631) false = box30328_23_gram422_left := by decide +kernel

private def box30328_23_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram422_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram422_right : Option (Grid 12) := box30328_23_gram422_rightRows.map Grid.ofRows
private theorem box30328_23_gram422_right_eq : splitChild? row30328Orientation.signs box30328_23_gram422_run0 0 0 0 7 (105745263104631) true = box30328_23_gram422_right := by decide +kernel

private def box30328_23_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram422_left.bind (run row30328Orientation.signs 20 0xa172b052b2a0712072b5a0b571a5b052b2a072a0a0b5b052b2a0b0a56372b052a1b0b2a072a03270))).map Grid.toRows)
private def box30328_23_gram423_run0 : Option (Grid 12) := box30328_23_gram423_run0Rows.map Grid.ofRows
private theorem box30328_23_gram423_run0_eq : (box30328_23_gram422_left.bind (run row30328Orientation.signs 20 0xa172b052b2a0712072b5a0b571a5b052b2a072a0a0b5b052b2a0b0a56372b052a1b0b2a072a03270)) = box30328_23_gram423_run0 := by decide +kernel

private theorem box30328_23_gram423_run : box30328_23_gram422_left.bind (run row30328Orientation.signs 20 0xa172b052b2a0712072b5a0b571a5b052b2a072a0a0b5b052b2a0b0a56372b052a1b0b2a072a03270) = box30328_23_gram423_run0 :=
  box30328_23_gram423_run0_eq

private def box30328_23_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram423_run0 0 0 5 7 (-135544558088462) false).map Grid.toRows)
private def box30328_23_gram423_left : Option (Grid 12) := box30328_23_gram423_leftRows.map Grid.ofRows
private theorem box30328_23_gram423_left_eq : splitChild? row30328Orientation.signs box30328_23_gram423_run0 0 0 5 7 (-135544558088462) false = box30328_23_gram423_left := by decide +kernel

private def box30328_23_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram423_run0 0 0 5 7 (-135544558088462) true).map Grid.toRows)
private def box30328_23_gram423_right : Option (Grid 12) := box30328_23_gram423_rightRows.map Grid.ofRows
private theorem box30328_23_gram423_right_eq : splitChild? row30328Orientation.signs box30328_23_gram423_run0 0 0 5 7 (-135544558088462) true = box30328_23_gram423_right := by decide +kernel

private def box30328_23_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram423_left.bind (run row30328Orientation.signs 32 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58675b2756572a0726072b052b271b071a05171b072a03170b310a2b572b5b1a571a5b275a1753172a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b052a051a1b0b2a0b3a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram424_run0 : Option (Grid 12) := box30328_23_gram424_run0Rows.map Grid.ofRows
private theorem box30328_23_gram424_run0_eq : (box30328_23_gram423_left.bind (run row30328Orientation.signs 32 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58675b2756572a0726072b052b271b071a05171b072a03170b310a2b572b5b1a571a5b275a1753172a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b052a051a1b0b2a0b3a7a0b5b0a5ba75)) = box30328_23_gram424_run0 := by decide +kernel

private def box30328_23_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram424_run0.bind (run row30328Orientation.signs 24 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58675b2756572a0726072b052b271b071a05171b0))).map Grid.toRows)
private def box30328_23_gram424_run32 : Option (Grid 12) := box30328_23_gram424_run32Rows.map Grid.ofRows
private theorem box30328_23_gram424_run32_eq : (box30328_23_gram424_run0.bind (run row30328Orientation.signs 24 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58675b2756572a0726072b052b271b071a05171b0)) = box30328_23_gram424_run32 := by decide +kernel

private theorem box30328_23_gram424_run : box30328_23_gram423_left.bind (run row30328Orientation.signs 56 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58675b2756572a0726072b052b271b071a05171b072a03170b310a2b572b5b1a571a5b275a1753172a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b052a051a1b0b2a0b3a7a0b5b0a5ba75) = box30328_23_gram424_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58675b2756572a0726072b052b271b071a05171b072a03170b310a2b572b5b1a571a5b275a1753172a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b052a051a1b0b2a0b3a7a0b5b0a5ba75 box30328_23_gram424_run0_eq (box30328_23_gram424_run32_eq)

def box30328_23_gram424 : Tree 12 := .close 56 0x763063b8607386536072653272a0b3706370b3105310321063b8a2b58675b2756572a0726072b052b271b071a05171b072a03170b310a2b572b5b1a571a5b275a1753172a072b052b271b071a051a1b0327071207210a2b572b5a0b5b1a571a5b052a051a1b0b2a0b3a7a0b5b0a5ba75
private theorem box30328_23_gram424_checked : box30328_23_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram423_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram424_run (by decide +kernel)

private def box30328_23_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram423_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073876360728732653282a072a032a063708730531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a3726072b052b071a0513270a12071207210a0b7a2b572b571a5b2758073a1723172b05272a03270712065b7b3a7b2a787b5a2b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_23_gram425_run0 : Option (Grid 12) := box30328_23_gram425_run0Rows.map Grid.ofRows
private theorem box30328_23_gram425_run0_eq : (box30328_23_gram423_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073876360728732653282a072a032a063708730531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a3726072b052b071a0513270a12071207210a0b7a2b572b571a5b2758073a1723172b05272a03270712065b7b3a7b2a787b5a2b572b5a0b571a5ba75)) = box30328_23_gram425_run0 := by decide +kernel

private def box30328_23_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram425_run0.bind (run row30328Orientation.signs 27 0x7086807676858675876580736073876360728732653282a072a032a063708730531063b8a8b7a0b753a782b680b6a2b58675b2758765))).map Grid.toRows)
private def box30328_23_gram425_run32 : Option (Grid 12) := box30328_23_gram425_run32Rows.map Grid.ofRows
private theorem box30328_23_gram425_run32_eq : (box30328_23_gram425_run0.bind (run row30328Orientation.signs 27 0x7086807676858675876580736073876360728732653282a072a032a063708730531063b8a8b7a0b753a782b680b6a2b58675b2758765)) = box30328_23_gram425_run32 := by decide +kernel

private theorem box30328_23_gram425_run : box30328_23_gram423_right.bind (run row30328Orientation.signs 59 0x7086807676858675876580736073876360728732653282a072a032a063708730531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a3726072b052b071a0513270a12071207210a0b7a2b572b571a5b2758073a1723172b05272a03270712065b7b3a7b2a787b5a2b572b5a0b571a5ba75) = box30328_23_gram425_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x7086807676858675876580736073876360728732653282a072a032a063708730531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a3726072b052b071a0513270a12071207210a0b7a2b572b571a5b2758073a1723172b05272a03270712065b7b3a7b2a787b5a2b572b5a0b571a5ba75 box30328_23_gram425_run0_eq (box30328_23_gram425_run32_eq)

def box30328_23_gram425 : Tree 12 := .close 59 0x7086807676858675876580736073876360728732653282a072a032a063708730531063b8a8b7a0b753a782b680b6a2b58675b2758765b3a26572a3726072b052b071a0513270a12071207210a0b7a2b572b571a5b2758073a1723172b05272a03270712065b7b3a7b2a787b5a2b572b5a0b571a5ba75
private theorem box30328_23_gram425_checked : box30328_23_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram423_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram425_run (by decide +kernel)

def box30328_23_gram423 : Tree 12 := .split 20 0xa172b052b2a0712072b5a0b571a5b052b2a072a0a0b5b052b2a0b0a56372b052a1b0b2a072a03270 5 7 (-135544558088462) box30328_23_gram424 box30328_23_gram425
private theorem box30328_23_gram423_checked : box30328_23_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram422_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram423_run box30328_23_gram423_left_eq box30328_23_gram423_right_eq box30328_23_gram424_checked box30328_23_gram425_checked

private def box30328_23_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram422_right.bind (run row30328Orientation.signs 32 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a063707130b3105310321063b8a8b7a2b5a0b5b1a58675b275a17231707130b310b1a571a5b0a56572a372a17231726072b05272a032a07130a2b571a5b27563a2a672a3723172a1b072a0327071303120a2b572b5a0b5b1a571a5b052a1b0b2a072a03270a2b572b5a0b5b0a5b052b2a072a0b3a7a0b5b0a5a0736372b052b2a03270))).map Grid.toRows)
private def box30328_23_gram426_run0 : Option (Grid 12) := box30328_23_gram426_run0Rows.map Grid.ofRows
private theorem box30328_23_gram426_run0_eq : (box30328_23_gram422_right.bind (run row30328Orientation.signs 32 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a063707130b3105310321063b8a8b7a2b5a0b5b1a58675b275a17231707130b310b1a571a5b0a56572a372a17231726072b05272a032a07130a2b571a5b27563a2a672a3723172a1b072a0327071303120a2b572b5a0b5b1a571a5b052a1b0b2a072a03270a2b572b5a0b5b0a5b052b2a072a0b3a7a0b5b0a5a0736372b052b2a03270)) = box30328_23_gram426_run0 := by decide +kernel

private def box30328_23_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram426_run0.bind (run row30328Orientation.signs 32 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a063707130b3105310321063b8a8b7a2b5a0b5b1a58675b275a17231707130b310b1a571a5b0a56572a372a17231726072b05272a032a07130a2b571a5b27563a2a672))).map Grid.toRows)
private def box30328_23_gram426_run32 : Option (Grid 12) := box30328_23_gram426_run32Rows.map Grid.ofRows
private theorem box30328_23_gram426_run32_eq : (box30328_23_gram426_run0.bind (run row30328Orientation.signs 32 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a063707130b3105310321063b8a8b7a2b5a0b5b1a58675b275a17231707130b310b1a571a5b0a56572a372a17231726072b05272a032a07130a2b571a5b27563a2a672)) = box30328_23_gram426_run32 := by decide +kernel

private def box30328_23_gram426_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram426_run32.bind (run row30328Orientation.signs 32 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a06370))).map Grid.toRows)
private def box30328_23_gram426_run64 : Option (Grid 12) := box30328_23_gram426_run64Rows.map Grid.ofRows
private theorem box30328_23_gram426_run64_eq : (box30328_23_gram426_run32.bind (run row30328Orientation.signs 32 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a06370)) = box30328_23_gram426_run64 := by decide +kernel

private def box30328_23_gram426_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram426_run64.bind (run row30328Orientation.signs 10 0x706360526370652063b865878675876560736572))).map Grid.toRows)
private def box30328_23_gram426_run96 : Option (Grid 12) := box30328_23_gram426_run96Rows.map Grid.ofRows
private theorem box30328_23_gram426_run96_eq : (box30328_23_gram426_run64.bind (run row30328Orientation.signs 10 0x706360526370652063b865878675876560736572)) = box30328_23_gram426_run96 := by decide +kernel

private theorem box30328_23_gram426_run : box30328_23_gram422_right.bind (run row30328Orientation.signs 106 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a063707130b3105310321063b8a8b7a2b5a0b5b1a58675b275a17231707130b310b1a571a5b0a56572a372a17231726072b05272a032a07130a2b571a5b27563a2a672a3723172a1b072a0327071303120a2b572b5a0b5b1a571a5b052a1b0b2a072a03270a2b572b5a0b5b0a5b052b2a072a0b3a7a0b5b0a5a0736372b052b2a03270) = box30328_23_gram426_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a063707130b3105310321063b8a8b7a2b5a0b5b1a58675b275a17231707130b310b1a571a5b0a56572a372a17231726072b05272a032a07130a2b571a5b27563a2a672a3723172a1b072a0327071303120a2b572b5a0b5b1a571a5b052a1b0b2a072a03270a2b572b5a0b5b0a5b052b2a072a0b3a7a0b5b0a5a0736372b052b2a03270 box30328_23_gram426_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a063707130b3105310321063b8a8b7a2b5a0b5b1a58675b275a17231707130b310b1a571a5b0a56572a372a17231726072b05272a032a07130a2b571a5b27563a2a672 box30328_23_gram426_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a06370 box30328_23_gram426_run64_eq (box30328_23_gram426_run96_eq)))

def box30328_23_gram426 : Tree 12 := .close 106 0x706360526370652063b86587867587656073657260728732653272a08730b31063b882b6a2b58673b052805263708250b31063b882b6a0b5b1a5b0a5b275a17582a3867382738073a85387536072b05272a063707130b3105310321063b8a8b7a2b5a0b5b1a58675b275a17231707130b310b1a571a5b0a56572a372a17231726072b05272a032a07130a2b571a5b27563a2a672a3723172a1b072a0327071303120a2b572b5a0b5b1a571a5b052a1b0b2a072a03270a2b572b5a0b5b0a5b052b2a072a0b3a7a0b5b0a5a0736372b052b2a03270
private theorem box30328_23_gram426_checked : box30328_23_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram422_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram426_run (by decide +kernel)

def box30328_23_gram422 : Tree 12 := .split 12 0xa0b5b052b2a072b5a0b5b052b2a072a0b0a5a0b5b0522150 0 7 (105745263104631) box30328_23_gram423 box30328_23_gram426
private theorem box30328_23_gram422_checked : box30328_23_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram421_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram422_run box30328_23_gram422_left_eq box30328_23_gram422_right_eq box30328_23_gram423_checked box30328_23_gram426_checked

private def box30328_23_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram421_right.bind (run row30328Orientation.signs 26 0xa2b5a0b5b052b2a0a2b572b5b2a0a2b5a0b5b0a56372b052b2a03270b3a772b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_23_gram427_run0 : Option (Grid 12) := box30328_23_gram427_run0Rows.map Grid.ofRows
private theorem box30328_23_gram427_run0_eq : (box30328_23_gram421_right.bind (run row30328Orientation.signs 26 0xa2b5a0b5b052b2a0a2b572b5b2a0a2b5a0b5b0a56372b052b2a03270b3a772b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150)) = box30328_23_gram427_run0 := by decide +kernel

private theorem box30328_23_gram427_run : box30328_23_gram421_right.bind (run row30328Orientation.signs 26 0xa2b5a0b5b052b2a0a2b572b5b2a0a2b5a0b5b0a56372b052b2a03270b3a772b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150) = box30328_23_gram427_run0 :=
  box30328_23_gram427_run0_eq

private def box30328_23_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram427_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram427_left : Option (Grid 12) := box30328_23_gram427_leftRows.map Grid.ofRows
private theorem box30328_23_gram427_left_eq : splitChild? row30328Orientation.signs box30328_23_gram427_run0 0 0 0 7 (105745263104631) false = box30328_23_gram427_left := by decide +kernel

private def box30328_23_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram427_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram427_right : Option (Grid 12) := box30328_23_gram427_rightRows.map Grid.ofRows
private theorem box30328_23_gram427_right_eq : splitChild? row30328Orientation.signs box30328_23_gram427_run0 0 0 0 7 (105745263104631) true = box30328_23_gram427_right := by decide +kernel

private def box30328_23_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram427_left.bind (run row30328Orientation.signs 23 0xb31063b8b1a5a1727130b31031727130b1a571a5a172317271308675317263703270652071a56072a1b072a07120))).map Grid.toRows)
private def box30328_23_gram428_run0 : Option (Grid 12) := box30328_23_gram428_run0Rows.map Grid.ofRows
private theorem box30328_23_gram428_run0_eq : (box30328_23_gram427_left.bind (run row30328Orientation.signs 23 0xb31063b8b1a5a1727130b31031727130b1a571a5a172317271308675317263703270652071a56072a1b072a07120)) = box30328_23_gram428_run0 := by decide +kernel

private theorem box30328_23_gram428_run : box30328_23_gram427_left.bind (run row30328Orientation.signs 23 0xb31063b8b1a5a1727130b31031727130b1a571a5a172317271308675317263703270652071a56072a1b072a07120) = box30328_23_gram428_run0 :=
  box30328_23_gram428_run0_eq

private def box30328_23_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram428_run0 0 0 5 7 (-135544558088462) false).map Grid.toRows)
private def box30328_23_gram428_left : Option (Grid 12) := box30328_23_gram428_leftRows.map Grid.ofRows
private theorem box30328_23_gram428_left_eq : splitChild? row30328Orientation.signs box30328_23_gram428_run0 0 0 5 7 (-135544558088462) false = box30328_23_gram428_left := by decide +kernel

private def box30328_23_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram428_run0 0 0 5 7 (-135544558088462) true).map Grid.toRows)
private def box30328_23_gram428_right : Option (Grid 12) := box30328_23_gram428_rightRows.map Grid.ofRows
private theorem box30328_23_gram428_right_eq : splitChild? row30328Orientation.signs box30328_23_gram428_run0 0 0 5 7 (-135544558088462) true = box30328_23_gram428_right := by decide +kernel

private def box30328_23_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram428_left.bind (run row30328Orientation.signs 32 0x8563865353828532653263b882b686538253653282a063706520b3105310321063b882b6a2b5a0b5867380736072b05287b03170b31063b8a8b7b3a772b5b1a571a5b0a5ba75b275a17586738073a85387535370))).map Grid.toRows)
private def box30328_23_gram429_run0 : Option (Grid 12) := box30328_23_gram429_run0Rows.map Grid.ofRows
private theorem box30328_23_gram429_run0_eq : (box30328_23_gram428_left.bind (run row30328Orientation.signs 32 0x8563865353828532653263b882b686538253653282a063706520b3105310321063b882b6a2b5a0b5867380736072b05287b03170b31063b8a8b7b3a772b5b1a571a5b0a5ba75b275a17586738073a85387535370)) = box30328_23_gram429_run0 := by decide +kernel

private def box30328_23_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram429_run0.bind (run row30328Orientation.signs 10 0x8563865353828532653263b882b6865382536532))).map Grid.toRows)
private def box30328_23_gram429_run32 : Option (Grid 12) := box30328_23_gram429_run32Rows.map Grid.ofRows
private theorem box30328_23_gram429_run32_eq : (box30328_23_gram429_run0.bind (run row30328Orientation.signs 10 0x8563865353828532653263b882b6865382536532)) = box30328_23_gram429_run32 := by decide +kernel

private theorem box30328_23_gram429_run : box30328_23_gram428_left.bind (run row30328Orientation.signs 42 0x8563865353828532653263b882b686538253653282a063706520b3105310321063b882b6a2b5a0b5867380736072b05287b03170b31063b8a8b7b3a772b5b1a571a5b0a5ba75b275a17586738073a85387535370) = box30328_23_gram429_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x8563865353828532653263b882b686538253653282a063706520b3105310321063b882b6a2b5a0b5867380736072b05287b03170b31063b8a8b7b3a772b5b1a571a5b0a5ba75b275a17586738073a85387535370 box30328_23_gram429_run0_eq (box30328_23_gram429_run32_eq)

def box30328_23_gram429 : Tree 12 := .close 42 0x8563865353828532653263b882b686538253653282a063706520b3105310321063b882b6a2b5a0b5867380736072b05287b03170b31063b8a8b7b3a772b5b1a571a5b0a5ba75b275a17586738073a85387535370
private theorem box30328_23_gram429_checked : box30328_23_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram428_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram429_run (by decide +kernel)

private def box30328_23_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram428_right.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6a2b5b275876560737263865365326370b3105310321063b8867360736072b052b07172a03170b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a17587656572))).map Grid.toRows)
private def box30328_23_gram430_run0 : Option (Grid 12) := box30328_23_gram430_run0Rows.map Grid.ofRows
private theorem box30328_23_gram430_run0_eq : (box30328_23_gram428_right.bind (run row30328Orientation.signs 32 0x632032a8a8b7a3b782b6a2b5b275876560737263865365326370b3105310321063b8867360736072b052b07172a03170b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a17587656572)) = box30328_23_gram430_run0 := by decide +kernel

private def box30328_23_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram430_run0.bind (run row30328Orientation.signs 8 0x632032a8a8b7a3b782b6a2b5b2758765))).map Grid.toRows)
private def box30328_23_gram430_run32 : Option (Grid 12) := box30328_23_gram430_run32Rows.map Grid.ofRows
private theorem box30328_23_gram430_run32_eq : (box30328_23_gram430_run0.bind (run row30328Orientation.signs 8 0x632032a8a8b7a3b782b6a2b5b2758765)) = box30328_23_gram430_run32 := by decide +kernel

private theorem box30328_23_gram430_run : box30328_23_gram428_right.bind (run row30328Orientation.signs 40 0x632032a8a8b7a3b782b6a2b5b275876560737263865365326370b3105310321063b8867360736072b052b07172a03170b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a17587656572) = box30328_23_gram430_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x632032a8a8b7a3b782b6a2b5b275876560737263865365326370b3105310321063b8867360736072b052b07172a03170b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a17587656572 box30328_23_gram430_run0_eq (box30328_23_gram430_run32_eq)

def box30328_23_gram430 : Tree 12 := .close 40 0x632032a8a8b7a3b782b6a2b5b275876560737263865365326370b3105310321063b8867360736072b052b07172a03170b31063b865b7b3a7a2b572b5a0b5b1a571a5b0a5ba758675b275a17587656572
private theorem box30328_23_gram430_checked : box30328_23_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram428_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram430_run (by decide +kernel)

def box30328_23_gram428 : Tree 12 := .split 23 0xb31063b8b1a5a1727130b31031727130b1a571a5a172317271308675317263703270652071a56072a1b072a07120 5 7 (-135544558088462) box30328_23_gram429 box30328_23_gram430
private theorem box30328_23_gram428_checked : box30328_23_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram427_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram428_run box30328_23_gram428_left_eq box30328_23_gram428_right_eq box30328_23_gram429_checked box30328_23_gram430_checked

private def box30328_23_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram427_right.bind (run row30328Orientation.signs 32 0x65206587876560736572653232a0873063b8867380738753a372805232a06370b310531063b882b6a2b5a0b5b1a58253a372a1726072b2a082a072a032a0867031707130b3105310a8b7a2b5b1a571a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b0))).map Grid.toRows)
private def box30328_23_gram431_run0 : Option (Grid 12) := box30328_23_gram431_run0Rows.map Grid.ofRows
private theorem box30328_23_gram431_run0_eq : (box30328_23_gram427_right.bind (run row30328Orientation.signs 32 0x65206587876560736572653232a0873063b8867380738753a372805232a06370b310531063b882b6a2b5a0b5b1a58253a372a1726072b2a082a072a032a0867031707130b3105310a8b7a2b5b1a571a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b0)) = box30328_23_gram431_run0 := by decide +kernel

private def box30328_23_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram431_run0.bind (run row30328Orientation.signs 28 0x65206587876560736572653232a0873063b8867380738753a372805232a06370b310531063b882b6a2b5a0b5b1a58253a372a1726072b2a0))).map Grid.toRows)
private def box30328_23_gram431_run32 : Option (Grid 12) := box30328_23_gram431_run32Rows.map Grid.ofRows
private theorem box30328_23_gram431_run32_eq : (box30328_23_gram431_run0.bind (run row30328Orientation.signs 28 0x65206587876560736572653232a0873063b8867380738753a372805232a06370b310531063b882b6a2b5a0b5b1a58253a372a1726072b2a0)) = box30328_23_gram431_run32 := by decide +kernel

private theorem box30328_23_gram431_run : box30328_23_gram427_right.bind (run row30328Orientation.signs 60 0x65206587876560736572653232a0873063b8867380738753a372805232a06370b310531063b882b6a2b5a0b5b1a58253a372a1726072b2a082a072a032a0867031707130b3105310a8b7a2b5b1a571a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b0) = box30328_23_gram431_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x65206587876560736572653232a0873063b8867380738753a372805232a06370b310531063b882b6a2b5a0b5b1a58253a372a1726072b2a082a072a032a0867031707130b3105310a8b7a2b5b1a571a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b0 box30328_23_gram431_run0_eq (box30328_23_gram431_run32_eq)

def box30328_23_gram431 : Tree 12 := .close 60 0x65206587876560736572653232a0873063b8867380738753a372805232a06370b310531063b882b6a2b5a0b5b1a58253a372a1726072b2a082a072a032a0867031707130b3105310a8b7a2b5b1a571a58073a37231726072b05287b0a1b0b2a072a032a0a37082307130312071a5b0a5a073807387b0a1b0
private theorem box30328_23_gram431_checked : box30328_23_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram427_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram431_run (by decide +kernel)

def box30328_23_gram427 : Tree 12 := .split 26 0xa2b5a0b5b052b2a0a2b572b5b2a0a2b5a0b5b0a56372b052b2a03270b3a772b5a0b5b0a5b052b2a072a0a0b5b0a5b052b2512150 0 7 (105745263104631) box30328_23_gram428 box30328_23_gram431
private theorem box30328_23_gram427_checked : box30328_23_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram421_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram427_run box30328_23_gram427_left_eq box30328_23_gram427_right_eq box30328_23_gram428_checked box30328_23_gram431_checked

def box30328_23_gram421 : Tree 12 := .split 3 0x65a7b2a5ba75 0 5 (174062497049348) box30328_23_gram422 box30328_23_gram427
private theorem box30328_23_gram421_checked : box30328_23_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram411_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram421_run box30328_23_gram421_left_eq box30328_23_gram421_right_eq box30328_23_gram422_checked box30328_23_gram427_checked

def box30328_23_gram411 : Tree 12 := .split 1 0xa073 5 7 (-145926923221783) box30328_23_gram412 box30328_23_gram421
theorem box30328_23_gram411_checked : box30328_23_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram393_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram411_run box30328_23_gram411_left_eq box30328_23_gram411_right_eq box30328_23_gram412_checked box30328_23_gram421_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
