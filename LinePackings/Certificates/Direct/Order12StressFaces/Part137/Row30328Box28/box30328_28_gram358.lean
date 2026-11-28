module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_28_gram358_run : box30328_28_gram338_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram338_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram338_right

private def box30328_28_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram338_right 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram358_left : Option (Grid 12) := box30328_28_gram358_leftRows.map Grid.ofRows
private theorem box30328_28_gram358_left_eq : splitChild? row30328Orientation.signs box30328_28_gram338_right 0 0 5 7 (-189036698875532) false = box30328_28_gram358_left := by decide +kernel

private def box30328_28_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram338_right 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram358_right : Option (Grid 12) := box30328_28_gram358_rightRows.map Grid.ofRows
private theorem box30328_28_gram358_right_eq : splitChild? row30328Orientation.signs box30328_28_gram338_right 0 0 5 7 (-189036698875532) true = box30328_28_gram358_right := by decide +kernel

private def box30328_28_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram358_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram359_run0 : Option (Grid 12) := box30328_28_gram359_run0Rows.map Grid.ofRows
private theorem box30328_28_gram359_run0_eq : (box30328_28_gram358_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram359_run0 := by decide +kernel

private theorem box30328_28_gram359_run : box30328_28_gram358_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram359_run0 :=
  box30328_28_gram359_run0_eq

def box30328_28_gram359 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram359_checked : box30328_28_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram358_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram359_run (by decide +kernel)

private def box30328_28_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram358_right.bind (run row30328Orientation.signs 32 0x72b5a0b5b052b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram360_run0 : Option (Grid 12) := box30328_28_gram360_run0Rows.map Grid.ofRows
private theorem box30328_28_gram360_run0_eq : (box30328_28_gram358_right.bind (run row30328Orientation.signs 32 0x72b5a0b5b052b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_28_gram360_run0 := by decide +kernel

private def box30328_28_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram360_run0.bind (run row30328Orientation.signs 4 0x72b5a0b5b052b2a0))).map Grid.toRows)
private def box30328_28_gram360_run32 : Option (Grid 12) := box30328_28_gram360_run32Rows.map Grid.ofRows
private theorem box30328_28_gram360_run32_eq : (box30328_28_gram360_run0.bind (run row30328Orientation.signs 4 0x72b5a0b5b052b2a0)) = box30328_28_gram360_run32 := by decide +kernel

private theorem box30328_28_gram360_run : box30328_28_gram358_right.bind (run row30328Orientation.signs 36 0x72b5a0b5b052b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_28_gram360_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x72b5a0b5b052b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_28_gram360_run0_eq (box30328_28_gram360_run32_eq)

private def box30328_28_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram360_run32 0 0 0 5 (152780222060810) false).map Grid.toRows)
private def box30328_28_gram360_left : Option (Grid 12) := box30328_28_gram360_leftRows.map Grid.ofRows
private theorem box30328_28_gram360_left_eq : splitChild? row30328Orientation.signs box30328_28_gram360_run32 0 0 0 5 (152780222060810) false = box30328_28_gram360_left := by decide +kernel

private def box30328_28_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram360_run32 0 0 0 5 (152780222060810) true).map Grid.toRows)
private def box30328_28_gram360_right : Option (Grid 12) := box30328_28_gram360_rightRows.map Grid.ofRows
private theorem box30328_28_gram360_right_eq : splitChild? row30328Orientation.signs box30328_28_gram360_run32 0 0 0 5 (152780222060810) true = box30328_28_gram360_right := by decide +kernel

private def box30328_28_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram360_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_28_gram361_run0 : Option (Grid 12) := box30328_28_gram361_run0Rows.map Grid.ofRows
private theorem box30328_28_gram361_run0_eq : (box30328_28_gram360_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5b052a051a1b0b2a02150)) = box30328_28_gram361_run0 := by decide +kernel

private theorem box30328_28_gram361_run : box30328_28_gram360_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5b052a051a1b0b2a02150) = box30328_28_gram361_run0 :=
  box30328_28_gram361_run0_eq

private def box30328_28_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram361_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram361_left : Option (Grid 12) := box30328_28_gram361_leftRows.map Grid.ofRows
private theorem box30328_28_gram361_left_eq : splitChild? row30328Orientation.signs box30328_28_gram361_run0 0 0 0 7 (107688636678228) false = box30328_28_gram361_left := by decide +kernel

private def box30328_28_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram361_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram361_right : Option (Grid 12) := box30328_28_gram361_rightRows.map Grid.ofRows
private theorem box30328_28_gram361_right_eq : splitChild? row30328Orientation.signs box30328_28_gram361_run0 0 0 0 7 (107688636678228) true = box30328_28_gram361_right := by decide +kernel

private def box30328_28_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram361_left.bind (run row30328Orientation.signs 3 0x3120b3a0a370))).map Grid.toRows)
private def box30328_28_gram362_run0 : Option (Grid 12) := box30328_28_gram362_run0Rows.map Grid.ofRows
private theorem box30328_28_gram362_run0_eq : (box30328_28_gram361_left.bind (run row30328Orientation.signs 3 0x3120b3a0a370)) = box30328_28_gram362_run0 := by decide +kernel

private theorem box30328_28_gram362_run : box30328_28_gram361_left.bind (run row30328Orientation.signs 3 0x3120b3a0a370) = box30328_28_gram362_run0 :=
  box30328_28_gram362_run0_eq

private def box30328_28_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram362_run0 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram362_left : Option (Grid 12) := box30328_28_gram362_leftRows.map Grid.ofRows
private theorem box30328_28_gram362_left_eq : splitChild? row30328Orientation.signs box30328_28_gram362_run0 0 0 5 7 (-178982696418779) false = box30328_28_gram362_left := by decide +kernel

private def box30328_28_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram362_run0 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram362_right : Option (Grid 12) := box30328_28_gram362_rightRows.map Grid.ofRows
private theorem box30328_28_gram362_right_eq : splitChild? row30328Orientation.signs box30328_28_gram362_run0 0 0 5 7 (-178982696418779) true = box30328_28_gram362_right := by decide +kernel

private def box30328_28_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram362_left.bind (run row30328Orientation.signs 29 0x8750873080738762805282b6825386b086a032106072a8b031708230a8b731b772b5a0b571a5b0a5ba758073a8538753a6725370327072507150))).map Grid.toRows)
private def box30328_28_gram363_run0 : Option (Grid 12) := box30328_28_gram363_run0Rows.map Grid.ofRows
private theorem box30328_28_gram363_run0_eq : (box30328_28_gram362_left.bind (run row30328Orientation.signs 29 0x8750873080738762805282b6825386b086a032106072a8b031708230a8b731b772b5a0b571a5b0a5ba758073a8538753a6725370327072507150)) = box30328_28_gram363_run0 := by decide +kernel

private theorem box30328_28_gram363_run : box30328_28_gram362_left.bind (run row30328Orientation.signs 29 0x8750873080738762805282b6825386b086a032106072a8b031708230a8b731b772b5a0b571a5b0a5ba758073a8538753a6725370327072507150) = box30328_28_gram363_run0 :=
  box30328_28_gram363_run0_eq

def box30328_28_gram363 : Tree 12 := .close 29 0x8750873080738762805282b6825386b086a032106072a8b031708230a8b731b772b5a0b571a5b0a5ba758073a8538753a6725370327072507150
private theorem box30328_28_gram363_checked : box30328_28_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram362_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram363_run (by decide +kernel)

private def box30328_28_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram362_right.bind (run row30328Orientation.signs 32 0x307676856385867560735382605285326532873063b8658782768052873286b082b6807386538762653263b882b687538253637286a065a08230531032108073a8538753a6723170a8b7a3b753b73172607287b071b072a032a0b37072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram364_run0 : Option (Grid 12) := box30328_28_gram364_run0Rows.map Grid.ofRows
private theorem box30328_28_gram364_run0_eq : (box30328_28_gram362_right.bind (run row30328Orientation.signs 32 0x307676856385867560735382605285326532873063b8658782768052873286b082b6807386538762653263b882b687538253637286a065a08230531032108073a8538753a6723170a8b7a3b753b73172607287b071b072a032a0b37072b5a0b571a5b0a5ba75)) = box30328_28_gram364_run0 := by decide +kernel

private def box30328_28_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram364_run0.bind (run row30328Orientation.signs 19 0x307676856385867560735382605285326532873063b8658782768052873286b082b680738653))).map Grid.toRows)
private def box30328_28_gram364_run32 : Option (Grid 12) := box30328_28_gram364_run32Rows.map Grid.ofRows
private theorem box30328_28_gram364_run32_eq : (box30328_28_gram364_run0.bind (run row30328Orientation.signs 19 0x307676856385867560735382605285326532873063b8658782768052873286b082b680738653)) = box30328_28_gram364_run32 := by decide +kernel

private theorem box30328_28_gram364_run : box30328_28_gram362_right.bind (run row30328Orientation.signs 51 0x307676856385867560735382605285326532873063b8658782768052873286b082b6807386538762653263b882b687538253637286a065a08230531032108073a8538753a6723170a8b7a3b753b73172607287b071b072a032a0b37072b5a0b571a5b0a5ba75) = box30328_28_gram364_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x307676856385867560735382605285326532873063b8658782768052873286b082b6807386538762653263b882b687538253637286a065a08230531032108073a8538753a6723170a8b7a3b753b73172607287b071b072a032a0b37072b5a0b571a5b0a5ba75 box30328_28_gram364_run0_eq (box30328_28_gram364_run32_eq)

def box30328_28_gram364 : Tree 12 := .close 51 0x307676856385867560735382605285326532873063b8658782768052873286b082b6807386538762653263b882b687538253637286a065a08230531032108073a8538753a6723170a8b7a3b753b73172607287b071b072a032a0b37072b5a0b571a5b0a5ba75
private theorem box30328_28_gram364_checked : box30328_28_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram362_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram364_run (by decide +kernel)

def box30328_28_gram362 : Tree 12 := .split 3 0x3120b3a0a370 5 7 (-178982696418779) box30328_28_gram363 box30328_28_gram364
private theorem box30328_28_gram362_checked : box30328_28_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram361_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram362_run box30328_28_gram362_left_eq box30328_28_gram362_right_eq box30328_28_gram363_checked box30328_28_gram364_checked

private def box30328_28_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram361_right.bind (run row30328Orientation.signs 27 0x763063b86073605286b08670873063b880b6658386a06370a8536052b370a8b780738753a67265726372b3a0a3705370327072507230))).map Grid.toRows)
private def box30328_28_gram365_run0 : Option (Grid 12) := box30328_28_gram365_run0Rows.map Grid.ofRows
private theorem box30328_28_gram365_run0_eq : (box30328_28_gram361_right.bind (run row30328Orientation.signs 27 0x763063b86073605286b08670873063b880b6658386a06370a8536052b370a8b780738753a67265726372b3a0a3705370327072507230)) = box30328_28_gram365_run0 := by decide +kernel

private theorem box30328_28_gram365_run : box30328_28_gram361_right.bind (run row30328Orientation.signs 27 0x763063b86073605286b08670873063b880b6658386a06370a8536052b370a8b780738753a67265726372b3a0a3705370327072507230) = box30328_28_gram365_run0 :=
  box30328_28_gram365_run0_eq

def box30328_28_gram365 : Tree 12 := .close 27 0x763063b86073605286b08670873063b880b6658386a06370a8536052b370a8b780738753a67265726372b3a0a3705370327072507230
private theorem box30328_28_gram365_checked : box30328_28_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram361_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram365_run (by decide +kernel)

def box30328_28_gram361 : Tree 12 := .split 7 0xa0b5b0a5b052a051a1b0b2a02150 0 7 (107688636678228) box30328_28_gram362 box30328_28_gram365
private theorem box30328_28_gram361_checked : box30328_28_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram360_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram361_run box30328_28_gram361_left_eq box30328_28_gram361_right_eq box30328_28_gram362_checked box30328_28_gram365_checked

private def box30328_28_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram360_right.bind (run row30328Orientation.signs 24 0xa0b5b052b2a0b0a5a051a1b082a08230a8b7a0b5b0a58073a85387536372b052b271a051a1b053703270725071502150))).map Grid.toRows)
private def box30328_28_gram366_run0 : Option (Grid 12) := box30328_28_gram366_run0Rows.map Grid.ofRows
private theorem box30328_28_gram366_run0_eq : (box30328_28_gram360_right.bind (run row30328Orientation.signs 24 0xa0b5b052b2a0b0a5a051a1b082a08230a8b7a0b5b0a58073a85387536372b052b271a051a1b053703270725071502150)) = box30328_28_gram366_run0 := by decide +kernel

private theorem box30328_28_gram366_run : box30328_28_gram360_right.bind (run row30328Orientation.signs 24 0xa0b5b052b2a0b0a5a051a1b082a08230a8b7a0b5b0a58073a85387536372b052b271a051a1b053703270725071502150) = box30328_28_gram366_run0 :=
  box30328_28_gram366_run0_eq

private def box30328_28_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram366_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram366_left : Option (Grid 12) := box30328_28_gram366_leftRows.map Grid.ofRows
private theorem box30328_28_gram366_left_eq : splitChild? row30328Orientation.signs box30328_28_gram366_run0 0 0 0 7 (107688636678228) false = box30328_28_gram366_left := by decide +kernel

private def box30328_28_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram366_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram366_right : Option (Grid 12) := box30328_28_gram366_rightRows.map Grid.ofRows
private theorem box30328_28_gram366_right_eq : splitChild? row30328Orientation.signs box30328_28_gram366_run0 0 0 0 7 (107688636678228) true = box30328_28_gram366_right := by decide +kernel

private def box30328_28_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram366_left.bind (run row30328Orientation.signs 32 0x8520827680738672805287508250873082b68073805286708750873082b68653805286a063b882b6a8b086a063708073a85387538253a6726072b3a0a370537032707250))).map Grid.toRows)
private def box30328_28_gram367_run0 : Option (Grid 12) := box30328_28_gram367_run0Rows.map Grid.ofRows
private theorem box30328_28_gram367_run0_eq : (box30328_28_gram366_left.bind (run row30328Orientation.signs 32 0x8520827680738672805287508250873082b68073805286708750873082b68653805286a063b882b6a8b086a063708073a85387538253a6726072b3a0a370537032707250)) = box30328_28_gram367_run0 := by decide +kernel

private def box30328_28_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram367_run0.bind (run row30328Orientation.signs 2 0x85208276))).map Grid.toRows)
private def box30328_28_gram367_run32 : Option (Grid 12) := box30328_28_gram367_run32Rows.map Grid.ofRows
private theorem box30328_28_gram367_run32_eq : (box30328_28_gram367_run0.bind (run row30328Orientation.signs 2 0x85208276)) = box30328_28_gram367_run32 := by decide +kernel

private theorem box30328_28_gram367_run : box30328_28_gram366_left.bind (run row30328Orientation.signs 34 0x8520827680738672805287508250873082b68073805286708750873082b68653805286a063b882b6a8b086a063708073a85387538253a6726072b3a0a370537032707250) = box30328_28_gram367_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x8520827680738672805287508250873082b68073805286708750873082b68653805286a063b882b6a8b086a063708073a85387538253a6726072b3a0a370537032707250 box30328_28_gram367_run0_eq (box30328_28_gram367_run32_eq)

def box30328_28_gram367 : Tree 12 := .close 34 0x8520827680738672805287508250873082b68073805286708750873082b68653805286a063b882b6a8b086a063708073a85387538253a6726072b3a0a370537032707250
private theorem box30328_28_gram367_checked : box30328_28_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram366_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram367_run (by decide +kernel)

private def box30328_28_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram366_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram368_run0 : Option (Grid 12) := box30328_28_gram368_run0Rows.map Grid.ofRows
private theorem box30328_28_gram368_run0_eq : (box30328_28_gram366_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram368_run0 := by decide +kernel

private theorem box30328_28_gram368_run : box30328_28_gram366_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram368_run0 :=
  box30328_28_gram368_run0_eq

def box30328_28_gram368 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram368_checked : box30328_28_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram366_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram368_run (by decide +kernel)

def box30328_28_gram366 : Tree 12 := .split 24 0xa0b5b052b2a0b0a5a051a1b082a08230a8b7a0b5b0a58073a85387536372b052b271a051a1b053703270725071502150 0 7 (107688636678228) box30328_28_gram367 box30328_28_gram368
private theorem box30328_28_gram366_checked : box30328_28_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram360_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram366_run box30328_28_gram366_left_eq box30328_28_gram366_right_eq box30328_28_gram367_checked box30328_28_gram368_checked

def box30328_28_gram360 : Tree 12 := .split 36 0x72b5a0b5b052b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (152780222060810) box30328_28_gram361 box30328_28_gram366
private theorem box30328_28_gram360_checked : box30328_28_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram358_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram360_run box30328_28_gram360_left_eq box30328_28_gram360_right_eq box30328_28_gram361_checked box30328_28_gram366_checked

def box30328_28_gram358 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram359 box30328_28_gram360
theorem box30328_28_gram358_checked : box30328_28_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram338_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram358_run box30328_28_gram358_left_eq box30328_28_gram358_right_eq box30328_28_gram359_checked box30328_28_gram360_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
