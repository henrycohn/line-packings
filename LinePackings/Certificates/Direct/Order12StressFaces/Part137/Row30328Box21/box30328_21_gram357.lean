module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram345_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_21_gram357_run0 : Option (Grid 12) := box30328_21_gram357_run0Rows.map Grid.ofRows
private theorem box30328_21_gram357_run0_eq : (box30328_21_gram345_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_21_gram357_run0 := by decide +kernel

private theorem box30328_21_gram357_run : box30328_21_gram345_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_21_gram357_run0 :=
  box30328_21_gram357_run0_eq

private def box30328_21_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram357_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram357_left : Option (Grid 12) := box30328_21_gram357_leftRows.map Grid.ofRows
private theorem box30328_21_gram357_left_eq : splitChild? row30328Orientation.signs box30328_21_gram357_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram357_left := by decide +kernel

private def box30328_21_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram357_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram357_right : Option (Grid 12) := box30328_21_gram357_rightRows.map Grid.ofRows
private theorem box30328_21_gram357_right_eq : splitChild? row30328Orientation.signs box30328_21_gram357_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram357_right := by decide +kernel

private def box30328_21_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram357_left.bind (run row30328Orientation.signs 8 0x72b5a0b5b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_21_gram358_run0 : Option (Grid 12) := box30328_21_gram358_run0Rows.map Grid.ofRows
private theorem box30328_21_gram358_run0_eq : (box30328_21_gram357_left.bind (run row30328Orientation.signs 8 0x72b5a0b5b2a0b0a7a0b5b0a5ba75b075)) = box30328_21_gram358_run0 := by decide +kernel

private theorem box30328_21_gram358_run : box30328_21_gram357_left.bind (run row30328Orientation.signs 8 0x72b5a0b5b2a0b0a7a0b5b0a5ba75b075) = box30328_21_gram358_run0 :=
  box30328_21_gram358_run0_eq

private def box30328_21_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram358_run0 0 0 0 5 (173557726379321) false).map Grid.toRows)
private def box30328_21_gram358_left : Option (Grid 12) := box30328_21_gram358_leftRows.map Grid.ofRows
private theorem box30328_21_gram358_left_eq : splitChild? row30328Orientation.signs box30328_21_gram358_run0 0 0 0 5 (173557726379321) false = box30328_21_gram358_left := by decide +kernel

private def box30328_21_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram358_run0 0 0 0 5 (173557726379321) true).map Grid.toRows)
private def box30328_21_gram358_right : Option (Grid 12) := box30328_21_gram358_rightRows.map Grid.ofRows
private theorem box30328_21_gram358_right_eq : splitChild? row30328Orientation.signs box30328_21_gram358_run0 0 0 0 5 (173557726379321) true = box30328_21_gram358_right := by decide +kernel

private def box30328_21_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram358_left.bind (run row30328Orientation.signs 24 0xb052a051a1b0b2a0a0b5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a0327072502150))).map Grid.toRows)
private def box30328_21_gram359_run0 : Option (Grid 12) := box30328_21_gram359_run0Rows.map Grid.ofRows
private theorem box30328_21_gram359_run0_eq : (box30328_21_gram358_left.bind (run row30328Orientation.signs 24 0xb052a051a1b0b2a0a0b5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a0327072502150)) = box30328_21_gram359_run0 := by decide +kernel

private theorem box30328_21_gram359_run : box30328_21_gram358_left.bind (run row30328Orientation.signs 24 0xb052a051a1b0b2a0a0b5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a0327072502150) = box30328_21_gram359_run0 :=
  box30328_21_gram359_run0_eq

private def box30328_21_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram359_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram359_left : Option (Grid 12) := box30328_21_gram359_leftRows.map Grid.ofRows
private theorem box30328_21_gram359_left_eq : splitChild? row30328Orientation.signs box30328_21_gram359_run0 0 0 0 7 (104969822908416) false = box30328_21_gram359_left := by decide +kernel

private def box30328_21_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram359_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram359_right : Option (Grid 12) := box30328_21_gram359_rightRows.map Grid.ofRows
private theorem box30328_21_gram359_right_eq : splitChild? row30328Orientation.signs box30328_21_gram359_run0 0 0 0 7 (104969822908416) true = box30328_21_gram359_right := by decide +kernel

private def box30328_21_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram359_left.bind (run row30328Orientation.signs 32 0x30767685638553826052853265325380873063b8658782b680738672876280528732873082b68673825380528250823063b882b6b3a5867380738753b31053103210637031703172607271b072a032707210))).map Grid.toRows)
private def box30328_21_gram360_run0 : Option (Grid 12) := box30328_21_gram360_run0Rows.map Grid.ofRows
private theorem box30328_21_gram360_run0_eq : (box30328_21_gram359_left.bind (run row30328Orientation.signs 32 0x30767685638553826052853265325380873063b8658782b680738672876280528732873082b68673825380528250823063b882b6b3a5867380738753b31053103210637031703172607271b072a032707210)) = box30328_21_gram360_run0 := by decide +kernel

private def box30328_21_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram360_run0.bind (run row30328Orientation.signs 9 0x307676856385538260528532653253808730))).map Grid.toRows)
private def box30328_21_gram360_run32 : Option (Grid 12) := box30328_21_gram360_run32Rows.map Grid.ofRows
private theorem box30328_21_gram360_run32_eq : (box30328_21_gram360_run0.bind (run row30328Orientation.signs 9 0x307676856385538260528532653253808730)) = box30328_21_gram360_run32 := by decide +kernel

private theorem box30328_21_gram360_run : box30328_21_gram359_left.bind (run row30328Orientation.signs 41 0x30767685638553826052853265325380873063b8658782b680738672876280528732873082b68673825380528250823063b882b6b3a5867380738753b31053103210637031703172607271b072a032707210) = box30328_21_gram360_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x30767685638553826052853265325380873063b8658782b680738672876280528732873082b68673825380528250823063b882b6b3a5867380738753b31053103210637031703172607271b072a032707210 box30328_21_gram360_run0_eq (box30328_21_gram360_run32_eq)

def box30328_21_gram360 : Tree 12 := .close 41 0x30767685638553826052853265325380873063b8658782b680738672876280528732873082b68673825380528250823063b882b6b3a5867380738753b31053103210637031703172607271b072a032707210
private theorem box30328_21_gram360_checked : box30328_21_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram359_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram360_run (by decide +kernel)

private def box30328_21_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram359_right.bind (run row30328Orientation.signs 26 0x63706072b052b3a0b2a072a08670a370825087b082a0a8b7a2b5a0b58073a8536072b05287b0b2a072a08230b0a5a07380735370))).map Grid.toRows)
private def box30328_21_gram361_run0 : Option (Grid 12) := box30328_21_gram361_run0Rows.map Grid.ofRows
private theorem box30328_21_gram361_run0_eq : (box30328_21_gram359_right.bind (run row30328Orientation.signs 26 0x63706072b052b3a0b2a072a08670a370825087b082a0a8b7a2b5a0b58073a8536072b05287b0b2a072a08230b0a5a07380735370)) = box30328_21_gram361_run0 := by decide +kernel

private theorem box30328_21_gram361_run : box30328_21_gram359_right.bind (run row30328Orientation.signs 26 0x63706072b052b3a0b2a072a08670a370825087b082a0a8b7a2b5a0b58073a8536072b05287b0b2a072a08230b0a5a07380735370) = box30328_21_gram361_run0 :=
  box30328_21_gram361_run0_eq

private def box30328_21_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram361_run0 0 0 5 7 (-155316511112804) false).map Grid.toRows)
private def box30328_21_gram361_left : Option (Grid 12) := box30328_21_gram361_leftRows.map Grid.ofRows
private theorem box30328_21_gram361_left_eq : splitChild? row30328Orientation.signs box30328_21_gram361_run0 0 0 5 7 (-155316511112804) false = box30328_21_gram361_left := by decide +kernel

private def box30328_21_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram361_run0 0 0 5 7 (-155316511112804) true).map Grid.toRows)
private def box30328_21_gram361_right : Option (Grid 12) := box30328_21_gram361_rightRows.map Grid.ofRows
private theorem box30328_21_gram361_right_eq : splitChild? row30328Orientation.signs box30328_21_gram361_run0 0 0 5 7 (-155316511112804) true = box30328_21_gram361_right := by decide +kernel

private def box30328_21_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram361_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram362_run0 : Option (Grid 12) := box30328_21_gram362_run0Rows.map Grid.ofRows
private theorem box30328_21_gram362_run0_eq : (box30328_21_gram361_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram362_run0 := by decide +kernel

private theorem box30328_21_gram362_run : box30328_21_gram361_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram362_run0 :=
  box30328_21_gram362_run0_eq

def box30328_21_gram362 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram362_checked : box30328_21_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram361_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram362_run (by decide +kernel)

private def box30328_21_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram361_right.bind (run row30328Orientation.signs 32 0x652065878765607360528732653232a08730531063b8a3b782b6a2b5a0b586736572b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a586738073825331726072b05287b0b3a0b2a072a032a0a37063b8b3a7a2b572b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_21_gram363_run0 : Option (Grid 12) := box30328_21_gram363_run0Rows.map Grid.ofRows
private theorem box30328_21_gram363_run0_eq : (box30328_21_gram361_right.bind (run row30328Orientation.signs 32 0x652065878765607360528732653232a08730531063b8a3b782b6a2b5a0b586736572b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a586738073825331726072b05287b0b3a0b2a072a032a0a37063b8b3a7a2b572b5a0b571a5b0a5ba75807387535370)) = box30328_21_gram363_run0 := by decide +kernel

private def box30328_21_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram363_run0.bind (run row30328Orientation.signs 21 0x652065878765607360528732653232a08730531063b8a3b782b6a2b5a0b586736572b052805287b0b2a0))).map Grid.toRows)
private def box30328_21_gram363_run32 : Option (Grid 12) := box30328_21_gram363_run32Rows.map Grid.ofRows
private theorem box30328_21_gram363_run32_eq : (box30328_21_gram363_run0.bind (run row30328Orientation.signs 21 0x652065878765607360528732653232a08730531063b8a3b782b6a2b5a0b586736572b052805287b0b2a0)) = box30328_21_gram363_run32 := by decide +kernel

private theorem box30328_21_gram363_run : box30328_21_gram361_right.bind (run row30328Orientation.signs 53 0x652065878765607360528732653232a08730531063b8a3b782b6a2b5a0b586736572b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a586738073825331726072b05287b0b3a0b2a072a032a0a37063b8b3a7a2b572b5a0b571a5b0a5ba75807387535370) = box30328_21_gram363_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x652065878765607360528732653232a08730531063b8a3b782b6a2b5a0b586736572b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a586738073825331726072b05287b0b3a0b2a072a032a0a37063b8b3a7a2b572b5a0b571a5b0a5ba75807387535370 box30328_21_gram363_run0_eq (box30328_21_gram363_run32_eq)

def box30328_21_gram363 : Tree 12 := .close 53 0x652065878765607360528732653232a08730531063b8a3b782b6a2b5a0b586736572b052805287b0b2a0b37063703170b31063b882b6a2b5a0b5b1a586738073825331726072b05287b0b3a0b2a072a032a0a37063b8b3a7a2b572b5a0b571a5b0a5ba75807387535370
private theorem box30328_21_gram363_checked : box30328_21_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram361_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram363_run (by decide +kernel)

def box30328_21_gram361 : Tree 12 := .split 26 0x63706072b052b3a0b2a072a08670a370825087b082a0a8b7a2b5a0b58073a8536072b05287b0b2a072a08230b0a5a07380735370 5 7 (-155316511112804) box30328_21_gram362 box30328_21_gram363
private theorem box30328_21_gram361_checked : box30328_21_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram359_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram361_run box30328_21_gram361_left_eq box30328_21_gram361_right_eq box30328_21_gram362_checked box30328_21_gram363_checked

def box30328_21_gram359 : Tree 12 := .split 24 0xb052a051a1b0b2a0a0b5b052a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a0327072502150 0 7 (104969822908416) box30328_21_gram360 box30328_21_gram361
private theorem box30328_21_gram359_checked : box30328_21_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram358_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram359_run box30328_21_gram359_left_eq box30328_21_gram359_right_eq box30328_21_gram360_checked box30328_21_gram361_checked

private def box30328_21_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram358_right.bind (run row30328Orientation.signs 17 0xb052b2a072b5a0b571a5b052a1b0b2a08230a0b5b0a580736372b052327072502150))).map Grid.toRows)
private def box30328_21_gram364_run0 : Option (Grid 12) := box30328_21_gram364_run0Rows.map Grid.ofRows
private theorem box30328_21_gram364_run0_eq : (box30328_21_gram358_right.bind (run row30328Orientation.signs 17 0xb052b2a072b5a0b571a5b052a1b0b2a08230a0b5b0a580736372b052327072502150)) = box30328_21_gram364_run0 := by decide +kernel

private theorem box30328_21_gram364_run : box30328_21_gram358_right.bind (run row30328Orientation.signs 17 0xb052b2a072b5a0b571a5b052a1b0b2a08230a0b5b0a580736372b052327072502150) = box30328_21_gram364_run0 :=
  box30328_21_gram364_run0_eq

private def box30328_21_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram364_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram364_left : Option (Grid 12) := box30328_21_gram364_leftRows.map Grid.ofRows
private theorem box30328_21_gram364_left_eq : splitChild? row30328Orientation.signs box30328_21_gram364_run0 0 0 0 7 (104969822908416) false = box30328_21_gram364_left := by decide +kernel

private def box30328_21_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram364_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram364_right : Option (Grid 12) := box30328_21_gram364_rightRows.map Grid.ofRows
private theorem box30328_21_gram364_right_eq : splitChild? row30328Orientation.signs box30328_21_gram364_run0 0 0 0 7 (104969822908416) true = box30328_21_gram364_right := by decide +kernel

private def box30328_21_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram364_left.bind (run row30328Orientation.signs 32 0x6520658760736052873063b86587b3878073805287b08670873082b68073805287b08670873082b686738073805287b0873063b882b68673805263b882b6825382a086706370b310a8b78073a8538753317260725370327072507150))).map Grid.toRows)
private def box30328_21_gram365_run0 : Option (Grid 12) := box30328_21_gram365_run0Rows.map Grid.ofRows
private theorem box30328_21_gram365_run0_eq : (box30328_21_gram364_left.bind (run row30328Orientation.signs 32 0x6520658760736052873063b86587b3878073805287b08670873082b68073805287b08670873082b686738073805287b0873063b882b68673805263b882b6825382a086706370b310a8b78073a8538753317260725370327072507150)) = box30328_21_gram365_run0 := by decide +kernel

private def box30328_21_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram365_run0.bind (run row30328Orientation.signs 14 0x6520658760736052873063b86587b3878073805287b08670873082b6))).map Grid.toRows)
private def box30328_21_gram365_run32 : Option (Grid 12) := box30328_21_gram365_run32Rows.map Grid.ofRows
private theorem box30328_21_gram365_run32_eq : (box30328_21_gram365_run0.bind (run row30328Orientation.signs 14 0x6520658760736052873063b86587b3878073805287b08670873082b6)) = box30328_21_gram365_run32 := by decide +kernel

private theorem box30328_21_gram365_run : box30328_21_gram364_left.bind (run row30328Orientation.signs 46 0x6520658760736052873063b86587b3878073805287b08670873082b68073805287b08670873082b686738073805287b0873063b882b68673805263b882b6825382a086706370b310a8b78073a8538753317260725370327072507150) = box30328_21_gram365_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x6520658760736052873063b86587b3878073805287b08670873082b68073805287b08670873082b686738073805287b0873063b882b68673805263b882b6825382a086706370b310a8b78073a8538753317260725370327072507150 box30328_21_gram365_run0_eq (box30328_21_gram365_run32_eq)

def box30328_21_gram365 : Tree 12 := .close 46 0x6520658760736052873063b86587b3878073805287b08670873082b68073805287b08670873082b686738073805287b0873063b882b68673805263b882b6825382a086706370b310a8b78073a8538753317260725370327072507150
private theorem box30328_21_gram365_checked : box30328_21_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram364_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram365_run (by decide +kernel)

private def box30328_21_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram364_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram366_run0 : Option (Grid 12) := box30328_21_gram366_run0Rows.map Grid.ofRows
private theorem box30328_21_gram366_run0_eq : (box30328_21_gram364_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram366_run0 := by decide +kernel

private theorem box30328_21_gram366_run : box30328_21_gram364_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram366_run0 :=
  box30328_21_gram366_run0_eq

def box30328_21_gram366 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram366_checked : box30328_21_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram364_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram366_run (by decide +kernel)

def box30328_21_gram364 : Tree 12 := .split 17 0xb052b2a072b5a0b571a5b052a1b0b2a08230a0b5b0a580736372b052327072502150 0 7 (104969822908416) box30328_21_gram365 box30328_21_gram366
private theorem box30328_21_gram364_checked : box30328_21_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram358_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram364_run box30328_21_gram364_left_eq box30328_21_gram364_right_eq box30328_21_gram365_checked box30328_21_gram366_checked

def box30328_21_gram358 : Tree 12 := .split 8 0x72b5a0b5b2a0b0a7a0b5b0a5ba75b075 0 5 (173557726379321) box30328_21_gram359 box30328_21_gram364
private theorem box30328_21_gram358_checked : box30328_21_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram357_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram358_run box30328_21_gram358_left_eq box30328_21_gram358_right_eq box30328_21_gram359_checked box30328_21_gram364_checked

private def box30328_21_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram357_right.bind (run row30328Orientation.signs 4 0x65a7b3a7b2a5ba75))).map Grid.toRows)
private def box30328_21_gram367_run0 : Option (Grid 12) := box30328_21_gram367_run0Rows.map Grid.ofRows
private theorem box30328_21_gram367_run0_eq : (box30328_21_gram357_right.bind (run row30328Orientation.signs 4 0x65a7b3a7b2a5ba75)) = box30328_21_gram367_run0 := by decide +kernel

private theorem box30328_21_gram367_run : box30328_21_gram357_right.bind (run row30328Orientation.signs 4 0x65a7b3a7b2a5ba75) = box30328_21_gram367_run0 :=
  box30328_21_gram367_run0_eq

private def box30328_21_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram367_run0 0 0 0 5 (173557726379321) false).map Grid.toRows)
private def box30328_21_gram367_left : Option (Grid 12) := box30328_21_gram367_leftRows.map Grid.ofRows
private theorem box30328_21_gram367_left_eq : splitChild? row30328Orientation.signs box30328_21_gram367_run0 0 0 0 5 (173557726379321) false = box30328_21_gram367_left := by decide +kernel

private def box30328_21_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram367_run0 0 0 0 5 (173557726379321) true).map Grid.toRows)
private def box30328_21_gram367_right : Option (Grid 12) := box30328_21_gram367_rightRows.map Grid.ofRows
private theorem box30328_21_gram367_right_eq : splitChild? row30328Orientation.signs box30328_21_gram367_run0 0 0 0 5 (173557726379321) true = box30328_21_gram367_right := by decide +kernel

private def box30328_21_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram367_left.bind (run row30328Orientation.signs 28 0x72b5a0b571a5b052a1b0b2a0a0b5b0a5b052b2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b052b2a0b0a5b052b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_21_gram368_run0 : Option (Grid 12) := box30328_21_gram368_run0Rows.map Grid.ofRows
private theorem box30328_21_gram368_run0_eq : (box30328_21_gram367_left.bind (run row30328Orientation.signs 28 0x72b5a0b571a5b052a1b0b2a0a0b5b0a5b052b2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b052b2a0b0a5b052b210a0b5b0a5b0522150)) = box30328_21_gram368_run0 := by decide +kernel

private theorem box30328_21_gram368_run : box30328_21_gram367_left.bind (run row30328Orientation.signs 28 0x72b5a0b571a5b052a1b0b2a0a0b5b0a5b052b2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b052b2a0b0a5b052b210a0b5b0a5b0522150) = box30328_21_gram368_run0 :=
  box30328_21_gram368_run0_eq

private def box30328_21_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram368_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram368_left : Option (Grid 12) := box30328_21_gram368_leftRows.map Grid.ofRows
private theorem box30328_21_gram368_left_eq : splitChild? row30328Orientation.signs box30328_21_gram368_run0 0 0 0 7 (104969822908416) false = box30328_21_gram368_left := by decide +kernel

private def box30328_21_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram368_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram368_right : Option (Grid 12) := box30328_21_gram368_rightRows.map Grid.ofRows
private theorem box30328_21_gram368_right_eq : splitChild? row30328Orientation.signs box30328_21_gram368_run0 0 0 0 7 (104969822908416) true = box30328_21_gram368_right := by decide +kernel

private def box30328_21_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram368_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765657231726072b052b271b07171b03270b310721072b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b2a072a032707120))).map Grid.toRows)
private def box30328_21_gram369_run0 : Option (Grid 12) := box30328_21_gram369_run0Rows.map Grid.ofRows
private theorem box30328_21_gram369_run0_eq : (box30328_21_gram368_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765657231726072b052b271b07171b03270b310721072b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b2a072a032707120)) = box30328_21_gram369_run0 := by decide +kernel

private def box30328_21_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram369_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765657231726072b052b271b07171b03270b310721072b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0))).map Grid.toRows)
private def box30328_21_gram369_run32 : Option (Grid 12) := box30328_21_gram369_run32Rows.map Grid.ofRows
private theorem box30328_21_gram369_run32_eq : (box30328_21_gram369_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765657231726072b052b271b07171b03270b310721072b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0)) = box30328_21_gram369_run32 := by decide +kernel

private def box30328_21_gram369_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram369_run32.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765))).map Grid.toRows)
private def box30328_21_gram369_run64 : Option (Grid 12) := box30328_21_gram369_run64Rows.map Grid.ofRows
private theorem box30328_21_gram369_run64_eq : (box30328_21_gram369_run32.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765)) = box30328_21_gram369_run64 := by decide +kernel

private def box30328_21_gram369_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram369_run64.bind (run row30328Orientation.signs 7 0x76535382653263b882b686538253))).map Grid.toRows)
private def box30328_21_gram369_run96 : Option (Grid 12) := box30328_21_gram369_run96Rows.map Grid.ofRows
private theorem box30328_21_gram369_run96_eq : (box30328_21_gram369_run64.bind (run row30328Orientation.signs 7 0x76535382653263b882b686538253)) = box30328_21_gram369_run96 := by decide +kernel

private theorem box30328_21_gram369_run : box30328_21_gram368_left.bind (run row30328Orientation.signs 103 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765657231726072b052b271b07171b03270b310721072b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b2a072a032707120) = box30328_21_gram369_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765657231726072b052b271b07171b03270b310721072b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b2a072a032707120 box30328_21_gram369_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765657231726072b052b271b07171b03270b310721072b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0 box30328_21_gram369_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765 box30328_21_gram369_run64_eq (box30328_21_gram369_run96_eq)))

def box30328_21_gram369 : Tree 12 := .close 103 0x76535382653263b882b686538253653282a063708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a0726072b052637031707120b3105310721063b872b5b1a571a58675b275a1758765657231726072b052b271b07171b03270b310721072b5b1a571a5a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b052b27172a0712072b5a0b571a5a172b0527120b2a772b571a56372a172b2a072a032707120
private theorem box30328_21_gram369_checked : box30328_21_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram368_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram369_run (by decide +kernel)

private def box30328_21_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram368_right.bind (run row30328Orientation.signs 32 0x80738052853282b6876586538253653263b882a386738273a8538753a3726370b3105310321063b8a8b7b1a586756572a1726072b05272a031707130b310a2b5b1a571a5b0a5b275a172317272a032707130a2b572b5a0b571a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b052a1b0b2a03270b052b2a072a0a0b5b0a5a073637232707230))).map Grid.toRows)
private def box30328_21_gram370_run0 : Option (Grid 12) := box30328_21_gram370_run0Rows.map Grid.ofRows
private theorem box30328_21_gram370_run0_eq : (box30328_21_gram368_right.bind (run row30328Orientation.signs 32 0x80738052853282b6876586538253653263b882a386738273a8538753a3726370b3105310321063b8a8b7b1a586756572a1726072b05272a031707130b310a2b5b1a571a5b0a5b275a172317272a032707130a2b572b5a0b571a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b052a1b0b2a03270b052b2a072a0a0b5b0a5a073637232707230)) = box30328_21_gram370_run0 := by decide +kernel

private def box30328_21_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram370_run0.bind (run row30328Orientation.signs 32 0x80738052853282b6876586538253653263b882a386738273a8538753a3726370b3105310321063b8a8b7b1a586756572a1726072b05272a031707130b310a2b5b1a571a5b0a5b275a1723172))).map Grid.toRows)
private def box30328_21_gram370_run32 : Option (Grid 12) := box30328_21_gram370_run32Rows.map Grid.ofRows
private theorem box30328_21_gram370_run32_eq : (box30328_21_gram370_run0.bind (run row30328Orientation.signs 32 0x80738052853282b6876586538253653263b882a386738273a8538753a3726370b3105310321063b8a8b7b1a586756572a1726072b05272a031707130b310a2b5b1a571a5b0a5b275a1723172)) = box30328_21_gram370_run32 := by decide +kernel

private def box30328_21_gram370_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram370_run32.bind (run row30328Orientation.signs 6 0x80738052853282b687658653))).map Grid.toRows)
private def box30328_21_gram370_run64 : Option (Grid 12) := box30328_21_gram370_run64Rows.map Grid.ofRows
private theorem box30328_21_gram370_run64_eq : (box30328_21_gram370_run32.bind (run row30328Orientation.signs 6 0x80738052853282b687658653)) = box30328_21_gram370_run64 := by decide +kernel

private theorem box30328_21_gram370_run : box30328_21_gram368_right.bind (run row30328Orientation.signs 70 0x80738052853282b6876586538253653263b882a386738273a8538753a3726370b3105310321063b8a8b7b1a586756572a1726072b05272a031707130b310a2b5b1a571a5b0a5b275a172317272a032707130a2b572b5a0b571a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b052a1b0b2a03270b052b2a072a0a0b5b0a5a073637232707230) = box30328_21_gram370_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x80738052853282b6876586538253653263b882a386738273a8538753a3726370b3105310321063b8a8b7b1a586756572a1726072b05272a031707130b310a2b5b1a571a5b0a5b275a172317272a032707130a2b572b5a0b571a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b052a1b0b2a03270b052b2a072a0a0b5b0a5a073637232707230 box30328_21_gram370_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x80738052853282b6876586538253653263b882a386738273a8538753a3726370b3105310321063b8a8b7b1a586756572a1726072b05272a031707130b310a2b5b1a571a5b0a5b275a1723172 box30328_21_gram370_run32_eq (box30328_21_gram370_run64_eq))

def box30328_21_gram370 : Tree 12 := .close 70 0x80738052853282b6876586538253653263b882a386738273a8538753a3726370b3105310321063b8a8b7b1a586756572a1726072b05272a031707130b310a2b5b1a571a5b0a5b275a172317272a032707130a2b572b5a0b571a53172b052a1b0b2a072a0327071303120a2b572b5a0b571a5b052a1b0b2a03270b052b2a072a0a0b5b0a5a073637232707230
private theorem box30328_21_gram370_checked : box30328_21_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram368_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram370_run (by decide +kernel)

def box30328_21_gram368 : Tree 12 := .split 28 0x72b5a0b571a5b052a1b0b2a0a0b5b0a5b052b2a072a0a0b5b0a5b052b2a0a0b5b052b2a0a0b5b052b2a0b0a5b052b210a0b5b0a5b0522150 0 7 (104969822908416) box30328_21_gram369 box30328_21_gram370
private theorem box30328_21_gram368_checked : box30328_21_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram367_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram368_run box30328_21_gram368_left_eq box30328_21_gram368_right_eq box30328_21_gram369_checked box30328_21_gram370_checked

private def box30328_21_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram367_right.bind (run row30328Orientation.signs 32 0xa2b572b5a0b5b1a571a5b0a5b052a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b052b2a080736372b05287b0b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_21_gram371_run0 : Option (Grid 12) := box30328_21_gram371_run0Rows.map Grid.ofRows
private theorem box30328_21_gram371_run0_eq : (box30328_21_gram367_right.bind (run row30328Orientation.signs 32 0xa2b572b5a0b5b1a571a5b0a5b052a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b052b2a080736372b05287b0b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5b052b2512150)) = box30328_21_gram371_run0 := by decide +kernel

private def box30328_21_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram371_run0.bind (run row30328Orientation.signs 2 0xa2b572b5))).map Grid.toRows)
private def box30328_21_gram371_run32 : Option (Grid 12) := box30328_21_gram371_run32Rows.map Grid.ofRows
private theorem box30328_21_gram371_run32_eq : (box30328_21_gram371_run0.bind (run row30328Orientation.signs 2 0xa2b572b5)) = box30328_21_gram371_run32 := by decide +kernel

private theorem box30328_21_gram371_run : box30328_21_gram367_right.bind (run row30328Orientation.signs 34 0xa2b572b5a0b5b1a571a5b0a5b052a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b052b2a080736372b05287b0b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5b052b2512150) = box30328_21_gram371_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xa2b572b5a0b5b1a571a5b0a5b052a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b052b2a080736372b05287b0b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5b052b2512150 box30328_21_gram371_run0_eq (box30328_21_gram371_run32_eq)

private def box30328_21_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram371_run32 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram371_left : Option (Grid 12) := box30328_21_gram371_leftRows.map Grid.ofRows
private theorem box30328_21_gram371_left_eq : splitChild? row30328Orientation.signs box30328_21_gram371_run32 0 0 0 7 (104969822908416) false = box30328_21_gram371_left := by decide +kernel

private def box30328_21_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram371_run32 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram371_right : Option (Grid 12) := box30328_21_gram371_rightRows.map Grid.ofRows
private theorem box30328_21_gram371_right_eq : splitChild? row30328Orientation.signs box30328_21_gram371_run32 0 0 0 7 (104969822908416) true = box30328_21_gram371_right := by decide +kernel

private def box30328_21_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram371_left.bind (run row30328Orientation.signs 32 0x80738052853282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a175317071306520b310b1a571a563a2a672a372a17231726072b052b27172a032707130a2b5b1a571a5a1723172b2a072a0327071207210))).map Grid.toRows)
private def box30328_21_gram372_run0 : Option (Grid 12) := box30328_21_gram372_run0Rows.map Grid.ofRows
private theorem box30328_21_gram372_run0_eq : (box30328_21_gram371_left.bind (run row30328Orientation.signs 32 0x80738052853282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a175317071306520b310b1a571a563a2a672a372a17231726072b052b27172a032707130a2b5b1a571a5a1723172b2a072a0327071207210)) = box30328_21_gram372_run0 := by decide +kernel

private def box30328_21_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram372_run0.bind (run row30328Orientation.signs 15 0x80738052853282b6876586538253653263b88673827387536370b3105310))).map Grid.toRows)
private def box30328_21_gram372_run32 : Option (Grid 12) := box30328_21_gram372_run32Rows.map Grid.ofRows
private theorem box30328_21_gram372_run32_eq : (box30328_21_gram372_run0.bind (run row30328Orientation.signs 15 0x80738052853282b6876586538253653263b88673827387536370b3105310)) = box30328_21_gram372_run32 := by decide +kernel

private theorem box30328_21_gram372_run : box30328_21_gram371_left.bind (run row30328Orientation.signs 47 0x80738052853282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a175317071306520b310b1a571a563a2a672a372a17231726072b052b27172a032707130a2b5b1a571a5a1723172b2a072a0327071207210) = box30328_21_gram372_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x80738052853282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a175317071306520b310b1a571a563a2a672a372a17231726072b052b27172a032707130a2b5b1a571a5a1723172b2a072a0327071207210 box30328_21_gram372_run0_eq (box30328_21_gram372_run32_eq)

def box30328_21_gram372 : Tree 12 := .close 47 0x80738052853282b6876586538253653263b88673827387536370b3105310321063b8b1a58675a175317071306520b310b1a571a563a2a672a372a17231726072b052b27172a032707130a2b5b1a571a5a1723172b2a072a0327071207210
private theorem box30328_21_gram372_checked : box30328_21_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram371_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram372_run (by decide +kernel)

private def box30328_21_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram371_right.bind (run row30328Orientation.signs 32 0x6583865353828532653232a0637063b882b6a2b5607386538253a37260726532b2a072a032a06370b310531063b8a2b5a0b5b1a56572a372a1726072b052b2a082a072a032a0867031707130b310a8b7a2b5a0b5b1a571a5b0a5807363a2a672a37231726072b05287b0a1b0b2a072a032a0a37071303120a2b5a0b5b1a571a5b0a5a0738073b05287b0a1b0b2a032708230))).map Grid.toRows)
private def box30328_21_gram373_run0 : Option (Grid 12) := box30328_21_gram373_run0Rows.map Grid.ofRows
private theorem box30328_21_gram373_run0_eq : (box30328_21_gram371_right.bind (run row30328Orientation.signs 32 0x6583865353828532653232a0637063b882b6a2b5607386538253a37260726532b2a072a032a06370b310531063b8a2b5a0b5b1a56572a372a1726072b052b2a082a072a032a0867031707130b310a8b7a2b5a0b5b1a571a5b0a5807363a2a672a37231726072b05287b0a1b0b2a072a032a0a37071303120a2b5a0b5b1a571a5b0a5a0738073b05287b0a1b0b2a032708230)) = box30328_21_gram373_run0 := by decide +kernel

private def box30328_21_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram373_run0.bind (run row30328Orientation.signs 32 0x6583865353828532653232a0637063b882b6a2b5607386538253a37260726532b2a072a032a06370b310531063b8a2b5a0b5b1a56572a372a1726072b052b2a082a072a032a0867031707130b310a8b7a2b5))).map Grid.toRows)
private def box30328_21_gram373_run32 : Option (Grid 12) := box30328_21_gram373_run32Rows.map Grid.ofRows
private theorem box30328_21_gram373_run32_eq : (box30328_21_gram373_run0.bind (run row30328Orientation.signs 32 0x6583865353828532653232a0637063b882b6a2b5607386538253a37260726532b2a072a032a06370b310531063b8a2b5a0b5b1a56572a372a1726072b052b2a082a072a032a0867031707130b310a8b7a2b5)) = box30328_21_gram373_run32 := by decide +kernel

private def box30328_21_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram373_run32.bind (run row30328Orientation.signs 9 0x6583865353828532653232a0637063b882b6))).map Grid.toRows)
private def box30328_21_gram373_run64 : Option (Grid 12) := box30328_21_gram373_run64Rows.map Grid.ofRows
private theorem box30328_21_gram373_run64_eq : (box30328_21_gram373_run32.bind (run row30328Orientation.signs 9 0x6583865353828532653232a0637063b882b6)) = box30328_21_gram373_run64 := by decide +kernel

private theorem box30328_21_gram373_run : box30328_21_gram371_right.bind (run row30328Orientation.signs 73 0x6583865353828532653232a0637063b882b6a2b5607386538253a37260726532b2a072a032a06370b310531063b8a2b5a0b5b1a56572a372a1726072b052b2a082a072a032a0867031707130b310a8b7a2b5a0b5b1a571a5b0a5807363a2a672a37231726072b05287b0a1b0b2a072a032a0a37071303120a2b5a0b5b1a571a5b0a5a0738073b05287b0a1b0b2a032708230) = box30328_21_gram373_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x6583865353828532653232a0637063b882b6a2b5607386538253a37260726532b2a072a032a06370b310531063b8a2b5a0b5b1a56572a372a1726072b052b2a082a072a032a0867031707130b310a8b7a2b5a0b5b1a571a5b0a5807363a2a672a37231726072b05287b0a1b0b2a072a032a0a37071303120a2b5a0b5b1a571a5b0a5a0738073b05287b0a1b0b2a032708230 box30328_21_gram373_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x6583865353828532653232a0637063b882b6a2b5607386538253a37260726532b2a072a032a06370b310531063b8a2b5a0b5b1a56572a372a1726072b052b2a082a072a032a0867031707130b310a8b7a2b5 box30328_21_gram373_run32_eq (box30328_21_gram373_run64_eq))

def box30328_21_gram373 : Tree 12 := .close 73 0x6583865353828532653232a0637063b882b6a2b5607386538253a37260726532b2a072a032a06370b310531063b8a2b5a0b5b1a56572a372a1726072b052b2a082a072a032a0867031707130b310a8b7a2b5a0b5b1a571a5b0a5807363a2a672a37231726072b05287b0a1b0b2a072a032a0a37071303120a2b5a0b5b1a571a5b0a5a0738073b05287b0a1b0b2a032708230
private theorem box30328_21_gram373_checked : box30328_21_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram371_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram373_run (by decide +kernel)

def box30328_21_gram371 : Tree 12 := .split 34 0xa2b572b5a0b5b1a571a5b0a5b052a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b052b2a080736372b05287b0b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5b052b2512150 0 7 (104969822908416) box30328_21_gram372 box30328_21_gram373
private theorem box30328_21_gram371_checked : box30328_21_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram367_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram371_run box30328_21_gram371_left_eq box30328_21_gram371_right_eq box30328_21_gram372_checked box30328_21_gram373_checked

def box30328_21_gram367 : Tree 12 := .split 4 0x65a7b3a7b2a5ba75 0 5 (173557726379321) box30328_21_gram368 box30328_21_gram371
private theorem box30328_21_gram367_checked : box30328_21_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram357_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram367_run box30328_21_gram367_left_eq box30328_21_gram367_right_eq box30328_21_gram368_checked box30328_21_gram371_checked

def box30328_21_gram357 : Tree 12 := .split 1 0xa073 5 7 (-144809477712410) box30328_21_gram358 box30328_21_gram367
theorem box30328_21_gram357_checked : box30328_21_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram345_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram357_run box30328_21_gram357_left_eq box30328_21_gram357_right_eq box30328_21_gram358_checked box30328_21_gram367_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
