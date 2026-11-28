module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram465_left.bind (run row30328Orientation.signs 4 0xa0b5b052b2a5ba75))).map Grid.toRows)
private def box30328_30_gram466_run0 : Option (Grid 12) := box30328_30_gram466_run0Rows.map Grid.ofRows
private theorem box30328_30_gram466_run0_eq : (box30328_30_gram465_left.bind (run row30328Orientation.signs 4 0xa0b5b052b2a5ba75)) = box30328_30_gram466_run0 := by decide +kernel

private theorem box30328_30_gram466_run : box30328_30_gram465_left.bind (run row30328Orientation.signs 4 0xa0b5b052b2a5ba75) = box30328_30_gram466_run0 :=
  box30328_30_gram466_run0_eq

private def box30328_30_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram466_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram466_left : Option (Grid 12) := box30328_30_gram466_leftRows.map Grid.ofRows
private theorem box30328_30_gram466_left_eq : splitChild? row30328Orientation.signs box30328_30_gram466_run0 0 0 0 7 (108467895340888) false = box30328_30_gram466_left := by decide +kernel

private def box30328_30_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram466_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram466_right : Option (Grid 12) := box30328_30_gram466_rightRows.map Grid.ofRows
private theorem box30328_30_gram466_right_eq : splitChild? row30328Orientation.signs box30328_30_gram466_run0 0 0 0 7 (108467895340888) true = box30328_30_gram466_right := by decide +kernel

private def box30328_30_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram466_left.bind (run row30328Orientation.signs 2 0x327072a0))).map Grid.toRows)
private def box30328_30_gram467_run0 : Option (Grid 12) := box30328_30_gram467_run0Rows.map Grid.ofRows
private theorem box30328_30_gram467_run0_eq : (box30328_30_gram466_left.bind (run row30328Orientation.signs 2 0x327072a0)) = box30328_30_gram467_run0 := by decide +kernel

private theorem box30328_30_gram467_run : box30328_30_gram466_left.bind (run row30328Orientation.signs 2 0x327072a0) = box30328_30_gram467_run0 :=
  box30328_30_gram467_run0_eq

private def box30328_30_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram467_run0 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram467_left : Option (Grid 12) := box30328_30_gram467_leftRows.map Grid.ofRows
private theorem box30328_30_gram467_left_eq : splitChild? row30328Orientation.signs box30328_30_gram467_run0 0 0 0 5 (153377337276481) false = box30328_30_gram467_left := by decide +kernel

private def box30328_30_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram467_run0 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram467_right : Option (Grid 12) := box30328_30_gram467_rightRows.map Grid.ofRows
private theorem box30328_30_gram467_right_eq : splitChild? row30328Orientation.signs box30328_30_gram467_run0 0 0 0 5 (153377337276481) true = box30328_30_gram467_right := by decide +kernel

private def box30328_30_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram467_left.bind (run row30328Orientation.signs 32 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051a1b071b072a0b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_30_gram468_run0 : Option (Grid 12) := box30328_30_gram468_run0Rows.map Grid.ofRows
private theorem box30328_30_gram468_run0_eq : (box30328_30_gram467_left.bind (run row30328Orientation.signs 32 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051a1b071b072a0b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b0522150)) = box30328_30_gram468_run0 := by decide +kernel

private def box30328_30_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram468_run0.bind (run row30328Orientation.signs 32 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051a1b071b072a0b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052))).map Grid.toRows)
private def box30328_30_gram468_run32 : Option (Grid 12) := box30328_30_gram468_run32Rows.map Grid.ofRows
private theorem box30328_30_gram468_run32_eq : (box30328_30_gram468_run0.bind (run row30328Orientation.signs 32 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051a1b071b072a0b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052)) = box30328_30_gram468_run32 := by decide +kernel

private def box30328_30_gram468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram468_run32.bind (run row30328Orientation.signs 12 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051))).map Grid.toRows)
private def box30328_30_gram468_run64 : Option (Grid 12) := box30328_30_gram468_run64Rows.map Grid.ofRows
private theorem box30328_30_gram468_run64_eq : (box30328_30_gram468_run32.bind (run row30328Orientation.signs 12 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051)) = box30328_30_gram468_run64 := by decide +kernel

private theorem box30328_30_gram468_run : box30328_30_gram467_left.bind (run row30328Orientation.signs 76 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051a1b071b072a0b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b0522150) = box30328_30_gram468_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051a1b071b072a0b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b0522150 box30328_30_gram468_run0_eq (run_from_eq row30328Orientation.signs 32 12 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051a1b071b072a0b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052 box30328_30_gram468_run32_eq (box30328_30_gram468_run64_eq))

private def box30328_30_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram468_run64 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram468_left : Option (Grid 12) := box30328_30_gram468_leftRows.map Grid.ofRows
private theorem box30328_30_gram468_left_eq : splitChild? row30328Orientation.signs box30328_30_gram468_run64 0 0 5 7 (-159934907026389) false = box30328_30_gram468_left := by decide +kernel

private def box30328_30_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram468_run64 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram468_right : Option (Grid 12) := box30328_30_gram468_rightRows.map Grid.ofRows
private theorem box30328_30_gram468_right_eq : splitChild? row30328Orientation.signs box30328_30_gram468_run64 0 0 5 7 (-159934907026389) true = box30328_30_gram468_right := by decide +kernel

private def box30328_30_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram468_left.bind (run row30328Orientation.signs 32 0x307676856385867565837083607353828052605285326532873063b865878276876580738672876280528732653263b882b68653825386a072a063b8867382738073a853875363a2a6726572637253103210a8b7a3b753b78753b370317053b7a2b531726072b3a0b2a072a072b5a0b571a5b0a5ba75a37272a032a0))).map Grid.toRows)
private def box30328_30_gram469_run0 : Option (Grid 12) := box30328_30_gram469_run0Rows.map Grid.ofRows
private theorem box30328_30_gram469_run0_eq : (box30328_30_gram468_left.bind (run row30328Orientation.signs 32 0x307676856385867565837083607353828052605285326532873063b865878276876580738672876280528732653263b882b68653825386a072a063b8867382738073a853875363a2a6726572637253103210a8b7a3b753b78753b370317053b7a2b531726072b3a0b2a072a072b5a0b571a5b0a5ba75a37272a032a0)) = box30328_30_gram469_run0 := by decide +kernel

private def box30328_30_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram469_run0.bind (run row30328Orientation.signs 30 0x307676856385867565837083607353828052605285326532873063b865878276876580738672876280528732653263b882b68653825386a072a063b8))).map Grid.toRows)
private def box30328_30_gram469_run32 : Option (Grid 12) := box30328_30_gram469_run32Rows.map Grid.ofRows
private theorem box30328_30_gram469_run32_eq : (box30328_30_gram469_run0.bind (run row30328Orientation.signs 30 0x307676856385867565837083607353828052605285326532873063b865878276876580738672876280528732653263b882b68653825386a072a063b8)) = box30328_30_gram469_run32 := by decide +kernel

private theorem box30328_30_gram469_run : box30328_30_gram468_left.bind (run row30328Orientation.signs 62 0x307676856385867565837083607353828052605285326532873063b865878276876580738672876280528732653263b882b68653825386a072a063b8867382738073a853875363a2a6726572637253103210a8b7a3b753b78753b370317053b7a2b531726072b3a0b2a072a072b5a0b571a5b0a5ba75a37272a032a0) = box30328_30_gram469_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x307676856385867565837083607353828052605285326532873063b865878276876580738672876280528732653263b882b68653825386a072a063b8867382738073a853875363a2a6726572637253103210a8b7a3b753b78753b370317053b7a2b531726072b3a0b2a072a072b5a0b571a5b0a5ba75a37272a032a0 box30328_30_gram469_run0_eq (box30328_30_gram469_run32_eq)

def box30328_30_gram469 : Tree 12 := .close 62 0x307676856385867565837083607353828052605285326532873063b865878276876580738672876280528732653263b882b68653825386a072a063b8867382738073a853875363a2a6726572637253103210a8b7a3b753b78753b370317053b7a2b531726072b3a0b2a072a072b5a0b571a5b0a5ba75a37272a032a0
private theorem box30328_30_gram469_checked : box30328_30_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram468_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram469_run (by decide +kernel)

private def box30328_30_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram468_right.bind (run row30328Orientation.signs 32 0x652060b8658380738653538260728762805263b882b686738253637282a05310321063b8a8b78675876582738073a853657287b0b3a072a03170a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275a17571b0b3a0))).map Grid.toRows)
private def box30328_30_gram470_run0 : Option (Grid 12) := box30328_30_gram470_run0Rows.map Grid.ofRows
private theorem box30328_30_gram470_run0_eq : (box30328_30_gram468_right.bind (run row30328Orientation.signs 32 0x652060b8658380738653538260728762805263b882b686738253637282a05310321063b8a8b78675876582738073a853657287b0b3a072a03170a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275a17571b0b3a0)) = box30328_30_gram470_run0 := by decide +kernel

private def box30328_30_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram470_run0.bind (run row30328Orientation.signs 12 0x652060b8658380738653538260728762805263b882b68673))).map Grid.toRows)
private def box30328_30_gram470_run32 : Option (Grid 12) := box30328_30_gram470_run32Rows.map Grid.ofRows
private theorem box30328_30_gram470_run32_eq : (box30328_30_gram470_run0.bind (run row30328Orientation.signs 12 0x652060b8658380738653538260728762805263b882b68673)) = box30328_30_gram470_run32 := by decide +kernel

private theorem box30328_30_gram470_run : box30328_30_gram468_right.bind (run row30328Orientation.signs 44 0x652060b8658380738653538260728762805263b882b686738253637282a05310321063b8a8b78675876582738073a853657287b0b3a072a03170a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275a17571b0b3a0) = box30328_30_gram470_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x652060b8658380738653538260728762805263b882b686738253637282a05310321063b8a8b78675876582738073a853657287b0b3a072a03170a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275a17571b0b3a0 box30328_30_gram470_run0_eq (box30328_30_gram470_run32_eq)

def box30328_30_gram470 : Tree 12 := .close 44 0x652060b8658380738653538260728762805263b882b686738253637282a05310321063b8a8b78675876582738073a853657287b0b3a072a03170a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275a17571b0b3a0
private theorem box30328_30_gram470_checked : box30328_30_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram468_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram470_run (by decide +kernel)

def box30328_30_gram468 : Tree 12 := .split 76 0xa372a07272a03270a05172a072b5a0b5a172b052b271a051a1b071b072a0b052b271a051a1b071b072a0312072b5a0b571a5b0a5a172b052b271a051a1b071b072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a07120a0b5b0a5b0522150 5 7 (-159934907026389) box30328_30_gram469 box30328_30_gram470
private theorem box30328_30_gram468_checked : box30328_30_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram467_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram468_run box30328_30_gram468_left_eq box30328_30_gram468_right_eq box30328_30_gram469_checked box30328_30_gram470_checked

private def box30328_30_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram467_right.bind (run row30328Orientation.signs 18 0xb052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b56372b052b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_30_gram471_run0 : Option (Grid 12) := box30328_30_gram471_run0Rows.map Grid.ofRows
private theorem box30328_30_gram471_run0_eq : (box30328_30_gram467_right.bind (run row30328Orientation.signs 18 0xb052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b56372b052b2a0a0b5b0a52150)) = box30328_30_gram471_run0 := by decide +kernel

private theorem box30328_30_gram471_run : box30328_30_gram467_right.bind (run row30328Orientation.signs 18 0xb052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b56372b052b2a0a0b5b0a52150) = box30328_30_gram471_run0 :=
  box30328_30_gram471_run0_eq

private def box30328_30_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram471_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram471_left : Option (Grid 12) := box30328_30_gram471_leftRows.map Grid.ofRows
private theorem box30328_30_gram471_left_eq : splitChild? row30328Orientation.signs box30328_30_gram471_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram471_left := by decide +kernel

private def box30328_30_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram471_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram471_right : Option (Grid 12) := box30328_30_gram471_rightRows.map Grid.ofRows
private theorem box30328_30_gram471_right_eq : splitChild? row30328Orientation.signs box30328_30_gram471_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram471_right := by decide +kernel

private def box30328_30_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram471_left.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073825353828052653287b0873063b882b6b0a586538052653263b882b6b3a58673807387538253b3a2a37263705310321063b8a2b586a0b3a0b2a072a03170a853a672a37231726052a051a1b071b082a072a032a082b6a2b5b1a5b0a56572a37286a0b2a072a032a0a370a2b5a0b5a853a6726072b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_30_gram472_run0 : Option (Grid 12) := box30328_30_gram472_run0Rows.map Grid.ofRows
private theorem box30328_30_gram472_run0_eq : (box30328_30_gram471_left.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073825353828052653287b0873063b882b6b0a586538052653263b882b6b3a58673807387538253b3a2a37263705310321063b8a2b586a0b3a0b2a072a03170a853a672a37231726052a051a1b071b082a072a032a082b6a2b5b1a5b0a56572a37286a0b2a072a032a0a370a2b5a0b5a853a6726072b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370)) = box30328_30_gram472_run0 := by decide +kernel

private def box30328_30_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram472_run0.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073825353828052653287b0873063b882b6b0a586538052653263b882b6b3a58673807387538253b3a2a37263705310321063b8a2b586a0b3a0b2a072a03170a853a672a37231726052a051a1b071b0))).map Grid.toRows)
private def box30328_30_gram472_run32 : Option (Grid 12) := box30328_30_gram472_run32Rows.map Grid.ofRows
private theorem box30328_30_gram472_run32_eq : (box30328_30_gram472_run0.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073825353828052653287b0873063b882b6b0a586538052653263b882b6b3a58673807387538253b3a2a37263705310321063b8a2b586a0b3a0b2a072a03170a853a672a37231726052a051a1b071b0)) = box30328_30_gram472_run32 := by decide +kernel

private def box30328_30_gram472_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram472_run32.bind (run row30328Orientation.signs 14 0x8520857682767685728586758073825353828052653287b0873063b8))).map Grid.toRows)
private def box30328_30_gram472_run64 : Option (Grid 12) := box30328_30_gram472_run64Rows.map Grid.ofRows
private theorem box30328_30_gram472_run64_eq : (box30328_30_gram472_run32.bind (run row30328Orientation.signs 14 0x8520857682767685728586758073825353828052653287b0873063b8)) = box30328_30_gram472_run64 := by decide +kernel

private theorem box30328_30_gram472_run : box30328_30_gram471_left.bind (run row30328Orientation.signs 78 0x8520857682767685728586758073825353828052653287b0873063b882b6b0a586538052653263b882b6b3a58673807387538253b3a2a37263705310321063b8a2b586a0b3a0b2a072a03170a853a672a37231726052a051a1b071b082a072a032a082b6a2b5b1a5b0a56572a37286a0b2a072a032a0a370a2b5a0b5a853a6726072b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370) = box30328_30_gram472_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x8520857682767685728586758073825353828052653287b0873063b882b6b0a586538052653263b882b6b3a58673807387538253b3a2a37263705310321063b8a2b586a0b3a0b2a072a03170a853a672a37231726052a051a1b071b082a072a032a082b6a2b5b1a5b0a56572a37286a0b2a072a032a0a370a2b5a0b5a853a6726072b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370 box30328_30_gram472_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x8520857682767685728586758073825353828052653287b0873063b882b6b0a586538052653263b882b6b3a58673807387538253b3a2a37263705310321063b8a2b586a0b3a0b2a072a03170a853a672a37231726052a051a1b071b0 box30328_30_gram472_run32_eq (box30328_30_gram472_run64_eq))

def box30328_30_gram472 : Tree 12 := .close 78 0x8520857682767685728586758073825353828052653287b0873063b882b6b0a586538052653263b882b6b3a58673807387538253b3a2a37263705310321063b8a2b586a0b3a0b2a072a03170a853a672a37231726052a051a1b071b082a072a032a082b6a2b5b1a5b0a56572a37286a0b2a072a032a0a370a2b5a0b5a853a6726072b052a051a1b0b2a0a8b772b5a0b571a5b0a5ba75807387535370
private theorem box30328_30_gram472_checked : box30328_30_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram471_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram472_run (by decide +kernel)

private def box30328_30_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram471_right.bind (run row30328Orientation.signs 32 0x30767685638586756583708353828052605285326532873063b8658782b686758765805287326532873063b882b686538253805286a0b3a063b8a8b782b6867382738073a8538753b3a263a2a6726572a372607272a0637053103210a2b5b2756072a051a1b072a03170a2b5a0b5b1a5b0a53172b052a051a1b071b0b2a072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram473_run0 : Option (Grid 12) := box30328_30_gram473_run0Rows.map Grid.ofRows
private theorem box30328_30_gram473_run0_eq : (box30328_30_gram471_right.bind (run row30328Orientation.signs 32 0x30767685638586756583708353828052605285326532873063b8658782b686758765805287326532873063b882b686538253805286a0b3a063b8a8b782b6867382738073a8538753b3a263a2a6726572a372607272a0637053103210a2b5b2756072a051a1b072a03170a2b5a0b5b1a5b0a53172b052a051a1b071b0b2a072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_30_gram473_run0 := by decide +kernel

private def box30328_30_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram473_run0.bind (run row30328Orientation.signs 32 0x30767685638586756583708353828052605285326532873063b8658782b686758765805287326532873063b882b686538253805286a0b3a063b8a8b782b6867382738073a8538753b3a263a2a6726572a3726072))).map Grid.toRows)
private def box30328_30_gram473_run32 : Option (Grid 12) := box30328_30_gram473_run32Rows.map Grid.ofRows
private theorem box30328_30_gram473_run32_eq : (box30328_30_gram473_run0.bind (run row30328Orientation.signs 32 0x30767685638586756583708353828052605285326532873063b8658782b686758765805287326532873063b882b686538253805286a0b3a063b8a8b782b6867382738073a8538753b3a263a2a6726572a3726072)) = box30328_30_gram473_run32 := by decide +kernel

private def box30328_30_gram473_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram473_run32.bind (run row30328Orientation.signs 10 0x3076768563858675658370835382805260528532))).map Grid.toRows)
private def box30328_30_gram473_run64 : Option (Grid 12) := box30328_30_gram473_run64Rows.map Grid.ofRows
private theorem box30328_30_gram473_run64_eq : (box30328_30_gram473_run32.bind (run row30328Orientation.signs 10 0x3076768563858675658370835382805260528532)) = box30328_30_gram473_run64 := by decide +kernel

private theorem box30328_30_gram473_run : box30328_30_gram471_right.bind (run row30328Orientation.signs 74 0x30767685638586756583708353828052605285326532873063b8658782b686758765805287326532873063b882b686538253805286a0b3a063b8a8b782b6867382738073a8538753b3a263a2a6726572a372607272a0637053103210a2b5b2756072a051a1b072a03170a2b5a0b5b1a5b0a53172b052a051a1b071b0b2a072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75) = box30328_30_gram473_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x30767685638586756583708353828052605285326532873063b8658782b686758765805287326532873063b882b686538253805286a0b3a063b8a8b782b6867382738073a8538753b3a263a2a6726572a372607272a0637053103210a2b5b2756072a051a1b072a03170a2b5a0b5b1a5b0a53172b052a051a1b071b0b2a072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75 box30328_30_gram473_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x30767685638586756583708353828052605285326532873063b8658782b686758765805287326532873063b882b686538253805286a0b3a063b8a8b782b6867382738073a8538753b3a263a2a6726572a3726072 box30328_30_gram473_run32_eq (box30328_30_gram473_run64_eq))

def box30328_30_gram473 : Tree 12 := .close 74 0x30767685638586756583708353828052605285326532873063b8658782b686758765805287326532873063b882b686538253805286a0b3a063b8a8b782b6867382738073a8538753b3a263a2a6726572a372607272a0637053103210a2b5b2756072a051a1b072a03170a2b5a0b5b1a5b0a53172b052a051a1b071b0b2a072a0327065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_30_gram473_checked : box30328_30_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram471_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram473_run (by decide +kernel)

def box30328_30_gram471 : Tree 12 := .split 18 0xb052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b56372b052b2a0a0b5b0a52150 5 7 (-159934907026389) box30328_30_gram472 box30328_30_gram473
private theorem box30328_30_gram471_checked : box30328_30_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram467_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram471_run box30328_30_gram471_left_eq box30328_30_gram471_right_eq box30328_30_gram472_checked box30328_30_gram473_checked

def box30328_30_gram467 : Tree 12 := .split 2 0x327072a0 0 5 (153377337276481) box30328_30_gram468 box30328_30_gram471
private theorem box30328_30_gram467_checked : box30328_30_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram466_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram467_run box30328_30_gram467_left_eq box30328_30_gram467_right_eq box30328_30_gram468_checked box30328_30_gram471_checked

private def box30328_30_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram466_right.bind (run row30328Orientation.signs 5 0xa0736372327072507230))).map Grid.toRows)
private def box30328_30_gram474_run0 : Option (Grid 12) := box30328_30_gram474_run0Rows.map Grid.ofRows
private theorem box30328_30_gram474_run0_eq : (box30328_30_gram466_right.bind (run row30328Orientation.signs 5 0xa0736372327072507230)) = box30328_30_gram474_run0 := by decide +kernel

private theorem box30328_30_gram474_run : box30328_30_gram466_right.bind (run row30328Orientation.signs 5 0xa0736372327072507230) = box30328_30_gram474_run0 :=
  box30328_30_gram474_run0_eq

private def box30328_30_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram474_run0 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram474_left : Option (Grid 12) := box30328_30_gram474_leftRows.map Grid.ofRows
private theorem box30328_30_gram474_left_eq : splitChild? row30328Orientation.signs box30328_30_gram474_run0 0 0 0 5 (153377337276481) false = box30328_30_gram474_left := by decide +kernel

private def box30328_30_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram474_run0 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram474_right : Option (Grid 12) := box30328_30_gram474_rightRows.map Grid.ofRows
private theorem box30328_30_gram474_right_eq : splitChild? row30328Orientation.signs box30328_30_gram474_run0 0 0 0 5 (153377337276481) true = box30328_30_gram474_right := by decide +kernel

private def box30328_30_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram474_left.bind (run row30328Orientation.signs 32 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b0b2a03270a0b5b052a051a1b0b2a03120a0b5b052b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_30_gram475_run0 : Option (Grid 12) := box30328_30_gram475_run0Rows.map Grid.ofRows
private theorem box30328_30_gram475_run0_eq : (box30328_30_gram474_left.bind (run row30328Orientation.signs 32 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b0b2a03270a0b5b052a051a1b0b2a03120a0b5b052b2a072a0a0b5b0a5b0522150)) = box30328_30_gram475_run0 := by decide +kernel

private def box30328_30_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram475_run0.bind (run row30328Orientation.signs 32 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372))).map Grid.toRows)
private def box30328_30_gram475_run32 : Option (Grid 12) := box30328_30_gram475_run32Rows.map Grid.ofRows
private theorem box30328_30_gram475_run32_eq : (box30328_30_gram475_run0.bind (run row30328Orientation.signs 32 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372)) = box30328_30_gram475_run32 := by decide +kernel

private def box30328_30_gram475_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram475_run32.bind (run row30328Orientation.signs 7 0xa0b5b0a5a372b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_30_gram475_run64 : Option (Grid 12) := box30328_30_gram475_run64Rows.map Grid.ofRows
private theorem box30328_30_gram475_run64_eq : (box30328_30_gram475_run32.bind (run row30328Orientation.signs 7 0xa0b5b0a5a372b052a051a1b0b2a0)) = box30328_30_gram475_run64 := by decide +kernel

private theorem box30328_30_gram475_run : box30328_30_gram474_left.bind (run row30328Orientation.signs 71 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b0b2a03270a0b5b052a051a1b0b2a03120a0b5b052b2a072a0a0b5b0a5b0522150) = box30328_30_gram475_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b0b2a03270a0b5b052a051a1b0b2a03120a0b5b052b2a072a0a0b5b0a5b0522150 box30328_30_gram475_run0_eq (run_from_eq row30328Orientation.signs 32 7 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372 box30328_30_gram475_run32_eq (box30328_30_gram475_run64_eq))

private def box30328_30_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram475_run64 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram475_left : Option (Grid 12) := box30328_30_gram475_leftRows.map Grid.ofRows
private theorem box30328_30_gram475_left_eq : splitChild? row30328Orientation.signs box30328_30_gram475_run64 0 0 5 7 (-159934907026389) false = box30328_30_gram475_left := by decide +kernel

private def box30328_30_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram475_run64 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram475_right : Option (Grid 12) := box30328_30_gram475_rightRows.map Grid.ofRows
private theorem box30328_30_gram475_right_eq : splitChild? row30328Orientation.signs box30328_30_gram475_run64 0 0 5 7 (-159934907026389) true = box30328_30_gram475_right := by decide +kernel

private def box30328_30_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram475_left.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b08730652063b86587807360738653805287b08730652063b882b6607386538253805232a0637063b882b6a2b5825386a0b2a0825082308073a8538753a672605232a0a8b7a3b753b78753b370a2b5b3a0a3b753b76572b052a051a1b0b3a0b2a072a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram476_run0 : Option (Grid 12) := box30328_30_gram476_run0Rows.map Grid.ofRows
private theorem box30328_30_gram476_run0_eq : (box30328_30_gram475_left.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b08730652063b86587807360738653805287b08730652063b882b6607386538253805232a0637063b882b6a2b5825386a0b2a0825082308073a8538753a672605232a0a8b7a3b753b78753b370a2b5b3a0a3b753b76572b052a051a1b0b3a0b2a072a0a0b5b0a5ba75)) = box30328_30_gram476_run0 := by decide +kernel

private def box30328_30_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram476_run0.bind (run row30328Orientation.signs 29 0x7086807676858675876580736073605287b08730652063b86587807360738653805287b08730652063b882b6607386538253805232a0637063b8))).map Grid.toRows)
private def box30328_30_gram476_run32 : Option (Grid 12) := box30328_30_gram476_run32Rows.map Grid.ofRows
private theorem box30328_30_gram476_run32_eq : (box30328_30_gram476_run0.bind (run row30328Orientation.signs 29 0x7086807676858675876580736073605287b08730652063b86587807360738653805287b08730652063b882b6607386538253805232a0637063b8)) = box30328_30_gram476_run32 := by decide +kernel

private theorem box30328_30_gram476_run : box30328_30_gram475_left.bind (run row30328Orientation.signs 61 0x7086807676858675876580736073605287b08730652063b86587807360738653805287b08730652063b882b6607386538253805232a0637063b882b6a2b5825386a0b2a0825082308073a8538753a672605232a0a8b7a3b753b78753b370a2b5b3a0a3b753b76572b052a051a1b0b3a0b2a072a0a0b5b0a5ba75) = box30328_30_gram476_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x7086807676858675876580736073605287b08730652063b86587807360738653805287b08730652063b882b6607386538253805232a0637063b882b6a2b5825386a0b2a0825082308073a8538753a672605232a0a8b7a3b753b78753b370a2b5b3a0a3b753b76572b052a051a1b0b3a0b2a072a0a0b5b0a5ba75 box30328_30_gram476_run0_eq (box30328_30_gram476_run32_eq)

def box30328_30_gram476 : Tree 12 := .close 61 0x7086807676858675876580736073605287b08730652063b86587807360738653805287b08730652063b882b6607386538253805232a0637063b882b6a2b5825386a0b2a0825082308073a8538753a672605232a0a8b7a3b753b78753b370a2b5b3a0a3b753b76572b052a051a1b0b3a0b2a072a0a0b5b0a5ba75
private theorem box30328_30_gram476_checked : box30328_30_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram475_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram476_run (by decide +kernel)

private def box30328_30_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram475_right.bind (run row30328Orientation.signs 32 0x765353826372652063b882b66073726386535382653263b882b6865386a0b37063b886738073a8538753825363a2a672a3726372b3a072a0823053103210a8b7a3b780738753b3a03170a3b753b7a2b572b571a531726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b052a051a1b0b3a0b2a0))).map Grid.toRows)
private def box30328_30_gram477_run0 : Option (Grid 12) := box30328_30_gram477_run0Rows.map Grid.ofRows
private theorem box30328_30_gram477_run0_eq : (box30328_30_gram475_right.bind (run row30328Orientation.signs 32 0x765353826372652063b882b66073726386535382653263b882b6865386a0b37063b886738073a8538753825363a2a672a3726372b3a072a0823053103210a8b7a3b780738753b3a03170a3b753b7a2b572b571a531726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b052a051a1b0b3a0b2a0)) = box30328_30_gram477_run0 := by decide +kernel

private def box30328_30_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram477_run0.bind (run row30328Orientation.signs 32 0x765353826372652063b882b66073726386535382653263b882b6865386a0b37063b886738073a8538753825363a2a672a3726372b3a072a0823053103210a8b7a3b7))).map Grid.toRows)
private def box30328_30_gram477_run32 : Option (Grid 12) := box30328_30_gram477_run32Rows.map Grid.ofRows
private theorem box30328_30_gram477_run32_eq : (box30328_30_gram477_run0.bind (run row30328Orientation.signs 32 0x765353826372652063b882b66073726386535382653263b882b6865386a0b37063b886738073a8538753825363a2a672a3726372b3a072a0823053103210a8b7a3b7)) = box30328_30_gram477_run32 := by decide +kernel

private def box30328_30_gram477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram477_run32.bind (run row30328Orientation.signs 1 0x7653))).map Grid.toRows)
private def box30328_30_gram477_run64 : Option (Grid 12) := box30328_30_gram477_run64Rows.map Grid.ofRows
private theorem box30328_30_gram477_run64_eq : (box30328_30_gram477_run32.bind (run row30328Orientation.signs 1 0x7653)) = box30328_30_gram477_run64 := by decide +kernel

private theorem box30328_30_gram477_run : box30328_30_gram475_right.bind (run row30328Orientation.signs 65 0x765353826372652063b882b66073726386535382653263b882b6865386a0b37063b886738073a8538753825363a2a672a3726372b3a072a0823053103210a8b7a3b780738753b3a03170a3b753b7a2b572b571a531726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b052a051a1b0b3a0b2a0) = box30328_30_gram477_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x765353826372652063b882b66073726386535382653263b882b6865386a0b37063b886738073a8538753825363a2a672a3726372b3a072a0823053103210a8b7a3b780738753b3a03170a3b753b7a2b572b571a531726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b052a051a1b0b3a0b2a0 box30328_30_gram477_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x765353826372652063b882b66073726386535382653263b882b6865386a0b37063b886738073a8538753825363a2a672a3726372b3a072a0823053103210a8b7a3b7 box30328_30_gram477_run32_eq (box30328_30_gram477_run64_eq))

def box30328_30_gram477 : Tree 12 := .close 65 0x765353826372652063b882b66073726386535382653263b882b6865386a0b37063b886738073a8538753825363a2a672a3726372b3a072a0823053103210a8b7a3b780738753b3a03170a3b753b7a2b572b571a531726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75b052a051a1b0b3a0b2a0
private theorem box30328_30_gram477_checked : box30328_30_gram477.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram475_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram477_run (by decide +kernel)

def box30328_30_gram475 : Tree 12 := .split 71 0xa0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b0a5a051a1b0b052b2a0a0b5b0a5b052a051a1b0b2a03270a0b5b052a051a1b0b2a03120a0b5b052b2a072a0a0b5b0a5b0522150 5 7 (-159934907026389) box30328_30_gram476 box30328_30_gram477
private theorem box30328_30_gram475_checked : box30328_30_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram474_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram475_run box30328_30_gram475_left_eq box30328_30_gram475_right_eq box30328_30_gram476_checked box30328_30_gram477_checked

private def box30328_30_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram474_right.bind (run row30328Orientation.signs 13 0xb0526052b2a0a0b5b052b2a08230a0b5b0a58073a67265727250))).map Grid.toRows)
private def box30328_30_gram478_run0 : Option (Grid 12) := box30328_30_gram478_run0Rows.map Grid.ofRows
private theorem box30328_30_gram478_run0_eq : (box30328_30_gram474_right.bind (run row30328Orientation.signs 13 0xb0526052b2a0a0b5b052b2a08230a0b5b0a58073a67265727250)) = box30328_30_gram478_run0 := by decide +kernel

private theorem box30328_30_gram478_run : box30328_30_gram474_right.bind (run row30328Orientation.signs 13 0xb0526052b2a0a0b5b052b2a08230a0b5b0a58073a67265727250) = box30328_30_gram478_run0 :=
  box30328_30_gram478_run0_eq

private def box30328_30_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram478_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram478_left : Option (Grid 12) := box30328_30_gram478_leftRows.map Grid.ofRows
private theorem box30328_30_gram478_left_eq : splitChild? row30328Orientation.signs box30328_30_gram478_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram478_left := by decide +kernel

private def box30328_30_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram478_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram478_right : Option (Grid 12) := box30328_30_gram478_rightRows.map Grid.ofRows
private theorem box30328_30_gram478_right_eq : splitChild? row30328Orientation.signs box30328_30_gram478_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram478_right := by decide +kernel

private def box30328_30_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram478_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram479_run0 : Option (Grid 12) := box30328_30_gram479_run0Rows.map Grid.ofRows
private theorem box30328_30_gram479_run0_eq : (box30328_30_gram478_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram479_run0 := by decide +kernel

private theorem box30328_30_gram479_run : box30328_30_gram478_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram479_run0 :=
  box30328_30_gram479_run0_eq

def box30328_30_gram479 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram479_checked : box30328_30_gram479.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram478_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram479_run (by decide +kernel)

private def box30328_30_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram478_right.bind (run row30328Orientation.signs 32 0x87b087608730763063b8b387807360738052605287b086b086708250873063b8658782b68073805287b08670873082b6867380738253805287b032a0637063b882b68253a3728052605286a0b3a032a0825082b6a2b5a0b58073a853a6726572a372b0526052a8b087b086a0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370))).map Grid.toRows)
private def box30328_30_gram480_run0 : Option (Grid 12) := box30328_30_gram480_run0Rows.map Grid.ofRows
private theorem box30328_30_gram480_run0_eq : (box30328_30_gram478_right.bind (run row30328Orientation.signs 32 0x87b087608730763063b8b387807360738052605287b086b086708250873063b8658782b68073805287b08670873082b6867380738253805287b032a0637063b882b68253a3728052605286a0b3a032a0825082b6a2b5a0b58073a853a6726572a372b0526052a8b087b086a0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370)) = box30328_30_gram480_run0 := by decide +kernel

private def box30328_30_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram480_run0.bind (run row30328Orientation.signs 32 0x87b087608730763063b8b387807360738052605287b086b086708250873063b8658782b68073805287b08670873082b6867380738253805287b032a0637063b882b68253a3728052605286a0b3a032a0))).map Grid.toRows)
private def box30328_30_gram480_run32 : Option (Grid 12) := box30328_30_gram480_run32Rows.map Grid.ofRows
private theorem box30328_30_gram480_run32_eq : (box30328_30_gram480_run0.bind (run row30328Orientation.signs 32 0x87b087608730763063b8b387807360738052605287b086b086708250873063b8658782b68073805287b08670873082b6867380738253805287b032a0637063b882b68253a3728052605286a0b3a032a0)) = box30328_30_gram480_run32 := by decide +kernel

private def box30328_30_gram480_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram480_run32.bind (run row30328Orientation.signs 8 0x87b087608730763063b8b38780736073))).map Grid.toRows)
private def box30328_30_gram480_run64 : Option (Grid 12) := box30328_30_gram480_run64Rows.map Grid.ofRows
private theorem box30328_30_gram480_run64_eq : (box30328_30_gram480_run32.bind (run row30328Orientation.signs 8 0x87b087608730763063b8b38780736073)) = box30328_30_gram480_run64 := by decide +kernel

private theorem box30328_30_gram480_run : box30328_30_gram478_right.bind (run row30328Orientation.signs 72 0x87b087608730763063b8b387807360738052605287b086b086708250873063b8658782b68073805287b08670873082b6867380738253805287b032a0637063b882b68253a3728052605286a0b3a032a0825082b6a2b5a0b58073a853a6726572a372b0526052a8b087b086a0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370) = box30328_30_gram480_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x87b087608730763063b8b387807360738052605287b086b086708250873063b8658782b68073805287b08670873082b6867380738253805287b032a0637063b882b68253a3728052605286a0b3a032a0825082b6a2b5a0b58073a853a6726572a372b0526052a8b087b086a0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370 box30328_30_gram480_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x87b087608730763063b8b387807360738052605287b086b086708250873063b8658782b68073805287b08670873082b6867380738253805287b032a0637063b882b68253a3728052605286a0b3a032a0 box30328_30_gram480_run32_eq (box30328_30_gram480_run64_eq))

def box30328_30_gram480 : Tree 12 := .close 72 0x87b087608730763063b8b387807360738052605287b086b086708250873063b8658782b68073805287b08670873082b6867380738253805287b032a0637063b882b68253a3728052605286a0b3a032a0825082b6a2b5a0b58073a853a6726572a372b0526052a8b087b086a0b2a082a072a032a0a370a8b765a7b3a7a2b572b5a0b5b0a5ba758073a853875365725370
private theorem box30328_30_gram480_checked : box30328_30_gram480.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram478_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram480_run (by decide +kernel)

def box30328_30_gram478 : Tree 12 := .split 13 0xb0526052b2a0a0b5b052b2a08230a0b5b0a58073a67265727250 5 7 (-159934907026389) box30328_30_gram479 box30328_30_gram480
private theorem box30328_30_gram478_checked : box30328_30_gram478.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram474_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram478_run box30328_30_gram478_left_eq box30328_30_gram478_right_eq box30328_30_gram479_checked box30328_30_gram480_checked

def box30328_30_gram474 : Tree 12 := .split 5 0xa0736372327072507230 0 5 (153377337276481) box30328_30_gram475 box30328_30_gram478
private theorem box30328_30_gram474_checked : box30328_30_gram474.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram466_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram474_run box30328_30_gram474_left_eq box30328_30_gram474_right_eq box30328_30_gram475_checked box30328_30_gram478_checked

def box30328_30_gram466 : Tree 12 := .split 4 0xa0b5b052b2a5ba75 0 7 (108467895340888) box30328_30_gram467 box30328_30_gram474
theorem box30328_30_gram466_checked : box30328_30_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram465_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram466_run box30328_30_gram466_left_eq box30328_30_gram466_right_eq box30328_30_gram467_checked box30328_30_gram474_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
