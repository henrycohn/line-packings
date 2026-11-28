module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram283_right.bind (run row30328Orientation.signs 1 0xa0b5))).map Grid.toRows)
private def box30328_10_gram297_run0 : Option (Grid 12) := box30328_10_gram297_run0Rows.map Grid.ofRows
private theorem box30328_10_gram297_run0_eq : (box30328_10_gram283_right.bind (run row30328Orientation.signs 1 0xa0b5)) = box30328_10_gram297_run0 := by decide +kernel

private theorem box30328_10_gram297_run : box30328_10_gram283_right.bind (run row30328Orientation.signs 1 0xa0b5) = box30328_10_gram297_run0 :=
  box30328_10_gram297_run0_eq

private def box30328_10_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram297_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram297_left : Option (Grid 12) := box30328_10_gram297_leftRows.map Grid.ofRows
private theorem box30328_10_gram297_left_eq : splitChild? row30328Orientation.signs box30328_10_gram297_run0 0 0 0 7 (135756195730783) false = box30328_10_gram297_left := by decide +kernel

private def box30328_10_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram297_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram297_right : Option (Grid 12) := box30328_10_gram297_rightRows.map Grid.ofRows
private theorem box30328_10_gram297_right_eq : splitChild? row30328Orientation.signs box30328_10_gram297_run0 0 0 0 7 (135756195730783) true = box30328_10_gram297_right := by decide +kernel

private def box30328_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram297_left.bind (run row30328Orientation.signs 3 0x6372327072a0))).map Grid.toRows)
private def box30328_10_gram298_run0 : Option (Grid 12) := box30328_10_gram298_run0Rows.map Grid.ofRows
private theorem box30328_10_gram298_run0_eq : (box30328_10_gram297_left.bind (run row30328Orientation.signs 3 0x6372327072a0)) = box30328_10_gram298_run0 := by decide +kernel

private theorem box30328_10_gram298_run : box30328_10_gram297_left.bind (run row30328Orientation.signs 3 0x6372327072a0) = box30328_10_gram298_run0 :=
  box30328_10_gram298_run0_eq

private def box30328_10_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram298_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram298_left : Option (Grid 12) := box30328_10_gram298_leftRows.map Grid.ofRows
private theorem box30328_10_gram298_left_eq : splitChild? row30328Orientation.signs box30328_10_gram298_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram298_left := by decide +kernel

private def box30328_10_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram298_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram298_right : Option (Grid 12) := box30328_10_gram298_rightRows.map Grid.ofRows
private theorem box30328_10_gram298_right_eq : splitChild? row30328Orientation.signs box30328_10_gram298_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram298_right := by decide +kernel

private def box30328_10_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram298_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073b052a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram299_run0 : Option (Grid 12) := box30328_10_gram299_run0Rows.map Grid.ofRows
private theorem box30328_10_gram299_run0_eq : (box30328_10_gram298_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073b052a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_10_gram299_run0 := by decide +kernel

private def box30328_10_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram299_run0.bind (run row30328Orientation.signs 26 0xa0b571a5b073b052a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052))).map Grid.toRows)
private def box30328_10_gram299_run32 : Option (Grid 12) := box30328_10_gram299_run32Rows.map Grid.ofRows
private theorem box30328_10_gram299_run32_eq : (box30328_10_gram299_run0.bind (run row30328Orientation.signs 26 0xa0b571a5b073b052a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052)) = box30328_10_gram299_run32 := by decide +kernel

private theorem box30328_10_gram299_run : box30328_10_gram298_left.bind (run row30328Orientation.signs 58 0xa0b571a5b073b052a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_10_gram299_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0xa0b571a5b073b052a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75 box30328_10_gram299_run0_eq (box30328_10_gram299_run32_eq)

private def box30328_10_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram299_run32 0 0 0 5 (147433459880093) false).map Grid.toRows)
private def box30328_10_gram299_left : Option (Grid 12) := box30328_10_gram299_leftRows.map Grid.ofRows
private theorem box30328_10_gram299_left_eq : splitChild? row30328Orientation.signs box30328_10_gram299_run32 0 0 0 5 (147433459880093) false = box30328_10_gram299_left := by decide +kernel

private def box30328_10_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram299_run32 0 0 0 5 (147433459880093) true).map Grid.toRows)
private def box30328_10_gram299_right : Option (Grid 12) := box30328_10_gram299_rightRows.map Grid.ofRows
private theorem box30328_10_gram299_right_eq : splitChild? row30328Orientation.signs box30328_10_gram299_run32 0 0 0 5 (147433459880093) true = box30328_10_gram299_right := by decide +kernel

private def box30328_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram299_left.bind (run row30328Orientation.signs 32 0x80738762805272a082b6a253825386a0531032108073a8538753a372a8b031708230713053103210a8b753b7b07380738753a67231726072b3a072a0531053b7a0b571a53172b052a051a1b0b3a0b2a072a032a071303120a0b5b073a3723172b052a051a1b0b3a0b2a072a032a02150))).map Grid.toRows)
private def box30328_10_gram300_run0 : Option (Grid 12) := box30328_10_gram300_run0Rows.map Grid.ofRows
private theorem box30328_10_gram300_run0_eq : (box30328_10_gram299_left.bind (run row30328Orientation.signs 32 0x80738762805272a082b6a253825386a0531032108073a8538753a372a8b031708230713053103210a8b753b7b07380738753a67231726072b3a072a0531053b7a0b571a53172b052a051a1b0b3a0b2a072a032a071303120a0b5b073a3723172b052a051a1b0b3a0b2a072a032a02150)) = box30328_10_gram300_run0 := by decide +kernel

private def box30328_10_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram300_run0.bind (run row30328Orientation.signs 24 0x80738762805272a082b6a253825386a0531032108073a8538753a372a8b031708230713053103210a8b753b7b0738073))).map Grid.toRows)
private def box30328_10_gram300_run32 : Option (Grid 12) := box30328_10_gram300_run32Rows.map Grid.ofRows
private theorem box30328_10_gram300_run32_eq : (box30328_10_gram300_run0.bind (run row30328Orientation.signs 24 0x80738762805272a082b6a253825386a0531032108073a8538753a372a8b031708230713053103210a8b753b7b0738073)) = box30328_10_gram300_run32 := by decide +kernel

private theorem box30328_10_gram300_run : box30328_10_gram299_left.bind (run row30328Orientation.signs 56 0x80738762805272a082b6a253825386a0531032108073a8538753a372a8b031708230713053103210a8b753b7b07380738753a67231726072b3a072a0531053b7a0b571a53172b052a051a1b0b3a0b2a072a032a071303120a0b5b073a3723172b052a051a1b0b3a0b2a072a032a02150) = box30328_10_gram300_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x80738762805272a082b6a253825386a0531032108073a8538753a372a8b031708230713053103210a8b753b7b07380738753a67231726072b3a072a0531053b7a0b571a53172b052a051a1b0b3a0b2a072a032a071303120a0b5b073a3723172b052a051a1b0b3a0b2a072a032a02150 box30328_10_gram300_run0_eq (box30328_10_gram300_run32_eq)

def box30328_10_gram300 : Tree 12 := .close 56 0x80738762805272a082b6a253825386a0531032108073a8538753a372a8b031708230713053103210a8b753b7b07380738753a67231726072b3a072a0531053b7a0b571a53172b052a051a1b0b3a0b2a072a032a071303120a0b5b073a3723172b052a051a1b0b3a0b2a072a032a02150
private theorem box30328_10_gram300_checked : box30328_10_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram299_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram300_run (by decide +kernel)

private def box30328_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram299_right.bind (run row30328Orientation.signs 32 0x7063605263b8658786758730652060736372805263b882b686a0a8538253a6726052a8b065b08230a8b7a3b7a0b580738753605265b0b3a032a065205310a3b753b73172b0526052a051a1b0b3a0b2a0a0b571a5b0a56572a372b052a051a1b0b2a072a032a0a0b52150))).map Grid.toRows)
private def box30328_10_gram301_run0 : Option (Grid 12) := box30328_10_gram301_run0Rows.map Grid.ofRows
private theorem box30328_10_gram301_run0_eq : (box30328_10_gram299_right.bind (run row30328Orientation.signs 32 0x7063605263b8658786758730652060736372805263b882b686a0a8538253a6726052a8b065b08230a8b7a3b7a0b580738753605265b0b3a032a065205310a3b753b73172b0526052a051a1b0b3a0b2a0a0b571a5b0a56572a372b052a051a1b0b2a072a032a0a0b52150)) = box30328_10_gram301_run0 := by decide +kernel

private def box30328_10_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram301_run0.bind (run row30328Orientation.signs 21 0x7063605263b8658786758730652060736372805263b882b686a0a8538253a6726052a8b065b08230a8b7))).map Grid.toRows)
private def box30328_10_gram301_run32 : Option (Grid 12) := box30328_10_gram301_run32Rows.map Grid.ofRows
private theorem box30328_10_gram301_run32_eq : (box30328_10_gram301_run0.bind (run row30328Orientation.signs 21 0x7063605263b8658786758730652060736372805263b882b686a0a8538253a6726052a8b065b08230a8b7)) = box30328_10_gram301_run32 := by decide +kernel

private theorem box30328_10_gram301_run : box30328_10_gram299_right.bind (run row30328Orientation.signs 53 0x7063605263b8658786758730652060736372805263b882b686a0a8538253a6726052a8b065b08230a8b7a3b7a0b580738753605265b0b3a032a065205310a3b753b73172b0526052a051a1b0b3a0b2a0a0b571a5b0a56572a372b052a051a1b0b2a072a032a0a0b52150) = box30328_10_gram301_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x7063605263b8658786758730652060736372805263b882b686a0a8538253a6726052a8b065b08230a8b7a3b7a0b580738753605265b0b3a032a065205310a3b753b73172b0526052a051a1b0b3a0b2a0a0b571a5b0a56572a372b052a051a1b0b2a072a032a0a0b52150 box30328_10_gram301_run0_eq (box30328_10_gram301_run32_eq)

def box30328_10_gram301 : Tree 12 := .close 53 0x7063605263b8658786758730652060736372805263b882b686a0a8538253a6726052a8b065b08230a8b7a3b7a0b580738753605265b0b3a032a065205310a3b753b73172b0526052a051a1b0b3a0b2a0a0b571a5b0a56572a372b052a051a1b0b2a072a032a0a0b52150
private theorem box30328_10_gram301_checked : box30328_10_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram299_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram301_run (by decide +kernel)

def box30328_10_gram299 : Tree 12 := .split 58 0xa0b571a5b073b052a1b0b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (147433459880093) box30328_10_gram300 box30328_10_gram301
private theorem box30328_10_gram299_checked : box30328_10_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram298_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram299_run box30328_10_gram299_left_eq box30328_10_gram299_right_eq box30328_10_gram300_checked box30328_10_gram301_checked

private def box30328_10_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram298_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58675807365b765a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_10_gram302_run0 : Option (Grid 12) := box30328_10_gram302_run0Rows.map Grid.ofRows
private theorem box30328_10_gram302_run0_eq : (box30328_10_gram298_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58675807365b765a7b3a7b0a787b5ba75)) = box30328_10_gram302_run0 := by decide +kernel

private theorem box30328_10_gram302_run : box30328_10_gram298_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58675807365b765a7b3a7b0a787b5ba75) = box30328_10_gram302_run0 :=
  box30328_10_gram302_run0_eq

private def box30328_10_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram302_run0 0 0 0 5 (147433459880093) false).map Grid.toRows)
private def box30328_10_gram302_left : Option (Grid 12) := box30328_10_gram302_leftRows.map Grid.ofRows
private theorem box30328_10_gram302_left_eq : splitChild? row30328Orientation.signs box30328_10_gram302_run0 0 0 0 5 (147433459880093) false = box30328_10_gram302_left := by decide +kernel

private def box30328_10_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram302_run0 0 0 0 5 (147433459880093) true).map Grid.toRows)
private def box30328_10_gram302_right : Option (Grid 12) := box30328_10_gram302_rightRows.map Grid.ofRows
private theorem box30328_10_gram302_right_eq : splitChild? row30328Orientation.signs box30328_10_gram302_run0 0 0 0 5 (147433459880093) true = box30328_10_gram302_right := by decide +kernel

private def box30328_10_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram302_left.bind (run row30328Orientation.signs 7 0x312071a572a0a1b7a0b571202150))).map Grid.toRows)
private def box30328_10_gram303_run0 : Option (Grid 12) := box30328_10_gram303_run0Rows.map Grid.ofRows
private theorem box30328_10_gram303_run0_eq : (box30328_10_gram302_left.bind (run row30328Orientation.signs 7 0x312071a572a0a1b7a0b571202150)) = box30328_10_gram303_run0 := by decide +kernel

private theorem box30328_10_gram303_run : box30328_10_gram302_left.bind (run row30328Orientation.signs 7 0x312071a572a0a1b7a0b571202150) = box30328_10_gram303_run0 :=
  box30328_10_gram303_run0_eq

private def box30328_10_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram303_run0 0 0 0 7 (124078931581473) false).map Grid.toRows)
private def box30328_10_gram303_left : Option (Grid 12) := box30328_10_gram303_leftRows.map Grid.ofRows
private theorem box30328_10_gram303_left_eq : splitChild? row30328Orientation.signs box30328_10_gram303_run0 0 0 0 7 (124078931581473) false = box30328_10_gram303_left := by decide +kernel

private def box30328_10_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram303_run0 0 0 0 7 (124078931581473) true).map Grid.toRows)
private def box30328_10_gram303_right : Option (Grid 12) := box30328_10_gram303_rightRows.map Grid.ofRows
private theorem box30328_10_gram303_right_eq : splitChild? row30328Orientation.signs box30328_10_gram303_run0 0 0 0 7 (124078931581473) true = box30328_10_gram303_right := by decide +kernel

private def box30328_10_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram303_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17272a07120))).map Grid.toRows)
private def box30328_10_gram304_run0 : Option (Grid 12) := box30328_10_gram304_run0Rows.map Grid.ofRows
private theorem box30328_10_gram304_run0_eq : (box30328_10_gram303_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17272a07120)) = box30328_10_gram304_run0 := by decide +kernel

private theorem box30328_10_gram304_run : box30328_10_gram303_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17272a07120) = box30328_10_gram304_run0 :=
  box30328_10_gram304_run0_eq

def box30328_10_gram304 : Tree 12 := .close 10 0x51707150713031723270721071a5a17272a07120
private theorem box30328_10_gram304_checked : box30328_10_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram303_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram304_run (by decide +kernel)

private def box30328_10_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram303_right.bind (run row30328Orientation.signs 32 0x85638653657263727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230))).map Grid.toRows)
private def box30328_10_gram305_run0 : Option (Grid 12) := box30328_10_gram305_run0Rows.map Grid.ofRows
private theorem box30328_10_gram305_run0_eq : (box30328_10_gram303_right.bind (run row30328Orientation.signs 32 0x85638653657263727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230)) = box30328_10_gram305_run0 := by decide +kernel

private def box30328_10_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram305_run0.bind (run row30328Orientation.signs 2 0x85638653))).map Grid.toRows)
private def box30328_10_gram305_run32 : Option (Grid 12) := box30328_10_gram305_run32Rows.map Grid.ofRows
private theorem box30328_10_gram305_run32_eq : (box30328_10_gram305_run0.bind (run row30328Orientation.signs 2 0x85638653)) = box30328_10_gram305_run32 := by decide +kernel

private theorem box30328_10_gram305_run : box30328_10_gram303_right.bind (run row30328Orientation.signs 34 0x85638653657263727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230) = box30328_10_gram305_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x85638653657263727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230 box30328_10_gram305_run0_eq (box30328_10_gram305_run32_eq)

def box30328_10_gram305 : Tree 12 := .close 34 0x85638653657263727632653272a032a0531063b831b753a7a2b5b3a5b1a571a58675b2756572a372a172a07272a032a071205310b210b0a7a073a3723172a07232707230
private theorem box30328_10_gram305_checked : box30328_10_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram303_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram305_run (by decide +kernel)

def box30328_10_gram303 : Tree 12 := .split 7 0x312071a572a0a1b7a0b571202150 0 7 (124078931581473) box30328_10_gram304 box30328_10_gram305
private theorem box30328_10_gram303_checked : box30328_10_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram302_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram303_run box30328_10_gram303_left_eq box30328_10_gram303_right_eq box30328_10_gram304_checked box30328_10_gram305_checked

private def box30328_10_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram302_right.bind (run row30328Orientation.signs 32 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a086507120a0b571a5b0a5a372a152b052605232702150))).map Grid.toRows)
private def box30328_10_gram306_run0 : Option (Grid 12) := box30328_10_gram306_run0Rows.map Grid.ofRows
private theorem box30328_10_gram306_run0_eq : (box30328_10_gram302_right.bind (run row30328Orientation.signs 32 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a086507120a0b571a5b0a5a372a152b052605232702150)) = box30328_10_gram306_run0 := by decide +kernel

private def box30328_10_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram306_run0.bind (run row30328Orientation.signs 32 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a0))).map Grid.toRows)
private def box30328_10_gram306_run32 : Option (Grid 12) := box30328_10_gram306_run32Rows.map Grid.ofRows
private theorem box30328_10_gram306_run32_eq : (box30328_10_gram306_run0.bind (run row30328Orientation.signs 32 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a0)) = box30328_10_gram306_run32 := by decide +kernel

private def box30328_10_gram306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram306_run32.bind (run row30328Orientation.signs 32 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130))).map Grid.toRows)
private def box30328_10_gram306_run64 : Option (Grid 12) := box30328_10_gram306_run64Rows.map Grid.ofRows
private theorem box30328_10_gram306_run64_eq : (box30328_10_gram306_run32.bind (run row30328Orientation.signs 32 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130)) = box30328_10_gram306_run64 := by decide +kernel

private def box30328_10_gram306_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram306_run64.bind (run row30328Orientation.signs 32 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172))).map Grid.toRows)
private def box30328_10_gram306_run96 : Option (Grid 12) := box30328_10_gram306_run96Rows.map Grid.ofRows
private theorem box30328_10_gram306_run96_eq : (box30328_10_gram306_run64.bind (run row30328Orientation.signs 32 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172)) = box30328_10_gram306_run96 := by decide +kernel

private def box30328_10_gram306_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram306_run96.bind (run row30328Orientation.signs 15 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7))).map Grid.toRows)
private def box30328_10_gram306_run128 : Option (Grid 12) := box30328_10_gram306_run128Rows.map Grid.ofRows
private theorem box30328_10_gram306_run128_eq : (box30328_10_gram306_run96.bind (run row30328Orientation.signs 15 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7)) = box30328_10_gram306_run128 := by decide +kernel

private theorem box30328_10_gram306_run : box30328_10_gram302_right.bind (run row30328Orientation.signs 143 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a086507120a0b571a5b0a5a372a152b052605232702150) = box30328_10_gram306_run128 :=
  run_from_eq row30328Orientation.signs 32 111 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a086507120a0b571a5b0a5a372a152b052605232702150 box30328_10_gram306_run0_eq (run_from_eq row30328Orientation.signs 32 79 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a0 box30328_10_gram306_run32_eq (run_from_eq row30328Orientation.signs 32 47 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130 box30328_10_gram306_run64_eq (run_from_eq row30328Orientation.signs 32 15 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172 box30328_10_gram306_run96_eq (box30328_10_gram306_run128_eq))))

private def box30328_10_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram306_run128 0 0 0 7 (124078931581473) false).map Grid.toRows)
private def box30328_10_gram306_left : Option (Grid 12) := box30328_10_gram306_leftRows.map Grid.ofRows
private theorem box30328_10_gram306_left_eq : splitChild? row30328Orientation.signs box30328_10_gram306_run128 0 0 0 7 (124078931581473) false = box30328_10_gram306_left := by decide +kernel

private def box30328_10_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram306_run128 0 0 0 7 (124078931581473) true).map Grid.toRows)
private def box30328_10_gram306_right : Option (Grid 12) := box30328_10_gram306_rightRows.map Grid.ofRows
private theorem box30328_10_gram306_right_eq : splitChild? row30328Orientation.signs box30328_10_gram306_run128 0 0 0 7 (124078931581473) true = box30328_10_gram306_right := by decide +kernel

private def box30328_10_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram306_left.bind (run row30328Orientation.signs 26 0x6583538263727632653272a05310321063b853b7a0b782b6a2b572b5b3a58675b27582536572a372b052b27172a032a031705310))).map Grid.toRows)
private def box30328_10_gram307_run0 : Option (Grid 12) := box30328_10_gram307_run0Rows.map Grid.ofRows
private theorem box30328_10_gram307_run0_eq : (box30328_10_gram306_left.bind (run row30328Orientation.signs 26 0x6583538263727632653272a05310321063b853b7a0b782b6a2b572b5b3a58675b27582536572a372b052b27172a032a031705310)) = box30328_10_gram307_run0 := by decide +kernel

private theorem box30328_10_gram307_run : box30328_10_gram306_left.bind (run row30328Orientation.signs 26 0x6583538263727632653272a05310321063b853b7a0b782b6a2b572b5b3a58675b27582536572a372b052b27172a032a031705310) = box30328_10_gram307_run0 :=
  box30328_10_gram307_run0_eq

def box30328_10_gram307 : Tree 12 := .close 26 0x6583538263727632653272a05310321063b853b7a0b782b6a2b572b5b3a58675b27582536572a372b052b27172a032a031705310
private theorem box30328_10_gram307_checked : box30328_10_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram306_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram307_run (by decide +kernel)

private def box30328_10_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram306_right.bind (run row30328Orientation.signs 32 0x852082b680b6b2656583b073607386538253657263726072b052b27172a0b370b3105310321063b853b7a2b5b3a5b1a5a1758673b073a0738073a372a072b052b27172a032a06370317072307130b3105310))).map Grid.toRows)
private def box30328_10_gram308_run0 : Option (Grid 12) := box30328_10_gram308_run0Rows.map Grid.ofRows
private theorem box30328_10_gram308_run0_eq : (box30328_10_gram306_right.bind (run row30328Orientation.signs 32 0x852082b680b6b2656583b073607386538253657263726072b052b27172a0b370b3105310321063b853b7a2b5b3a5b1a5a1758673b073a0738073a372a072b052b27172a032a06370317072307130b3105310)) = box30328_10_gram308_run0 := by decide +kernel

private def box30328_10_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram308_run0.bind (run row30328Orientation.signs 9 0x852082b680b6b2656583b073607386538253))).map Grid.toRows)
private def box30328_10_gram308_run32 : Option (Grid 12) := box30328_10_gram308_run32Rows.map Grid.ofRows
private theorem box30328_10_gram308_run32_eq : (box30328_10_gram308_run0.bind (run row30328Orientation.signs 9 0x852082b680b6b2656583b073607386538253)) = box30328_10_gram308_run32 := by decide +kernel

private theorem box30328_10_gram308_run : box30328_10_gram306_right.bind (run row30328Orientation.signs 41 0x852082b680b6b2656583b073607386538253657263726072b052b27172a0b370b3105310321063b853b7a2b5b3a5b1a5a1758673b073a0738073a372a072b052b27172a032a06370317072307130b3105310) = box30328_10_gram308_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x852082b680b6b2656583b073607386538253657263726072b052b27172a0b370b3105310321063b853b7a2b5b3a5b1a5a1758673b073a0738073a372a072b052b27172a032a06370317072307130b3105310 box30328_10_gram308_run0_eq (box30328_10_gram308_run32_eq)

def box30328_10_gram308 : Tree 12 := .close 41 0x852082b680b6b2656583b073607386538253657263726072b052b27172a0b370b3105310321063b853b7a2b5b3a5b1a5a1758673b073a0738073a372a072b052b27172a032a06370317072307130b3105310
private theorem box30328_10_gram308_checked : box30328_10_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram306_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram308_run (by decide +kernel)

def box30328_10_gram306 : Tree 12 := .split 143 0x63b8a3b7a2b5a0b571a5b0733172b052b271b3a072a032a07130a3b753b7a1b7a0b5b1a571a5b0733172b052b271b3a072a032a07130a3b7a1b7a0b5b1a571a5b073a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a0825082307130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b073a372a1723172b052b3a0b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a086507120a0b571a5b0a5a372a152b052605232702150 0 7 (124078931581473) box30328_10_gram307 box30328_10_gram308
private theorem box30328_10_gram306_checked : box30328_10_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram302_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram306_run box30328_10_gram306_left_eq box30328_10_gram306_right_eq box30328_10_gram307_checked box30328_10_gram308_checked

def box30328_10_gram302 : Tree 12 := .split 11 0xb2a772a0a0b58675807365b765a7b3a7b0a787b5ba75 0 5 (147433459880093) box30328_10_gram303 box30328_10_gram306
private theorem box30328_10_gram302_checked : box30328_10_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram298_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram302_run box30328_10_gram302_left_eq box30328_10_gram302_right_eq box30328_10_gram303_checked box30328_10_gram306_checked

def box30328_10_gram298 : Tree 12 := .split 3 0x6372327072a0 5 7 (-139057128377980) box30328_10_gram299 box30328_10_gram302
private theorem box30328_10_gram298_checked : box30328_10_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram297_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram298_run box30328_10_gram298_left_eq box30328_10_gram298_right_eq box30328_10_gram299_checked box30328_10_gram302_checked

private def box30328_10_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram297_right.bind (run row30328Orientation.signs 14 0x6572a07272a0a07272a0a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_10_gram309_run0 : Option (Grid 12) := box30328_10_gram309_run0Rows.map Grid.ofRows
private theorem box30328_10_gram309_run0_eq : (box30328_10_gram297_right.bind (run row30328Orientation.signs 14 0x6572a07272a0a07272a0a07272a06372a07272a0a073807332707230)) = box30328_10_gram309_run0 := by decide +kernel

private theorem box30328_10_gram309_run : box30328_10_gram297_right.bind (run row30328Orientation.signs 14 0x6572a07272a0a07272a0a07272a06372a07272a0a073807332707230) = box30328_10_gram309_run0 :=
  box30328_10_gram309_run0_eq

private def box30328_10_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram309_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram309_left : Option (Grid 12) := box30328_10_gram309_leftRows.map Grid.ofRows
private theorem box30328_10_gram309_left_eq : splitChild? row30328Orientation.signs box30328_10_gram309_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram309_left := by decide +kernel

private def box30328_10_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram309_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram309_right : Option (Grid 12) := box30328_10_gram309_rightRows.map Grid.ofRows
private theorem box30328_10_gram309_right_eq : splitChild? row30328Orientation.signs box30328_10_gram309_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram309_right := by decide +kernel

private def box30328_10_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram309_left.bind (run row30328Orientation.signs 24 0x852082b680b6807387b086b086a0b2a0a8b7a0b58073b0526052a8b087b0b2a0b2a7b0a7a0b5b0a5ba75b075a6726572))).map Grid.toRows)
private def box30328_10_gram310_run0 : Option (Grid 12) := box30328_10_gram310_run0Rows.map Grid.ofRows
private theorem box30328_10_gram310_run0_eq : (box30328_10_gram309_left.bind (run row30328Orientation.signs 24 0x852082b680b6807387b086b086a0b2a0a8b7a0b58073b0526052a8b087b0b2a0b2a7b0a7a0b5b0a5ba75b075a6726572)) = box30328_10_gram310_run0 := by decide +kernel

private theorem box30328_10_gram310_run : box30328_10_gram309_left.bind (run row30328Orientation.signs 24 0x852082b680b6807387b086b086a0b2a0a8b7a0b58073b0526052a8b087b0b2a0b2a7b0a7a0b5b0a5ba75b075a6726572) = box30328_10_gram310_run0 :=
  box30328_10_gram310_run0_eq

def box30328_10_gram310 : Tree 12 := .close 24 0x852082b680b6807387b086b086a0b2a0a8b7a0b58073b0526052a8b087b0b2a0b2a7b0a7a0b5b0a5ba75b075a6726572
private theorem box30328_10_gram310_checked : box30328_10_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram309_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram310_run (by decide +kernel)

private def box30328_10_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram309_right.bind (run row30328Orientation.signs 32 0x87658730652060738052605263b882b686a0b2a082508230b2a7b376a0b58073a6726572b052a8b0b2a072a063703270a8b7b3a7b2a7b0a787b5b0a5ba75a072605272a0))).map Grid.toRows)
private def box30328_10_gram311_run0 : Option (Grid 12) := box30328_10_gram311_run0Rows.map Grid.ofRows
private theorem box30328_10_gram311_run0_eq : (box30328_10_gram309_right.bind (run row30328Orientation.signs 32 0x87658730652060738052605263b882b686a0b2a082508230b2a7b376a0b58073a6726572b052a8b0b2a072a063703270a8b7b3a7b2a7b0a787b5b0a5ba75a072605272a0)) = box30328_10_gram311_run0 := by decide +kernel

private def box30328_10_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram311_run0.bind (run row30328Orientation.signs 2 0x87658730))).map Grid.toRows)
private def box30328_10_gram311_run32 : Option (Grid 12) := box30328_10_gram311_run32Rows.map Grid.ofRows
private theorem box30328_10_gram311_run32_eq : (box30328_10_gram311_run0.bind (run row30328Orientation.signs 2 0x87658730)) = box30328_10_gram311_run32 := by decide +kernel

private theorem box30328_10_gram311_run : box30328_10_gram309_right.bind (run row30328Orientation.signs 34 0x87658730652060738052605263b882b686a0b2a082508230b2a7b376a0b58073a6726572b052a8b0b2a072a063703270a8b7b3a7b2a7b0a787b5b0a5ba75a072605272a0) = box30328_10_gram311_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x87658730652060738052605263b882b686a0b2a082508230b2a7b376a0b58073a6726572b052a8b0b2a072a063703270a8b7b3a7b2a7b0a787b5b0a5ba75a072605272a0 box30328_10_gram311_run0_eq (box30328_10_gram311_run32_eq)

def box30328_10_gram311 : Tree 12 := .close 34 0x87658730652060738052605263b882b686a0b2a082508230b2a7b376a0b58073a6726572b052a8b0b2a072a063703270a8b7b3a7b2a7b0a787b5b0a5ba75a072605272a0
private theorem box30328_10_gram311_checked : box30328_10_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram309_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram311_run (by decide +kernel)

def box30328_10_gram309 : Tree 12 := .split 14 0x6572a07272a0a07272a0a07272a06372a07272a0a073807332707230 5 7 (-139057128377980) box30328_10_gram310 box30328_10_gram311
private theorem box30328_10_gram309_checked : box30328_10_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram297_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram309_run box30328_10_gram309_left_eq box30328_10_gram309_right_eq box30328_10_gram310_checked box30328_10_gram311_checked

def box30328_10_gram297 : Tree 12 := .split 1 0xa0b5 0 7 (135756195730783) box30328_10_gram298 box30328_10_gram309
theorem box30328_10_gram297_checked : box30328_10_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram283_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram297_run box30328_10_gram297_left_eq box30328_10_gram297_right_eq box30328_10_gram298_checked box30328_10_gram309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
