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
private def box30328_22_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram181_right.bind (run row30328Orientation.signs 3 0x615240512150))).map Grid.toRows)
private def box30328_22_gram195_run0 : Option (Grid 12) := box30328_22_gram195_run0Rows.map Grid.ofRows
private theorem box30328_22_gram195_run0_eq : (box30328_22_gram181_right.bind (run row30328Orientation.signs 3 0x615240512150)) = box30328_22_gram195_run0 := by decide +kernel

private theorem box30328_22_gram195_run : box30328_22_gram181_right.bind (run row30328Orientation.signs 3 0x615240512150) = box30328_22_gram195_run0 :=
  box30328_22_gram195_run0_eq

private def box30328_22_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram195_run0 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram195_left : Option (Grid 12) := box30328_22_gram195_leftRows.map Grid.ofRows
private theorem box30328_22_gram195_left_eq : splitChild? row30328Orientation.signs box30328_22_gram195_run0 0 0 5 7 (-187146056203559) false = box30328_22_gram195_left := by decide +kernel

private def box30328_22_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram195_run0 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram195_right : Option (Grid 12) := box30328_22_gram195_rightRows.map Grid.ofRows
private theorem box30328_22_gram195_right_eq : splitChild? row30328Orientation.signs box30328_22_gram195_run0 0 0 5 7 (-187146056203559) true = box30328_22_gram195_right := by decide +kernel

private def box30328_22_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram195_left.bind (run row30328Orientation.signs 14 0x72b571a574b1a1b0b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram196_run0 : Option (Grid 12) := box30328_22_gram196_run0Rows.map Grid.ofRows
private theorem box30328_22_gram196_run0_eq : (box30328_22_gram195_left.bind (run row30328Orientation.signs 14 0x72b571a574b1a1b0b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_22_gram196_run0 := by decide +kernel

private theorem box30328_22_gram196_run : box30328_22_gram195_left.bind (run row30328Orientation.signs 14 0x72b571a574b1a1b0b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_22_gram196_run0 :=
  box30328_22_gram196_run0_eq

private def box30328_22_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram196_run0 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram196_left : Option (Grid 12) := box30328_22_gram196_leftRows.map Grid.ofRows
private theorem box30328_22_gram196_left_eq : splitChild? row30328Orientation.signs box30328_22_gram196_run0 0 0 0 5 (150992513048507) false = box30328_22_gram196_left := by decide +kernel

private def box30328_22_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram196_run0 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram196_right : Option (Grid 12) := box30328_22_gram196_rightRows.map Grid.ofRows
private theorem box30328_22_gram196_right_eq : splitChild? row30328Orientation.signs box30328_22_gram196_run0 0 0 0 5 (150992513048507) true = box30328_22_gram196_right := by decide +kernel

private def box30328_22_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram196_left.bind (run row30328Orientation.signs 10 0x637271b0b3a032a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_22_gram197_run0 : Option (Grid 12) := box30328_22_gram197_run0Rows.map Grid.ofRows
private theorem box30328_22_gram197_run0_eq : (box30328_22_gram196_left.bind (run row30328Orientation.signs 10 0x637271b0b3a032a0a370a0b5b0a5b052a0512150)) = box30328_22_gram197_run0 := by decide +kernel

private theorem box30328_22_gram197_run : box30328_22_gram196_left.bind (run row30328Orientation.signs 10 0x637271b0b3a032a0a370a0b5b0a5b052a0512150) = box30328_22_gram197_run0 :=
  box30328_22_gram197_run0_eq

private def box30328_22_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram197_run0 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram197_left : Option (Grid 12) := box30328_22_gram197_leftRows.map Grid.ofRows
private theorem box30328_22_gram197_left_eq : splitChild? row30328Orientation.signs box30328_22_gram197_run0 0 0 0 7 (82539853424829) false = box30328_22_gram197_left := by decide +kernel

private def box30328_22_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram197_run0 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram197_right : Option (Grid 12) := box30328_22_gram197_rightRows.map Grid.ofRows
private theorem box30328_22_gram197_right_eq : splitChild? row30328Orientation.signs box30328_22_gram197_run0 0 0 0 7 (82539853424829) true = box30328_22_gram197_right := by decide +kernel

private def box30328_22_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram197_left.bind (run row30328Orientation.signs 32 0xb0646052b4714071746140517460546064a9658774836073617260726532408172a0a480a8706370a8508730813063b8807360738653a2538052653287b0a6b063b882b686538052653263b882b686538253607286a072a082308073a85387535310321043b853b765b071b0b370a3706370317031b7a0b5b0a565b2a6726072b27171b072a0ba70))).map Grid.toRows)
private def box30328_22_gram198_run0 : Option (Grid 12) := box30328_22_gram198_run0Rows.map Grid.ofRows
private theorem box30328_22_gram198_run0_eq : (box30328_22_gram197_left.bind (run row30328Orientation.signs 32 0xb0646052b4714071746140517460546064a9658774836073617260726532408172a0a480a8706370a8508730813063b8807360738653a2538052653287b0a6b063b882b686538052653263b882b686538253607286a072a082308073a85387535310321043b853b765b071b0b370a3706370317031b7a0b5b0a565b2a6726072b27171b072a0ba70)) = box30328_22_gram198_run0 := by decide +kernel

private def box30328_22_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram198_run0.bind (run row30328Orientation.signs 32 0xb0646052b4714071746140517460546064a9658774836073617260726532408172a0a480a8706370a8508730813063b8807360738653a2538052653287b0a6b063b882b686538052))).map Grid.toRows)
private def box30328_22_gram198_run32 : Option (Grid 12) := box30328_22_gram198_run32Rows.map Grid.ofRows
private theorem box30328_22_gram198_run32_eq : (box30328_22_gram198_run0.bind (run row30328Orientation.signs 32 0xb0646052b4714071746140517460546064a9658774836073617260726532408172a0a480a8706370a8508730813063b8807360738653a2538052653287b0a6b063b882b686538052)) = box30328_22_gram198_run32 := by decide +kernel

private def box30328_22_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram198_run32.bind (run row30328Orientation.signs 4 0xb0646052b4714071))).map Grid.toRows)
private def box30328_22_gram198_run64 : Option (Grid 12) := box30328_22_gram198_run64Rows.map Grid.ofRows
private theorem box30328_22_gram198_run64_eq : (box30328_22_gram198_run32.bind (run row30328Orientation.signs 4 0xb0646052b4714071)) = box30328_22_gram198_run64 := by decide +kernel

private theorem box30328_22_gram198_run : box30328_22_gram197_left.bind (run row30328Orientation.signs 68 0xb0646052b4714071746140517460546064a9658774836073617260726532408172a0a480a8706370a8508730813063b8807360738653a2538052653287b0a6b063b882b686538052653263b882b686538253607286a072a082308073a85387535310321043b853b765b071b0b370a3706370317031b7a0b5b0a565b2a6726072b27171b072a0ba70) = box30328_22_gram198_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0xb0646052b4714071746140517460546064a9658774836073617260726532408172a0a480a8706370a8508730813063b8807360738653a2538052653287b0a6b063b882b686538052653263b882b686538253607286a072a082308073a85387535310321043b853b765b071b0b370a3706370317031b7a0b5b0a565b2a6726072b27171b072a0ba70 box30328_22_gram198_run0_eq (run_from_eq row30328Orientation.signs 32 4 0xb0646052b4714071746140517460546064a9658774836073617260726532408172a0a480a8706370a8508730813063b8807360738653a2538052653287b0a6b063b882b686538052 box30328_22_gram198_run32_eq (box30328_22_gram198_run64_eq))

def box30328_22_gram198 : Tree 12 := .close 68 0xb0646052b4714071746140517460546064a9658774836073617260726532408172a0a480a8706370a8508730813063b8807360738653a2538052653287b0a6b063b882b686538052653263b882b686538253607286a072a082308073a85387535310321043b853b765b071b0b370a3706370317031b7a0b5b0a565b2a6726072b27171b072a0ba70
private theorem box30328_22_gram198_checked : box30328_22_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram197_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram198_run (by decide +kernel)

private theorem box30328_22_gram199_run : box30328_22_gram197_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram197_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram197_right

private def box30328_22_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram197_right 0 0 5 7 (-197591226135900) false).map Grid.toRows)
private def box30328_22_gram199_left : Option (Grid 12) := box30328_22_gram199_leftRows.map Grid.ofRows
private theorem box30328_22_gram199_left_eq : splitChild? row30328Orientation.signs box30328_22_gram197_right 0 0 5 7 (-197591226135900) false = box30328_22_gram199_left := by decide +kernel

private def box30328_22_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram197_right 0 0 5 7 (-197591226135900) true).map Grid.toRows)
private def box30328_22_gram199_right : Option (Grid 12) := box30328_22_gram199_rightRows.map Grid.ofRows
private theorem box30328_22_gram199_right_eq : splitChild? row30328Orientation.signs box30328_22_gram197_right 0 0 5 7 (-197591226135900) true = box30328_22_gram199_right := by decide +kernel

private def box30328_22_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram199_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram200_run0 : Option (Grid 12) := box30328_22_gram200_run0Rows.map Grid.ofRows
private theorem box30328_22_gram200_run0_eq : (box30328_22_gram199_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram200_run0 := by decide +kernel

private theorem box30328_22_gram200_run : box30328_22_gram199_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram200_run0 :=
  box30328_22_gram200_run0_eq

def box30328_22_gram200 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram200_checked : box30328_22_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram199_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram200_run (by decide +kernel)

private def box30328_22_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram199_right.bind (run row30328Orientation.signs 32 0x807387628052825085208276807382538672876280528732853282b68653825363a26372a6b065b086a05310321053b7a85365b2a672a372607282a072a032a0b370a3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_22_gram201_run0 : Option (Grid 12) := box30328_22_gram201_run0Rows.map Grid.ofRows
private theorem box30328_22_gram201_run0_eq : (box30328_22_gram199_right.bind (run row30328Orientation.signs 32 0x807387628052825085208276807382538672876280528732853282b68653825363a26372a6b065b086a05310321053b7a85365b2a672a372607282a072a032a0b370a3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370)) = box30328_22_gram201_run0 := by decide +kernel

private def box30328_22_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram201_run0.bind (run row30328Orientation.signs 15 0x807387628052825085208276807382538672876280528732853282b68653))).map Grid.toRows)
private def box30328_22_gram201_run32 : Option (Grid 12) := box30328_22_gram201_run32Rows.map Grid.ofRows
private theorem box30328_22_gram201_run32_eq : (box30328_22_gram201_run0.bind (run row30328Orientation.signs 15 0x807387628052825085208276807382538672876280528732853282b68653)) = box30328_22_gram201_run32 := by decide +kernel

private theorem box30328_22_gram201_run : box30328_22_gram199_right.bind (run row30328Orientation.signs 47 0x807387628052825085208276807382538672876280528732853282b68653825363a26372a6b065b086a05310321053b7a85365b2a672a372607282a072a032a0b370a3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370) = box30328_22_gram201_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x807387628052825085208276807382538672876280528732853282b68653825363a26372a6b065b086a05310321053b7a85365b2a672a372607282a072a032a0b370a3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370 box30328_22_gram201_run0_eq (box30328_22_gram201_run32_eq)

def box30328_22_gram201 : Tree 12 := .close 47 0x807387628052825085208276807382538672876280528732853282b68653825363a26372a6b065b086a05310321053b7a85365b2a672a372607282a072a032a0b370a3703170b250823031b772b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_22_gram201_checked : box30328_22_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram199_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram201_run (by decide +kernel)

def box30328_22_gram199 : Tree 12 := .split 0 0x0 5 7 (-197591226135900) box30328_22_gram200 box30328_22_gram201
private theorem box30328_22_gram199_checked : box30328_22_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram197_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram199_run box30328_22_gram199_left_eq box30328_22_gram199_right_eq box30328_22_gram200_checked box30328_22_gram201_checked

def box30328_22_gram197 : Tree 12 := .split 10 0x637271b0b3a032a0a370a0b5b0a5b052a0512150 0 7 (82539853424829) box30328_22_gram198 box30328_22_gram199
private theorem box30328_22_gram197_checked : box30328_22_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram197_run box30328_22_gram197_left_eq box30328_22_gram197_right_eq box30328_22_gram198_checked box30328_22_gram199_checked

private def box30328_22_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram196_right.bind (run row30328Orientation.signs 15 0xb3a0a3706372a051a1b032a0a370ba504210a0b5b0a5b052a05140512150))).map Grid.toRows)
private def box30328_22_gram202_run0 : Option (Grid 12) := box30328_22_gram202_run0Rows.map Grid.ofRows
private theorem box30328_22_gram202_run0_eq : (box30328_22_gram196_right.bind (run row30328Orientation.signs 15 0xb3a0a3706372a051a1b032a0a370ba504210a0b5b0a5b052a05140512150)) = box30328_22_gram202_run0 := by decide +kernel

private theorem box30328_22_gram202_run : box30328_22_gram196_right.bind (run row30328Orientation.signs 15 0xb3a0a3706372a051a1b032a0a370ba504210a0b5b0a5b052a05140512150) = box30328_22_gram202_run0 :=
  box30328_22_gram202_run0_eq

private def box30328_22_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram202_run0 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram202_left : Option (Grid 12) := box30328_22_gram202_leftRows.map Grid.ofRows
private theorem box30328_22_gram202_left_eq : splitChild? row30328Orientation.signs box30328_22_gram202_run0 0 0 0 7 (82539853424829) false = box30328_22_gram202_left := by decide +kernel

private def box30328_22_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram202_run0 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram202_right : Option (Grid 12) := box30328_22_gram202_rightRows.map Grid.ofRows
private theorem box30328_22_gram202_right_eq : splitChild? row30328Orientation.signs box30328_22_gram202_run0 0 0 0 7 (82539853424829) true = box30328_22_gram202_right := by decide +kernel

private def box30328_22_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram202_left.bind (run row30328Orientation.signs 32 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5748380736073a253b0528052a05187b0a6b0a1b0b2a0a480a870a3706370a850873063b843b882b6b0a586536172607280526532a051a1b063b882b6a0b58653b052b2a072a063b8867380738753a253825365a082a0531032108073a8538753a6b065b0637031708230312053b78073607287b071b072a032a0b370a3705370))).map Grid.toRows)
private def box30328_22_gram203_run0 : Option (Grid 12) := box30328_22_gram203_run0Rows.map Grid.ofRows
private theorem box30328_22_gram203_run0_eq : (box30328_22_gram202_left.bind (run row30328Orientation.signs 32 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5748380736073a253b0528052a05187b0a6b0a1b0b2a0a480a870a3706370a850873063b843b882b6b0a586536172607280526532a051a1b063b882b6a0b58653b052b2a072a063b8867380738753a253825365a082a0531032108073a8538753a6b065b0637031708230312053b78073607287b071b072a032a0b370a3705370)) = box30328_22_gram203_run0 := by decide +kernel

private def box30328_22_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram203_run0.bind (run row30328Orientation.signs 32 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5748380736073a253b0528052a05187b0a6b0a1b0b2a0a480a870a3706370a850873063b843b882b6b0a586536172607280526532a051a1b063b882b6a0b58653))).map Grid.toRows)
private def box30328_22_gram203_run32 : Option (Grid 12) := box30328_22_gram203_run32Rows.map Grid.ofRows
private theorem box30328_22_gram203_run32_eq : (box30328_22_gram203_run0.bind (run row30328Orientation.signs 32 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5748380736073a253b0528052a05187b0a6b0a1b0b2a0a480a870a3706370a850873063b843b882b6b0a586536172607280526532a051a1b063b882b6a0b58653)) = box30328_22_gram203_run32 := by decide +kernel

private def box30328_22_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram203_run32.bind (run row30328Orientation.signs 23 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5))).map Grid.toRows)
private def box30328_22_gram203_run64 : Option (Grid 12) := box30328_22_gram203_run64Rows.map Grid.ofRows
private theorem box30328_22_gram203_run64_eq : (box30328_22_gram203_run32.bind (run row30328Orientation.signs 23 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5)) = box30328_22_gram203_run64 := by decide +kernel

private theorem box30328_22_gram203_run : box30328_22_gram202_left.bind (run row30328Orientation.signs 87 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5748380736073a253b0528052a05187b0a6b0a1b0b2a0a480a870a3706370a850873063b843b882b6b0a586536172607280526532a051a1b063b882b6a0b58653b052b2a072a063b8867380738753a253825365a082a0531032108073a8538753a6b065b0637031708230312053b78073607287b071b072a032a0b370a3705370) = box30328_22_gram203_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5748380736073a253b0528052a05187b0a6b0a1b0b2a0a480a870a3706370a850873063b843b882b6b0a586536172607280526532a051a1b063b882b6a0b58653b052b2a072a063b8867380738753a253825365a082a0531032108073a8538753a6b065b0637031708230312053b78073607287b071b072a032a0b370a3705370 box30328_22_gram203_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5748380736073a253b0528052a05187b0a6b0a1b0b2a0a480a870a3706370a850873063b843b882b6b0a586536172607280526532a051a1b063b882b6a0b58653 box30328_22_gram203_run32_eq (box30328_22_gram203_run64_eq))

def box30328_22_gram203 : Tree 12 := .close 87 0x42a742b674a5a25354a1b471647154714271746174b0a1b071b061b072a0a4807480a870a370a85064a9a0b5b0a5748380736073a253b0528052a05187b0a6b0a1b0b2a0a480a870a3706370a850873063b843b882b6b0a586536172607280526532a051a1b063b882b6a0b58653b052b2a072a063b8867380738753a253825365a082a0531032108073a8538753a6b065b0637031708230312053b78073607287b071b072a032a0b370a3705370
private theorem box30328_22_gram203_checked : box30328_22_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram203_run (by decide +kernel)

private def box30328_22_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram202_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram204_run0 : Option (Grid 12) := box30328_22_gram204_run0Rows.map Grid.ofRows
private theorem box30328_22_gram204_run0_eq : (box30328_22_gram202_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram204_run0 := by decide +kernel

private theorem box30328_22_gram204_run : box30328_22_gram202_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram204_run0 :=
  box30328_22_gram204_run0_eq

def box30328_22_gram204 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram204_checked : box30328_22_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram204_run (by decide +kernel)

def box30328_22_gram202 : Tree 12 := .split 15 0xb3a0a3706372a051a1b032a0a370ba504210a0b5b0a5b052a05140512150 0 7 (82539853424829) box30328_22_gram203 box30328_22_gram204
private theorem box30328_22_gram202_checked : box30328_22_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram202_run box30328_22_gram202_left_eq box30328_22_gram202_right_eq box30328_22_gram203_checked box30328_22_gram204_checked

def box30328_22_gram196 : Tree 12 := .split 14 0x72b571a574b1a1b0b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (150992513048507) box30328_22_gram197 box30328_22_gram202
private theorem box30328_22_gram196_checked : box30328_22_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram195_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram196_run box30328_22_gram196_left_eq box30328_22_gram196_right_eq box30328_22_gram197_checked box30328_22_gram202_checked

private def box30328_22_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram195_right.bind (run row30328Orientation.signs 27 0x72b571a56372a172b27171b03270712072b571a5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram205_run0 : Option (Grid 12) := box30328_22_gram205_run0Rows.map Grid.ofRows
private theorem box30328_22_gram205_run0_eq : (box30328_22_gram195_right.bind (run row30328Orientation.signs 27 0x72b571a56372a172b27171b03270712072b571a5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_22_gram205_run0 := by decide +kernel

private theorem box30328_22_gram205_run : box30328_22_gram195_right.bind (run row30328Orientation.signs 27 0x72b571a56372a172b27171b03270712072b571a5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_22_gram205_run0 :=
  box30328_22_gram205_run0_eq

private def box30328_22_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram205_run0 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram205_left : Option (Grid 12) := box30328_22_gram205_leftRows.map Grid.ofRows
private theorem box30328_22_gram205_left_eq : splitChild? row30328Orientation.signs box30328_22_gram205_run0 0 0 0 5 (150992513048507) false = box30328_22_gram205_left := by decide +kernel

private def box30328_22_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram205_run0 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram205_right : Option (Grid 12) := box30328_22_gram205_rightRows.map Grid.ofRows
private theorem box30328_22_gram205_right_eq : splitChild? row30328Orientation.signs box30328_22_gram205_run0 0 0 0 5 (150992513048507) true = box30328_22_gram205_right := by decide +kernel

private def box30328_22_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram205_left.bind (run row30328Orientation.signs 28 0x92a6a672a372b071a6b065b071b032a0b410a3723172a072b07171b065a0b3a072a032a0ba704210a372a0726072b052b271b071a0512150))).map Grid.toRows)
private def box30328_22_gram206_run0 : Option (Grid 12) := box30328_22_gram206_run0Rows.map Grid.ofRows
private theorem box30328_22_gram206_run0_eq : (box30328_22_gram205_left.bind (run row30328Orientation.signs 28 0x92a6a672a372b071a6b065b071b032a0b410a3723172a072b07171b065a0b3a072a032a0ba704210a372a0726072b052b271b071a0512150)) = box30328_22_gram206_run0 := by decide +kernel

private theorem box30328_22_gram206_run : box30328_22_gram205_left.bind (run row30328Orientation.signs 28 0x92a6a672a372b071a6b065b071b032a0b410a3723172a072b07171b065a0b3a072a032a0ba704210a372a0726072b052b271b071a0512150) = box30328_22_gram206_run0 :=
  box30328_22_gram206_run0_eq

private def box30328_22_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram206_run0 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram206_left : Option (Grid 12) := box30328_22_gram206_leftRows.map Grid.ofRows
private theorem box30328_22_gram206_left_eq : splitChild? row30328Orientation.signs box30328_22_gram206_run0 0 0 0 7 (82539853424829) false = box30328_22_gram206_left := by decide +kernel

private def box30328_22_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram206_run0 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram206_right : Option (Grid 12) := box30328_22_gram206_rightRows.map Grid.ofRows
private theorem box30328_22_gram206_right_eq : splitChild? row30328Orientation.signs box30328_22_gram206_run0 0 0 0 7 (82539853424829) true = box30328_22_gram206_right := by decide +kernel

private def box30328_22_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram206_left.bind (run row30328Orientation.signs 32 0x6341643143a0a480a8503150a83064a963b880b6538660b563856583807386536572a37263726172a0726072a4324271b0714031a6b076b071b072a07410b3105310321043b831b787656572a372a0726072b07171b072a032a0ba70b370a270b1703170))).map Grid.toRows)
private def box30328_22_gram207_run0 : Option (Grid 12) := box30328_22_gram207_run0Rows.map Grid.ofRows
private theorem box30328_22_gram207_run0_eq : (box30328_22_gram206_left.bind (run row30328Orientation.signs 32 0x6341643143a0a480a8503150a83064a963b880b6538660b563856583807386536572a37263726172a0726072a4324271b0714031a6b076b071b072a07410b3105310321043b831b787656572a372a0726072b07171b072a032a0ba70b370a270b1703170)) = box30328_22_gram207_run0 := by decide +kernel

private def box30328_22_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram207_run0.bind (run row30328Orientation.signs 18 0x6341643143a0a480a8503150a83064a963b880b6538660b563856583807386536572a372))).map Grid.toRows)
private def box30328_22_gram207_run32 : Option (Grid 12) := box30328_22_gram207_run32Rows.map Grid.ofRows
private theorem box30328_22_gram207_run32_eq : (box30328_22_gram207_run0.bind (run row30328Orientation.signs 18 0x6341643143a0a480a8503150a83064a963b880b6538660b563856583807386536572a372)) = box30328_22_gram207_run32 := by decide +kernel

private theorem box30328_22_gram207_run : box30328_22_gram206_left.bind (run row30328Orientation.signs 50 0x6341643143a0a480a8503150a83064a963b880b6538660b563856583807386536572a37263726172a0726072a4324271b0714031a6b076b071b072a07410b3105310321043b831b787656572a372a0726072b07171b072a032a0ba70b370a270b1703170) = box30328_22_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x6341643143a0a480a8503150a83064a963b880b6538660b563856583807386536572a37263726172a0726072a4324271b0714031a6b076b071b072a07410b3105310321043b831b787656572a372a0726072b07171b072a032a0ba70b370a270b1703170 box30328_22_gram207_run0_eq (box30328_22_gram207_run32_eq)

def box30328_22_gram207 : Tree 12 := .close 50 0x6341643143a0a480a8503150a83064a963b880b6538660b563856583807386536572a37263726172a0726072a4324271b0714031a6b076b071b072a07410b3105310321043b831b787656572a372a0726072b07171b072a032a0ba70b370a270b1703170
private theorem box30328_22_gram207_checked : box30328_22_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram206_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram207_run (by decide +kernel)

private def box30328_22_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram206_right.bind (run row30328Orientation.signs 32 0x61a991849872a17291728172617287628732a63263b882b68653a253825397a26572a37272a063b8867382738753a253a37263725310321053b731b7b3703170))).map Grid.toRows)
private def box30328_22_gram208_run0 : Option (Grid 12) := box30328_22_gram208_run0Rows.map Grid.ofRows
private theorem box30328_22_gram208_run0_eq : (box30328_22_gram206_right.bind (run row30328Orientation.signs 32 0x61a991849872a17291728172617287628732a63263b882b68653a253825397a26572a37272a063b8867382738753a253a37263725310321053b731b7b3703170)) = box30328_22_gram208_run0 := by decide +kernel

private theorem box30328_22_gram208_run : box30328_22_gram206_right.bind (run row30328Orientation.signs 32 0x61a991849872a17291728172617287628732a63263b882b68653a253825397a26572a37272a063b8867382738753a253a37263725310321053b731b7b3703170) = box30328_22_gram208_run0 :=
  box30328_22_gram208_run0_eq

def box30328_22_gram208 : Tree 12 := .close 32 0x61a991849872a17291728172617287628732a63263b882b68653a253825397a26572a37272a063b8867382738753a253a37263725310321053b731b7b3703170
private theorem box30328_22_gram208_checked : box30328_22_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram206_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram208_run (by decide +kernel)

def box30328_22_gram206 : Tree 12 := .split 28 0x92a6a672a372b071a6b065b071b032a0b410a3723172a072b07171b065a0b3a072a032a0ba704210a372a0726072b052b271b071a0512150 0 7 (82539853424829) box30328_22_gram207 box30328_22_gram208
private theorem box30328_22_gram206_checked : box30328_22_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram206_run box30328_22_gram206_left_eq box30328_22_gram206_right_eq box30328_22_gram207_checked box30328_22_gram208_checked

private def box30328_22_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram205_right.bind (run row30328Orientation.signs 32 0x31b76072b052b271a05171b065a0b3a072a0a372a172a0726072b052b271b071a05171b072a032a0a372a172a072b052b271b071a05171b072a032a0a672a372a172a072b052b271b071a0512150))).map Grid.toRows)
private def box30328_22_gram209_run0 : Option (Grid 12) := box30328_22_gram209_run0Rows.map Grid.ofRows
private theorem box30328_22_gram209_run0_eq : (box30328_22_gram205_right.bind (run row30328Orientation.signs 32 0x31b76072b052b271a05171b065a0b3a072a0a372a172a0726072b052b271b071a05171b072a032a0a372a172a072b052b271b071a05171b072a032a0a672a372a172a072b052b271b071a0512150)) = box30328_22_gram209_run0 := by decide +kernel

private def box30328_22_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram209_run0.bind (run row30328Orientation.signs 7 0x31b76072b052b271a05171b065a0))).map Grid.toRows)
private def box30328_22_gram209_run32 : Option (Grid 12) := box30328_22_gram209_run32Rows.map Grid.ofRows
private theorem box30328_22_gram209_run32_eq : (box30328_22_gram209_run0.bind (run row30328Orientation.signs 7 0x31b76072b052b271a05171b065a0)) = box30328_22_gram209_run32 := by decide +kernel

private theorem box30328_22_gram209_run : box30328_22_gram205_right.bind (run row30328Orientation.signs 39 0x31b76072b052b271a05171b065a0b3a072a0a372a172a0726072b052b271b071a05171b072a032a0a372a172a072b052b271b071a05171b072a032a0a672a372a172a072b052b271b071a0512150) = box30328_22_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x31b76072b052b271a05171b065a0b3a072a0a372a172a0726072b052b271b071a05171b072a032a0a372a172a072b052b271b071a05171b072a032a0a672a372a172a072b052b271b071a0512150 box30328_22_gram209_run0_eq (box30328_22_gram209_run32_eq)

private def box30328_22_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram209_run32 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram209_left : Option (Grid 12) := box30328_22_gram209_leftRows.map Grid.ofRows
private theorem box30328_22_gram209_left_eq : splitChild? row30328Orientation.signs box30328_22_gram209_run32 0 0 0 7 (82539853424829) false = box30328_22_gram209_left := by decide +kernel

private def box30328_22_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram209_run32 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram209_right : Option (Grid 12) := box30328_22_gram209_rightRows.map Grid.ofRows
private theorem box30328_22_gram209_right_eq : splitChild? row30328Orientation.signs box30328_22_gram209_run32 0 0 0 7 (82539853424829) true = box30328_22_gram209_right := by decide +kernel

private def box30328_22_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram209_left.bind (run row30328Orientation.signs 32 0xa643a372a4324361643164a942a961a963b843b831b792a68653a253a672a372a172917261726532a6b072a0a480ba70b3706370b3105310321063b831b780b697a692a686738073a8538753a253a3726372a0726072b052b071a0514051a6b076b0a1b071b0b2a072a0ba70b3105310321031b7a8b5a0726072b05254b1b271b07171b072a0b370a270b1703170))).map Grid.toRows)
private def box30328_22_gram210_run0 : Option (Grid 12) := box30328_22_gram210_run0Rows.map Grid.ofRows
private theorem box30328_22_gram210_run0_eq : (box30328_22_gram209_left.bind (run row30328Orientation.signs 32 0xa643a372a4324361643164a942a961a963b843b831b792a68653a253a672a372a172917261726532a6b072a0a480ba70b3706370b3105310321063b831b780b697a692a686738073a8538753a253a3726372a0726072b052b071a0514051a6b076b0a1b071b0b2a072a0ba70b3105310321031b7a8b5a0726072b05254b1b271b07171b072a0b370a270b1703170)) = box30328_22_gram210_run0 := by decide +kernel

private def box30328_22_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram210_run0.bind (run row30328Orientation.signs 32 0xa643a372a4324361643164a942a961a963b843b831b792a68653a253a672a372a172917261726532a6b072a0a480ba70b3706370b3105310321063b831b780b697a692a686738073a8538753a253))).map Grid.toRows)
private def box30328_22_gram210_run32 : Option (Grid 12) := box30328_22_gram210_run32Rows.map Grid.ofRows
private theorem box30328_22_gram210_run32_eq : (box30328_22_gram210_run0.bind (run row30328Orientation.signs 32 0xa643a372a4324361643164a942a961a963b843b831b792a68653a253a672a372a172917261726532a6b072a0a480ba70b3706370b3105310321063b831b780b697a692a686738073a8538753a253)) = box30328_22_gram210_run32 := by decide +kernel

private def box30328_22_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram210_run32.bind (run row30328Orientation.signs 7 0xa643a372a4324361643164a942a9))).map Grid.toRows)
private def box30328_22_gram210_run64 : Option (Grid 12) := box30328_22_gram210_run64Rows.map Grid.ofRows
private theorem box30328_22_gram210_run64_eq : (box30328_22_gram210_run32.bind (run row30328Orientation.signs 7 0xa643a372a4324361643164a942a9)) = box30328_22_gram210_run64 := by decide +kernel

private theorem box30328_22_gram210_run : box30328_22_gram209_left.bind (run row30328Orientation.signs 71 0xa643a372a4324361643164a942a961a963b843b831b792a68653a253a672a372a172917261726532a6b072a0a480ba70b3706370b3105310321063b831b780b697a692a686738073a8538753a253a3726372a0726072b052b071a0514051a6b076b0a1b071b0b2a072a0ba70b3105310321031b7a8b5a0726072b05254b1b271b07171b072a0b370a270b1703170) = box30328_22_gram210_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0xa643a372a4324361643164a942a961a963b843b831b792a68653a253a672a372a172917261726532a6b072a0a480ba70b3706370b3105310321063b831b780b697a692a686738073a8538753a253a3726372a0726072b052b071a0514051a6b076b0a1b071b0b2a072a0ba70b3105310321031b7a8b5a0726072b05254b1b271b07171b072a0b370a270b1703170 box30328_22_gram210_run0_eq (run_from_eq row30328Orientation.signs 32 7 0xa643a372a4324361643164a942a961a963b843b831b792a68653a253a672a372a172917261726532a6b072a0a480ba70b3706370b3105310321063b831b780b697a692a686738073a8538753a253 box30328_22_gram210_run32_eq (box30328_22_gram210_run64_eq))

def box30328_22_gram210 : Tree 12 := .close 71 0xa643a372a4324361643164a942a961a963b843b831b792a68653a253a672a372a172917261726532a6b072a0a480ba70b3706370b3105310321063b831b780b697a692a686738073a8538753a253a3726372a0726072b052b071a0514051a6b076b0a1b071b0b2a072a0ba70b3105310321031b7a8b5a0726072b05254b1b271b07171b072a0b370a270b1703170
private theorem box30328_22_gram210_checked : box30328_22_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram209_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram210_run (by decide +kernel)

private def box30328_22_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram209_right.bind (run row30328Orientation.signs 32 0x8052853282b680738653825353828762653272a0637063b882b68653a2538253a372a072607286a072a063b8867382738073a8538753a253a37253103210a8b753b787b0b37063703170))).map Grid.toRows)
private def box30328_22_gram211_run0 : Option (Grid 12) := box30328_22_gram211_run0Rows.map Grid.ofRows
private theorem box30328_22_gram211_run0_eq : (box30328_22_gram209_right.bind (run row30328Orientation.signs 32 0x8052853282b680738653825353828762653272a0637063b882b68653a2538253a372a072607286a072a063b8867382738073a8538753a253a37253103210a8b753b787b0b37063703170)) = box30328_22_gram211_run0 := by decide +kernel

private def box30328_22_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram211_run0.bind (run row30328Orientation.signs 5 0x8052853282b680738653))).map Grid.toRows)
private def box30328_22_gram211_run32 : Option (Grid 12) := box30328_22_gram211_run32Rows.map Grid.ofRows
private theorem box30328_22_gram211_run32_eq : (box30328_22_gram211_run0.bind (run row30328Orientation.signs 5 0x8052853282b680738653)) = box30328_22_gram211_run32 := by decide +kernel

private theorem box30328_22_gram211_run : box30328_22_gram209_right.bind (run row30328Orientation.signs 37 0x8052853282b680738653825353828762653272a0637063b882b68653a2538253a372a072607286a072a063b8867382738073a8538753a253a37253103210a8b753b787b0b37063703170) = box30328_22_gram211_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x8052853282b680738653825353828762653272a0637063b882b68653a2538253a372a072607286a072a063b8867382738073a8538753a253a37253103210a8b753b787b0b37063703170 box30328_22_gram211_run0_eq (box30328_22_gram211_run32_eq)

def box30328_22_gram211 : Tree 12 := .close 37 0x8052853282b680738653825353828762653272a0637063b882b68653a2538253a372a072607286a072a063b8867382738073a8538753a253a37253103210a8b753b787b0b37063703170
private theorem box30328_22_gram211_checked : box30328_22_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram209_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram211_run (by decide +kernel)

def box30328_22_gram209 : Tree 12 := .split 39 0x31b76072b052b271a05171b065a0b3a072a0a372a172a0726072b052b271b071a05171b072a032a0a372a172a072b052b271b071a05171b072a032a0a672a372a172a072b052b271b071a0512150 0 7 (82539853424829) box30328_22_gram210 box30328_22_gram211
private theorem box30328_22_gram209_checked : box30328_22_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram209_run box30328_22_gram209_left_eq box30328_22_gram209_right_eq box30328_22_gram210_checked box30328_22_gram211_checked

def box30328_22_gram205 : Tree 12 := .split 27 0x72b571a56372a172b27171b03270712072b571a5b0a5b052a051a1b0b2a072a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (150992513048507) box30328_22_gram206 box30328_22_gram209
private theorem box30328_22_gram205_checked : box30328_22_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram205_run box30328_22_gram205_left_eq box30328_22_gram205_right_eq box30328_22_gram206_checked box30328_22_gram209_checked

def box30328_22_gram195 : Tree 12 := .split 3 0x615240512150 5 7 (-187146056203559) box30328_22_gram196 box30328_22_gram205
theorem box30328_22_gram195_checked : box30328_22_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram181_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram195_run box30328_22_gram195_left_eq box30328_22_gram195_right_eq box30328_22_gram196_checked box30328_22_gram205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
